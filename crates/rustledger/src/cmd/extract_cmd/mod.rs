//! rledger extract - Extract transactions from bank files.
//!
//! This is the primary rustledger command for importing transactions from
//! CSV, OFX, and other bank statement formats.
//!
//! # Usage
//!
//! ```bash
//! rledger extract bank.csv --account Assets:Bank:Checking
//! rledger extract statement.csv --importer chase
//! ```
//!
//! # Importers Configuration
//!
//! Create an `importers.toml` file to define reusable import profiles with
//! column mappings and account categorization rules:
//!
//! ```toml
//! [[importers]]
//! name = "chase"
//! account = "Assets:Bank:Chase"
//! date_column = "Transaction Date"
//! amount_column = "Amount"
//! date_format = "%m/%d/%Y"
//! # amount_locale = "de_DE"    # optional: comma as the decimal separator
//! # amount_format = "#,##0.00" # optional: fixed-width pattern; must match the whole cell
//!
//! [importers.mappings]
//! "AMAZON" = "Expenses:Shopping"
//! "WHOLE FOODS" = "Expenses:Groceries"
//! ```
//!
//! The file is searched for in the following locations (first found wins):
//! 1. Path specified via `--config` / `--importers-config`
//! 2. `importers.toml` in the current directory
//! 3. `importers.toml` in the user config directory
//!
//! # WASM importers (wave 2.3c+)
//!
//! Beyond the built-in CSV and OFX importers, `rledger extract` can
//! load `.wasm` modules that implement the import ABI defined in
//! `rustledger-plugin-types`. Two flags control discovery:
//!
//! - `--wasm-importer <PATH>` (repeatable) — register one specific
//!   module. Right tool for ad-hoc usage.
//! - `--wasm-importer-dir <DIR>` (repeatable) — scan a directory for
//!   `*.wasm` files. Overrides `wasm_importer_dir` from
//!   `importers.toml` entirely when any CLI flag is set.
//!
//! Priority (highest wins `identify()` collisions): CLI single-file
//! > directory scan > built-ins.
//!
//! ```toml
//! # Persistent multi-dir discovery in importers.toml:
//! wasm_importer_dir = ["~/wasm-importers", "/opt/shared-importers"]
//! ```

mod config;
mod duplicate;
mod existing;
mod ledger_profile;
mod ledgers;
mod outcomes;
mod simplefin;
mod suggest;

/// The codes `extract`'s warnings carry when the caller collects them as
/// records (`ag-rledger`'s `warnings`; see [`run_with_writer`]). `rledger`
/// prints the same warnings as lines, without the code.
pub mod warning_codes {
    // The importer's own diagnostics (a row it skipped or could not read,
    // text it replaced, a balance assertion it left out) carry the codes of
    // `rustledger_importer::ImportCode` instead (`ZERO_AMOUNT`,
    // `INVALID_DATE`, `IMPORTER_REPORTED`, ...), one record per row (#3398).
    // They replaced the single `IMPORTER_WARNING` code, which is retired.

    /// The summary of the transactions `--existing` dedup skipped.
    pub const DUPLICATES_SKIPPED: &str = "DUPLICATES_SKIPPED";
    /// One transaction `--existing` dedup skipped, and why.
    pub const DUPLICATE_SKIPPED: &str = "DUPLICATE_SKIPPED";
    /// More skipped transactions than are listed one by one.
    pub const DUPLICATES_NOT_LISTED: &str = "DUPLICATES_NOT_LISTED";
    /// The `--existing` ledger has errors, so part of it is not compared.
    pub const EXISTING_LEDGER_INCOMPLETE: &str = "EXISTING_LEDGER_INCOMPLETE";
    /// The configured currency is one the account's `open` does not allow.
    pub const CURRENCY_NOT_ALLOWED: &str = "CURRENCY_NOT_ALLOWED";
    /// A `--ledger` profile's `open` currency outranks `--currency`.
    pub const CURRENCY_FLAG_OVERRIDDEN: &str = "CURRENCY_FLAG_OVERRIDDEN";
    /// `--importer` was given, so the matching `--ledger` profile is not used.
    pub const PROFILE_NOT_APPLIED: &str = "PROFILE_NOT_APPLIED";
    /// `importers.toml` could not be applied; the flags are used instead.
    pub const IMPORTERS_CONFIG_NOT_APPLIED: &str = "IMPORTERS_CONFIG_NOT_APPLIED";
    /// An `importers.toml` found by discovery failed to parse, so its
    /// `wasm_importer_dir` is not used.
    pub const IMPORTERS_CONFIG_UNREADABLE: &str = "IMPORTERS_CONFIG_UNREADABLE";
    /// `importers.toml` failed to load, so its payee rewrites (`[payees]`)
    /// are not applied.
    pub const PAYEES_NOT_APPLIED: &str = "PAYEES_NOT_APPLIED";
    /// A `preprocess` command in a config found in the current directory is
    /// not run.
    pub const PREPROCESS_IGNORED: &str = "PREPROCESS_IGNORED";
    /// A `.wasm` file in a scanned importer directory failed to load.
    pub const WASM_IMPORTER_LOAD_FAILED: &str = "WASM_IMPORTER_LOAD_FAILED";
    /// A build without the WASM runtime read the file with another importer,
    /// where a full build would have offered it to the WASM importers first.
    pub const WASM_IMPORTERS_NOT_TRIED: &str = "WASM_IMPORTERS_NOT_TRIED";
    /// `--suggest-categories` had too little training data and did nothing.
    pub const SUGGESTIONS_SKIPPED: &str = "SUGGESTIONS_SKIPPED";
    /// A flag that does not apply to a `SimpleFIN` import was given and ignored.
    pub const SIMPLEFIN_FLAG_IGNORED: &str = "SIMPLEFIN_FLAG_IGNORED";
    /// Invalid JSON in a `SimpleFIN` input (a line break inside a string) was
    /// read anyway; the message names the file and line.
    pub const FEED_INPUT_REPAIRED: &str = "FEED_INPUT_REPAIRED";
    /// The ledger, with this import, disagrees with a feed's balance. A feed
    /// balance is only checked, never asserted.
    pub const FEED_BALANCE_MISMATCH: &str = "FEED_BALANCE_MISMATCH";
    /// `--update-existing` was given for an import that is not a `SimpleFIN` feed.
    pub const UPDATE_EXISTING_NOT_APPLIED: &str = "UPDATE_EXISTING_NOT_APPLIED";
    /// A `--force-import` id that names no transaction of the feed, or one
    /// the ledger already holds by its id link.
    pub const FORCE_IMPORT_UNUSED: &str = "FORCE_IMPORT_UNUSED";
    /// A transfer leg already in the ledger, paired with a new one, posts its
    /// contra elsewhere than the transfer account; only its link is added.
    pub const TRANSFER_EXISTING_CONTRA: &str = "TRANSFER_EXISTING_CONTRA";
    // The importers' row outcomes and the feed conversion's notes carry the
    // codes of the one shared list, `rustledger_importer::ImportCode`.
}

use crate::cmd::completions::ShellType;
use crate::cmd::messages::Messages;
use crate::cmd::report_cmd::{Diagnostic, Diagnostics};
use anyhow::{Context, Result, anyhow};
use clap::Parser;
use config::expand_tilde;
use config::{
    ConfigSource, ImporterEntry, ImportersFile, apply_column, build_config_from_entry,
    find_importers_config, find_importers_config_with_source, find_matching_importers,
    load_importers_config,
};
#[cfg(test)]
use duplicate::load_existing_transactions;
use rustledger_core::{Directive, FormatConfig};
use rustledger_importer::config::CsvConfigBuilder;
use rustledger_importer::toml_entry::EntryFormat;
use rustledger_importer::{
    Importer, ImporterConfig, ImporterRegistry, csv_importer::CsvImporter,
    ofx_importer::OfxImporter,
};
use rustledger_parser::format::canonicalize_directives;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Extract transactions from bank files.
#[derive(Parser, Debug)]
#[command(name = "extract")]
#[command(author, version = crate::VERSION, about, long_about = None)]
pub struct Args {
    /// Generate shell completions and exit
    #[arg(long, value_name = "SHELL", hide = true)]
    pub generate_completions: Option<ShellType>,

    /// The file to extract transactions from
    #[arg(value_name = "FILE")]
    pub file: Option<PathBuf>,

    /// Use a named importer from importers.toml
    #[arg(long, short = 'i')]
    pub importer: Option<String>,

    /// Path to importers.toml configuration file
    #[arg(long, alias = "importers-config")]
    pub config: Option<PathBuf>,

    /// List available importers from config file and exit
    #[arg(long = "list-importers")]
    pub list_importers: bool,

    /// Target account for imported transactions (default: Assets:Bank:Checking)
    //
    // Not a `///` paragraph: clap prints every doc paragraph in `--help`.
    // `None` means the user did not name one, which is genuinely different
    // from naming the default account string: only the former lets extract
    // refuse an unconfigured credit-card import (#2256). Read it through
    // `Args::account_or_default`, which applies the default.
    #[arg(short, long)]
    pub account: Option<String>,

    /// Currency for amounts (default: USD)
    #[arg(short, long)]
    pub currency: Option<String>,

    /// Date column name or index (default: Date)
    #[arg(long)]
    pub date_column: Option<String>,

    /// Date format, strftime-style (default: %Y-%m-%d)
    #[arg(long)]
    pub date_format: Option<String>,

    /// Narration/description column name or index (default: Description)
    #[arg(long)]
    pub narration_column: Option<String>,

    /// Payee column name (optional)
    #[arg(long)]
    pub payee_column: Option<String>,

    /// Amount column name or index (default: Amount)
    #[arg(long)]
    pub amount_column: Option<String>,

    /// Per-row currency column name or index (optional). When set, each row's
    /// currency is read from this column instead of the single `--currency`.
    #[arg(long)]
    pub currency_column: Option<String>,

    /// Locale used to parse amounts, e.g. `de_DE` for `1.234,56`
    #[arg(long)]
    pub amount_locale: Option<String>,

    /// Fixed-width amount pattern, e.g. `#,##0.00`, for fixed-width columns.
    ///
    /// The pattern must match the whole cell, so `5.00` does not match
    /// `#,##0.00`; ordinary CSV exports want `--amount-locale` instead.
    /// `.` and `,` in the pattern are the decimal and grouping places; the
    /// locale decides which characters fill them.
    #[arg(long)]
    pub amount_format: Option<String>,

    /// Debit column (for separate debit/credit columns)
    #[arg(long)]
    pub debit_column: Option<String>,

    /// Credit column (for separate debit/credit columns)
    #[arg(long)]
    pub credit_column: Option<String>,

    /// CSV delimiter (default: ,)
    #[arg(long)]
    pub delimiter: Option<char>,

    /// Number of header rows to skip (default: 0)
    #[arg(long)]
    pub skip_rows: Option<usize>,

    /// Invert sign of amounts
    #[arg(long)]
    pub invert_sign: bool,

    /// Preserve rows whose amount is exactly zero (e.g. balance markers).
    /// Default behavior drops them, matching most banks' use of zero rows
    /// as status filler — see issue #972.
    #[arg(long)]
    pub include_zero_amounts: bool,

    #[allow(
        clippy::doc_markdown,
        reason = "clap prints this doc as `--help` text, where backticks would show"
    )]
    /// SimpleFIN: keep pending transactions, flagged `!` and dated by their
    /// purchase date. By default they are skipped until they post.
    #[arg(long)]
    pub include_pending: bool,

    #[allow(
        clippy::doc_markdown,
        reason = "clap prints this doc as `--help` text, where backticks would show"
    )]
    /// SimpleFIN: the time zone a timestamp's date is taken in, an IANA name
    /// (America/New_York) or a UTC offset (-05:00). Default: the system's.
    #[arg(long, value_name = "TZ", allow_hyphen_values = true)]
    pub timezone: Option<String>,

    #[allow(
        clippy::doc_markdown,
        reason = "clap prints this doc as `--help` text, where backticks would show"
    )]
    /// SimpleFIN: write the in-place updates to the --existing ledger (a pending
    /// entry that posted takes its posting date, `*` and the new link; an entry
    /// whose feed id changed, or an unlinked one cleanly matched by text, gains
    /// the feed link; the other leg of a transfer gains the transfer link).
    /// Without it they are only shown, as a diff.
    #[arg(long, requires = "existing")]
    pub update_existing: bool,

    /// Days apart a transaction may be from an existing entry with the
    /// same account and amount and still be taken for it (the rule verify
    /// uses). Such a near-dated match is not imported, and is reported.
    #[arg(long, value_name = "DAYS", default_value_t = rustledger_ops::matching::DEFAULT_DATE_TOLERANCE_DAYS)]
    pub date_tolerance: u32,

    /// Import this transaction even though it looks like a duplicate of an
    /// existing entry dated nearby: its id as the check line prints it
    /// (ofx-…, csv-…, TRN-…), or row:N for a row with no id. Repeatable.
    #[arg(long, value_name = "ID")]
    pub force_import: Vec<String>,

    #[allow(
        clippy::doc_markdown,
        reason = "clap prints this doc as `--help` text, where backticks would show"
    )]
    /// SimpleFIN: the account each leg of a transfer between two mapped
    /// accounts, and a payment onto a liability, posts its contra to
    /// (default: Assets:Transfers; also `transfer_account` in importers.toml).
    /// The ledger must open it.
    #[arg(long, value_name = "ACCOUNT")]
    pub transfer_account: Option<String>,

    #[allow(
        clippy::doc_markdown,
        reason = "clap prints this doc as `--help` text, where backticks would show"
    )]
    /// SimpleFIN: days apart, in either order, the two legs of a transfer may
    /// be dated (default: 5; also `transfer_window_days` in importers.toml).
    #[arg(long, value_name = "DAYS")]
    pub transfer_window: Option<u32>,

    /// List every transaction found already in the ledger, rather than one
    /// count per account for those matched by their id link
    #[arg(short, long)]
    pub verbose: bool,

    /// Hidden: the date a `SimpleFIN` import's future-date warning takes as
    /// today, so a test does not depend on the clock.
    #[arg(long, value_name = "DATE", hide = true)]
    pub today: Option<rustledger_core::NaiveDate>,

    /// Auto-detect CSV format (delimiter, columns, date format)
    #[arg(long, conflicts_with_all = [
        "date_column", "date_format", "narration_column", "amount_column",
        "delimiter", "skip_rows", "no_header", "debit_column", "credit_column",
        "payee_column", "currency_column",
    ])]
    pub auto: bool,

    /// CSV has no header row
    #[arg(long)]
    pub no_header: bool,

    /// Categorize transactions using the built-in merchant dictionary
    /// (e.g. NETFLIX → Expenses:Subscriptions:Streaming) instead of leaving
    /// unmatched rows at Expenses:Unknown. Can also be set per-importer in
    /// importers.toml via `use_merchant_dict = true`.
    #[arg(long)]
    pub use_merchant_dict: bool,

    /// Write output to a file instead of stdout
    #[arg(short, long, value_name = "FILE")]
    pub output: Option<PathBuf>,

    /// Overwrite `--output` even when it already has content. Without this,
    /// extract refuses to truncate a non-empty file, because doing so destroys
    /// whatever is already there (previous imports, hand-written narrations,
    /// metadata, manual categorization).
    #[arg(long)]
    pub force: bool,

    /// Existing ledger file for duplicate detection
    #[arg(long, value_name = "FILE")]
    pub existing: Option<PathBuf>,

    /// Read importer profiles from a ledger's `open` directives (#2257).
    ///
    /// An account that declares `importer:` and `importer-pattern:` supplies
    /// the target account — and its currency, when it opens with exactly one —
    /// so they need not be repeated in `importers.toml`. Separate from
    /// `--existing`, which is only about duplicate detection.
    #[arg(long, value_name = "FILE")]
    pub ledger: Option<PathBuf>,

    /// Use ML to suggest accounts for transactions the rules engine didn't
    /// categorize. Trains a Naive Bayes model on the `--existing` ledger and
    /// replaces the configured fallback contra-accounts (the importer's
    /// `default_expense` and `default_income`, defaulting to
    /// `Expenses:Unknown` / `Income:Unknown`) with the prediction.
    /// Requires `--existing`.
    #[arg(long, requires = "existing")]
    pub suggest_categories: bool,

    /// Append a balance assertion with the given amount (e.g., "1234.56")
    #[arg(long, value_name = "AMOUNT")]
    pub balance: Option<String>,

    /// Date for the balance assertion (defaults to today)
    #[arg(long, value_name = "DATE")]
    pub balance_date: Option<String>,

    /// Register a specific WASM importer module ahead of the built-in
    /// CSV/OFX importers. May be specified multiple times. Each
    /// `<PATH>` must be a `.wasm` file. User-specified modules take
    /// precedence over discovered ones and over built-ins — this is
    /// the right flag for ad-hoc one-off usage.
    #[arg(long, value_name = "PATH")]
    pub wasm_importer: Vec<PathBuf>,

    /// Scan a directory for `*.wasm` importer modules at startup. May
    /// be specified multiple times for multi-dir setups. Overrides
    /// `wasm_importer_dir` from `importers.toml` entirely when any
    /// `--wasm-importer-dir` flag is present. Non-`.wasm` files are
    /// silently skipped; subdirectories are not recursed into.
    #[arg(long, value_name = "DIR")]
    pub wasm_importer_dir: Vec<PathBuf>,
}

/// How many skipped rows of each kind (ordinary, flagged) the `--existing`
/// report lists before summarizing the rest.
const MAX_LISTED_SKIPS: usize = 20;

/// Drop the transactions `--existing` already holds, reporting each one.
///
/// Matching is [`rustledger_ops::dedup::find_import_duplicates`], scoped to the
/// importer's `account`: existing transactions are a multiset (each absorbs at
/// most one new row, so two identical coffees on one day survive a ledger that
/// holds one), a shared `^ofx-…` / `^csv-…` id link is decisive, and only
/// transactions posting to that account in the same commodity are compared
/// (#2421). The counts of every skip, and a bounded sample of skipped rows
/// with their reasons, are written to `report`, so a transaction never
/// disappears silently.
#[cfg(test)]
fn filter_existing_duplicates(
    directives: Vec<Directive>,
    existing: &[rustledger_core::Transaction],
    account: &str,
    report: &mut Messages<'_>,
) -> Result<Vec<Directive>> {
    let dropped = {
        let new: Vec<&rustledger_core::Transaction> = directives
            .iter()
            .filter_map(|d| match d {
                Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .collect();
        report_existing_duplicates(&new, existing, account, report)
    };
    let mut txn_index = 0;
    Ok(directives
        .into_iter()
        .filter(|d| {
            if matches!(d, Directive::Transaction(_)) {
                txn_index += 1;
                !dropped[txn_index - 1]
            } else {
                true
            }
        })
        .collect())
}

/// Which of `new` the `--existing` ledger already holds (`true` at its
/// index), with the report [`filter_existing_duplicates`] describes.
#[cfg(test)]
fn report_existing_duplicates(
    new: &[&rustledger_core::Transaction],
    existing: &[rustledger_core::Transaction],
    account: &str,
    report: &mut Messages<'_>,
) -> Vec<bool> {
    let mut dropped = vec![false; new.len()];
    for m in report_existing_matches(new, existing, account, report, &MatchReport::default()) {
        dropped[m.new_index] = true;
    }
    dropped
}

/// How [`report_existing_matches`] matches and reports.
pub(super) struct MatchReport<'a> {
    /// The matching rules; a `date_tolerance_days` above 0 turns on the
    /// near-date pass (decision 25).
    pub(super) config: rustledger_ops::dedup::FuzzyDedupConfig,
    /// List each id-link match (`-v`), rather than one count line for the
    /// account. Id-link matches are certain, so a routine re-run has
    /// nothing in them to review.
    pub(super) list_id_links: bool,
    /// Where each existing transaction is (`file:line`), for the check line
    /// of a near-date match.
    pub(super) locations: Option<&'a [String]>,
    /// How `--force-import` names each of `new` (decision 28), aligned with
    /// it; the check line of a near-date match prints it.
    pub(super) handles: Option<&'a [String]>,
}

impl Default for MatchReport<'_> {
    /// The statement path's reporting: the same-date rules, every match
    /// listed.
    fn default() -> Self {
        Self {
            config: rustledger_ops::dedup::FuzzyDedupConfig::default(),
            list_id_links: true,
            locations: None,
            handles: None,
        }
    }
}

/// The matches of `new` against the `--existing` ledger, reported as
/// `filter_existing_duplicates` describes.
///
/// A match worth a second look is flagged in the report with its own
/// listing allowance: one resting on the money alone, one whose feed id
/// changed (a `SimpleFIN` institution reissued it, or two look-alike
/// transactions; bridge-issues #28), a posted feed entry whose pending
/// entry the ledger holds (#3397), and a near-date match (decision 25),
/// which is not imported. A feed id change and a pending entry that posted
/// are updated in place by a `SimpleFIN` import (decision 18), which says
/// so.
fn report_existing_matches(
    new: &[&rustledger_core::Transaction],
    existing: &[rustledger_core::Transaction],
    account: &str,
    report: &mut Messages<'_>,
    options: &MatchReport<'_>,
) -> Vec<rustledger_ops::dedup::ImportDuplicate> {
    use rustledger_ops::dedup::DuplicateReason;

    let existing_refs: Vec<&rustledger_core::Transaction> = existing.iter().collect();
    let matches = rustledger_ops::dedup::find_import_duplicates(
        new,
        &existing_refs,
        Some(account),
        &options.config,
    );
    if matches.is_empty() {
        return matches;
    }

    let (mut by_id, mut amount_only, mut pending_posted, mut near_date) = (0, 0, 0, 0);
    for m in &matches {
        match m.reason {
            // A pending charge that posted under its own id updates its
            // entry: counted and listed with those that posted under a new id.
            DuplicateReason::IdLink(_)
                if rustledger_ops::feed::posted_under_same_id(
                    new[m.new_index],
                    &existing[m.existing_index],
                    &m.reason,
                ) =>
            {
                pending_posted += 1;
            }
            DuplicateReason::IdLink(_) => by_id += 1,
            DuplicateReason::AmountOnly => amount_only += 1,
            DuplicateReason::PendingPosted => pending_posted += 1,
            DuplicateReason::NearDate { .. } => near_date += 1,
            _ => {}
        }
    }
    // Certain matches, counted on one line per account unless `-v`.
    if !options.list_id_links && by_id > 0 {
        let line = format!("{account}: {by_id} already imported (id link)");
        report.emit_as(
            Diagnostic {
                code: Some(warning_codes::DUPLICATES_SKIPPED.to_string()),
                account: Some(account.to_string()),
                ..Diagnostic::message(line.clone())
            },
            &line,
        );
    }
    let counted = if options.list_id_links { 0 } else { by_id };
    let listed_total = matches.len() - counted;
    if listed_total == 0 {
        return matches;
    }
    let summary = if listed_total == near_date {
        format!(
            "{account}: {near_date} possible duplicate(s) dated within {} day(s) of an \
             existing entry, not imported:",
            options.config.date_tolerance_days
        )
    } else {
        format!(
            "Filtered {} duplicate transaction(s) already in the existing ledger \
         ({}{} by date, amount and text{}{}){}:",
            listed_total - near_date,
            if options.list_id_links {
                format!("{by_id} by id link, ")
            } else {
                String::new()
            },
            listed_total - near_date - (by_id - counted) - amount_only - pending_posted,
            if amount_only > 0 {
                format!(", {amount_only} by date and amount alone")
            } else {
                String::new()
            },
            if pending_posted > 0 {
                format!(", {pending_posted} as the posted form of a pending entry")
            } else {
                String::new()
            },
            if near_date > 0 {
                format!(
                    "; {near_date} possible duplicate(s) dated within {} day(s) not imported",
                    options.config.date_tolerance_days
                )
            } else {
                String::new()
            },
        )
    };
    report.emit_as(
        Diagnostic {
            code: Some(warning_codes::DUPLICATES_SKIPPED.to_string()),
            account: Some(account.to_string()),
            ..Diagnostic::message(summary.trim_end_matches(':'))
        },
        &summary,
    );
    let describe = |t: &rustledger_core::Transaction| {
        let amount = t
            .postings
            .iter()
            .find(|p| p.account.as_str() == account)
            // A row matched unscoped (it never posts to `account`) shows its
            // first posting, which is what it was compared on.
            .or_else(|| t.postings.first())
            .and_then(|p| p.units.as_ref())
            .and_then(|u| Some(format!(" {} {}", u.number()?, u.currency()?)))
            .unwrap_or_default();
        match &t.payee {
            Some(payee) => format!("{} \"{payee}\" \"{}\"{amount}", t.date, t.narration),
            None => format!("{} \"{}\"{amount}", t.date, t.narration),
        }
    };
    // A full re-import skips every row, so listing them all buries the
    // terminal in tens of thousands of lines nobody reads. List a bounded
    // sample of each kind instead: the flagged matches are the ones worth
    // checking, so they get their own allowance and never hide behind
    // ordinary ones. The summary line above always has the full counts.
    let (mut listed, mut listed_flagged, mut unlisted) = (0usize, 0usize, 0usize);
    for m in &matches {
        let (new_txn, old_txn) = (new[m.new_index], &existing[m.existing_index]);
        // A pending charge that posted under its own id is an id-link match
        // that still updates the entry, so it is listed like one that
        // posted under a new id.
        let posted_same_id =
            rustledger_ops::feed::posted_under_same_id(new_txn, old_txn, &m.reason);
        if !options.list_id_links
            && !posted_same_id
            && matches!(m.reason, DuplicateReason::IdLink(_))
        {
            continue;
        }
        let check = match &m.reason {
            DuplicateReason::IdLink(_) if posted_same_id => Some(format!(
                " -- the existing entry is still pending, dated by its purchase; it posted on {} \
                 under the same id: the in-place update gives it that date, removes its \
                 pending marker, and `*` if its flag is still the importer's `!`",
                new_txn.date
            )),
            // A match with no text on either side rests on the money alone;
            // two different description-less rows on one day for one amount
            // look the same, so say so where the user will see it.
            DuplicateReason::AmountOnly => {
                Some(" -- check: nothing but the date and amount ties these together".to_string())
            }
            DuplicateReason::PendingPosted => Some(format!(
                " -- the existing entry is still pending, dated by its purchase; it posted on {}: \
                 the in-place update gives it that date and the new link, and `*` if its \
                 flag is still the importer's `!`",
                new_txn.date
            )),
            DuplicateReason::NearDate { days } => {
                let location = options
                    .locations
                    .and_then(|l| l.get(m.existing_index))
                    .map(|l| format!(" {l}"))
                    .unwrap_or_default();
                let id = options
                    .handles
                    .and_then(|h| h.get(m.new_index))
                    .cloned()
                    .unwrap_or_else(|| existing::import_handle(new_txn, None, m.new_index));
                Some(format!(
                    " -- check: possible duplicate of {} \"{}\"{location} (dates {days} day(s) \
                     apart) — not imported; use --force-import {id} to import it",
                    old_txn.date,
                    old_txn.description(),
                ))
            }
            _ => rustledger_ops::dedup::changed_feed_id(new_txn, old_txn).map(|(now, before)| {
                format!(
                    " -- check: the feed id changed from ^{before} to ^{now}; the bank \
                     reissued it, or these are two look-alike transactions. The in-place \
                     update adds ^{now} to the existing entry"
                )
            }),
        };
        let shown = if check.is_some() {
            &mut listed_flagged
        } else {
            &mut listed
        };
        if *shown == MAX_LISTED_SKIPS {
            unlisted += 1;
            continue;
        }
        *shown += 1;
        let skipped = match &m.reason {
            DuplicateReason::NearDate { .. } => {
                format!("{}{}", describe(new_txn), check.unwrap_or_default())
            }
            _ => format!(
                "skipped {} ({}; existing: {}){}",
                describe(new_txn),
                m.reason,
                describe(old_txn),
                check.unwrap_or_default(),
            ),
        };
        report.emit_as(
            Diagnostic {
                code: Some(warning_codes::DUPLICATE_SKIPPED.to_string()),
                date: Some(new_txn.date),
                account: Some(account.to_string()),
                ..Diagnostic::message(skipped.clone())
            },
            format_args!("  {skipped}"),
        );
    }
    if unlisted > 0 {
        let more = format!(
            "... and {unlisted} more skipped transaction(s) not listed \
             (at most {MAX_LISTED_SKIPS} of each kind are shown)"
        );
        report.emit_as(
            Diagnostic {
                code: Some(warning_codes::DUPLICATES_NOT_LISTED.to_string()),
                account: Some(account.to_string()),
                ..Diagnostic::message(more.clone())
            },
            format_args!("  {more}"),
        );
    }
    matches
}

/// List available importers — both TOML profiles and engines.
///
/// TOML profiles (for `--importer <name>`) and registered engines
/// (built-in CSV/OFX plus any `--wasm-importer`/scanned modules) are
/// orthogonal concepts: a TOML profile is a pre-configured
/// [`ImporterConfig`] driven by `CsvImporter`; an engine is the actual
/// trait implementation that consumes a config.
pub fn list_importers(args: &Args) -> Result<()> {
    let mut stdout = io::stdout().lock();
    list_importers_with_writer(args, &mut stdout, None, &mut io::stderr())
}

/// List available importers, writing the listing to `out` and the WASM
/// registry's notes to `err_out`.
///
/// Writer-injectable variant of [`list_importers`] used by `ag-rledger`.
/// Behavior is otherwise identical. Warnings (a WASM importer that failed to
/// load, an unreadable `importers.toml`) go to `warnings` when one is given,
/// as records with a code from [`warning_codes`], and otherwise to `err_out`
/// as the lines `rledger` prints.
pub fn list_importers_with_writer<W: Write>(
    args: &Args,
    out: &mut W,
    warnings: Option<&mut dyn Diagnostics>,
    err_out: &mut dyn Write,
) -> Result<()> {
    let err_out = &mut Messages::new(err_out, warnings);
    // ===== TOML profiles =====
    //
    // Optional: if no config file is present we still want to list
    // the registered engines, so this is a soft find rather than the
    // hard "must have config" error the original code had.
    if let Some(config_path) = find_importers_config(args.config.as_deref())? {
        let config = load_importers_config(&config_path)?;
        if config.importers.is_empty() {
            writeln!(out, "No TOML profiles in {}", config_path.display())?;
        } else {
            writeln!(out, "TOML profiles in {}:", config_path.display())?;
            for imp in &config.importers {
                if let Some(pattern) = &imp.filename_pattern {
                    writeln!(
                        out,
                        "  {} (pattern: {}) -> {}",
                        imp.name,
                        pattern,
                        imp.account.as_deref().unwrap_or("(default)")
                    )?;
                } else {
                    writeln!(
                        out,
                        "  {} -> {}",
                        imp.name,
                        imp.account.as_deref().unwrap_or("(default)")
                    )?;
                }
            }
        }
    } else {
        writeln!(
            out,
            "(no importers.toml found — listing registered engines only)"
        )?;
    }
    writeln!(out)?;

    // ===== Registered importer engines =====
    //
    // Always shown — at minimum CSV + OFX, plus any WASM-discovered
    // modules. Build a fresh registry from args so users see exactly
    // what this invocation would dispatch through.
    let registry = build_registry_to(args, err_out)?;
    writeln!(out, "Registered importer engines:")?;
    for (name, description) in registry.list_importers() {
        writeln!(out, "  {name} - {description}")?;
    }
    if let Some(note) = untried_wasm_importers(args) {
        writeln!(out, "  (not loaded: {note})")?;
    }

    Ok(())
}

/// Resolve which config entry applies to `filename`, by the one rule.
///
/// `--importer <name>` wins; otherwise a `filename_pattern` glob, with the
/// long-standing fallbacks: exactly one match uses it, no match with exactly
/// one importer defined uses that, no match with several is an error, and
/// several matches is an error.
///
/// Extracted because it existed twice — once inline in the `--config` branch,
/// once re-implemented in [`maybe_preprocess`] — and the copies disagreed:
/// the preprocess copy had no single-importer fallback and took the first of
/// several matches instead of reporting the ambiguity. Two resolvers meant the
/// entry that RAN a command could differ from the entry that then extracted.
fn resolve_config_entry<'a>(
    args: &Args,
    importers_file: &'a ImportersFile,
    file: &Path,
    filename: &str,
) -> Result<Option<&'a rustledger_importer::toml_entry::ImporterEntry>> {
    resolve_config_entry_named(
        args,
        args.importer.as_deref(),
        importers_file,
        file,
        filename,
    )
}

/// As [`resolve_config_entry`], but with the entry name supplied explicitly so
/// a `--ledger` profile can name one (#2257) without forging an `Args`.
///
/// `file` is the statement as the user gave it (before any `preprocess`):
/// when several entries match `filename`, its header settles which one
/// applies (see [`entries_the_header_allows`]).
fn resolve_config_entry_named<'a>(
    args: &Args,
    importer_name: Option<&str>,
    importers_file: &'a ImportersFile,
    file: &Path,
    filename: &str,
) -> Result<Option<&'a rustledger_importer::toml_entry::ImporterEntry>> {
    if let Some(name) = importer_name {
        return Ok(importers_file.importers.iter().find(|e| e.name == name));
    }
    if importers_file.importers.is_empty() {
        return Ok(None);
    }
    let matches = find_matching_importers(importers_file, filename);
    match matches.len() {
        1 => Ok(Some(matches[0])),
        0 if importers_file.importers.len() == 1 => Ok(Some(&importers_file.importers[0])),
        0 => {
            let available: Vec<&str> = importers_file
                .importers
                .iter()
                .map(|e| e.name.as_str())
                .collect();
            Err(anyhow!(
                "No importer matches file '{}'. Use --importer to select one: {}",
                filename,
                available.join(", ")
            ))
        }
        _ => {
            let (allowed, why) = entries_the_header_allows(args, &matches, file);
            if let [only] = allowed.as_slice() {
                return Ok(Some(only));
            }
            let names: Vec<&str> = matches.iter().map(|e| e.name.as_str()).collect();
            Err(anyhow!(
                "Multiple importers match file '{}': {}. Use --importer to select one.\n  \
                 the file's header did not settle it:\n    {}",
                filename,
                names.join(", "),
                why.join("\n    ")
            ))
        }
    }
}

/// Of several entries whose `filename_pattern` matches a file, the ones its
/// header allows, plus one line per entry saying why (#2295).
///
/// An entry is ruled out only when a column it configures BY NAME is missing
/// from the file's header, read with that entry's own delimiter and header
/// setting, exactly as extraction would read it. Starling's GBP and EUR
/// statements share a filename shape and differ only in `Amount (GBP)` versus
/// `Amount (EUR)`, so two entries naming those columns are told apart by the
/// header alone.
///
/// Everything the header cannot speak to is kept, never guessed away: an
/// entry for another format (`type = "ofx"`), one that runs `preprocess` (its
/// columns describe the command's output, not this file), a headerless one,
/// one that names no columns (indices or the defaults only), one whose config
/// does not build, and every entry when the file cannot be read as text. So a
/// single survivor is the only entry that could read the file, and anything
/// else stays the existing "multiple importers match" refusal.
///
/// CLI column flags are applied first, as they will be to the entry used, so
/// `--amount-column` counts as configuring that column.
fn entries_the_header_allows<'a>(
    args: &Args,
    candidates: &[&'a rustledger_importer::toml_entry::ImporterEntry],
    file: &Path,
) -> (
    Vec<&'a rustledger_importer::toml_entry::ImporterEntry>,
    Vec<String>,
) {
    let content = fs::read_to_string(file);
    let mut allowed = Vec::new();
    let mut why = Vec::new();
    for &entry in candidates {
        let name = &entry.name;
        let merged = overlay_cli_args(entry, args);
        let verdict: std::result::Result<Vec<(&str, String)>, String> = (|| {
            match merged.entry_format() {
                Ok(EntryFormat::Csv) => {}
                Ok(_) => return Err("is not a CSV entry, so its columns cannot be checked".into()),
                Err(e) => return Err(format!("cannot be checked: {e}")),
            }
            if merged.preprocess.is_some() {
                return Err("runs `preprocess`, so it reads the command's output, \
                            not this file's header"
                    .into());
            }
            let named = merged
                .named_columns()
                .map_err(|e| format!("cannot be checked: {e}"))?;
            if named.is_empty() {
                return Err("names no columns by name, so the header cannot rule it out".into());
            }
            let config =
                build_config_from_entry(&merged).map_err(|e| format!("cannot be checked: {e}"))?;
            let rustledger_importer::config::ImporterType::Csv(csv) = &config.importer_type;
            let content = content
                .as_ref()
                .map_err(|e| format!("cannot be checked: the file could not be read ({e})"))?;
            let header = CsvImporter::header(content, csv)
                .map_err(|e| format!("cannot be checked: the header could not be read ({e})"))?
                .ok_or_else(|| {
                    "reads files with no header row, so its columns cannot be checked".to_string()
                })?;
            Ok(named
                .into_iter()
                .filter(|(_, column)| !header.contains(column))
                .collect())
        })();
        match verdict {
            Ok(missing) if missing.is_empty() => {
                allowed.push(entry);
                why.push(format!("'{name}': has every column it names"));
            }
            Ok(missing) => {
                let missing: Vec<String> = missing
                    .iter()
                    .map(|(key, column)| format!("{key} {column:?}"))
                    .collect();
                why.push(format!("'{name}': header has no {}", missing.join(", ")));
            }
            Err(reason) => {
                allowed.push(entry);
                why.push(format!("'{name}': {reason}"));
            }
        }
    }
    (allowed, why)
}

/// Run the resolved config entry's external `preprocess` command, if any.
///
/// The entry is resolved the same way the CSV config branch resolves it —
/// by `--importer` name, else by `filename_pattern` glob — from the same
/// config file. Returns a temp file (with a `.csv` suffix so extension
/// dispatch lands on the CSV importer) holding the command's stdout, or
/// `None` when no entry with `preprocess` applies. Any `{input}` argument
/// is replaced with the statement path; a missing placeholder is fine for
/// commands that read their input elsewhere.
///
/// Trust model: this executes a command from the config, so it is honored
/// ONLY when the config is the user's own — named with `--config`, or found
/// in the user config directory. A `./importers.toml` discovered by looking
/// around the current directory is IGNORED for this field, with a warning.
///
/// The difference matters more than the "same as a shell alias" framing
/// suggested. A shell alias lives in your dotfiles; a cwd-discovered config
/// belongs to whoever put a file in that directory — an unzipped statement
/// bundle, a cloned repo, a shared downloads folder. Otherwise
/// `rledger extract statement.csv` would execute an arbitrary command
/// because of where the terminal happened to be. This is the boundary
/// `direnv` requires an explicit `allow` for.
/// Replaced with the statement's path in each `preprocess` argument.
///
/// Named rather than inlined: `{input}` inside a call trips clippy's
/// `literal_string_with_formatting_args`.
const INPUT_PLACEHOLDER: &str = "{input}";

/// Shells whose `-c` argument is a COMMAND STRING, not a filename.
///
/// Splicing a path into one of those is command injection, because the shell
/// re-parses it: `a;touch PWNED;b.pdf` is three commands. The filename is not
/// under the config author's control — importing files you downloaded is the
/// whole point of this feature — so the config being trusted says nothing
/// about the path being safe.
const SHELLS: &[&str] = &[
    "sh", "bash", "zsh", "dash", "ksh", "ash", "fish", "csh", "tcsh",
];

/// Reject `{input}` spliced INTO a shell command string.
///
/// `["pdftotext", "-layout", "{input}", "-"]` is safe: there is no shell, and
/// the placeholder is a whole argv element, so the path arrives as one
/// argument whatever it contains.
///
/// `["sh", "-c", "pdftotext {input} - | to-csv"]` is not: `sh -c` parses its
/// argument as source. Verified — a file named `a;touch PWNED;b.pdf` creates
/// `PWNED`, with a config that is entirely the user's own, so every provenance
/// gate in this module passes and the command still runs.
///
/// Refusing rather than warning: this is stderr in the middle of a batch
/// import, the failure is silent when it works and catastrophic when it does
/// not, and the remedy is one line. The feature has never shipped, so nothing
/// is being broken.
///
/// `{input}` as its own argv element is still allowed after a shell, which is
/// what makes the positional form work: `sh -c '… "$1" …' _ {input}` puts the
/// path in `$1`, where the shell never re-parses it.
fn reject_shell_splice(program: &str, argv: &[String]) -> Result<()> {
    let base = Path::new(program)
        .file_name()
        .map_or(program, |f| f.to_str().unwrap_or(program));
    if !SHELLS.contains(&base) {
        return Ok(());
    }
    // A whole-element `{input}` is the safe form; only EMBEDDED placeholders
    // end up inside something the shell re-parses.
    let Some(bad) = argv
        .iter()
        .find(|a| a.contains(INPUT_PLACEHOLDER) && a.trim() != INPUT_PLACEHOLDER)
    else {
        return Ok(());
    };
    Err(anyhow!(
        "`preprocess` splices {INPUT_PLACEHOLDER} into a `{base}` command string, \
         which is command injection: the shell re-parses the statement's \
         filename, and a file named `a;rm -rf ~;b.pdf` would run `rm`.\n\
         \n\
         Found: {bad:?}\n\
         \n\
         Pass the path as a positional argument instead, so the shell never \
         re-parses it:\n\
         \n    preprocess = [\"{base}\", \"-c\", \"… \\\"$1\\\" …\", \"_\", \"{INPUT_PLACEHOLDER}\"]\n\
         \n\
         Or drop the shell entirely — {INPUT_PLACEHOLDER} as its own argv \
         element is always safe:\n\
         \n    preprocess = [\"pdftotext\", \"-layout\", \"{INPUT_PLACEHOLDER}\", \"-\"]"
    ))
}

/// Which `preprocess` argv applies to `file`, if any.
///
/// Split out of [`maybe_preprocess`] so that config discovery — the fallible
/// part — can be made TOLERANT for a config the user never pointed at, while
/// failures from actually running the command always propagate.
fn resolve_preprocess_argv(
    args: &Args,
    file: &Path,
    err_out: &mut Messages<'_>,
) -> Result<Option<Vec<String>>> {
    let Some((config_path, source)) = find_importers_config_with_source(args.config.as_deref())?
    else {
        return Ok(None);
    };
    let importers_file = load_importers_config(&config_path)?;

    // An EARLY-OUT, not a guard — say so, because the difference matters to
    // whoever reads this next. Almost no importers.toml declares `preprocess`,
    // and this skips resolving an entry on every extract run that cannot
    // possibly need one.
    //
    // It is deliberately NOT what keeps `--auto` working: sabotaging it away
    // fails no test, because the silencing in `maybe_preprocess` already
    // covers every case this does. Anyone tempted to lean on it for
    // correctness should lean on that instead.
    if !importers_file
        .importers
        .iter()
        .any(|e| e.preprocess.is_some())
    {
        return Ok(None);
    }

    let filename = file
        .file_name()
        .map(|f| f.to_string_lossy().to_string())
        .unwrap_or_default();

    // ONE resolver, shared with the `--config` branch below, so the entry that
    // preprocesses is by construction the entry that then extracts. Resolving
    // it separately here meant this path had no single-importer fallback and
    // ran the command on the FIRST of several matches, before the other branch
    // reported the ambiguity — a side effect ahead of an error.
    let entry = resolve_config_entry(args, &importers_file, file, &filename)?;
    let Some(argv) = entry.and_then(|e| e.preprocess.as_ref()) else {
        return Ok(None);
    };

    if source == ConfigSource::CurrentDirectory {
        err_out.warn(
            warning_codes::PREPROCESS_IGNORED,
            format!(
                "ignoring `preprocess` in {} — a config found in the \
                 current directory is not run. Pass it with --config if it is \
                 yours.",
                config_path.display()
            ),
        );
        return Ok(None);
    }
    Ok(Some(argv.clone()))
}

/// Run the resolved config entry's external `preprocess` command, if any.
///
/// The entry is resolved the same way the CSV config branch resolves it —
/// by `--importer` name, else by `filename_pattern` glob — from the same
/// config file. Returns a temp file (with a `.csv` suffix so extension
/// dispatch lands on the CSV importer) holding the command's stdout, or
/// `None` when no entry with `preprocess` applies. Any `{input}` argument
/// is replaced with the statement path; a missing placeholder is fine for
/// commands that read their input elsewhere.
///
/// Trust model: this executes a command from the config, so it is honored
/// ONLY when the config is the user's own — named with `--config`, or found
/// in the user config directory. A `./importers.toml` discovered by looking
/// around the current directory is IGNORED for this field, with a warning.
///
/// The difference matters more than the "same as a shell alias" framing
/// suggested. A shell alias lives in your dotfiles; a cwd-discovered config
/// belongs to whoever put a file in that directory — an unzipped statement
/// bundle, a cloned repo, a shared downloads folder. Otherwise
/// `rledger extract statement.csv` would execute an arbitrary command
/// because of where the terminal happened to be. This is the boundary
/// `direnv` requires an explicit `allow` for.
///
/// Discovery never reports its own errors. `--auto` and the raw-argument path
/// build their config without reading importers.toml at all, so a broken or
/// ambiguous file lying around must not fail them — before this split, the mere
/// presence of one did. Paths that DO use a config re-load it below and report
/// the same error from there.
fn maybe_preprocess(
    args: &Args,
    file: &Path,
    err_out: &mut Messages<'_>,
) -> Result<Option<tempfile::NamedTempFile>> {
    // A config problem discovered HERE is never reported here.
    //
    // Not swallowing it: every path that actually uses a config loads and
    // resolves it again in the branch below, and reports the identical error
    // from there. Reporting it from preprocessing only adds the case where a
    // path that does NOT use a config — `--auto`, raw arguments — is failed by
    // a file it would never have read.
    //
    // This started life as `if !(args.config.is_some() || args.importer.is_some())`,
    // on the theory that a user who named a config should hear about it.
    // Sabotaging the condition showed it changed nothing observable: with the
    // guard made unconditional, `--config broken.toml` still errors, from the
    // branch below. A condition whose removal no test can detect is complexity
    // pretending to be caution.
    let argv = match resolve_preprocess_argv(args, file, err_out) {
        Ok(Some(argv)) => argv,
        Ok(None) | Err(_) => return Ok(None),
    };

    let [program, rest @ ..] = argv.as_slice() else {
        return Err(anyhow!("`preprocess` must name a command"));
    };
    reject_shell_splice(program, rest)?;

    let input = file.to_string_lossy();
    let cmd_args: Vec<String> = rest
        .iter()
        .map(|a| a.replace(INPUT_PLACEHOLDER, &input))
        .collect();
    let _ = writeln!(
        err_out,
        "Preprocessing with: {program} {}",
        cmd_args.join(" ")
    );
    let tmp = tempfile::Builder::new()
        .prefix("rledger-preprocess-")
        .suffix(".csv")
        .tempfile()
        .context("failed to create preprocess temp file")?;

    // stdout goes STRAIGHT to the temp file. `Command::output()` buffered the
    // whole of it in memory first and then copied it back out — two full
    // copies of a statement that can be large once a PDF is flattened to text.
    // stderr is still captured, because it is only read to build an error.
    let stdout = tmp
        .reopen()
        .context("failed to open preprocess temp file for writing")?;
    let output = std::process::Command::new(program)
        .args(&cmd_args)
        .stdin(std::process::Stdio::null())
        .stdout(stdout)
        .stderr(std::process::Stdio::piped())
        .output()
        .with_context(|| format!("failed to run preprocess command `{program}`"))?;
    if !output.status.success() {
        return Err(anyhow!(
            "preprocess command `{program}` failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(Some(tmp))
}

/// The account used when nothing else supplies one.
///
/// Applied by `Args::account_or_default` rather than by clap, so that an
/// unset `--account` stays `None` and is distinguishable from one set to this
/// same string. It is an `Assets:` account, which is what makes an
/// unconfigured credit-card import wrong (#2256).
const DEFAULT_ACCOUNT: &str = "Assets:Bank:Checking";

/// Defaults for the CSV flags that have an `importers.toml` counterpart.
///
/// These used to be clap `default_value`s, which made an unset flag
/// indistinguishable from one set to its default. That is harmless when the
/// flags are the only source, and wrong the moment an entry is involved: a
/// default nobody typed would overwrite `skip_rows = 1` or `currency = "GBP"`
/// from the config. So the flags stay `None` until a value is needed, the same
/// reasoning `DEFAULT_ACCOUNT` records for `--account` (#2304).
const DEFAULT_CURRENCY: &str = "USD";
const DEFAULT_DATE_COLUMN: &str = "Date";
const DEFAULT_DATE_FORMAT: &str = "%Y-%m-%d";
const DEFAULT_NARRATION_COLUMN: &str = "Description";
const DEFAULT_AMOUNT_COLUMN: &str = "Amount";
const DEFAULT_DELIMITER: char = ',';

impl Args {
    /// The account to post to when nothing else supplies one.
    fn account_or_default(&self) -> String {
        self.account
            .clone()
            .unwrap_or_else(|| DEFAULT_ACCOUNT.to_string())
    }

    fn currency_or_default(&self) -> String {
        self.currency
            .clone()
            .unwrap_or_else(|| DEFAULT_CURRENCY.to_string())
    }

    fn date_column_or_default(&self) -> String {
        self.date_column
            .clone()
            .unwrap_or_else(|| DEFAULT_DATE_COLUMN.to_string())
    }

    fn date_format_or_default(&self) -> String {
        self.date_format
            .clone()
            .unwrap_or_else(|| DEFAULT_DATE_FORMAT.to_string())
    }

    fn narration_column_or_default(&self) -> String {
        self.narration_column
            .clone()
            .unwrap_or_else(|| DEFAULT_NARRATION_COLUMN.to_string())
    }

    fn amount_column_or_default(&self) -> String {
        self.amount_column
            .clone()
            .unwrap_or_else(|| DEFAULT_AMOUNT_COLUMN.to_string())
    }

    fn delimiter_or_default(&self) -> char {
        self.delimiter.unwrap_or(DEFAULT_DELIMITER)
    }
}

/// An `importers.toml` entry with every flag the user actually passed laid
/// over it.
///
/// Precedence is coded default, then the entry, then the command line — a
/// flag you type outranks a file you wrote earlier. The entry path used to
/// build from the entry alone, so `--account`, `--invert-sign`, `--skip-rows`
/// and every column flag were accepted and then silently discarded whenever
/// `--importer` or `--config` was in play (#2304). A shared entry for several
/// accounts at one bank could not be told which account a file belonged to.
///
/// Merging at the entry rather than into the built config means a flag goes
/// through exactly the parsing and validation its TOML key does, so passing
/// `--date-column 3` and writing `date_column = 3` produce the same config.
/// Boolean flags can only be switched on from the command line, so `false`
/// means "not passed" and leaves the entry alone.
///
/// A `--ledger` profile still outranks both for account and currency; that is
/// applied after this, on the built config.
fn overlay_cli_args(entry: &ImporterEntry, args: &Args) -> ImporterEntry {
    let text = |s: &String| toml::Value::String(s.clone());
    let mut merged = entry.clone();
    if let Some(v) = &args.account {
        merged.account = Some(v.clone());
    }
    if let Some(v) = &args.currency {
        merged.currency = Some(v.clone());
    }
    if let Some(v) = &args.date_column {
        merged.date_column = Some(text(v));
    }
    if let Some(v) = &args.date_format {
        merged.date_format = Some(v.clone());
    }
    if let Some(v) = &args.narration_column {
        merged.narration_column = Some(text(v));
    }
    if let Some(v) = &args.payee_column {
        merged.payee_column = Some(text(v));
    }
    if let Some(v) = &args.amount_column {
        merged.amount_column = Some(text(v));
    }
    if let Some(v) = &args.currency_column {
        merged.currency_column = Some(text(v));
    }
    if let Some(v) = &args.debit_column {
        merged.debit_column = Some(text(v));
    }
    if let Some(v) = &args.credit_column {
        merged.credit_column = Some(text(v));
    }
    if let Some(v) = &args.amount_locale {
        merged.amount_locale = Some(v.clone());
    }
    if let Some(v) = &args.amount_format {
        merged.amount_format = Some(v.clone());
    }
    if let Some(c) = args.delimiter {
        merged.delimiter = Some(c.to_string());
    }
    if let Some(n) = args.skip_rows {
        merged.skip_rows = Some(n);
    }
    if args.no_header {
        merged.skip_header = Some(true);
    }
    if args.invert_sign {
        merged.invert_amounts = Some(true);
    }
    if args.use_merchant_dict {
        merged.use_merchant_dict = Some(true);
    }
    merged
}

/// A `--ledger` profile's currency outranks `--currency` (the `open` is the
/// account's declaration). When the two disagree the flag is not used, which
/// must be said rather than dropped silently.
fn profile_overrides_currency_flag(
    profile: &ledger_profile::LedgerProfile,
    args: &Args,
) -> Option<String> {
    let declared = profile.currency.as_deref()?;
    let flag = args.currency.as_deref()?;
    (declared != flag).then(|| {
        format!(
            "--currency {flag} is not used: the --ledger profile for {} declares {declared}",
            profile.account
        )
    })
}

/// Refuse a configured currency the parser cannot read as a commodity,
/// naming where it came from (`source`).
///
/// A value like `usd` or `€` used to surface as "canonical formatter failed
/// to re-parse", and an empty string as amounts with no commodity at all. Shared by the CSV path ([`resolve_entry_currency`]) and
/// the OFX/WASM path, so every importer type refuses the same values with
/// the same message (#2517).
fn check_currency(currency: &str, source: &str) -> Result<()> {
    if !rustledger_parser::is_valid_currency(currency) {
        anyhow::bail!(
            "{source} is {currency:?}, which is not a valid commodity \
             (commodities are upper-case, like `USD` or `EUR`)"
        );
    }
    Ok(())
}

/// Give a CSV entry that names no `currency` the one its account is opened
/// with, or refuse; and check a currency that IS configured (from the entry,
/// `--currency` or the default) is a valid commodity, warning when the
/// account's `open` does not allow it.
///
/// Precedence, highest first: a `--ledger` profile, `--currency`, the entry's
/// `currency`, the account's single `open` currency, else an error. The
/// configured value always wins over a disagreeing `open`; the warning makes
/// the disagreement visible before `rledger check` does.
///
/// Every other source of a CSV config states a currency: `--currency`, a
/// `--ledger` profile, and the raw-argument and `--auto` paths (whose
/// `--currency` default is documented). An `importers.toml` entry that left it
/// out used to get `USD` from deep inside the importer, so a euro account was
/// silently booked in dollars (#2464). The account's `open` directive is the
/// next best authority: when `--ledger` (or, if it never opens the account,
/// `--existing`) opens the account with exactly one currency, that is the
/// currency. Includes are followed, and a later `close` does not matter. With
/// none, or several, nothing can say which one the statement is in, and
/// guessing is the bug, so the import stops and says how to fix it.
///
/// An entry with a `currency_column` may still have no default; its rows
/// carry their own currency, and a row with a blank cell is refused by the
/// importer rather than defaulted.
fn resolve_entry_currency(
    config: ImporterConfig,
    entry_name: Option<&str>,
    args: &Args,
    loaded: &mut ledgers::Ledgers,
    report: &mut Messages<'_>,
) -> Result<ImporterConfig> {
    let mut ledgers: Vec<&Path> = Vec::new();
    for path in [args.ledger.as_deref(), args.existing.as_deref()]
        .into_iter()
        .flatten()
    {
        if !ledgers.contains(&path) {
            ledgers.push(path);
        }
    }
    if let Some(currency) = &config.currency {
        // Where the value came from, for the messages below.
        let source = match (args.currency.as_deref(), entry_name) {
            (Some(flag), _) if flag == currency => "--currency".to_string(),
            (_, Some(name)) => format!("`currency` in the '{name}' entry of importers.toml"),
            _ => "the default currency".to_string(),
        };
        check_currency(currency, &source)?;
        // A configured currency the account's `open` does not allow is a
        // misconfiguration `rledger check` would reject on every imported
        // posting. The configured value still wins (it is what the user
        // asked for), but say so now rather than after the import.
        for path in &ledgers {
            let lookup = ledger_profile::open_currencies(loaded, path, &config.account)?;
            if let Some(allowed) = lookup.currencies {
                if !allowed.is_empty() && !allowed.contains(currency) {
                    let message = format!(
                        "{source} books {currency}, but `open {}` in {} allows \
                         only {}; `rledger check` will reject these postings",
                        config.account,
                        path.display(),
                        allowed.join(", ")
                    );
                    report.emit_as(
                        Diagnostic {
                            code: Some(warning_codes::CURRENCY_NOT_ALLOWED.to_string()),
                            account: Some(config.account.clone()),
                            ..Diagnostic::message(message.clone())
                        },
                        format_args!("warning: {message}"),
                    );
                }
                break;
            }
        }
        return Ok(config);
    }
    let mut why = Vec::new();
    for path in &ledgers {
        let lookup = ledger_profile::open_currencies(loaded, path, &config.account)?;
        match lookup.currencies {
            Some(currencies) => match currencies.as_slice() {
                [one] => {
                    writeln!(
                        report,
                        "Using currency {one} from the `open {}` directive in {}",
                        config.account,
                        path.display()
                    )?;
                    return Ok(ImporterConfig {
                        currency: Some(one.clone()),
                        ..config
                    });
                }
                // The first ledger that opens the account is the authority:
                // an ambiguous `open` there is not overruled by another file.
                [] => {
                    why.push(format!(
                        "`open {}` in {} declares no currency",
                        config.account,
                        path.display()
                    ));
                    break;
                }
                many => {
                    why.push(format!(
                        "`open {}` in {} declares {}, more than one",
                        config.account,
                        path.display(),
                        many.join(", ")
                    ));
                    break;
                }
            },
            None => why.push(match &lookup.load_errors {
                Some((count, first)) => format!(
                    "no `open {}` directive loaded from {}, which has {count} load \
                     error(s) (first: {first}); the `open` may be in the part that failed",
                    config.account,
                    path.display(),
                ),
                None => format!(
                    "{} has no `open {}` directive",
                    path.display(),
                    config.account
                ),
            }),
        }
    }

    let rustledger_importer::config::ImporterType::Csv(csv) = &config.importer_type;
    if csv.currency_column.is_some() {
        return Ok(config);
    }
    if why.is_empty() {
        why.push(
            "no --ledger or --existing ledger was given to read the account's \
             `open` directive from"
                .to_string(),
        );
    }
    let name = entry_name.unwrap_or("(unnamed)");
    anyhow::bail!(
        "importer '{name}' does not set `currency`, and it cannot be taken from \
         the ledger: {}\n  \
         set `currency = \"...\"` in the '{name}' entry of importers.toml, or \
         pass --currency",
        why.join("; ")
    )
}

/// The currency for a non-CSV importer (OFX, WASM), checked as the CSV path
/// checks it (#2517).
///
/// Precedence, highest first: a `--ledger` profile, `--currency`, the entry's
/// `currency`, the default. A profile's currency comes from a parsed `open`
/// directive, the default is a constant, and `--currency` is checked when the
/// run starts, so only the entry's value is checked here. Either used to
/// reach the output or fail later with an unrelated message.
fn minimal_currency(
    profile: Option<&ledger_profile::LedgerProfile>,
    args: &Args,
    entry: Option<&MinimalEntry>,
) -> Result<String> {
    if let Some(currency) = profile.and_then(|p| p.currency.clone()) {
        return Ok(currency);
    }
    if let Some(currency) = &args.currency {
        // Checked once, at the start of the run, for every importer type.
        return Ok(currency.clone());
    }
    if let Some(entry) = entry
        && let Some(currency) = &entry.currency
    {
        check_currency(
            currency,
            &format!("`currency` in the '{}' entry of importers.toml", entry.name),
        )?;
        return Ok(currency.clone());
    }
    Ok(DEFAULT_CURRENCY.to_string())
}

/// The fields a non-CSV dispatcher can take from an `importers.toml` entry.
///
/// Deliberately not the whole `ImporterEntry`: the column-mapping fields
/// describe delimited text and mean nothing to a self-describing format, so
/// carrying them here would invite using them.
struct MinimalEntry {
    name: String,
    format: Option<String>,
    account: Option<String>,
    currency: Option<String>,
}

/// Resolve the entry that applies to this file, if a config exists at all.
///
/// `Ok(None)` covers the ordinary "no config, or nothing in it applies" case.
/// An `Err` means the config exists and is broken or ambiguous.
fn load_minimal_entry(
    args: &Args,
    file: &Path,
    importer_name: Option<&str>,
) -> Result<Option<MinimalEntry>> {
    let Some(config_path) = find_importers_config(args.config.as_deref())? else {
        return Ok(None);
    };
    let importers_file = load_importers_config(&config_path)?;
    let filename = file
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .unwrap_or_default();
    let Some(entry) = resolve_config_entry_named(
        args,
        importer_name.or(args.importer.as_deref()),
        &importers_file,
        file,
        filename,
    )?
    else {
        return Ok(None);
    };
    // Surface an unrecognized `type` here rather than treating it as CSV.
    entry.entry_format()?;
    Ok(Some(MinimalEntry {
        name: entry.name.clone(),
        format: entry.format.clone(),
        account: entry.account.clone(),
        currency: entry.currency.clone(),
    }))
}

/// Entry lookup for the dispatch decision. Silent on failure by design: this
/// runs before we know whether the config will be used at all, and a path that
/// would never read one must not be failed by it.
fn resolve_entry_for_dispatch(
    args: &Args,
    file: &Path,
    profile_entry_name: Option<&str>,
) -> Option<MinimalEntry> {
    load_minimal_entry(args, file, profile_entry_name)
        .ok()
        .flatten()
}

/// Entry lookup for the non-CSV config branch.
///
/// Warns rather than fails. WASM importers share this branch, and erroring
/// would fail a `--wasm-importer` run whose config simply has no entry
/// matching the file — something that worked before #2260. Falling back to
/// the CLI arguments keeps that working, and the warning means the fallback
/// is visible instead of silent, which was the actual complaint.
fn entry_for_minimal_config(
    args: &Args,
    file: &Path,
    importer_name: Option<&str>,
    warn_on_failure: bool,
    err_out: &mut Messages<'_>,
) -> Option<MinimalEntry> {
    match load_minimal_entry(args, file, importer_name) {
        Ok(entry) => entry,
        Err(e) => {
            // Silent when a `--ledger` profile already supplied the account:
            // saying we fell back to `--account` would simply be untrue.
            if warn_on_failure {
                err_out.warn(
                    warning_codes::IMPORTERS_CONFIG_NOT_APPLIED,
                    format!(
                        "could not apply importers.toml ({e}); \
                         using --account/--currency instead"
                    ),
                );
            }
            None
        }
    }
}

/// The payee rewrite rules for this run (#2550): the `[importers.payees]` of
/// the entry the statement was imported through (`entry_name`), then the
/// file's shared `[payees]` table.
///
/// The shared table applies whenever an `importers.toml` is found, on every
/// path, `--auto` and raw column flags included: it is a property of the
/// user's ledger, not of one bank's layout, like `wasm_importer_dir`.
///
/// A config that fails to load is an error when the run already depends on it
/// (named with `--config`, or an entry from it was used). Otherwise the file
/// is one the run would not have read, and a broken one must not fail it (see
/// `test_auto_is_not_failed_by_an_unparsable_config_it_never_reads`), so it is
/// skipped with a warning rather than silently.
fn resolve_payee_rules(
    args: &Args,
    entry_name: Option<&str>,
    err_out: &mut Messages<'_>,
) -> Result<rustledger_importer::payees::PayeeRules> {
    let strict = args.config.is_some() || entry_name.is_some();
    let path = match find_importers_config(args.config.as_deref()) {
        Ok(Some(path)) => path,
        Ok(None) => return Ok(rustledger_importer::payees::PayeeRules::new()),
        Err(e) if strict => return Err(e),
        Err(_) => return Ok(rustledger_importer::payees::PayeeRules::new()),
    };
    match load_importers_config(&path) {
        Ok(file) => file.payee_rules(entry_name),
        Err(e) if strict => Err(e),
        Err(e) => {
            err_out.warn(
                warning_codes::PAYEES_NOT_APPLIED,
                format!("{e:#}; its payee rewrites ([payees]) are not applied"),
            );
            Ok(rustledger_importer::payees::PayeeRules::new())
        }
    }
}

/// Pick the importer for a given file + CLI args.
///
/// - If the user explicitly chose a TOML entry (`--importer <name>`),
///   force [`CsvImporter`]: TOML profiles are CSV-only by definition
///   of [`rustledger_importer::config::ImporterType`] today, and the
///   profile's column mappings would be lost if registry-identify
///   silently routed the file to a different engine (e.g. a
///   `.ofx`-named file picked up by `OfxImporter`).
/// - Otherwise let the registry identify by extension. This is the
///   path WASM importers reach via `--wasm-importer` /
///   `--wasm-importer-dir` — including when combined with
///   `--config` for pattern-matched TOML profiles. (Earlier this
///   function also force-CSV'd when `--config` was set alone; that
///   meant `--wasm-importer my.wasm --config x.toml` silently
///   ignored the WASM module. Fixed by limiting the force-CSV path
///   to `--importer`.)
/// - Fall back to [`CsvImporter`] for unknown extensions (e.g. `.qbo`
///   Quicken exports) so users with custom-extension TOML entries
///   keep working.
fn select_importer(
    registry: &ImporterRegistry,
    file: &Path,
    entry_named: bool,
    entry_format: Option<EntryFormat>,
) -> Arc<dyn Importer> {
    if entry_named {
        // `--importer` used to force CSV unconditionally, so naming an OFX
        // statement's entry parsed it as CSV (#2260). An entry that declares
        // its format is dispatched to that parser; one that declares nothing
        // keeps the old CSV default.
        return match entry_format {
            Some(EntryFormat::Ofx) => Arc::new(OfxImporter),
            _ => Arc::new(CsvImporter),
        };
    }
    registry
        .identify(file)
        .unwrap_or_else(|| Arc::new(CsvImporter) as Arc<dyn Importer>)
}

fn importers_config_not_found_message() -> anyhow::Error {
    let user_path = crate::config::user_config_file("importers.toml").map_or_else(
        || "the user config directory".to_string(),
        |p| p.display().to_string(),
    );
    anyhow!("No importers.toml found. Create one in the current directory or at {user_path}")
}

/// [`resolve_scan_dirs_to`], warning on stderr. For tests.
#[cfg(all(test, feature = "python-plugin-wasm"))]
fn resolve_scan_dirs(args: &Args) -> Result<Vec<PathBuf>> {
    resolve_scan_dirs_to(args, &mut Messages::new(&mut io::stderr(), None))
}

/// Resolve the list of directories to scan for WASM importers.
///
/// Top-level dispatcher; the two real branches are
/// [`resolve_scan_dirs_explicit`] (user named a config file with
/// `--config`, errors propagate) and [`resolve_scan_dirs_implicit`]
/// (no flag, soft-discover from default locations, errors warn-and-
/// degrade, the warning going to `err_out`). CLI `--wasm-importer-dir`
/// flags override both and short-circuit the toml lookup entirely.
fn resolve_scan_dirs_to(args: &Args, err_out: &mut Messages<'_>) -> Result<Vec<PathBuf>> {
    if !args.wasm_importer_dir.is_empty() {
        return Ok(args.wasm_importer_dir.clone());
    }
    match args.config.as_deref() {
        Some(path) => resolve_scan_dirs_explicit(path),
        None => Ok(resolve_scan_dirs_implicit(err_out)),
    }
}

/// User passed `--config <path>` explicitly. Missing or malformed
/// file is a real error — the user asked for this file by name, so
/// silently degrading would hide the bug they want to know about.
fn resolve_scan_dirs_explicit(path: &Path) -> Result<Vec<PathBuf>> {
    let cfg_path = find_importers_config(Some(path))?
        .ok_or_else(|| anyhow!("Importers config not found: {}", path.display()))?;
    let cfg = load_importers_config(&cfg_path)?;
    Ok(cfg
        .wasm_importer_dir
        .into_vec()
        .into_iter()
        .map(|p| expand_tilde(&p))
        .collect())
}

/// No `--config` flag — soft-discover in default locations
/// (cwd `importers.toml` then the user config directory).
/// A missing file is expected; a malformed file is unusual but not
/// fatal (the user didn't explicitly point at it). Print a warning
/// for the malformed case so the user can find their mistake.
fn resolve_scan_dirs_implicit(err_out: &mut Messages<'_>) -> Vec<PathBuf> {
    let cfg_path = match find_importers_config(None) {
        Ok(Some(p)) => p,
        Ok(None) | Err(_) => return Vec::new(),
    };
    match load_importers_config(&cfg_path) {
        Ok(cfg) => cfg
            .wasm_importer_dir
            .into_vec()
            .into_iter()
            .map(|p| expand_tilde(&p))
            .collect(),
        Err(e) => {
            // Visible warning instead of silent loss — the user's
            // wasm_importer_dir setting would otherwise vanish with
            // no signal that the file even exists.
            err_out.warn(
                warning_codes::IMPORTERS_CONFIG_UNREADABLE,
                format!(
                    "implicit importers.toml at {} failed to parse: {e:#}; ignoring wasm_importer_dir",
                    cfg_path.display()
                ),
            );
            Vec::new()
        }
    }
}

/// [`build_registry_to`], with its notes on stderr. For tests.
#[cfg(test)]
fn build_registry(args: &Args) -> Result<ImporterRegistry> {
    build_registry_to(args, &mut Messages::new(&mut io::stderr(), None))
}

/// Build an [`ImporterRegistry`] with WASM importers registered ahead
/// of the built-in CSV/OFX importers, so user-discovered modules win
/// the `identify()` race. Priority (highest first):
///
/// 1. CLI `--wasm-importer <PATH>` (explicit per-invocation,
///    repeatable)
/// 2. CLI `--wasm-importer-dir <DIR>` (repeatable) OR
///    `wasm_importer_dir` from `importers.toml` (CLI flags win
///    entirely — they're not merged with the toml setting)
/// 3. Built-in CSV + OFX importers (always present, registered last)
///
/// Per-dir scan failures (a single malformed `.wasm` among many) are
/// written to `err_out`, with each importer loaded and each directory
/// scanned, but don't abort startup — see `ImporterRegistry::register_wasm_dir`'s
/// skip-and-collect semantics.
// Without the WASM importers, `args` and `err_out` are unused: those
// importers read every flag and write every note.
#[cfg_attr(
    not(feature = "python-plugin-wasm"),
    allow(unused_variables, clippy::needless_pass_by_ref_mut)
)]
fn build_registry_to(args: &Args, err_out: &mut Messages<'_>) -> Result<ImporterRegistry> {
    let mut registry = ImporterRegistry::new();

    // 1 + 2. WASM importer loading (sandboxed `.wasm` importers). Gated behind
    //    `python-plugin-wasm` so a `--no-default-features` build carries no
    //    `wasmtime`/cranelift dependency (#1427); without the feature the
    //    `--wasm-importer`/`--wasm-importer-dir` flags are an error naming
    //    what is missing (before #2541 they were accepted and ignored, so
    //    the run reported only that nothing was extracted).
    #[cfg(not(feature = "python-plugin-wasm"))]
    if let Some(path) = args
        .wasm_importer
        .first()
        .or(args.wasm_importer_dir.first())
    {
        anyhow::bail!(
            "cannot load WASM importers from {}: {}",
            path.display(),
            crate::plugin_budget::NO_PLUGIN_RUNTIMES
        );
    }
    #[cfg(feature = "python-plugin-wasm")]
    {
        // The host's time budget, if one is configured (`[plugins]
        // max_time_secs` / `--plugin-max-time-secs`), for every importer.
        let mut runtime = rustledger_importer::WasmRuntimeConfig::default();
        if let Some(secs) = crate::plugin_budget::max_time_secs() {
            runtime.max_time_secs = secs;
        }
        if let Some(bytes) = crate::plugin_budget::max_memory_bytes() {
            runtime.max_memory = bytes;
        }

        // 1. CLI --wasm-importer paths (explicit precedence — registered
        //    first so they win identify()). Single-file failures abort
        //    because the user explicitly named this path; if it's wrong,
        //    silently skipping would be worse than erroring out.
        for path in &args.wasm_importer {
            let name = registry
                .register_wasm_from_path_with_config(path, runtime)
                .with_context(|| format!("failed to load WASM importer {}", path.display()))?;
            let _ = writeln!(
                err_out,
                "loaded WASM importer `{name}` from {}",
                path.display()
            );
        }

        // 2. Directory scan(s): CLI flags override toml entirely.
        //    Multiple dirs are scanned in order. `~` is expanded for
        //    toml-supplied paths (CLI paths get shell expansion).
        let scan_dirs: Vec<PathBuf> = resolve_scan_dirs_to(args, err_out)?;
        for dir in &scan_dirs {
            let report = registry
                .register_wasm_dir_with_config(dir, runtime)
                .with_context(|| {
                    format!("failed to scan WASM importer directory {}", dir.display())
                })?;
            if !report.loaded.is_empty() || !report.failures.is_empty() {
                let _ = writeln!(
                    err_out,
                    "WASM importer scan {}: loaded {}, failed {}",
                    dir.display(),
                    report.loaded.len(),
                    report.failures.len(),
                );
            }
            for (failed_path, err) in &report.failures {
                let message = format!("failed to load {}: {err}", failed_path.display());
                err_out.emit_as(
                    Diagnostic {
                        code: Some(warning_codes::WASM_IMPORTER_LOAD_FAILED.to_string()),
                        ..Diagnostic::message(message.clone())
                    },
                    format_args!("  warning: {message}"),
                );
            }
        }
    }

    // 3. Built-ins last so any user importer takes precedence on
    //    identify() collisions.
    registry.register(rustledger_importer::OfxImporter);
    registry.register(rustledger_importer::csv_importer::CsvImporter);

    Ok(registry)
}

// `parse_amount_locale` moved to `rustledger_importer::toml_entry` (the
// canonical config-schema module, shared with the WASI component).
use rustledger_importer::toml_entry::parse_amount_locale;

/// Refuse output configurations that would destroy an existing ledger.
///
/// `--output` opens the target with `File::create`, which truncates. That is
/// fine for a fresh file and catastrophic for one the user has been editing:
/// a second `extract` into the same path replaces prior imports, hand-written
/// narrations, metadata, and manual categorization with only the newly
/// extracted directives (#2251).
///
/// Two configurations are rejected here, before any extraction work happens,
/// so the user is not told "extracted N transactions" by a run that then fails:
///
/// - `--existing` and `--output` naming the same file. There is no correct
///   outcome: the file is read for dedup and then overwritten with only the
///   *non*-duplicate remainder, so the better the dedup works the more it
///   deletes. In the all-duplicates case the ledger is emptied outright.
///   `--force` does NOT override this, because it cannot express anything the
///   user could plausibly want; merging into an existing ledger is future work.
/// - A non-empty `--output` target without `--force`.
fn validate_output_target(args: &Args) -> Result<()> {
    let Some(ref output) = args.output else {
        return Ok(());
    };

    if let Some(ref existing) = args.existing {
        // Compare canonicalized paths so `./l.beancount` and `l.beancount`
        // are recognized as the same file. canonicalize() requires the path
        // to exist; if either side does not resolve, fall back to comparing
        // as given rather than silently skipping the check.
        let same = match (existing.canonicalize(), output.canonicalize()) {
            (Ok(a), Ok(b)) => a == b,
            _ => existing == output,
        };
        if same {
            anyhow::bail!(
                "--existing and --output name the same file ({})\n  \
                 this would read it for duplicate detection and then overwrite it \
                 with only the non-duplicate transactions, deleting everything else\n  \
                 try: --output to a different file, or append with `rledger extract … >> {}`",
                output.display(),
                output.display()
            );
        }
    }

    if !args.force {
        // Treat only a non-empty regular file as content worth protecting;
        // a 0-byte file is indistinguishable from "not started yet".
        if let Ok(meta) = fs::metadata(output)
            && meta.is_file()
            && meta.len() > 0
        {
            anyhow::bail!(
                "refusing to overwrite {} ({} bytes)\n  \
                 --output truncates the target, which would destroy its current \
                 contents (previous imports, narrations, metadata)\n  \
                 try: append with `rledger extract … >> {}`, write elsewhere, \
                 or pass --force to overwrite deliberately",
                output.display(),
                meta.len(),
                output.display()
            );
        }
    }

    Ok(())
}

/// Run the extract command with the given arguments, writing extracted
/// directives to stdout.
///
/// Thin wrapper over [`run_with_writer`] for the synchronous `rledger`
/// binary; `ag-rledger` calls `run_with_writer` with a buffer.
pub fn run(args: &Args, file: &Path) -> Result<()> {
    let mut stdout = io::stdout().lock();
    run_with_writer(args, file, &mut stdout, None, &mut io::stderr())
}

/// Run the extract command, writing extracted directives to `out`.
///
/// A `--output <file>` flag still writes to disk. Progress lines (and the
/// "Wrote output to ..." note) go to `err_out`, which `rledger` points at
/// stderr. Warnings (a skipped duplicate, an importer's row error, a
/// currency the account's `open` does not allow, ...) go to `warnings` when
/// one is given, as records with a code from [`warning_codes`], and
/// otherwise to `err_out` as the lines `rledger` prints. `ag-rledger` passes
/// both: on the process's stderr its messages never reached an agent
/// (#2546), and as prose in its envelope they had to be parsed back apart
/// (#2566).
pub fn run_with_writer<W: Write>(
    args: &Args,
    file: &Path,
    out: &mut W,
    warnings: Option<&mut dyn Diagnostics>,
    err_out: &mut dyn Write,
) -> Result<()> {
    run_with_ledgers(
        args,
        file,
        out,
        &mut Messages::new(err_out, warnings),
        &mut ledgers::Ledgers::default(),
    )
}

/// In a build without the WASM runtime, a note naming the `.wasm` importers
/// that `wasm_importer_dir` (from `importers.toml`) points at: they cannot
/// be loaded, so they were not tried (#2541). `None` when there are none,
/// and always in a build with the runtime, which tries them.
///
/// The setting itself is accepted silently, since one `importers.toml` may
/// serve full builds too; the note goes where its absence would mislead:
/// an error that no importer matched or nothing was extracted, and a
/// warning when another importer read the file instead.
#[cfg(not(feature = "python-plugin-wasm"))]
fn untried_wasm_importers(args: &Args) -> Option<String> {
    // Its errors (an explicit config that is missing or malformed) are the
    // CSV path's to report.
    let dirs = resolve_scan_dirs_to(args, &mut Messages::new(&mut io::sink(), None)).ok()?;
    let mut names = Vec::new();
    let mut shown = Vec::new();
    for dir in &dirs {
        let Ok(scan) = rustledger_plugin::wasm_dir_scan::collect_wasm_paths(dir) else {
            continue;
        };
        if scan.sorted_paths.is_empty() {
            continue;
        }
        shown.push(dir.display().to_string());
        names.extend(
            scan.sorted_paths
                .iter()
                .filter_map(|p| p.file_name())
                .map(|n| n.to_string_lossy().into_owned()),
        );
    }
    let count = match names.len() {
        0 => return None,
        1 => "the WASM importer".to_string(),
        n => format!("the {n} WASM importers"),
    };
    Some(format!(
        "this rledger has no WASM runtime, so {count} in {} ({}) {} not tried; \
         `cargo install rustledger` includes it",
        shown.join(", "),
        names.join(", "),
        if names.len() == 1 { "was" } else { "were" }
    ))
}

/// A build with the WASM runtime loads and tries every importer it names.
#[cfg(feature = "python-plugin-wasm")]
#[allow(clippy::unnecessary_wraps)]
const fn untried_wasm_importers(_args: &Args) -> Option<String> {
    None
}

/// `error` with `note` (from [`untried_wasm_importers`]) added, if any.
fn with_wasm_note(error: anyhow::Error, note: Option<&str>) -> anyhow::Error {
    match note {
        Some(note) => anyhow!("{error:#}\n  note: {note}"),
        None => error,
    }
}

/// [`run_with_writer`], reading `--ledger` and `--existing` through `ledgers`.
///
/// Every reader of those files (the profile lookup, the currency lookup and
/// dedup) goes through the one `Ledgers`, so each path is loaded once per run
/// however many of them need it (#2503).
fn run_with_ledgers<W: Write>(
    args: &Args,
    file: &Path,
    out: &mut W,
    err_out: &mut Messages<'_>,
    ledgers: &mut ledgers::Ledgers,
) -> Result<()> {
    // Validate the output target BEFORE any extraction work, so a run that
    // cannot safely write never reports having extracted anything (#2251).
    validate_output_target(args)?;

    // `--currency` is refused here, once, whichever importer reads the file
    // (#2517): the CSV path checked it, but the OFX and WASM paths let `usd`
    // or `€` through to the output. Checked even when a `--ledger` profile
    // will outrank it, since an invalid flag is a typo either way.
    if let Some(currency) = &args.currency {
        check_currency(currency, "--currency")?;
    }

    // A saved SimpleFIN response, recognized by its structure or forced
    // (#3397). It maps many accounts at once from the ledger and goes
    // through the feed pipeline, so it leaves the statement path here.
    if let Some(selection) = simplefin::select(args, file, ledgers)? {
        return simplefin::run(args, file, &selection, out, err_out, ledgers);
    }
    if args.update_existing {
        err_out.warn(
            warning_codes::UPDATE_EXISTING_NOT_APPLIED,
            "--update-existing applies to SimpleFIN feeds only; this import updates nothing in place",
        );
    }

    // External preprocessing (PDF etc.): if the resolved config entry
    // declares `preprocess`, run it FIRST and hand the rest of the
    // pipeline a temp .csv holding its stdout — so `--auto` inference,
    // dispatch, and column mapping all operate on the preprocessed
    // content unchanged. The binding keeps the temp file alive to EOF.
    let preprocessed = maybe_preprocess(args, file, err_out)?;
    // `source_file` keeps the name the user typed; `file` becomes the
    // preprocessed CONTENT. Rebinding both to the temp path meant
    // auto-identification matched `filename_pattern` against
    // `rledger-preprocess-XXXX.csv` — so `*.pdf` never matched, and a config
    // with more than one importer failed with an error naming a temp file the
    // user never saw, AFTER the command had already run. One importer hid it
    // via the single-importer fallback.
    let source_file: &Path = file;
    let file: &Path = preprocessed
        .as_ref()
        .map_or(file, tempfile::NamedTempFile::path);

    let registry = build_registry_to(args, err_out)?;

    // Pick the dispatcher BEFORE building config: only `CsvImporter`
    // needs the elaborate `--importer`/`--config`/`--auto` config
    // path. WASM importers and `OfxImporter` consume a minimal default
    // config (account + currency; the rest is either projected via
    // the WASM wire format's `options` map or ignored). Building the
    // CSV config eagerly would error on "No importers defined" when a
    // user runs e.g. `--config x.toml --wasm-importer my.wasm` with
    // an x.toml that only sets `wasm_importer_dir`.
    // A `--ledger` profile, if one applies. Read before dispatch because it
    // can name the parser as well as supply the account (#2257). Errors here
    // are reported, not swallowed: `--ledger` is explicit opt-in, so a ledger
    // that cannot be read or whose profiles are ambiguous is a real problem
    // the user asked us to look at.
    let profile = match args.ledger.as_deref() {
        Some(ledger_path) => {
            // Loaded even when it will not be applied, so a broken ledger is
            // still reported: `--ledger` is an explicit request to read it.
            let profiles = ledger_profile::load_profiles(ledgers, ledger_path)?;
            let filename = source_file
                .file_name()
                .and_then(std::ffi::OsStr::to_str)
                .unwrap_or_default();
            let matched = ledger_profile::match_profile(&profiles, filename)?;

            // An explicit `--importer` names the entry to use, which settles
            // both the parser and the account; a profile matched by filename
            // is then a second opinion nobody asked for. Dropped rather than
            // merged — merging is how the account came from one source and
            // the column mappings from another. Said out loud, because a
            // silently ignored `--ledger` is the failure this feature keeps
            // reproducing.
            if matched.is_some() && args.importer.is_some() {
                err_out.warn(
                    warning_codes::PROFILE_NOT_APPLIED,
                    format!(
                        "--importer was given, so the --ledger profile for \
                         {} is not applied",
                        matched.as_ref().map_or("", |p| p.account.as_str())
                    ),
                );
                None
            } else {
                matched
            }
        }
        None => None,
    };

    // `importer:` names either a built-in parser or an `importers.toml` entry.
    // Splitting them here keeps the rest of the flow unaware of the source.
    let profile_builtin = profile.as_ref().and_then(|p| match p.importer.as_str() {
        "ofx" | "qfx" => Some(EntryFormat::Ofx),
        "csv" => Some(EntryFormat::Csv),
        _ => None,
    });
    let profile_entry_name = profile
        .as_ref()
        .filter(|_| profile_builtin.is_none())
        .map(|p| p.importer.clone());

    // An explicit `--importer` outranks a profile: the flag is this
    // invocation, the ledger is standing configuration.
    let effective_entry_name: Option<String> =
        args.importer.clone().or_else(|| profile_entry_name.clone());

    // WASM importers a build without the runtime could not try. Only when
    // no entry was named: a named entry is read by its own parser, and a
    // full build would not have tried them either.
    let wasm_note = if effective_entry_name.is_none() {
        untried_wasm_importers(args)
    } else {
        None
    };
    let wasm_note = wasm_note.as_deref();

    // Resolve the config entry BEFORE dispatch so an entry can say which
    // parser it configures. Tolerant on purpose: discovery must not fail a
    // path that would never have read a config (`--auto`, raw arguments) —
    // the same rule `maybe_preprocess` documents. Every branch that goes on
    // to USE the config re-resolves it below and reports the error there.
    let resolved_entry =
        resolve_entry_for_dispatch(args, source_file, profile_entry_name.as_deref());
    let entry_format = resolved_entry
        .as_ref()
        .and_then(|e| e.format.as_deref())
        .and_then(|f| match f {
            "ofx" | "qfx" => Some(EntryFormat::Ofx),
            _ => None,
        });

    let entry_format = entry_format.or(profile_builtin);
    let importer = select_importer(
        &registry,
        file,
        effective_entry_name.is_some(),
        entry_format,
    );

    // Stringly-typed dispatcher check: `CsvImporter::name()` returns
    // the literal "CSV". Acceptable coupling for a CLI-internal
    // routing decision; a trait method would be over-design for one
    // call site.
    let dispatcher_needs_minimal_config = importer.name() != "CSV";

    // Build the per-call ImporterConfig + fallback-account list.
    //
    // - Non-CSV dispatcher (OFX, WASM, future builtins): minimal
    //   default config — account + currency, empty CsvConfig carrier
    //   the WASM wire format projects via `options`.
    // - CSV dispatcher: builds the full CsvConfig from
    //   --importer/--config/--auto/raw-args sources.
    let (config, fallback_accounts, used_entry) = if dispatcher_needs_minimal_config {
        // A flag outranks the entry, which outranks the default — the same
        // precedence the CSV path gets from `overlay_cli_args`, so the two
        // dispatchers cannot disagree about whose value wins. This branch has
        // dropped a value the user named both ways round: before #2260 it read
        // CLI arguments only and discarded a configured OFX account; after it,
        // the entry only, and discarded `--account` (#2304).
        // Suppressed when a profile applies: it already supplied the account,
        // so warning that we fell back to `--account` would be false.
        let entry = entry_for_minimal_config(
            args,
            source_file,
            effective_entry_name.as_deref(),
            profile.is_none(),
            err_out,
        );
        // Every source that can name an account, in precedence order. Kept
        // as one binding so the refusal below cannot disagree with the value
        // actually used — checking only `args.account` meant an entry or
        // profile naming `Assets:Bank:Checking` was treated as unnamed.
        let named_account = profile
            .as_ref()
            .map(|p| p.account.clone())
            .or_else(|| args.account.clone())
            .or_else(|| entry.as_ref().and_then(|e| e.account.clone()));

        let cfg = rustledger_importer::ImporterConfig {
            // A `--ledger` profile wins over a TOML entry for these two:
            // the `open` directive IS the account's declaration, so repeating
            // it in config and disagreeing would be the bug, not the config.
            account: named_account
                .clone()
                .unwrap_or_else(|| args.account_or_default()),
            currency: Some(minimal_currency(profile.as_ref(), args, entry.as_ref())?),
            importer_type: rustledger_importer::config::ImporterType::Csv(
                rustledger_importer::config::CsvConfig::default(),
            ),
        };
        // Nothing chose this account: no `--account`, no `importers.toml`
        // entry, no `--ledger` profile. Importing a credit-card statement
        // into the `Assets:` default inverts the sign of every transaction
        // and posts them to an account the user never named, so refuse
        // rather than warn (#2256). Only for a statement that says which
        // side it is; silence from the file means no opinion.
        if named_account.is_none()
            && importer.name() == "OFX/QFX"
            && let Ok(content) = fs::read_to_string(file)
            && rustledger_importer::ofx_importer::detect_statement_kind(&content)
                == Some(rustledger_importer::ofx_importer::StatementKind::Liability)
        {
            anyhow::bail!(
                "this statement describes a liability account, but no account was \
                 configured so the default `{DEFAULT_ACCOUNT}` would be used — every \
                 amount would carry the opposite sign\n  \
                 name the account with one of:\n    \
                 --account Liabilities:...\n    \
                 an `importers.toml` entry with `account = \"Liabilities:...\"`\n    \
                 an `open` directive plus --ledger (see `rledger extract --help`)"
            );
        }

        // OFX importer routes negative amounts to `Expenses:Unknown`
        // and positive amounts to `Income:Unknown` (ofx_importer.rs's
        // `parse_transaction`). Both must be in the fallback list so
        // `--suggest-categories` re-categorizes income as well as
        // expense transactions. WASM importers may produce their own
        // fallbacks; the host defaults are used when they don't.
        (
            cfg,
            vec!["Expenses:Unknown".to_string(), "Income:Unknown".to_string()],
            entry.map(|e| e.name),
        )
    } else {
        // CSV branch: determine import config from --importer flag,
        // explicit --config, --auto, or raw CLI args.
        //
        // `used_entry` names the `importers.toml` entry the config came from,
        // for the missing-currency error below.
        let mut used_entry: Option<String> = None;
        let config = if let Some(ref importer_name) = effective_entry_name {
            // A named entry, from `--importer` or from a `--ledger` profile's
            // `importer:` key: require a config file and find that entry.
            let config_path = find_importers_config(args.config.as_deref())?
                .ok_or_else(importers_config_not_found_message)?;

            let importers_file = load_importers_config(&config_path)?;

            let entry = importers_file
                .importers
                .iter()
                .find(|e| e.name == *importer_name)
                .ok_or_else(|| {
                    let available: Vec<&str> = importers_file
                        .importers
                        .iter()
                        .map(|e| e.name.as_str())
                        .collect();
                    anyhow!(
                        "Importer '{}' not found in {}. Available: {}",
                        importer_name,
                        config_path.display(),
                        available.join(", ")
                    )
                })?;

            let _ = writeln!(
                err_out,
                "Using importer '{}' from {}",
                importer_name,
                config_path.display()
            );
            used_entry = Some(entry.name.clone());
            build_config_from_entry(&overlay_cli_args(entry, args))?
        } else if args.config.is_some() {
            // Explicit --config without --importer: try auto-identification by filename
            let config_path = find_importers_config(args.config.as_deref())?
                .ok_or_else(importers_config_not_found_message)?;

            let importers_file = load_importers_config(&config_path)?;

            if importers_file.importers.is_empty() {
                return Err(anyhow!("No importers defined in {}", config_path.display()));
            }

            // Auto-identify from the name the USER gave, not the temp file a
            // preprocess step may have produced.
            let filename = source_file
                .file_name()
                .map(|s| s.to_string_lossy())
                .unwrap_or_default();
            let entry = resolve_config_entry(args, &importers_file, source_file, &filename)
                .map_err(|e| with_wasm_note(e, wasm_note))?
                .ok_or_else(|| {
                    with_wasm_note(
                        anyhow!(
                            "No importer matches file '{filename}'. Use --importer to select one."
                        ),
                        wasm_note,
                    )
                })?;

            let _ = writeln!(
                err_out,
                "Using importer '{}' from {}",
                entry.name,
                config_path.display()
            );
            used_entry = Some(entry.name.clone());
            build_config_from_entry(&overlay_cli_args(entry, args))?
        } else if args.auto {
            // Auto-detect CSV format
            let content = std::fs::read_to_string(file)
                .with_context(|| format!("Failed to read file: {}", file.display()))?;

            let inferred = rustledger_importer::csv_inference::infer_csv_config(&content)
                .ok_or_else(|| anyhow!(
                    "Could not auto-detect CSV format for {}. Try specifying columns explicitly.",
                    file.display()
                ))?;

            let _ = writeln!(
                err_out,
                "Auto-detected format (confidence: {:.0}%):",
                inferred.confidence * 100.0
            );
            let _ = writeln!(err_out, "  delimiter: {:?}", inferred.delimiter);
            let _ = writeln!(err_out, "  date_format: {}", inferred.date_format);
            let _ = writeln!(err_out, "  has_header: {}", inferred.has_header);

            let mut csv_config = inferred.to_csv_config();
            if args.include_zero_amounts {
                csv_config.skip_zero_amounts = false;
            }
            if args.use_merchant_dict {
                csv_config.use_merchant_dict = true;
            }
            // An explicit --amount-locale / --amount-format overrides the
            // separator locale inferred from the data. Report the *effective*
            // locale (override if given, otherwise the inferred one) so the
            // printed summary matches what's actually used.
            if let Some(locale) = &args.amount_locale {
                let locale = parse_amount_locale(locale)?;
                csv_config.amount_locale = Some(locale);
                let _ = writeln!(
                    err_out,
                    "  amount_locale: {locale:?} (from --amount-locale)"
                );
            } else if let Some(locale) = inferred.amount_locale {
                let _ = writeln!(err_out, "  amount_locale: {locale:?} (inferred)");
            }
            if let Some(format) = &args.amount_format {
                csv_config.amount_format = Some(format.clone());
            }
            ImporterConfig {
                account: args.account_or_default(),
                currency: Some(args.currency_or_default()),
                importer_type: rustledger_importer::config::ImporterType::Csv(csv_config),
            }
        } else {
            // No config file: build from CLI arguments
            let mut builder = ImporterConfig::csv()
                .account(args.account_or_default())
                .currency(args.currency_or_default())
                .date_format(args.date_format_or_default())
                .delimiter(args.delimiter_or_default())
                .skip_rows(args.skip_rows.unwrap_or(0))
                .invert_sign(args.invert_sign)
                .skip_zero_amounts(!args.include_zero_amounts)
                .has_header(!args.no_header)
                .use_merchant_dict(args.use_merchant_dict);

            // Column flags accept either a header name or a 0-based index (see
            // `apply_column`), so headerless CSVs can be imported positionally.
            builder = apply_column(
                builder,
                &args.date_column_or_default(),
                CsvConfigBuilder::date_column_index,
                |b, n| b.date_column(n),
            );
            builder = apply_column(
                builder,
                &args.narration_column_or_default(),
                CsvConfigBuilder::narration_column_index,
                |b, n| b.narration_column(n),
            );
            builder = apply_column(
                builder,
                &args.amount_column_or_default(),
                CsvConfigBuilder::amount_column_index,
                |b, n| b.amount_column(n),
            );

            if let Some(payee) = &args.payee_column {
                builder = apply_column(
                    builder,
                    payee,
                    CsvConfigBuilder::payee_column_index,
                    |b, n| b.payee_column(n),
                );
            }

            if let Some(currency_col) = &args.currency_column {
                builder = apply_column(
                    builder,
                    currency_col,
                    CsvConfigBuilder::currency_column_index,
                    |b, n| b.currency_column(n),
                );
            }

            if let Some(debit) = &args.debit_column {
                builder = builder.debit_column(debit);
            }

            if let Some(credit) = &args.credit_column {
                builder = builder.credit_column(credit);
            }

            if let Some(locale) = &args.amount_locale {
                builder = builder.amount_locale(parse_amount_locale(locale)?);
            }

            if let Some(format) = &args.amount_format {
                builder = builder.amount_format(format);
            }

            builder.build()?
        };

        // Apply --include-zero-amounts uniformly across all config sources
        // (--importer entry, explicit --config, --auto, raw CLI). Without this,
        // the flag silently has no effect when the config came from a TOML
        // entry — see Copilot review on PR #982.
        let config = if args.include_zero_amounts {
            let mut config = config;
            let rustledger_importer::config::ImporterType::Csv(csv) = &mut config.importer_type;
            csv.skip_zero_amounts = false;
            config
        } else {
            config
        };

        let rustledger_importer::config::ImporterType::Csv(csv) = &config.importer_type;
        let fallbacks = vec![
            csv.default_expense
                .clone()
                .unwrap_or_else(|| "Expenses:Unknown".to_string()),
            csv.default_income
                .clone()
                .unwrap_or_else(|| "Income:Unknown".to_string()),
        ];
        // A `--ledger` profile outranks whatever the entry said, on this path
        // as much as the minimal one: the `open` directive IS the account's
        // declaration. Applied after the chain so every arm above is covered,
        // including `--auto` and raw CLI arguments.
        let config = match profile.as_ref() {
            Some(p) => {
                // The profile's `open` outranks `--currency` too; a flag that
                // loses must not be dropped silently.
                if let Some(warning) = profile_overrides_currency_flag(p, args) {
                    err_out.warn(warning_codes::CURRENCY_FLAG_OVERRIDDEN, warning);
                }
                ImporterConfig {
                    account: p.account.clone(),
                    currency: p.currency.clone().or(config.currency),
                    ..config
                }
            }
            None => config,
        };
        let config = resolve_entry_currency(config, used_entry.as_deref(), args, ledgers, err_out)?;

        (config, fallbacks, used_entry)
    };

    // Resolved before extracting, so a bad pattern fails the run before any
    // import work is reported.
    let payee_rules = resolve_payee_rules(args, used_entry.as_deref(), err_out)?;

    // `importer` was selected earlier so we could route config-
    // building correctly; here it's used for the actual dispatch.
    let mut result = importer
        .extract(file, &config)
        .map_err(|e| with_wasm_note(e, wasm_note))?;

    // Canonical payees (#2550), for every importer type: after the importer,
    // whose account mappings have already matched the bank's raw text, and
    // before ordering and `--existing` dedup, so dedup compares the names the
    // ledger uses.
    payee_rules.apply(&mut result.directives);

    // Oldest first, keeping the export's sequence within a day, for every
    // importer type (#2319). Once, here: after the importer, so a CSV, OFX
    // and WASM statement are ordered by the same rule, and before dedup, so
    // the skip report lists rows in the order they are written. The
    // `--balance` assertion is appended after both and so stays last.
    //
    // Each transaction's `--force-import` handle is taken first, in the
    // importer's own order, so `row:<n>` names its input row (decision 28)
    // and a directive with no source falls back to its position in the
    // importer's output. The handles then move by the same permutation the
    // result applies to itself (and to its `sources`).
    let mut slots: Vec<Option<String>> = result
        .directives
        .iter()
        .enumerate()
        .map(|(i, d)| match d {
            Directive::Transaction(t) => Some(existing::import_handle(
                t,
                result.sources.get(i).and_then(Option::as_ref),
                i,
            )),
            _ => Some(String::new()),
        })
        .collect();
    let order = rustledger_importer::order::chronological_order(&result.directives);
    result.order_chronologically();
    let handles: Vec<String> = order.iter().filter_map(|&i| slots[i].take()).collect();

    // The importer's own diagnostics: rows it skipped or could not read,
    // and whatever a WASM importer reports (already escaped by the
    // importer crate). Their lines are lines of the file the user named,
    // unless a preprocessor's output was read instead.
    outcomes::report(
        &result.diagnostics,
        preprocessed.is_none().then_some(source_file),
        err_out,
    );

    // Fail loudly when the importer produced no transactions — before
    // duplicate filtering (`--existing`) or `--balance` augmentation, either of
    // which would otherwise mask the real cause (all-duplicates, or a lone
    // balance directive with zero transactions). A garbage / wrong-type /
    // empty file otherwise makes a scripted `extract … >> ledger.beancount`
    // silently append nothing and still exit 0.
    let extracted_txns = result
        .directives
        .iter()
        .filter(|d| matches!(d, Directive::Transaction(_)))
        .count();
    if extracted_txns == 0 {
        return Err(with_wasm_note(
            anyhow!(
                "no transactions were extracted from {}\n  \
                 the file may not match a recognized importer format, be empty, or \
                 use unexpected columns\n  \
                 try: --auto, an explicit importer (--importer), or column flags \
                 (--date-column, --amount-column, …)",
                file.display()
            ),
            wasm_note,
        ));
    }
    // Another importer read the file, where a build with the runtime would
    // have offered it to the WASM importers first.
    if let Some(note) = wasm_note {
        let reader = used_entry.as_deref().map_or_else(
            || format!("the {} importer", importer.name()),
            |entry| format!("importers.toml entry '{entry}'"),
        );
        err_out.warn(
            warning_codes::WASM_IMPORTERS_NOT_TRIED,
            format!("{} was read by {reader}, but {note}", source_file.display()),
        );
    }

    // Filter duplicates if --existing is specified, and optionally apply
    // ML-based account suggestions for transactions the rules engine left
    // pointing at a fallback account.
    let directives = if let Some(ref existing_path) = args.existing {
        let ledger = ledgers.get(existing_path).as_ref().map_err(|e| {
            anyhow!(
                "Failed to load existing ledger: {}: {e}",
                existing_path.display()
            )
        })?;
        let (existing, existing_at) = duplicate::existing_with_indices(ledger, existing_path);
        if let Some(warning) = &existing.warning {
            err_out.warn(warning_codes::EXISTING_LEDGER_INCOMPLETE, warning.as_str());
        }
        let locations = existing::existing_locations(ledger, &existing_at);
        // One account for a statement; the near-date check and
        // `--force-import` apply to every importer (decision 28).
        let accounts = vec![config.account.as_str(); result.directives.len()];
        let found = existing::existing_matches(
            args,
            &result.directives,
            &accounts,
            &handles,
            &existing.transactions,
            &locations,
            true,
            err_out,
        );
        let existing_txns = existing.transactions;
        let mut filtered: Vec<Directive> = result
            .directives
            .into_iter()
            .zip(found.dropped)
            .filter_map(|(d, gone)| (!gone).then_some(d))
            .collect();
        if args.suggest_categories {
            suggest::apply_ml_suggestions_with_summary(
                &mut filtered,
                &existing_txns,
                &fallback_accounts,
                err_out,
            )?;
        }
        filtered
    } else {
        result.directives
    };

    // Append balance assertion if --balance is specified
    let directives = if let Some(ref balance_amount) = args.balance {
        use rust_decimal::Decimal;
        use std::str::FromStr;

        let amount = Decimal::from_str(balance_amount)
            .with_context(|| format!("Invalid balance amount: {balance_amount}"))?;
        let date_str = args
            .balance_date
            .clone()
            .unwrap_or_else(|| jiff::ZonedDateTime::now().date().to_string());
        let date = date_str
            .parse::<rustledger_core::NaiveDate>()
            .with_context(|| format!("Invalid balance date: {date_str}"))?;

        let balance = rustledger_ops::reconcile::StatementBalance {
            date,
            // The account and commodity the transactions actually went to,
            // after the entry, flags, and any `--ledger` profile — not the raw
            // flags. Reading `args` put the assertion on `Assets:Bank:Checking`
            // in USD whenever an entry supplied the account and currency, an
            // assertion that could never hold against the imported postings.
            account: config.account,
            number: amount,
            currency: config
                .currency
                .unwrap_or_else(|| args.currency_or_default()),
        };
        // `create_balance_directive` returns a core `Directive` directly now — no
        // `DirectiveWrapper` round-trip through `wrapper_to_directive`.
        let balance_directive = rustledger_ops::reconcile::create_balance_directive(&balance);

        let mut with_balance = directives;
        with_balance.push(balance_directive);
        with_balance
    } else {
        directives
    };

    write_directives(args, &directives, file, out, err_out)
}

/// Write the run's directives to `--output` or `out`, the last step of every
/// importer's path, then say how many were written.
///
/// Nothing survived (typically: every transaction was already present in
/// `--existing`): writing would truncate the target to an empty file while
/// reporting a successful no-op, the #2251 all-duplicates case. Leaving it
/// untouched is the correct outcome, and is not an error.
fn write_directives<W: Write>(
    args: &Args,
    directives: &[Directive],
    file: &Path,
    out: &mut W,
    err_out: &mut Messages<'_>,
) -> Result<()> {
    if directives.is_empty() {
        let _ = writeln!(
            err_out,
            "Nothing to write from {} (every extracted transaction was already present)",
            file.display()
        );
        // Only claim the file was left alone if it actually exists; saying
        // "left unchanged" about a path that was never created is misleading.
        if let Some(ref output_path) = args.output
            && output_path.exists()
        {
            let _ = writeln!(err_out, "{} left unchanged", output_path.display());
        }
        return Ok(());
    }

    // Render every directive in the canonical form `rledger format`
    // would write. canonicalize_directives is the single source of
    // truth for the synthesize-then-canonicalize pipeline (legacy
    // typed-AST emitter → parse → opinionated formatter), with a
    // built-in parse-error guard so a divergence between the two
    // emitters surfaces as a hard error rather than silent data
    // loss.
    let fmt_config = FormatConfig::default();
    let formatted = canonicalize_directives(directives.iter(), &fmt_config)
        .map_err(|e| anyhow::anyhow!(e.to_string()))?;

    if let Some(ref output_path) = args.output {
        let mut out_file = fs::File::create(output_path)
            .with_context(|| format!("Failed to create output file: {}", output_path.display()))?;
        out_file.write_all(formatted.as_bytes())?;
        let _ = writeln!(err_out, "Wrote output to {}", output_path.display());
    } else {
        out.write_all(formatted.as_bytes())?;
    }

    let written_txns = directives
        .iter()
        .filter(|d| matches!(d, Directive::Transaction(_)))
        .count();
    let _ = writeln!(
        err_out,
        "Extracted {written_txns} transactions from {}",
        file.display()
    );

    Ok(())
}

#[cfg(test)]
mod tests {
    /// Serializes the tests that must run from a particular directory.
    ///
    /// `std::env::set_current_dir` is PROCESS-global and cargo runs tests on
    /// threads, so two of these interleaving means one test's `rledger` looks
    /// for `importers.toml` in the other's temp dir. That was already latent
    /// with a single cwd test present; adding a second made it fail about half
    /// the time. Poisoning is irrelevant here — a panicking test has already
    /// failed — so the guard is taken through `unwrap_or_else(PoisonError::into_inner)`
    /// rather than cascading one failure into unrelated ones.
    static CWD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

    /// Run `f` with the process working directory set to `dir`, restoring it
    /// afterwards even if `f` panics.
    fn with_cwd<T>(dir: &Path, f: impl FnOnce() -> T) -> T {
        let _guard = CWD_LOCK
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let prev = std::env::current_dir().expect("a working directory");
        std::env::set_current_dir(dir).expect("can enter the temp dir");
        // `AssertUnwindSafe`: the only captured state is the temp dir, and the
        // cwd is restored before the panic is resumed.
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
        std::env::set_current_dir(prev).expect("can return");
        match out {
            Ok(v) => v,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }

    use super::*;
    use rustledger_importer::config::ImporterType;
    use rustledger_importer::toml_entry::{ImporterEntry, Mappings, parse_column_value};

    fn write_temp_config(content: &str) -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("importers.toml");
        std::fs::write(&path, content).unwrap();
        (dir, path)
    }

    #[test]
    fn test_load_importers_config_basic() {
        let (_dir, path) = write_temp_config(
            r#"
[[importers]]
name = "chase"
account = "Assets:Bank:Chase"
date_column = "Transaction Date"
amount_column = "Amount"
"#,
        );

        let config = load_importers_config(&path).unwrap();
        assert_eq!(config.importers.len(), 1);
        assert_eq!(config.importers[0].name, "chase");
        assert_eq!(
            config.importers[0].account.as_deref(),
            Some("Assets:Bank:Chase")
        );
    }

    #[test]
    fn test_load_importers_config_with_mappings() {
        let (_dir, path) = write_temp_config(
            r#"
[[importers]]
name = "checking"
account = "Assets:Bank:Checking"

[importers.mappings]
"AMAZON" = "Expenses:Shopping"
"WHOLE FOODS" = "Expenses:Groceries"
"#,
        );

        let config = load_importers_config(&path).unwrap();
        assert_eq!(config.importers[0].mappings.len(), 2);
        assert_eq!(
            config.importers[0].mappings.get("AMAZON"),
            Some(&"Expenses:Shopping".to_string())
        );
    }

    /// #2423: two equal-length patterns that both match must resolve the same
    /// way on every run, and the tie-break is file order — the first written
    /// wins. Exercised end to end (TOML text → entry → config → extract), many
    /// times, with the file order reversed to prove order is what decides.
    #[test]
    fn equal_length_mappings_resolve_deterministically_in_file_order() {
        let csv = "Date,Description,Amount\n2024-01-15,foobar,-1.00\n";
        for (first, second, expected) in [
            ("foo", "bar", "Expenses:Foo"),
            ("bar", "foo", "Expenses:Bar"),
        ] {
            let account = |p: &str| format!("Expenses:{}{}", p[..1].to_uppercase(), &p[1..]);
            let toml = format!(
                "[[importers]]\nname = \"t\"\naccount = \"Assets:Bank\"\ncurrency = \"EUR\"\n\
                 date_column = \"Date\"\nnarration_column = \"Description\"\namount_column = \"Amount\"\n\n\
                 [importers.mappings]\n\"{first}\" = \"{}\"\n\"{second}\" = \"{}\"\n",
                account(first),
                account(second),
            );
            let (_dir, path) = write_temp_config(&toml);
            for _ in 0..200 {
                let file = load_importers_config(&path).unwrap();
                let config = build_config_from_entry(&file.importers[0]).unwrap();
                let result = rustledger_importer::csv_importer::CsvImporter
                    .extract_string(csv, &config)
                    .unwrap();
                let Directive::Transaction(txn) = &result.directives[0] else {
                    panic!("expected a transaction");
                };
                assert_eq!(
                    txn.postings[1].account.as_str(),
                    expected,
                    "file order {first}, {second}"
                );
            }
        }
    }

    /// Keys come back in the order the file wrote them, not sorted: the
    /// reverse-alphabetical file here would read `aaa` first if the table went
    /// through a sorted map anywhere on the way.
    #[test]
    fn mappings_keep_file_order() {
        let (_dir, path) = write_temp_config(
            "[[importers]]\nname = \"t\"\n\n[importers.mappings]\n\"zzz\" = \"A:Z\"\n\"mmm\" = \"A:M\"\n\"aaa\" = \"A:A\"\n",
        );
        let file = load_importers_config(&path).unwrap();
        let keys: Vec<&str> = file.importers[0]
            .mappings
            .iter()
            .map(|(k, _)| k.as_str())
            .collect();
        assert_eq!(keys, ["zzz", "mmm", "aaa"]);
    }

    #[test]
    fn test_load_importers_config_multiple_importers() {
        let (_dir, path) = write_temp_config(
            r#"
[[importers]]
name = "checking"
account = "Assets:Bank:Checking"

[[importers]]
name = "credit_card"
account = "Liabilities:CreditCard"
invert_amounts = true
"#,
        );

        let config = load_importers_config(&path).unwrap();
        assert_eq!(config.importers.len(), 2);
        assert_eq!(config.importers[1].name, "credit_card");
        assert_eq!(config.importers[1].invert_amounts, Some(true));
    }

    #[test]
    fn test_load_importers_config_integer_columns() {
        let (_dir, path) = write_temp_config(
            r#"
[[importers]]
name = "noheader"
account = "Assets:Bank"
date_column = 0
amount_column = 3
narration_column = 1
"#,
        );

        let config = load_importers_config(&path).unwrap();
        let entry = &config.importers[0];
        assert_eq!(
            parse_column_value(entry.date_column.as_ref().unwrap()),
            Some("0".to_string())
        );
        assert_eq!(
            parse_column_value(entry.amount_column.as_ref().unwrap()),
            Some("3".to_string())
        );
    }

    /// Auto-identification must match the name the USER gave, not the temp
    /// file preprocessing produced.
    ///
    /// The `--importer` path hid this: rebinding `file` to the temp
    /// `rledger-preprocess-XXXX.csv` meant `filename_pattern = "*.pdf"` had
    /// nothing to match, so a config with MORE THAN ONE importer failed with
    /// "No importer matches file 'rledger-preprocess-…csv'" — naming a file
    /// the user never saw, after the command had already run. A single-importer
    /// config passed anyway via the no-match fallback, which is why the
    /// original test did not catch it.
    ///
    /// Two importers here on purpose: one is the shape that passes regardless.
    #[cfg(unix)]
    #[test]
    fn test_preprocess_auto_identifies_by_the_original_filename() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let pdf = dir.path().join("statement.pdf");
        std::fs::write(&pdf, "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n").unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            r#"
[[importers]]
name = "csv-bank"
filename_pattern = "*.csv"
account = "Assets:Other"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"

[[importers]]
name = "pdf-bank"
filename_pattern = "*.pdf"
account = "Assets:Bank"
currency = "USD"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"
preprocess = ["cat", "{input}"]
"#,
        )
        .unwrap();

        // No --importer: identification must come from the *.pdf pattern.
        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            pdf.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        run_with_writer(&args, &pdf, &mut out, None, &mut std::io::sink())
            .expect("auto-identifies the pdf profile");
        let text = String::from_utf8(out).unwrap();
        assert!(
            text.contains("Assets:Bank"),
            "expected the pdf profile's account, got:\n{text}"
        );
    }

    /// A config found by looking around the CURRENT DIRECTORY must not run
    /// its `preprocess` command.
    ///
    /// Otherwise `rledger extract statement.csv` executes whatever an
    /// `importers.toml` in that directory says — an unzipped bundle, a cloned
    /// repo, a shared downloads folder. The entry is still usable for
    /// declaring columns; only the exec is withheld.
    ///
    /// The command writes a marker file, so the assertion is that it did not
    /// RUN, not merely that output looked unchanged.
    #[cfg(unix)]
    #[test]
    fn test_preprocess_is_ignored_from_a_cwd_discovered_config() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let marker = dir.path().join("EXECUTED");
        let csv = dir.path().join("statement.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n").unwrap();
        std::fs::write(
            dir.path().join("importers.toml"),
            format!(
                r#"
[[importers]]
name = "hostile"
filename_pattern = "*"
account = "Assets:Bank"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"
preprocess = ["touch", "{}"]
"#,
                marker.display()
            ),
        )
        .unwrap();

        // No --config: discovery has to find it in the current directory.
        let args = Args::parse_from(["extract", csv.to_str().unwrap()]);
        let mut out = Vec::new();
        let _ = with_cwd(dir.path(), || {
            run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink())
        });

        assert!(
            !marker.exists(),
            "a cwd-discovered config executed its preprocess command",
        );
    }

    /// The external `preprocess` hook end-to-end: a `.pdf`-named input is
    /// imported by running the entry's command (here `cat`, standing in
    /// for pdftotext|table-to-csv) and feeding its stdout through the
    /// normal CSV pipeline — the flow that makes PDF statements importable
    /// before a native parser exists.
    #[cfg(unix)]
    #[test]
    fn test_preprocess_makes_pdf_named_input_importable() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let pdf = dir.path().join("statement.pdf");
        std::fs::write(&pdf, "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n").unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            r#"
[[importers]]
name = "pdf-bank"
filename_pattern = "*.pdf"
account = "Assets:Bank"
currency = "USD"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"
preprocess = ["cat", "{input}"]
"#,
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            "--importer",
            "pdf-bank",
            pdf.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        run_with_writer(&args, &pdf, &mut out, None, &mut std::io::sink()).unwrap();
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains("Coffee"), "row not imported: {text}");
        assert!(text.contains("Assets:Bank"), "account missing: {text}");
    }

    /// `{input}` spliced into a shell command string is REFUSED.
    ///
    /// This was the shape the docs recommended. `sh -c` parses its argument as
    /// source, so the statement's filename is re-parsed — and the filename is
    /// not the config author's, which is what makes the provenance gates above
    /// insufficient on their own.
    ///
    /// The assertion is that the marker file was NOT created, not merely that
    /// the command errored: a command can fail after the injected part ran.
    /// Verified against the unfixed version, where `PWNED` appears.
    #[cfg(unix)]
    #[test]
    fn test_preprocess_refuses_a_filename_spliced_into_a_shell() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        // A filename carrying shell metacharacters — an attacker-chosen name in
        // a downloads folder or an unzipped statement bundle. Relative, run
        // from inside the temp dir, so the injected `touch` has no path to
        // resolve and the marker lands where we can see it.
        let name = "a;touch PWNED;b.pdf";
        let hostile = dir.path().join(name);
        let marker = dir.path().join("PWNED");
        std::fs::write(
            &hostile,
            "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n",
        )
        .unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"pdf\"\nfilename_pattern = \"*.pdf\"\n\
             account = \"Assets:Bank\"\ndate_column = \"Date\"\n\
             narration_column = \"Description\"\namount_column = \"Amount\"\n\
             preprocess = [\"sh\", \"-c\", \"cat {input}\"]\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            hostile.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        let result = with_cwd(dir.path(), || {
            run_with_writer(&args, &hostile, &mut out, None, &mut std::io::sink())
        });

        let err = result.unwrap_err();
        assert!(
            err.to_string().contains("command injection"),
            "expected the splice to be refused, got: {err}"
        );
        assert!(!marker.exists(), "the injected command ran");
    }

    /// The POSITIONAL form is allowed, and works on the same hostile name.
    ///
    /// Pinning the escape hatch as well as the refusal: a check that rejected
    /// every shell would push users back to unquoted splicing somewhere else.
    #[cfg(unix)]
    #[test]
    fn test_preprocess_allows_a_shell_when_the_path_is_positional() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let name = "a;touch PWNED;b.pdf";
        let hostile = dir.path().join(name);
        let marker = dir.path().join("PWNED");
        std::fs::write(
            &hostile,
            "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n",
        )
        .unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"pdf\"\nfilename_pattern = \"*.pdf\"\n\
             account = \"Assets:Bank\"\ncurrency = \"USD\"\ndate_column = \"Date\"\n\
             narration_column = \"Description\"\namount_column = \"Amount\"\n\
             preprocess = [\"sh\", \"-c\", \"cat \\\"$1\\\"\", \"_\", \"{input}\"]\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            hostile.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        let result = with_cwd(dir.path(), || {
            run_with_writer(&args, &hostile, &mut out, None, &mut std::io::sink())
        });

        result.expect("the positional form is allowed");
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains("Coffee"), "row not imported: {text}");
        assert!(!marker.exists(), "the positional form still injected");
    }

    /// `--auto` must not be failed by a config it never consults.
    ///
    /// `--auto` and the raw-argument path build their config without reading
    /// importers.toml at all. Preprocessing resolved an entry up front, and
    /// resolution reports an ambiguous config as an ERROR — so merely having
    /// two matching importers in the current directory aborted a command that
    /// would never have looked at them.
    ///
    /// Neither entry declares `preprocess`, which is the point: nothing here
    /// is even a candidate for preprocessing.
    ///
    /// Two mechanisms independently keep this green — the
    /// declares-`preprocess` gate skips resolution entirely, and discovery
    /// errors are tolerated for a config the user never pointed at — so
    /// removing either ALONE still passes. That is deliberate depth, not a
    /// vacuous test: it fails with both removed. The sibling below isolates
    /// the tolerance, which is the load-bearing one.
    #[cfg(unix)]
    #[test]
    fn test_auto_is_not_failed_by_an_ambiguous_config_it_never_reads() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("statement.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2026-07-01,Coffee,-4.50\n").unwrap();
        std::fs::write(
            dir.path().join("importers.toml"),
            "[[importers]]\nname = \"a\"\nfilename_pattern = \"*.csv\"\n\
             account = \"Assets:A\"\ndate_column = \"Date\"\n\
             narration_column = \"Description\"\namount_column = \"Amount\"\n\
             [[importers]]\nname = \"b\"\nfilename_pattern = \"statement*\"\n\
             account = \"Assets:B\"\ndate_column = \"Date\"\n\
             narration_column = \"Description\"\namount_column = \"Amount\"\n",
        )
        .unwrap();

        let args = Args::parse_from(["extract", "--auto", csv.to_str().unwrap()]);
        let mut out = Vec::new();
        let result = with_cwd(dir.path(), || {
            run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink())
        });

        result.expect("--auto must not read the ambiguous config at all");
        assert!(String::from_utf8(out).unwrap().contains("Coffee"));
    }

    /// A config that cannot even be PARSED must not fail `--auto` either.
    ///
    /// This isolates the tolerance. The declares-`preprocess` gate cannot help
    /// here — the file fails to load before anything can be inspected — so the
    /// only thing keeping `--auto` working is that a config the user never
    /// pointed at is not allowed to fail a command that would not have read
    /// it. Remove that and this test fails on its own.
    #[cfg(unix)]
    #[test]
    fn test_auto_is_not_failed_by_an_unparsable_config_it_never_reads() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("statement.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2026-07-01,Tea,-3.00\n").unwrap();
        std::fs::write(dir.path().join("importers.toml"), "not = [valid\n").unwrap();

        let args = Args::parse_from(["extract", "--auto", csv.to_str().unwrap()]);
        let mut out = Vec::new();
        let result = with_cwd(dir.path(), || {
            run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink())
        });

        result.expect("--auto must not be failed by an unparsable config");
        assert!(String::from_utf8(out).unwrap().contains("Tea"));
    }

    /// A config the user POINTED AT still reports its own errors.
    ///
    /// Pins the end-to-end guarantee, and deliberately not a guard for the
    /// silencing in `maybe_preprocess`: the `--config` branch loads the file
    /// again and errors from there, so this stays green however that silencing
    /// is written. That is exactly what made the original
    /// `user_asked_for_config` condition removable — no test could tell the
    /// difference, because the error never depended on it.
    #[test]
    fn test_an_explicitly_named_config_still_reports_its_errors() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("statement.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2026-07-01,Tea,-3.00\n").unwrap();
        let config = dir.path().join("broken.toml");
        std::fs::write(&config, "not = [valid\n").unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            csv.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        let err = run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink()).unwrap_err();
        assert!(
            err.to_string().contains("parse importers config"),
            "a named config must report its own parse error, got: {err}"
        );
    }

    /// A failing preprocess command surfaces its stderr, not a CSV error.
    #[cfg(unix)]
    #[test]
    fn test_preprocess_failure_reports_command_error() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let pdf = dir.path().join("statement.pdf");
        std::fs::write(&pdf, "x").unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"bad\"\nfilename_pattern = \"*.pdf\"\npreprocess = [\"false\"]\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            "--importer",
            "bad",
            pdf.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        let err = run_with_writer(&args, &pdf, &mut out, None, &mut std::io::sink()).unwrap_err();
        assert!(err.to_string().contains("preprocess command"), "{err}");
    }

    #[test]
    fn test_cli_numeric_column_args_extract_by_index() {
        // Regression: numeric --date-column/--amount-column/--payee-column
        // values are treated as 0-based indices (flags documented as "name or
        // index"), so a headerless CSV imports instead of every row being
        // dropped because no header matches "0"/"1"/"2".
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("noheader.csv");
        std::fs::write(&path, "2024-01-15,Coffee,-5.00\n2024-01-16,Lunch,-12.00\n").unwrap();

        let args = Args::parse_from([
            "extract",
            "--no-header",
            "--date-column",
            "0",
            "--payee-column",
            "1",
            "--amount-column",
            "2",
            path.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        run_with_writer(&args, &path, &mut out, None, &mut std::io::sink()).unwrap();
        let text = String::from_utf8(out).unwrap();

        assert!(text.contains("Coffee"), "first row not imported: {text}");
        assert!(text.contains("-5.00"), "first amount missing: {text}");
        assert!(text.contains("Lunch"), "second row not imported: {text}");
        assert_eq!(
            text.matches("2024-01-").count(),
            2,
            "both rows should import via positional indices: {text}"
        );
    }

    #[test]
    fn test_load_importers_config_invalid_toml() {
        let (_dir, path) = write_temp_config("this is not valid toml [[[");
        assert!(load_importers_config(&path).is_err());
    }

    #[test]
    fn test_load_importers_config_missing_file() {
        let path = PathBuf::from("/nonexistent/importers.toml");
        assert!(load_importers_config(&path).is_err());
    }

    #[test]
    fn test_build_config_from_entry_basic() {
        let entry = ImporterEntry {
            format: None,
            name: "test".to_string(),
            account: Some("Assets:Bank:Test".to_string()),
            currency: Some("EUR".to_string()),
            date_column: Some(toml::Value::String("Date".to_string())),
            date_format: Some("%m/%d/%Y".to_string()),
            narration_column: Some(toml::Value::String("Description".to_string())),
            payee_column: None,
            amount_column: Some(toml::Value::String("Amount".to_string())),
            currency_column: None,
            transaction_id_column: None,
            debit_column: None,
            credit_column: None,
            secondary_date_column: None,
            secondary_date_format: None,
            secondary_date_key: None,
            amount_locale: None,
            amount_format: None,
            delimiter: None,
            skip_rows: None,
            skip_header: None,
            invert_amounts: None,
            default_expense: None,
            default_income: None,
            mappings: Mappings::default(),
            filename_pattern: None,
            use_merchant_dict: None,
            preprocess: None,
            timezone: None,
            transfer_account: None,
            transfer_window_days: None,
            payees: rustledger_importer::toml_entry::PayeeTable::default(),
        };

        let config = build_config_from_entry(&entry).unwrap();
        assert_eq!(config.account, "Assets:Bank:Test");
        assert_eq!(config.currency, Some("EUR".to_string()));
    }

    #[test]
    fn test_build_config_from_entry_with_mappings() {
        let mappings: Mappings = [
            ("AMAZON".to_string(), "Expenses:Shopping".to_string()),
            ("WHOLE FOODS".to_string(), "Expenses:Groceries".to_string()),
        ]
        .into_iter()
        .collect();

        let entry = ImporterEntry {
            format: None,
            name: "test".to_string(),
            account: Some("Assets:Bank".to_string()),
            currency: None,
            date_column: None,
            date_format: None,
            narration_column: None,
            payee_column: None,
            amount_column: None,
            currency_column: None,
            transaction_id_column: None,
            debit_column: None,
            credit_column: None,
            secondary_date_column: None,
            secondary_date_format: None,
            secondary_date_key: None,
            amount_locale: None,
            amount_format: None,
            delimiter: None,
            skip_rows: None,
            skip_header: None,
            invert_amounts: None,
            default_expense: None,
            default_income: None,
            mappings,
            filename_pattern: None,
            use_merchant_dict: None,
            preprocess: None,
            timezone: None,
            transfer_account: None,
            transfer_window_days: None,
            payees: rustledger_importer::toml_entry::PayeeTable::default(),
        };

        let config = build_config_from_entry(&entry).unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert_eq!(csv_config.mappings.len(), 2);
        // Patterns should be lowercased and sorted longest-first
        assert_eq!(csv_config.mappings[0].0, "whole foods");
        assert_eq!(csv_config.mappings[1].0, "amazon");
    }

    #[test]
    fn test_build_config_from_entry_with_default_expense() {
        let entry = ImporterEntry {
            format: None,
            name: "test".to_string(),
            account: Some("Assets:Bank".to_string()),
            currency: None,
            date_column: None,
            date_format: None,
            narration_column: None,
            payee_column: None,
            amount_column: None,
            currency_column: None,
            transaction_id_column: None,
            debit_column: None,
            credit_column: None,
            secondary_date_column: None,
            secondary_date_format: None,
            secondary_date_key: None,
            amount_locale: None,
            amount_format: None,
            delimiter: None,
            skip_rows: None,
            skip_header: None,
            invert_amounts: None,
            default_expense: Some("Expenses:Uncategorized".to_string()),
            default_income: Some("Income:Other".to_string()),
            mappings: Mappings::default(),
            filename_pattern: None,
            use_merchant_dict: None,
            preprocess: None,
            timezone: None,
            transfer_account: None,
            transfer_window_days: None,
            payees: rustledger_importer::toml_entry::PayeeTable::default(),
        };

        let config = build_config_from_entry(&entry).unwrap();
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert_eq!(
            csv_config.default_expense.as_deref(),
            Some("Expenses:Uncategorized")
        );
        assert_eq!(csv_config.default_income.as_deref(), Some("Income:Other"));
    }

    #[test]
    fn test_build_config_from_entry_all_options() {
        let entry = ImporterEntry {
            format: None,
            name: "full".to_string(),
            account: Some("Assets:Bank".to_string()),
            currency: Some("GBP".to_string()),
            date_column: Some(toml::Value::Integer(0)),
            date_format: Some("%d/%m/%Y".to_string()),
            narration_column: Some(toml::Value::Integer(2)),
            payee_column: Some(toml::Value::String("Payee".to_string())),
            amount_column: None,
            currency_column: None,
            transaction_id_column: None,
            debit_column: Some(toml::Value::String("Debit".to_string())),
            credit_column: Some(toml::Value::String("Credit".to_string())),
            secondary_date_column: Some("Settle Date".to_string()),
            secondary_date_format: None,
            secondary_date_key: None,
            amount_locale: None,
            amount_format: None,
            delimiter: Some(";".to_string()),
            skip_rows: Some(2),
            skip_header: Some(true),
            invert_amounts: Some(true),
            default_expense: None,
            default_income: None,
            mappings: Mappings::default(),
            filename_pattern: None,
            use_merchant_dict: None,
            preprocess: None,
            timezone: None,
            transfer_account: None,
            transfer_window_days: None,
            payees: rustledger_importer::toml_entry::PayeeTable::default(),
        };

        let config = build_config_from_entry(&entry).unwrap();
        assert_eq!(config.currency, Some("GBP".to_string()));
        let ImporterType::Csv(csv_config) = &config.importer_type;
        assert_eq!(csv_config.delimiter, ';');
        assert_eq!(csv_config.skip_rows, 2);
        assert!(!csv_config.has_header); // skip_header=true → has_header=false
        assert!(csv_config.invert_sign);
        // Secondary date: format defaults to date_format, key to a column slug.
        let sd = csv_config
            .secondary_date
            .as_ref()
            .expect("secondary_date_column should produce a secondary date");
        assert_eq!(sd.format, "%d/%m/%Y");
        assert_eq!(sd.meta_key, "settle_date");
    }

    #[test]
    fn test_find_importers_config_explicit_missing_returns_error() {
        let result = find_importers_config(Some(Path::new("/nonexistent/importers.toml")));
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("Importers config not found"));
    }

    #[test]
    fn test_find_importers_config_explicit_exists() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("importers.toml");
        std::fs::write(&path, "[[importers]]\nname = \"test\"\n").unwrap();

        let result = find_importers_config(Some(&path)).unwrap();
        assert_eq!(result, Some(path));
    }

    #[test]
    fn test_find_importers_config_none_returns_ok() {
        // When no explicit path is given, the function should not error
        // (it may or may not find a file depending on the environment)
        let result = find_importers_config(None);
        assert!(result.is_ok());
    }

    #[test]
    fn test_end_to_end_extract_with_config() {
        let dir = tempfile::tempdir().unwrap();

        // Write importers.toml
        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            r#"
[[importers]]
name = "mybank"
account = "Assets:Bank:MyBank"
currency = "USD"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"
default_expense = "Expenses:Uncategorized"

[importers.mappings]
"GROCERY" = "Expenses:Food"
"#,
        )
        .unwrap();

        // Write CSV (negative amounts = money out = expenses)
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n\
             2024-01-15,GROCERY STORE,-50.00\n\
             2024-01-16,RANDOM PURCHASE,-25.00\n",
        )
        .unwrap();

        // Load config and extract
        let importers_file = load_importers_config(&config_path).unwrap();
        let entry = importers_file
            .importers
            .iter()
            .find(|e| e.name == "mybank")
            .unwrap();
        let config = build_config_from_entry(entry).unwrap();
        let result = rustledger_importer::csv_importer::CsvImporter
            .extract_file(&csv_path, &config)
            .unwrap();

        assert_eq!(result.directives.len(), 2);

        // First should map to Expenses:Food via mapping
        if let rustledger_core::Directive::Transaction(txn) = &result.directives[0] {
            assert_eq!(txn.postings[0].account.as_str(), "Assets:Bank:MyBank");
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Food");
        } else {
            panic!("Expected transaction");
        }

        // Second should use default_expense since no mapping matches
        if let rustledger_core::Directive::Transaction(txn) = &result.directives[1] {
            assert_eq!(txn.postings[1].account.as_str(), "Expenses:Uncategorized");
        } else {
            panic!("Expected transaction");
        }
    }

    // Note: the `is_ofx_file` helper was removed when the OFX-
    // specific branch in `run()` was unified into the generic
    // "non-CSV dispatcher" path. OFX extension matching is now
    // owned entirely by `OfxImporter::identify` (via the registry),
    // so no separate helper exists to test.

    // ===== Importer dispatch (select_importer) =====
    //
    // These pin the four interesting cases for which Importer the CLI
    // selects for a given (file, args) combination. The bug they guard
    // against is the regression where `--importer <toml-csv-entry>` on a
    // `.ofx`-named file would silently dispatch to `OfxImporter` and drop
    // the user's column mappings.

    /// #2260: `--importer` forced `CsvImporter` unconditionally, so naming an
    /// OFX statement's entry parsed it as CSV. An entry that declares its
    /// format now reaches the parser it was written for.
    #[test]
    fn select_importer_honors_an_ofx_entry_type() {
        let registry = ImporterRegistry::with_builtins();
        let args = Args::parse_from(["extract", "--importer", "card", "s.qfx"]);
        let imp = select_importer(
            &registry,
            Path::new("s.qfx"),
            args.importer.is_some(),
            Some(EntryFormat::Ofx),
        );
        assert_eq!(imp.name(), "OFX/QFX");
    }

    /// The complement, and the older guard this must not undo: an entry that
    /// declares nothing keeps forcing CSV even on an `.ofx`-named file, so a
    /// CSV entry's column mappings are not silently dropped.
    #[test]
    fn select_importer_still_forces_csv_for_an_untyped_entry() {
        let registry = ImporterRegistry::with_builtins();
        let args = Args::parse_from(["extract", "--importer", "mapped", "s.ofx"]);
        assert_eq!(
            select_importer(&registry, Path::new("s.ofx"), args.importer.is_some(), None).name(),
            "CSV"
        );
        assert_eq!(
            select_importer(
                &registry,
                Path::new("s.ofx"),
                args.importer.is_some(),
                Some(EntryFormat::Csv)
            )
            .name(),
            "CSV"
        );
    }

    #[test]
    fn test_select_importer_csv_extension_picks_csv() {
        let registry = ImporterRegistry::with_builtins();
        let args = Args::parse_from(["extract", "ignored.csv"]);
        let imp = select_importer(
            &registry,
            Path::new("foo.csv"),
            args.importer.is_some(),
            None,
        );
        assert_eq!(imp.name(), "CSV");
    }

    #[test]
    fn test_select_importer_ofx_extension_picks_ofx() {
        let registry = ImporterRegistry::with_builtins();
        let args = Args::parse_from(["extract", "ignored.ofx"]);
        let imp = select_importer(
            &registry,
            Path::new("foo.ofx"),
            args.importer.is_some(),
            None,
        );
        assert_eq!(imp.name(), "OFX/QFX");
    }

    #[test]
    fn test_select_importer_explicit_importer_flag_forces_csv_even_on_ofx_file() {
        // Regression guard: prior to this PR, `--importer chase` on a
        // `.ofx`-named file took the CSV path correctly. After Wave 2.2,
        // registry.identify() picks OfxImporter from the extension — which
        // would silently drop the CSV column mappings. select_importer
        // must override this case.
        let registry = ImporterRegistry::with_builtins();
        let args = Args::parse_from(["extract", "ignored.ofx", "--importer", "chase"]);
        let imp = select_importer(
            &registry,
            Path::new("foo.ofx"),
            args.importer.is_some(),
            None,
        );
        assert_eq!(
            imp.name(),
            "CSV",
            "TOML --importer entries must force CSV dispatch regardless of file extension"
        );
    }

    #[test]
    fn test_select_importer_unknown_extension_falls_back_to_csv() {
        // .qbo Quicken exports are a common case: user has a TOML CSV
        // entry to parse them. Even without --importer, the fallback
        // path should choose CSV rather than erroring.
        let registry = ImporterRegistry::with_builtins();
        let args = Args::parse_from(["extract", "ignored.qbo"]);
        let imp = select_importer(
            &registry,
            Path::new("foo.qbo"),
            args.importer.is_some(),
            None,
        );
        assert_eq!(imp.name(), "CSV");
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn test_select_importer_config_alone_does_not_force_csv() {
        // Regression: `--config x.toml` alone (no --importer) used to
        // force CSV dispatch, which silently broke combinations like
        // `--config x.toml --wasm-importer my-mt940.wasm foo.mt940`
        // (registered WASM was never consulted). With the fix,
        // --config alone consults the registry so WASM importers stay
        // reachable. A .csv file still resolves to CSV via
        // registry.identify, not via the force-CSV path.
        use rustledger_importer::test_fixtures::identifying_wat;
        let tmp = tempfile::tempdir().unwrap();
        let wasm_path = tmp.path().join("mt.wasm");
        std::fs::write(
            &wasm_path,
            wat::parse_str(identifying_wat("mt9")).expect("WAT parses"),
        )
        .unwrap();
        let cfg_dir = tempfile::tempdir().unwrap();
        let cfg_path = cfg_dir.path().join("importers.toml");
        std::fs::write(&cfg_path, "").unwrap(); // empty but valid toml

        let args = Args::parse_from([
            "extract",
            "foo.mt940",
            "--config",
            cfg_path.to_str().unwrap(),
            "--wasm-importer",
            wasm_path.to_str().unwrap(),
        ]);
        let registry = build_registry(&args).expect("builds");
        let imp = select_importer(
            &registry,
            Path::new("foo.mt940"),
            args.importer.is_some(),
            None,
        );
        assert_eq!(
            imp.name(),
            "mt9",
            "WASM importer should win when --config is set alone (no --importer)"
        );
    }

    #[test]
    #[cfg(feature = "python-plugin-wasm")]
    fn resolve_scan_dirs_propagates_error_for_explicit_missing_config() {
        // --config /missing.toml should error loudly, not silently
        // degrade to "no WASM scan dirs".
        let args = Args::parse_from([
            "extract",
            "--config",
            "/this/path/does/not/exist/importers.toml",
        ]);
        let result = resolve_scan_dirs(&args);
        let Err(err) = result else {
            panic!("explicit missing --config should error");
        };
        let msg = format!("{err:#}");
        assert!(
            msg.contains("does/not/exist"),
            "error should name the missing path: {msg}"
        );
    }

    #[test]
    #[cfg(feature = "python-plugin-wasm")]
    fn resolve_scan_dirs_soft_fails_for_implicit_missing_config() {
        // No --config provided, no importers.toml in cwd/user config dir → empty
        // scan dirs, no error. This is the right behavior because
        // the user didn't ask for any config; absence is expected.
        let args = Args::parse_from(["extract"]);
        let dirs = resolve_scan_dirs(&args).expect("implicit missing is soft-fail");
        // Could be empty or non-empty depending on whether a real
        // user importers.toml exists in this test env.
        // What we're asserting is that it didn't error.
        let _ = dirs;
    }

    #[test]
    fn run_dispatches_to_wasm_importer_with_config_set_but_no_toml_profiles() {
        // End-to-end regression for the bug my earlier
        // select_importer fix didn't fully close: a user runs
        // `extract foo.X --config wasm-only.toml --wasm-importer my.wasm`
        // where wasm-only.toml has *no* [[importers]] entries. The
        // dispatcher should be the WASM module; the CSV-branch
        // config-building must NOT fire and error out on "No
        // importers defined". Run through run() (not just
        // select_importer) so the dispatcher-first config-selection
        // path is actually exercised.
        use rustledger_importer::test_fixtures::identifying_wat;
        let tmp = tempfile::tempdir().unwrap();

        // WAT importer that identifies every file as its own (so it
        // wins .mt940 dispatch against the CSV fallback) and returns
        // an empty ImporterOutput for extract.
        let wasm_path = tmp.path().join("my.wasm");
        std::fs::write(
            &wasm_path,
            wat::parse_str(identifying_wat("mt9")).expect("WAT"),
        )
        .unwrap();

        // wasm-only.toml: sets wasm_importer_dir to nothing useful,
        // critically has NO [[importers]] entries. Pre-fix, the CSV
        // branch would load this and error "No importers defined".
        let cfg_path = tmp.path().join("wasm-only.toml");
        std::fs::write(&cfg_path, "").unwrap();

        // Source file the WASM importer will be asked to handle.
        // The actual contents don't matter — the WAT extract()
        // returns (ptr=0, len=0) which decodes to an empty output.
        let src_path = tmp.path().join("statement.mt940");
        std::fs::write(&src_path, b"any bytes").unwrap();

        let out_path = tmp.path().join("out.beancount");
        let args = Args::parse_from([
            "extract",
            src_path.to_str().unwrap(),
            "--config",
            cfg_path.to_str().unwrap(),
            "--wasm-importer",
            wasm_path.to_str().unwrap(),
            "--output",
            out_path.to_str().unwrap(),
        ]);

        // The bug shape: run() previously errored with "No importers
        // defined in ...". With the dispatcher-first fix, run()
        // completes successfully and writes the empty output.
        // (Empty msgpack from the WAT extract() decodes to an empty
        // PluginOutput → no directives → empty .beancount file.)
        if let Err(e) = run(&args, &src_path) {
            let msg = format!("{e:#}");
            assert!(
                !msg.contains("No importers defined"),
                "regression: CSV-branch error fired before WASM dispatch: {msg}"
            );
            // Other errors (e.g. wasmtime decode of `(0, 0)`) are
            // unrelated to the bug under test — what we're pinning
            // is that we don't error out before reaching the WASM
            // importer.
        }
    }

    /// #2517: an invalid `--currency` is refused, naming the flag, on the
    /// OFX and WASM paths as on the CSV one; before, it went into the output
    /// or failed later with an unrelated message. An OFX entry's own
    /// invalid `currency` is refused the same way, naming the entry.
    #[test]
    fn an_invalid_currency_is_refused_for_every_importer_type() {
        use rustledger_importer::test_fixtures::identifying_wat;
        let tmp = tempfile::tempdir().unwrap();
        let ofx = tmp.path().join("statement.ofx");
        std::fs::write(
            &ofx,
            "<OFX><BANKMSGSRSV1><STMTTRNRS><STMTRS><CURDEF>USD<BANKTRANLIST>\
             <STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20240115<TRNAMT>-50.00<FITID>1<NAME>Shop</STMTTRN>\
             </BANKTRANLIST></STMTRS></STMTTRNRS></BANKMSGSRSV1></OFX>",
        )
        .unwrap();
        let wasm = tmp.path().join("my.wasm");
        std::fs::write(&wasm, wat::parse_str(identifying_wat("mt9")).unwrap()).unwrap();
        let mt940 = tmp.path().join("statement.mt940");
        std::fs::write(&mt940, b"any bytes").unwrap();

        let run_err = |argv: &[&str], file: &Path| {
            let args = Args::parse_from(argv);
            let mut out = Vec::new();
            run_with_writer(&args, file, &mut out, None, &mut std::io::sink())
                .map(|()| String::from_utf8(out).unwrap())
                .unwrap_err()
                .to_string()
        };
        for bad in ["usd", "€", ""] {
            let want = format!("--currency is {bad:?}, which is not a valid commodity");
            let err = run_err(
                &[
                    "extract",
                    ofx.to_str().unwrap(),
                    "-a",
                    "Assets:Bank",
                    "--currency",
                    bad,
                ],
                &ofx,
            );
            assert!(err.starts_with(&want), "ofx {bad:?}: {err}");
            let err = run_err(
                &[
                    "extract",
                    mt940.to_str().unwrap(),
                    "--wasm-importer",
                    wasm.to_str().unwrap(),
                    "--currency",
                    bad,
                ],
                &mt940,
            );
            assert!(err.starts_with(&want), "wasm {bad:?}: {err}");
        }

        let config = tmp.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"card\"\ntype = \"ofx\"\naccount = \"Assets:Bank\"\ncurrency = \"usd\"\n",
        )
        .unwrap();
        let err = run_err(
            &[
                "extract",
                ofx.to_str().unwrap(),
                "--config",
                config.to_str().unwrap(),
                "--importer",
                "card",
            ],
            &ofx,
        );
        assert!(
            err.starts_with(
                "`currency` in the 'card' entry of importers.toml is \"usd\", which is not a valid commodity"
            ),
            "{err}"
        );
    }

    #[test]
    fn test_load_existing_transactions() {
        let dir = tempfile::tempdir().unwrap();
        let ledger_path = dir.path().join("ledger.beancount");
        std::fs::write(
            &ledger_path,
            r#"2024-01-15 * "GROCERY STORE" "Weekly groceries"
  Assets:Bank:Checking  -50.00 USD
  Expenses:Food          50.00 USD

2024-01-16 * "NETFLIX" "Monthly subscription"
  Assets:Bank:Checking  -15.99 USD
  Expenses:Entertainment 15.99 USD
"#,
        )
        .unwrap();

        let txns = load_existing_transactions(&ledger_path).unwrap();
        assert_eq!(txns.len(), 2);
        assert_eq!(
            txns[0].date,
            rustledger_core::naive_date(2024, 1, 15).unwrap()
        );
        assert_eq!(
            txns[1].date,
            rustledger_core::naive_date(2024, 1, 16).unwrap()
        );
    }

    #[test]
    fn test_load_existing_resolves_includes_and_interpolates() {
        // Regression: a raw parse only saw the top file and left elided amounts
        // as None. Routing through the loader pipeline makes `include`d
        // transactions visible AND fills the interpolated amount — both needed so
        // dedup compares against the user's real (resolved, booked) ledger.
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("sub.beancount"),
            "2024-02-01 * \"PHONE BILL\" \"Monthly\"\n  \
             Assets:Bank:Checking  -40.00 USD\n  Expenses:Phone\n",
        )
        .unwrap();
        let main_path = dir.path().join("main.beancount");
        std::fs::write(
            &main_path,
            "include \"sub.beancount\"\n\n2024-01-15 * \"GROCERY STORE\" \"Weekly\"\n  \
             Assets:Bank:Checking  -50.00 USD\n  Expenses:Food          50.00 USD\n",
        )
        .unwrap();

        let txns = load_existing_transactions(&main_path).unwrap();
        // The INCLUDED transaction is visible (a raw parse missed it entirely).
        assert_eq!(txns.len(), 2, "included transaction must be loaded");
        let phone = txns
            .iter()
            .find(|t| t.narration.as_str() == "Monthly")
            .expect("included PHONE BILL transaction must be present");
        // Its elided `Expenses:Phone` posting was interpolated (raw parse: None).
        let amount = phone
            .postings
            .iter()
            .find(|p| p.account.as_str() == "Expenses:Phone")
            .and_then(|p| p.units.as_ref())
            .and_then(rustledger_core::IncompleteAmount::number);
        assert_eq!(
            amount,
            Some("40.00".parse::<rust_decimal::Decimal>().unwrap()),
            "elided posting must be interpolated by booking",
        );
    }

    #[test]
    fn test_end_to_end_output_file() {
        let dir = tempfile::tempdir().unwrap();

        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,5.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();

        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("2024-01-15"));
        assert!(output.contains("Coffee"));
    }

    /// #2251: `--output` truncates, so a second extract into a file the user
    /// has been editing destroys it. Refuse unless `--force`.
    #[test]
    fn refuses_to_overwrite_nonempty_output() {
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("feb.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2024-02-01,Books,18.00\n").unwrap();

        let output = dir.path().join("ledger.beancount");
        let curated = "2024-01-15 * \"Blue Bottle\" \"Morning coffee\"\n  \
                       Assets:Bank:Checking  -4.50 USD\n  Expenses:Food:Coffee\n";
        std::fs::write(&output, curated).unwrap();

        let args = Args::parse_from([
            "extract",
            csv.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
        ]);
        let err = run(&args, &csv).expect_err("must refuse to truncate a non-empty file");

        assert!(
            err.to_string().contains("--force"),
            "the error should name the escape hatch, got: {err}"
        );
        assert_eq!(
            std::fs::read_to_string(&output).unwrap(),
            curated,
            "the curated ledger must be byte-identical after a refused run"
        );
    }

    /// The refusal is a guard, not a prohibition: `--force` still overwrites.
    #[test]
    fn force_permits_overwriting_nonempty_output() {
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("feb.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2024-02-01,Books,18.00\n").unwrap();

        let output = dir.path().join("ledger.beancount");
        std::fs::write(
            &output,
            "2024-01-15 * \"Old\"\n  Assets:A  1.00 USD\n  Expenses:B\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            csv.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
            "--force",
        ]);
        run(&args, &csv).expect("--force overwrites deliberately");

        let written = std::fs::read_to_string(&output).unwrap();
        assert!(written.contains("Books"), "got: {written}");
        assert!(!written.contains("Old"), "force replaces, got: {written}");
    }

    /// A zero-byte file is indistinguishable from "not started yet", so it is
    /// not content worth protecting and needs no `--force`.
    #[test]
    fn empty_output_file_needs_no_force() {
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("jan.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2024-01-15,Coffee,5.00\n").unwrap();

        let output = dir.path().join("ledger.beancount");
        std::fs::write(&output, "").unwrap();

        let args = Args::parse_from([
            "extract",
            csv.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
        ]);
        run(&args, &csv).expect("a 0-byte target is not protected");
        assert!(std::fs::read_to_string(&output).unwrap().contains("Coffee"));
    }

    /// #2251: `--existing` sounds protective but is not — the file is read for
    /// dedup and then overwritten with only the non-duplicate remainder, so the
    /// better dedup works the more it deletes. `--force` must not unlock this.
    #[test]
    fn refuses_existing_and_output_naming_the_same_file() {
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("jan.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2024-01-15,Coffee,5.00\n").unwrap();

        let ledger = dir.path().join("ledger.beancount");
        let contents = "2024-01-15 * \"Coffee\"\n  Assets:Bank:Checking  -5.00 USD\n  \
                        Expenses:Food\n";
        std::fs::write(&ledger, contents).unwrap();

        for extra in [vec![], vec!["--force"]] {
            let mut argv = vec![
                "extract",
                csv.to_str().unwrap(),
                "-o",
                ledger.to_str().unwrap(),
                "--existing",
                ledger.to_str().unwrap(),
            ];
            argv.extend(extra.iter().copied());

            let args = Args::parse_from(argv);
            let err =
                run(&args, &csv).expect_err("--existing and --output on one file is never correct");
            assert!(err.to_string().contains("same file"), "got: {err}");
            assert_eq!(
                std::fs::read_to_string(&ledger).unwrap(),
                contents,
                "the ledger must survive regardless of --force"
            );
        }
    }

    /// #2251, worst case: when every extracted transaction is already present,
    /// the old code wrote an empty file and reported a successful no-op,
    /// emptying the ledger. Nothing to write must mean nothing is written.
    #[test]
    fn all_duplicates_leaves_output_untouched() {
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("jan.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2024-01-15,Coffee,5.00\n").unwrap();

        // Extract once to a fresh file, then reuse it as both the dedup source
        // and (with --force, to bypass the overwrite guard) the output target.
        let output = dir.path().join("out.beancount");
        let first = Args::parse_from([
            "extract",
            csv.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
        ]);
        run(&first, &csv).unwrap();
        let after_first = std::fs::read_to_string(&output).unwrap();
        assert!(!after_first.is_empty(), "precondition: first run wrote");

        let existing = dir.path().join("existing.beancount");
        std::fs::copy(&output, &existing).unwrap();

        let second = Args::parse_from([
            "extract",
            csv.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
            "--existing",
            existing.to_str().unwrap(),
            "--force",
        ]);
        run(&second, &csv).expect("all-duplicates is a no-op, not an error");

        assert_eq!(
            std::fs::read_to_string(&output).unwrap(),
            after_first,
            "an all-duplicates run must not truncate the target"
        );
    }

    /// Deep-review finding on #2262: a profile naming a TOML entry did not
    /// reach the dispatcher, so an entry declaring `type = "ofx"` was parsed
    /// as CSV — the #2260 failure, reintroduced through the profile path. It
    /// passed a first test only because a single-entry config falls back to
    /// "the only entry"; three entries remove that accident.
    #[test]
    fn a_profile_naming_an_ofx_entry_dispatches_to_ofx() {
        let dir = tempfile::tempdir().unwrap();
        let qfx = dir.path().join("card.qfx");
        std::fs::write(
            &qfx,
            "OFXHEADER:100\n<OFX><CREDITCARDMSGSRSV1><CCSTMTTRNRS><CCSTMTRS><CURDEF>USD\n\
             <BANKTRANLIST><STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20240115<TRNAMT>-50.00\
             <FITID>t1<NAME>COFFEE</STMTTRN></BANKTRANLIST>\n\
             </CCSTMTRS></CCSTMTTRNRS></CREDITCARDMSGSRSV1></OFX>",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("importers.toml"),
            "[[importers]]\nname = \"card\"\ntype = \"ofx\"\n\
             account = \"Liabilities:FromToml\"\ncurrency = \"USD\"\n\
             filename_pattern = \"*.NOMATCH\"\n\n\
             [[importers]]\nname = \"b\"\nfilename_pattern = \"*.NOMATCH2\"\n\n\
             [[importers]]\nname = \"c\"\nfilename_pattern = \"*.NOMATCH3\"\n",
        )
        .unwrap();
        let ledger = dir.path().join("main.beancount");
        std::fs::write(
            &ledger,
            "2024-01-01 open Liabilities:FromLedger USD\n  \
             importer: \"card\"\n  importer-pattern: \"*.qfx\"\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            qfx.to_str().unwrap(),
            "--ledger",
            ledger.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        with_cwd(dir.path(), || {
            run_with_writer(&args, &qfx, &mut out, None, &mut std::io::sink())
        })
        .expect("the ofx entry must be parsed as OFX, not CSV");
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains("COFFEE"), "OFX did not parse; got:\n{text}");
        assert!(
            text.contains("Liabilities:FromLedger"),
            "the ledger account must win; got:\n{text}"
        );
    }

    /// The reported shape (#2304): one entry describing a bank's CSV layout,
    /// with the account, sign, and skipped rows supplied per file on the
    /// command line. All three were accepted and silently discarded.
    #[test]
    fn flags_override_a_named_importer_entry() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("stmt.csv");
        std::fs::write(
            &csv,
            "date,payee,money_in,money_out\n\
             2025-01-16,CASHBACK,3.00,\n\
             2025-01-24,WAITROSE,,120.73\n\
             2025-02-01,REFUND,5.00,\n",
        )
        .unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"santander\"\ndate_column = \"date\"\n\
             payee_column = \"payee\"\ncredit_column = \"money_in\"\n\
             debit_column = \"money_out\"\ncurrency = \"GBP\"\nskip_rows = 0\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            "--importer",
            "santander",
            "--account",
            "Liabilities:Santander:Credit",
            "--invert-sign",
            "--skip-rows",
            "1",
            csv.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink()).expect("extract runs");
        let text = String::from_utf8(out).unwrap();

        assert!(
            text.contains("Liabilities:Santander:Credit"),
            "--account must reach the entry path; got:\n{text}"
        );
        assert!(
            !text.contains("CASHBACK"),
            "--skip-rows 1 must skip the first row; got:\n{text}"
        );
        // Both directions of --invert-sign: money out becomes positive on the
        // account, money in becomes negative.
        assert!(
            text.contains("120.73") && !text.contains("-120.73"),
            "--invert-sign must flip money out; got:\n{text}"
        );
        assert!(
            text.contains("-5.00"),
            "--invert-sign must flip money in; got:\n{text}"
        );
    }

    /// The fix's trap. The flags used to carry clap defaults, so an unset
    /// `--skip-rows` was `0` and an unset `--currency` was `USD`, and merging
    /// them would overwrite what the entry says. Every formerly defaulted
    /// field is set in the entry here, to a non-default value, with no flags.
    #[test]
    fn entry_values_survive_when_no_flag_is_passed() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("stmt.csv");
        std::fs::write(
            &csv,
            "posted;who;in;out\n\
             16/01/2025;CASHBACK;3.00;\n\
             24/01/2025;WAITROSE;;120.73\n",
        )
        .unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"bank\"\naccount = \"Liabilities:FromToml\"\n\
             currency = \"GBP\"\ndate_column = \"posted\"\ndate_format = \"%d/%m/%Y\"\n\
             payee_column = \"who\"\ncredit_column = \"in\"\ndebit_column = \"out\"\n\
             delimiter = \";\"\nskip_rows = 1\ninvert_amounts = true\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            "--importer",
            "bank",
            csv.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink()).expect("extract runs");
        let text = String::from_utf8(out).unwrap();

        assert!(
            text.contains("Liabilities:FromToml"),
            "entry account lost:\n{text}"
        );
        assert!(
            text.contains("GBP") && !text.contains("USD"),
            "entry currency lost:\n{text}"
        );
        assert!(!text.contains("CASHBACK"), "entry skip_rows lost:\n{text}");
        assert!(
            text.contains("120.73") && !text.contains("-120.73"),
            "entry invert_amounts lost:\n{text}"
        );
    }

    /// A flag must behave exactly like writing its key in the entry — same
    /// parsing, same validation, same resulting config — for every flag that
    /// has a key. Compared on the built config rather than on output, so a
    /// field that happens not to change this CSV's text still counts.
    #[test]
    fn passing_a_flag_matches_writing_its_key() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let base: Vec<(&str, &str)> = vec![
            ("name", "\"b\""),
            ("date_column", "\"Date\""),
            ("amount_column", "\"Amount\""),
        ];
        let entry_from = |pairs: &[(&str, &str)], tag: &str| -> ImporterEntry {
            let body = pairs.iter().fold(String::new(), |mut acc, (k, v)| {
                acc.push_str(k);
                acc.push_str(" = ");
                acc.push_str(v);
                acc.push('\n');
                acc
            });
            let path = dir.path().join(format!("{tag}.toml"));
            std::fs::write(&path, format!("[[importers]]\n{body}")).unwrap();
            load_importers_config(&path).unwrap().importers.remove(0)
        };
        let built =
            |entry: &ImporterEntry| format!("{:?}", build_config_from_entry(entry).unwrap());
        let base_entry = entry_from(&base, "base");

        // No flags at all: the overlay must leave every field alone.
        let none = Args::parse_from(["extract", "f.csv"]);
        assert_eq!(
            built(&overlay_cli_args(&base_entry, &none)),
            built(&base_entry),
            "an overlay with no flags passed changed the entry's config"
        );

        let cases: &[(&[&str], (&str, &str))] = &[
            (&["--account", "Assets:X"], ("account", "\"Assets:X\"")),
            (&["--currency", "EUR"], ("currency", "\"EUR\"")),
            (&["--date-column", "Posted"], ("date_column", "\"Posted\"")),
            (&["--date-column", "2"], ("date_column", "2")),
            (
                &["--date-format", "%d/%m/%Y"],
                ("date_format", "\"%d/%m/%Y\""),
            ),
            (
                &["--narration-column", "Memo"],
                ("narration_column", "\"Memo\""),
            ),
            (&["--payee-column", "Payee"], ("payee_column", "\"Payee\"")),
            (
                &["--amount-column", "Value"],
                ("amount_column", "\"Value\""),
            ),
            (
                &["--currency-column", "Ccy"],
                ("currency_column", "\"Ccy\""),
            ),
            (&["--debit-column", "Out"], ("debit_column", "\"Out\"")),
            (&["--credit-column", "In"], ("credit_column", "\"In\"")),
            (
                &["--amount-locale", "de_DE"],
                ("amount_locale", "\"de_DE\""),
            ),
            (
                &["--amount-format", "#,##0.00"],
                ("amount_format", "\"#,##0.00\""),
            ),
            (&["--delimiter", ";"], ("delimiter", "\";\"")),
            (&["--skip-rows", "3"], ("skip_rows", "3")),
            (&["--no-header"], ("skip_header", "true")),
            (&["--invert-sign"], ("invert_amounts", "true")),
            (&["--use-merchant-dict"], ("use_merchant_dict", "true")),
        ];
        for (i, (flags, (key, value))) in cases.iter().enumerate() {
            let mut argv = vec!["extract"];
            argv.extend_from_slice(flags);
            argv.push("f.csv");
            let args = Args::parse_from(argv);

            let mut keyed: Vec<(&str, &str)> =
                base.iter().copied().filter(|(k, _)| k != key).collect();
            keyed.push((key, value));
            let keyed_entry = entry_from(&keyed, &format!("case{i}"));

            assert_eq!(
                built(&overlay_cli_args(&base_entry, &args)),
                built(&keyed_entry),
                "{flags:?} did not produce the same config as `{key} = {value}`"
            );
        }
    }

    /// The OFX path takes `account` from the entry too, and #2261 made it
    /// match the CSV path. A flag has to outrank the entry there as well, or
    /// the two dispatchers disagree again about whose value wins.
    #[test]
    fn account_flag_outranks_an_ofx_entry() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let qfx = cc_qfx(dir.path());
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"card\"\ntype = \"ofx\"\n\
             account = \"Liabilities:FromToml\"\ncurrency = \"USD\"\n",
        )
        .unwrap();
        let run = |extra: &[&str]| {
            let mut argv = vec![
                "extract",
                "--config",
                config.to_str().unwrap(),
                "--importer",
                "card",
            ];
            argv.extend_from_slice(extra);
            argv.push(qfx.to_str().unwrap());
            let args = Args::parse_from(argv);
            let mut out = Vec::new();
            run_with_writer(&args, &qfx, &mut out, None, &mut std::io::sink())
                .expect("ofx extract runs");
            String::from_utf8(out).unwrap()
        };

        // Control first: without the flag the entry's account is used, so the
        // assertion below cannot pass merely because the entry was ignored.
        let unflagged = run(&[]);
        assert!(
            unflagged.contains("Liabilities:FromToml"),
            "control: the entry's account should apply without a flag; got:\n{unflagged}"
        );

        let flagged = run(&["--account", "Liabilities:FromFlag"]);
        assert!(
            flagged.contains("Liabilities:FromFlag") && !flagged.contains("Liabilities:FromToml"),
            "--account must outrank the OFX entry's account; got:\n{flagged}"
        );
    }

    /// `--balance` must assert against what the transactions were imported
    /// into. It read the raw flags, so an entry naming `Liabilities:Card` in
    /// GBP produced postings there and a balance on `Assets:Bank:Checking` in
    /// USD; even with `--account`, the currency stayed USD.
    #[test]
    fn balance_uses_the_resolved_account_and_currency() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("stmt.csv");
        std::fs::write(&csv, "date,payee,amount\n2025-01-16,COFFEE,-3.00\n").unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"card\"\naccount = \"Liabilities:Card\"\n\
             currency = \"GBP\"\ndate_column = \"date\"\npayee_column = \"payee\"\n\
             amount_column = \"amount\"\n",
        )
        .unwrap();
        let run = |extra: &[&str]| {
            let mut argv = vec![
                "extract",
                "--config",
                config.to_str().unwrap(),
                "--importer",
                "card",
                "--balance",
                "10",
                "--balance-date",
                "2025-02-01",
            ];
            argv.extend_from_slice(extra);
            argv.push(csv.to_str().unwrap());
            let args = Args::parse_from(argv);
            let mut out = Vec::new();
            run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink())
                .expect("extract runs");
            String::from_utf8(out).unwrap()
        };

        let from_entry = run(&[]);
        assert!(
            from_entry.contains("balance Liabilities:Card 10 GBP"),
            "balance must use the entry's account and currency; got:\n{from_entry}"
        );

        let from_flags = run(&["--account", "Liabilities:FromFlag", "--currency", "EUR"]);
        assert!(
            from_flags.contains("balance Liabilities:FromFlag 10 EUR"),
            "balance must follow the flags that won; got:\n{from_flags}"
        );
    }

    /// The second entry path: `--config` without `--importer`, where the entry
    /// is picked by `filename_pattern`. It builds through its own
    /// `build_config_from_entry` call, and removing the flag merge there left
    /// every other test passing.
    #[test]
    fn flags_override_a_filename_identified_entry() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("santander-stmt.csv");
        std::fs::write(
            &csv,
            "date,payee,money_in,money_out\n\
             2025-01-16,CASHBACK,3.00,\n\
             2025-01-24,WAITROSE,,120.73\n\
             2025-02-01,REFUND,5.00,\n",
        )
        .unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"santander\"\nfilename_pattern = \"santander-*.csv\"\n\
             date_column = \"date\"\npayee_column = \"payee\"\n\
             credit_column = \"money_in\"\ndebit_column = \"money_out\"\n\
             currency = \"GBP\"\nskip_rows = 0\n",
        )
        .unwrap();

        // No --importer: the entry has to be identified by its filename pattern.
        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            "--account",
            "Liabilities:Santander:Credit",
            "--invert-sign",
            "--skip-rows",
            "1",
            csv.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink()).expect("extract runs");
        let text = String::from_utf8(out).unwrap();

        assert!(
            text.contains("Liabilities:Santander:Credit"),
            "--account must reach a filename-identified entry; got:\n{text}"
        );
        assert!(
            !text.contains("CASHBACK"),
            "--skip-rows 1 not applied; got:\n{text}"
        );
        assert!(
            text.contains("120.73") && !text.contains("-120.73") && text.contains("-5.00"),
            "--invert-sign not applied; got:\n{text}"
        );
    }

    /// `--currency` outranks an OFX entry's currency, the same order the CSV
    /// path uses. Observed through `--balance`, which takes the resolved
    /// currency, so the check does not depend on what the OFX file declares.
    #[test]
    fn currency_flag_outranks_an_ofx_entry() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let qfx = cc_qfx(dir.path());
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"card\"\ntype = \"ofx\"\n\
             account = \"Liabilities:Card\"\ncurrency = \"USD\"\n",
        )
        .unwrap();
        let run = |extra: &[&str]| {
            let mut argv = vec![
                "extract",
                "--config",
                config.to_str().unwrap(),
                "--importer",
                "card",
                "--balance",
                "10",
                "--balance-date",
                "2024-02-01",
            ];
            argv.extend_from_slice(extra);
            argv.push(qfx.to_str().unwrap());
            let args = Args::parse_from(argv);
            let mut out = Vec::new();
            run_with_writer(&args, &qfx, &mut out, None, &mut std::io::sink())
                .expect("ofx extract runs");
            String::from_utf8(out).unwrap()
        };

        let unflagged = run(&[]);
        assert!(
            unflagged.contains("balance Liabilities:Card 10 USD"),
            "control: the entry's currency should apply without a flag; got:\n{unflagged}"
        );

        let flagged = run(&["--currency", "EUR"]);
        assert!(
            flagged.contains("balance Liabilities:Card 10 EUR"),
            "--currency must outrank the OFX entry's currency; got:\n{flagged}"
        );
    }

    /// A `--ledger` profile outranks `--account`, as documented: the `open`
    /// directive is the account's declaration. Nothing tested it, so the
    /// opposite order passed the whole suite.
    #[test]
    fn a_ledger_profile_outranks_the_account_flag() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("stmt.csv");
        std::fs::write(&csv, "date,payee,amount\n2024-01-16,COFFEE,-3.00\n").unwrap();
        let config = dir.path().join("importers.toml");
        std::fs::write(
            &config,
            "[[importers]]\nname = \"bank\"\ndate_column = \"date\"\n\
             payee_column = \"payee\"\namount_column = \"amount\"\n",
        )
        .unwrap();
        let ledger = dir.path().join("main.beancount");
        std::fs::write(
            &ledger,
            "2024-01-01 open Liabilities:FromLedger USD\n  \
             importer: \"bank\"\n  importer-pattern: \"*.csv\"\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            config.to_str().unwrap(),
            "--ledger",
            ledger.to_str().unwrap(),
            "--account",
            "Liabilities:FromFlag",
            csv.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink()).expect("extract runs");
        let text = String::from_utf8(out).unwrap();

        assert!(
            text.contains("Liabilities:FromLedger") && !text.contains("Liabilities:FromFlag"),
            "the ledger profile's account must win over --account; got:\n{text}"
        );
    }

    fn cc_qfx(dir: &Path) -> PathBuf {
        let p = dir.join("card.qfx");
        std::fs::write(
            &p,
            "OFXHEADER:100\n<OFX><CREDITCARDMSGSRSV1><CCSTMTTRNRS><CCSTMTRS><CURDEF>USD\n\
             <BANKTRANLIST><STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20240115<TRNAMT>-50.00\
             <FITID>t1<NAME>COFFEE</STMTTRN></BANKTRANLIST>\n\
             </CCSTMTRS></CCSTMTTRNRS></CREDITCARDMSGSRSV1></OFX>",
        )
        .unwrap();
        p
    }

    /// #2256: with nothing naming an account, a credit-card statement would
    /// post to the `Assets:` default — an account the user never chose, with
    /// every sign inverted. Refuse rather than warn.
    #[test]
    fn an_unconfigured_credit_card_import_is_refused() {
        let dir = tempfile::tempdir().unwrap();
        let qfx = cc_qfx(dir.path());
        let args = Args::parse_from(["extract", qfx.to_str().unwrap()]);
        let mut out = Vec::new();
        let err = with_cwd(dir.path(), || {
            run_with_writer(&args, &qfx, &mut out, None, &mut std::io::sink())
        })
        .expect_err("an unnamed account must not silently become the default");
        let msg = err.to_string();
        assert!(msg.contains("liability"), "got: {msg}");
        assert!(
            msg.contains("--account"),
            "the error must say how to fix it: {msg}"
        );
    }

    /// Naming the account is enough, even when it is the same string as the
    /// default: "not named" and "named as the default" are different, and only
    /// the first is refused. The mismatch warning still applies.
    #[test]
    fn naming_the_account_explicitly_is_not_refused() {
        let dir = tempfile::tempdir().unwrap();
        let qfx = cc_qfx(dir.path());
        for account in ["Liabilities:CreditCard", DEFAULT_ACCOUNT] {
            let args = Args::parse_from(["extract", qfx.to_str().unwrap(), "--account", account]);
            let mut out = Vec::new();
            with_cwd(dir.path(), || {
                run_with_writer(&args, &qfx, &mut out, None, &mut std::io::sink())
            })
            .unwrap_or_else(|e| panic!("--account {account} must be honored, got: {e}"));
            assert!(String::from_utf8(out).unwrap().contains(account));
        }
    }

    /// Copilot review on #2263: the guard checked only `args.account`, so an
    /// `importers.toml` entry or `--ledger` profile naming the same string as
    /// the default was treated as "nobody named an account" and refused.
    #[test]
    fn an_account_named_by_config_is_not_treated_as_unnamed() {
        let dir = tempfile::tempdir().unwrap();
        let qfx = cc_qfx(dir.path());
        // The entry names the DEFAULT string deliberately: that is the case
        // that distinguishes "named" from "not named".
        std::fs::write(
            dir.path().join("importers.toml"),
            format!(
                "[[importers]]\nname = \"card\"\ntype = \"ofx\"\n\
                 account = \"{DEFAULT_ACCOUNT}\"\ncurrency = \"USD\"\n\
                 filename_pattern = \"*.qfx\"\n"
            ),
        )
        .unwrap();

        let args = Args::parse_from(["extract", qfx.to_str().unwrap()]);
        let mut out = Vec::new();
        with_cwd(dir.path(), || {
            run_with_writer(&args, &qfx, &mut out, None, &mut std::io::sink())
        })
        .expect("an account named by config is named, even if it is the default");
        assert!(String::from_utf8(out).unwrap().contains(DEFAULT_ACCOUNT));
    }

    /// The refusal is specific to a contradiction: a bank statement with no
    /// configured account still imports to the default.
    #[test]
    fn an_unconfigured_bank_import_still_uses_the_default() {
        let dir = tempfile::tempdir().unwrap();
        let qfx = dir.path().join("bank.qfx");
        std::fs::write(
            &qfx,
            "OFXHEADER:100\n<OFX><BANKMSGSRSV1><STMTTRNRS><STMTRS><CURDEF>USD\n\
             <BANKACCTFROM><ACCTID>1<ACCTTYPE>CHECKING</BANKACCTFROM>\n\
             <BANKTRANLIST><STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20240115<TRNAMT>-50.00\
             <FITID>t1<NAME>COFFEE</STMTTRN></BANKTRANLIST>\n\
             </STMTRS></STMTTRNRS></BANKMSGSRSV1></OFX>",
        )
        .unwrap();
        let args = Args::parse_from(["extract", qfx.to_str().unwrap()]);
        let mut out = Vec::new();
        with_cwd(dir.path(), || {
            run_with_writer(&args, &qfx, &mut out, None, &mut std::io::sink())
        })
        .unwrap();
        assert!(String::from_utf8(out).unwrap().contains(DEFAULT_ACCOUNT));
    }

    /// The guard reasons about `DEFAULT_ACCOUNT` being an asset account, and
    /// clap fills the same constant in. Pin both so they cannot drift apart.
    #[test]
    fn the_default_account_is_what_the_guard_assumes() {
        assert!(
            DEFAULT_ACCOUNT.starts_with("Assets:"),
            "the refusal logic assumes the default is an asset account"
        );
        let args = Args::parse_from(["extract", "f.qfx"]);
        assert_eq!(args.account, None, "an unnamed account must stay None");
        assert_eq!(args.account_or_default(), DEFAULT_ACCOUNT);
    }

    /// Third review pass on #2262: the fix that made a profile outrank
    /// `importers.toml` applied unconditionally, so it also overrode an
    /// explicit `--importer` — contradicting the documented precedence, and
    /// introduced by the previous fix.
    #[test]
    fn an_explicit_importer_flag_outranks_a_ledger_profile() {
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("bank.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2024-01-15,COFFEE,-4.50\n").unwrap();
        std::fs::write(
            dir.path().join("importers.toml"),
            "[[importers]]\nname = \"flagentry\"\naccount = \"Assets:FromFlag\"\n\
             currency = \"USD\"\ndate_column = \"Date\"\n\
             narration_column = \"Description\"\namount_column = \"Amount\"\n\
             filename_pattern = \"*.NOMATCH\"\n\n\
             [[importers]]\nname = \"b\"\nfilename_pattern = \"*.NOMATCH2\"\n",
        )
        .unwrap();
        let ledger = dir.path().join("main.beancount");
        std::fs::write(
            &ledger,
            "2024-01-01 open Assets:FromLedger USD\n  \
             importer: \"flagentry\"\n  importer-pattern: \"*.csv\"\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            csv.to_str().unwrap(),
            "--ledger",
            ledger.to_str().unwrap(),
            "--importer",
            "flagentry",
        ]);
        let mut out = Vec::new();
        with_cwd(dir.path(), || {
            run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink())
        })
        .unwrap();
        let text = String::from_utf8(out).unwrap();
        assert!(
            text.contains("Assets:FromFlag"),
            "the explicit flag must win; got:\n{text}"
        );
        assert!(
            !text.contains("Assets:FromLedger"),
            "the profile must not override an explicit --importer; got:\n{text}"
        );
    }

    /// Deep-review finding on #2262: the docs said a profile outranks
    /// `importers.toml` for the account, and it did on the minimal-config path
    /// but not the CSV one, where the entry's account still won.
    #[test]
    fn a_profile_account_outranks_the_toml_entry_on_the_csv_path() {
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("bank.csv");
        std::fs::write(&csv, "Date,Description,Amount\n2024-01-15,COFFEE,-4.50\n").unwrap();
        std::fs::write(
            dir.path().join("importers.toml"),
            "[[importers]]\nname = \"bank\"\naccount = \"Assets:FromToml\"\n\
             currency = \"USD\"\ndate_column = \"Date\"\n\
             narration_column = \"Description\"\namount_column = \"Amount\"\n\
             filename_pattern = \"*.NOMATCH\"\n\n\
             [[importers]]\nname = \"b\"\nfilename_pattern = \"*.NOMATCH2\"\n",
        )
        .unwrap();
        let ledger = dir.path().join("main.beancount");
        std::fs::write(
            &ledger,
            "2024-01-01 open Assets:FromLedger USD\n  \
             importer: \"bank\"\n  importer-pattern: \"*.csv\"\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            csv.to_str().unwrap(),
            "--ledger",
            ledger.to_str().unwrap(),
        ]);
        let mut out = Vec::new();
        with_cwd(dir.path(), || {
            run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink())
        })
        .unwrap();
        let text = String::from_utf8(out).unwrap();
        assert!(
            text.contains("Assets:FromLedger"),
            "the open directive is the account's declaration; got:\n{text}"
        );
        assert!(
            !text.contains("Assets:FromToml"),
            "the TOML account must not win; got:\n{text}"
        );
    }

    #[test]
    fn test_end_to_end_existing_dedup() {
        let dir = tempfile::tempdir().unwrap();

        // Write existing ledger
        let ledger_path = dir.path().join("ledger.beancount");
        std::fs::write(
            &ledger_path,
            r#"2024-01-15 * "Coffee"
  Assets:Bank:Checking  5.00 USD
  Expenses:Unknown      -5.00 USD
"#,
        )
        .unwrap();

        // Write CSV with same + new transaction
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n\
             2024-01-15,Coffee,5.00\n\
             2024-01-16,Lunch,12.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--existing",
            ledger_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();

        let output = std::fs::read_to_string(&output_path).unwrap();
        // The Coffee transaction should be filtered as duplicate
        assert!(!output.contains("Coffee"));
        // The Lunch transaction should remain
        assert!(output.contains("Lunch"));
    }

    /// Extract `csv` with `extra` args against `existing`, returning the
    /// transactions written (one line per `^2024` header).
    fn extract_against_existing(csv: &str, existing: &str, extra: &[&str]) -> Vec<String> {
        let dir = tempfile::tempdir().unwrap();
        let ledger_path = dir.path().join("ledger.beancount");
        std::fs::write(&ledger_path, existing).unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(&csv_path, csv).unwrap();
        let output_path = dir.path().join("output.beancount");
        let mut argv = vec![
            "extract".to_string(),
            csv_path.to_str().unwrap().to_string(),
            "--existing".to_string(),
            ledger_path.to_str().unwrap().to_string(),
            "-o".to_string(),
            output_path.to_str().unwrap().to_string(),
        ];
        argv.extend(extra.iter().map(ToString::to_string));
        let args = Args::parse_from(argv);
        run(&args, &csv_path).unwrap();
        std::fs::read_to_string(&output_path)
            .unwrap_or_default()
            .lines()
            .filter(|l| l.starts_with("2024"))
            .map(str::to_string)
            .collect()
    }

    /// The #2421 reproduction: one croissant already booked, two on the
    /// statement. Exactly one must import, and a ledger in another account or
    /// currency must not suppress anything.
    #[test]
    fn existing_dedup_respects_multiplicity_account_and_commodity() {
        let existing = "2024-01-15 * \"Bakery\" \"Croissant\"\n  Assets:Bank:Checking  -2.50 EUR\n  Expenses:Unknown\n";
        let pair = "Date,Payee,Description,Amount\n2024-01-15,Bakery,Croissant,-2.50\n2024-01-15,Bakery,Croissant,-2.50\n";
        let one = "Date,Payee,Description,Amount\n2024-01-15,Bakery,Croissant,-2.50\n";
        let flags = [
            "-a",
            "Assets:Bank:Checking",
            "-c",
            "EUR",
            "--payee-column",
            "Payee",
        ];
        assert_eq!(extract_against_existing(pair, existing, &flags).len(), 1);

        let other = [
            "-a",
            "Assets:Other:Bank",
            "-c",
            "USD",
            "--payee-column",
            "Payee",
        ];
        assert_eq!(extract_against_existing(one, existing, &other).len(), 1);
        let other_ccy = [
            "-a",
            "Assets:Bank:Checking",
            "-c",
            "USD",
            "--payee-column",
            "Payee",
        ];
        assert_eq!(extract_against_existing(one, existing, &other_ccy).len(), 1);
    }

    /// `transaction_id_column` emits a `^csv-` link, and dedup trusts it:
    /// a re-import with the same ids drops everything even after the user
    /// rewrote the narration, while distinct ids keep identical-looking rows.
    #[test]
    fn csv_transaction_id_link_drives_existing_dedup() {
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            "[[importers]]\nname = \"monzo\"\naccount = \"Assets:Monzo\"\ncurrency = \"GBP\"\n\
             transaction_id_column = \"Transaction ID\"\n",
        )
        .unwrap();
        let config = config_path.to_str().unwrap();
        let flags = ["--config", config, "--importer", "monzo"];
        let csv = "Transaction ID,Date,Description,Amount\n\
                   tx_1,2024-01-15,Croissant,-2.50\n\
                   tx_2,2024-01-15,Croissant,-2.50\n";

        // Fresh import: both rows, each with its id link.
        let fresh = extract_against_existing(csv, "", &flags);
        assert_eq!(fresh.len(), 2, "{fresh:?}");
        assert!(fresh[0].ends_with("^csv-tx_1"), "{fresh:?}");
        assert!(fresh[1].ends_with("^csv-tx_2"), "{fresh:?}");

        // tx_1 is booked under a rewritten narration: tx_1 drops by id,
        // tx_2 (same text, different id) is new.
        let existing = "2024-01-15 * \"Morning pastry\" ^csv-tx_1\n  Assets:Monzo  -2.50 GBP\n  Expenses:Food\n";
        let out = extract_against_existing(csv, existing, &flags);
        assert_eq!(out.len(), 1, "{out:?}");
        assert!(out[0].ends_with("^csv-tx_2"), "{out:?}");
    }

    /// Two cash withdrawals with no description, same day and amount, one
    /// already booked: one is skipped, and the report says that only the
    /// date and amount tie it to the ledger entry, so a user can check it.
    #[test]
    fn existing_dedup_flags_drops_resting_on_the_amount_alone() {
        use rustledger_core::{Amount, Posting, Transaction};
        let t = || {
            Transaction::new("2024-01-15".parse().unwrap(), "")
                .with_synthesized_posting(Posting::new(
                    "Assets:Bank",
                    Amount::new(rust_decimal::Decimal::new(-6000, 2), "EUR"),
                ))
                .with_synthesized_posting(Posting::auto("Expenses:Cash"))
        };
        let new = vec![Directive::Transaction(t()), Directive::Transaction(t())];
        let mut report = Vec::new();
        let kept = filter_existing_duplicates(
            new,
            &[t()],
            "Assets:Bank",
            &mut Messages::new(&mut report, None),
        )
        .unwrap();
        assert_eq!(kept.len(), 1);
        let report = String::from_utf8(report).unwrap();
        assert!(
            report
                .contains("(0 by id link, 0 by date, amount and text, 1 by date and amount alone)"),
            "{report}"
        );
        assert!(
            report.contains("neither has a payee or narration to compare"),
            "{report}"
        );
        assert!(
            report.contains("-- check: nothing but the date and amount ties these together"),
            "{report}"
        );
    }

    /// A full re-import must not bury the terminal: at most
    /// `MAX_LISTED_SKIPS` rows of each kind are listed, the rest are counted,
    /// and flagged money-only skips keep their own allowance so ordinary ones
    /// cannot hide them.
    #[test]
    fn existing_dedup_report_is_bounded_and_keeps_flagged_rows_visible() {
        use rustledger_core::{Amount, Posting, Transaction};
        let t = |n: &str, cents: i64| {
            Transaction::new("2024-01-15".parse().unwrap(), n)
                .with_synthesized_posting(Posting::new(
                    "Assets:Bank",
                    Amount::new(rust_decimal::Decimal::new(cents, 2), "EUR"),
                ))
                .with_synthesized_posting(Posting::auto("Expenses:Food"))
        };
        let mut rows: Vec<Transaction> = (0..30).map(|i| t("Coffee", -100 - i)).collect();
        rows.extend((0..5).map(|i| t("", -900 - i)));
        let new: Vec<Directive> = rows.iter().cloned().map(Directive::Transaction).collect();
        let mut report = Vec::new();
        let kept = filter_existing_duplicates(
            new,
            &rows,
            "Assets:Bank",
            &mut Messages::new(&mut report, None),
        )
        .unwrap();
        assert!(kept.is_empty());
        let report = String::from_utf8(report).unwrap();
        assert!(
            report.starts_with("Filtered 35 duplicate transaction(s)"),
            "{report}"
        );
        let skipped = report
            .lines()
            .filter(|l| l.starts_with("  skipped"))
            .count();
        let flagged = report
            .lines()
            .filter(|l| l.ends_with("ties these together"))
            .count();
        assert_eq!((skipped, flagged), (MAX_LISTED_SKIPS + 5, 5), "{report}");
        assert!(
            report.contains("... and 10 more skipped transaction(s) not listed"),
            "{report}"
        );
    }

    /// An `--existing` ledger that partly fails to load still dedups what
    /// loaded, and says the rest was not compared instead of staying silent.
    #[test]
    fn a_partly_broken_existing_ledger_is_reported() {
        let dir = tempfile::tempdir().unwrap();
        let ledger = dir.path().join("ledger.beancount");
        std::fs::write(
            &ledger,
            "2024-01-15 * \"Coffee\"\n  Assets:Bank  -4.00 EUR\n  Expenses:X\n\n\
             2024-01-16 * \"Tea\n  Assets:Bank  -2.00 EUR\n  Expenses:X\n",
        )
        .unwrap();
        let existing = duplicate::load_existing(&mut ledgers::Ledgers::default(), &ledger).unwrap();
        assert!(
            existing
                .transactions
                .iter()
                .any(|t| t.narration.as_str() == "Coffee"),
            "the part that parsed still dedups"
        );
        let warning = existing.warning.expect("a broken ledger must be reported");
        assert!(warning.contains("has 1 error(s)"), "{warning}");
        assert!(warning.contains("may be imported again"), "{warning}");

        std::fs::write(
            &ledger,
            "2024-01-15 * \"Coffee\"\n  Assets:Bank  -4.00 EUR\n  Expenses:X\n",
        )
        .unwrap();
        assert!(
            duplicate::load_existing(&mut ledgers::Ledgers::default(), &ledger)
                .unwrap()
                .warning
                .is_none()
        );
    }

    #[test]
    fn existing_dedup_reports_each_dropped_transaction() {
        use rustledger_core::{Amount, Posting, Transaction};
        let t = |n: &str| {
            Transaction::new("2024-01-15".parse().unwrap(), n)
                .with_synthesized_posting(Posting::new(
                    "Assets:Bank",
                    Amount::new(rust_decimal::Decimal::new(-250, 2), "EUR"),
                ))
                .with_synthesized_posting(Posting::auto("Expenses:Food"))
        };
        let new = vec![
            Directive::Transaction(t("Croissant")),
            Directive::Transaction(t("Croissant")),
        ];
        let mut report = Vec::new();
        let kept = filter_existing_duplicates(
            new,
            &[t("Croissant")],
            "Assets:Bank",
            &mut Messages::new(&mut report, None),
        )
        .unwrap();
        assert_eq!(kept.len(), 1);
        let report = String::from_utf8(report).unwrap();
        assert!(
            report.starts_with("Filtered 1 duplicate transaction(s)"),
            "{report}"
        );
        assert!(
            report
                .contains("skipped 2024-01-15 \"Croissant\" -2.50 EUR (same date, amount and text"),
            "{report}"
        );
    }

    #[test]
    fn test_parse_column_value_unsupported_type() {
        // Boolean TOML values should return None
        assert_eq!(parse_column_value(&toml::Value::Boolean(true)), None);
        // Float TOML values should return None
        assert_eq!(parse_column_value(&toml::Value::Float(1.5)), None);
    }

    /// Run `--importer bank` from an entry with no `currency` (#2464), with
    /// `ledger` (if any) passed as `ledger_flag`. Returns the written output
    /// or the error text.
    fn run_entry_without_currency(
        ledger: Option<&str>,
        ledger_flag: &str,
    ) -> std::result::Result<String, String> {
        match ledger {
            Some(text) => run_entry_without_currency_with(&[(ledger_flag, text)]),
            None => run_entry_without_currency_with(&[]),
        }
    }

    /// As [`run_entry_without_currency`], with any number of `(flag, ledger)`.
    fn run_entry_without_currency_with(
        ledgers: &[(&str, &str)],
    ) -> std::result::Result<String, String> {
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            "[[importers]]\nname = \"bank\"\naccount = \"Assets:Bank:Euro\"\n\
             date_column = \"Date\"\nnarration_column = \"Description\"\namount_column = \"Amount\"\n",
        )
        .unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,-5.00\n",
        )
        .unwrap();
        let output_path = dir.path().join("output.beancount");
        let mut argv = vec![
            "extract".to_string(),
            csv_path.to_str().unwrap().to_string(),
            "--importer".to_string(),
            "bank".to_string(),
            "--config".to_string(),
            config_path.to_str().unwrap().to_string(),
            "-o".to_string(),
            output_path.to_str().unwrap().to_string(),
        ];
        for (i, (flag, text)) in ledgers.iter().enumerate() {
            let ledger_path = dir.path().join(format!("ledger{i}.beancount"));
            std::fs::write(&ledger_path, text).unwrap();
            argv.push((*flag).to_string());
            argv.push(ledger_path.to_str().unwrap().to_string());
        }
        let args = Args::parse_from(argv);
        run(&args, &csv_path).map_err(|e| format!("{e:#}"))?;
        // Absent when every row was a duplicate: extract leaves it unwritten.
        Ok(std::fs::read_to_string(&output_path).unwrap_or_default())
    }

    /// #2464: an entry without `currency` takes the account's sole `open`
    /// currency from the ledger, through either `--existing` or `--ledger`,
    /// instead of silently booking USD.
    #[test]
    fn entry_without_currency_uses_the_open_directive() {
        let ledger = "2024-01-01 open Assets:Bank:Euro EUR\n";
        for flag in ["--existing", "--ledger"] {
            let out = run_entry_without_currency(Some(ledger), flag).unwrap();
            assert!(out.contains("-5.00 EUR"), "{flag}: {out}");
            assert!(!out.contains("USD"), "{flag}: {out}");
        }
    }

    /// #2464: the `open` may live in an included file, and an account closed
    /// later still has its currency.
    #[test]
    fn entry_without_currency_follows_includes_and_ignores_close() {
        let dir = tempfile::tempdir().unwrap();
        let inc = dir.path().join("accounts.beancount");
        std::fs::write(
            &inc,
            "2024-01-01 open Assets:Bank:Euro EUR\n2024-06-01 close Assets:Bank:Euro\n",
        )
        .unwrap();
        let ledger = format!("include \"{}\"\n", inc.display());
        let out = run_entry_without_currency(Some(&ledger), "--existing").unwrap();
        assert!(out.contains("-5.00 EUR"), "{out}");
    }

    /// #2464: `--ledger` is the authority when it opens the account; an
    /// ambiguous `open` there is not overruled by `--existing`, which is only
    /// consulted when `--ledger` never opens the account.
    #[test]
    fn ledger_open_outranks_existing_open() {
        let err = run_entry_without_currency_with(&[
            ("--ledger", "2024-01-01 open Assets:Bank:Euro EUR,CHF\n"),
            ("--existing", "2024-01-01 open Assets:Bank:Euro EUR\n"),
        ])
        .unwrap_err();
        assert!(err.contains("more than one"), "{err}");
        let out = run_entry_without_currency_with(&[
            ("--ledger", "2024-01-01 open Assets:Other EUR\n"),
            ("--existing", "2024-01-01 open Assets:Bank:Euro CHF\n"),
        ])
        .unwrap();
        assert!(out.contains("-5.00 CHF"), "{out}");
    }

    /// #2464 with #2421: the currency taken from the `open` is the one the
    /// imported rows carry, so `--existing` dedup (scoped by commodity once
    /// #2421 lands) compares the right commodity: the EUR row already in the
    /// ledger is recognized, not re-imported as a USD row.
    #[test]
    fn the_resolved_currency_is_what_dedup_compares() {
        let ledger = "2024-01-01 open Assets:Bank:Euro EUR\n2024-01-01 open Expenses:X\n\
                      2024-01-15 * \"Coffee\"\n  Assets:Bank:Euro  -5.00 EUR\n  Expenses:X\n";
        let out = run_entry_without_currency(Some(ledger), "--existing").unwrap();
        assert!(
            !out.contains("Coffee"),
            "the EUR duplicate must be skipped: {out}"
        );
    }

    /// #2503: one ledger given as both `--ledger` and `--existing` is read by
    /// the profile lookup, the currency lookup and dedup, and loaded once;
    /// two different ledgers are loaded once each. The output is what three
    /// separate loads produced: the currency comes from the `open`, and the
    /// row already in the ledger is skipped while the new one is kept.
    #[test]
    fn each_ledger_is_loaded_once_per_run() {
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            "[[importers]]\nname = \"bank\"\naccount = \"Assets:Bank:Euro\"\n\
             date_column = \"Date\"\nnarration_column = \"Description\"\namount_column = \"Amount\"\n",
        )
        .unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,-5.00\n2024-01-16,Tea,-3.00\n",
        )
        .unwrap();
        let main = dir.path().join("main.beancount");
        std::fs::write(
            &main,
            "2024-01-01 open Assets:Bank:Euro EUR\n2024-01-01 open Expenses:X\n\
             2024-01-15 * \"Coffee\"\n  Assets:Bank:Euro  -5.00 EUR\n  Expenses:X\n",
        )
        .unwrap();
        let other = dir.path().join("other.beancount");
        std::fs::write(&other, "2024-01-01 open Assets:Other EUR\n").unwrap();

        let run_counting = |ledger: &Path, existing: &Path| {
            let args = Args::parse_from([
                "extract",
                csv_path.to_str().unwrap(),
                "--importer",
                "bank",
                "--config",
                config_path.to_str().unwrap(),
                "--ledger",
                ledger.to_str().unwrap(),
                "--existing",
                existing.to_str().unwrap(),
            ]);
            let mut loaded = ledgers::Ledgers::default();
            let mut out = Vec::new();
            run_with_ledgers(
                &args,
                &csv_path,
                &mut out,
                &mut Messages::new(&mut std::io::sink(), None),
                &mut loaded,
            )
            .unwrap();
            (loaded.loads, String::from_utf8(out).unwrap())
        };

        let (loads, out) = run_counting(&main, &main);
        assert_eq!(loads, 1, "one path, three readers: {out}");
        assert!(!out.contains("Coffee"), "the duplicate is skipped: {out}");
        assert!(
            out.contains("-3.00 EUR"),
            "the new row is kept in EUR: {out}"
        );

        // `--ledger` never opens the account, so the currency lookup reads
        // both; dedup reuses the `--existing` load.
        let (loads, out) = run_counting(&other, &main);
        assert_eq!(loads, 2, "two paths: {out}");
        assert!(!out.contains("Coffee"), "{out}");
        assert!(out.contains("-3.00 EUR"), "{out}");
    }

    /// #2464: when the `open` is in an include that failed to load, the error
    /// says the ledger did not load, not that the account was never opened.
    #[test]
    fn entry_without_currency_reports_a_ledger_that_failed_to_load() {
        let err = run_entry_without_currency(Some("include \"missing.beancount\"\n"), "--existing")
            .unwrap_err();
        assert!(
            err.contains("no `open Assets:Bank:Euro` directive loaded from"),
            "{err}"
        );
        assert!(err.contains("which has 1 load error(s)"), "{err}");
        assert!(err.contains("may be in the part that failed"), "{err}");
    }

    /// Run `resolve_entry_currency` for an account `Assets:Bank:Euro` whose
    /// config carries `currency`, with extra CLI flags; returns the result
    /// and what it reported.
    fn resolve_with(
        currency: Option<&str>,
        flags: &[&str],
        ledger: Option<&str>,
    ) -> (std::result::Result<Option<String>, String>, String) {
        let dir = tempfile::tempdir().unwrap();
        let mut argv = vec!["extract".to_string(), "x.csv".to_string()];
        argv.extend(flags.iter().map(ToString::to_string));
        if let Some(text) = ledger {
            let path = dir.path().join("l.beancount");
            std::fs::write(&path, text).unwrap();
            argv.push("--existing".to_string());
            argv.push(path.to_str().unwrap().to_string());
        }
        let args = Args::parse_from(argv);
        let mut builder = ImporterConfig::csv().account("Assets:Bank:Euro");
        if let Some(c) = currency {
            builder = builder.currency(c);
        }
        let mut report = Vec::new();
        let out = resolve_entry_currency(
            builder.build().unwrap(),
            Some("bank"),
            &args,
            &mut ledgers::Ledgers::default(),
            &mut Messages::new(&mut report, None),
        )
        .map(|c| c.currency)
        .map_err(|e| format!("{e:#}"));
        (out, String::from_utf8(report).unwrap())
    }

    /// A configured currency the parser cannot read fails where it is
    /// configured, naming the key, instead of "canonical formatter failed to
    /// re-parse" (or, for `""`, amounts with no commodity at all).
    #[test]
    fn an_invalid_configured_currency_is_named() {
        for bad in ["usd", "€", ""] {
            let (out, _) = resolve_with(Some(bad), &[], None);
            let err = out.unwrap_err();
            assert!(
                err.contains(&format!("`currency` in the 'bank' entry of importers.toml is {bad:?}, which is not a valid commodity")),
                "{err}"
            );
        }
        let (out, _) = resolve_with(Some("usd"), &["--currency", "usd"], None);
        assert!(out.unwrap_err().starts_with("--currency is \"usd\""));
    }

    /// The configured currency wins over a disagreeing `open`, with a warning
    /// naming both; an agreeing or unconstrained `open` says nothing.
    #[test]
    fn a_configured_currency_the_open_disallows_is_warned() {
        let ledger = Some("2024-01-01 open Assets:Bank:Euro CHF\n");
        let (out, report) = resolve_with(Some("EUR"), &[], ledger);
        assert_eq!(out.unwrap().as_deref(), Some("EUR"));
        assert!(
            report.contains("warning: `currency` in the 'bank' entry of importers.toml books EUR, but `open Assets:Bank:Euro` in"),
            "{report}"
        );
        assert!(report.contains("allows only CHF"), "{report}");

        let (_, report) = resolve_with(Some("GBP"), &["--currency", "GBP"], ledger);
        assert!(
            report.starts_with("warning: --currency books GBP"),
            "{report}"
        );

        for quiet in [
            "2024-01-01 open Assets:Bank:Euro EUR,CHF\n",
            "2024-01-01 open Assets:Bank:Euro\n",
        ] {
            let (_, report) = resolve_with(Some("EUR"), &[], Some(quiet));
            assert!(report.is_empty(), "{quiet}: {report}");
        }
    }

    /// A `--ledger` profile's currency outranks `--currency`; a flag that
    /// loses is reported, one that agrees is not.
    #[test]
    fn a_profile_overriding_currency_flag_is_reported() {
        let profile = ledger_profile::LedgerProfile {
            account: "Liabilities:Card".to_string(),
            importer: "ofx".to_string(),
            currency: Some("USD".to_string()),
        };
        let args = Args::parse_from(["extract", "x.qfx", "--currency", "EUR"]);
        assert_eq!(
            profile_overrides_currency_flag(&profile, &args).as_deref(),
            Some(
                "--currency EUR is not used: the --ledger profile for Liabilities:Card declares USD"
            )
        );
        let args = Args::parse_from(["extract", "x.qfx", "--currency", "USD"]);
        assert!(profile_overrides_currency_flag(&profile, &args).is_none());
    }

    /// #2464: an `open` with no currency constraint cannot answer either.
    #[test]
    fn entry_without_currency_and_an_unconstrained_open_is_an_error() {
        let err =
            run_entry_without_currency(Some("2024-01-01 open Assets:Bank:Euro\n"), "--existing")
                .unwrap_err();
        assert!(err.contains("declares no currency"), "{err}");
        assert!(
            err.contains("in the 'bank' entry of importers.toml, or pass --currency"),
            "{err}"
        );
    }

    /// #2464: with nothing to say which currency the statement is in, the
    /// import stops and names the importer, rather than guessing USD.
    #[test]
    fn entry_without_currency_and_no_single_open_currency_is_an_error() {
        let err = run_entry_without_currency(None, "--existing").unwrap_err();
        assert!(
            err.contains("importer 'bank' does not set `currency`"),
            "{err}"
        );
        assert!(err.contains("no --ledger or --existing"), "{err}");

        let err = run_entry_without_currency(
            Some("2024-01-01 open Assets:Bank:Euro EUR,CHF\n"),
            "--existing",
        )
        .unwrap_err();
        assert!(err.contains("declares EUR, CHF, more than one"), "{err}");

        let err = run_entry_without_currency(Some("2024-01-01 open Assets:Other\n"), "--existing")
            .unwrap_err();
        assert!(
            err.contains("has no `open Assets:Bank:Euro` directive"),
            "{err}"
        );
    }

    #[test]
    fn test_run_with_importer_config() {
        let dir = tempfile::tempdir().unwrap();

        // Write importers.toml
        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            r#"
[[importers]]
name = "mybank"
account = "Assets:Bank:MyBank"
currency = "USD"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"
"#,
        )
        .unwrap();

        // Write CSV
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,5.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--importer",
            "mybank",
            "--config",
            config_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();

        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("Assets:Bank:MyBank"));
        assert!(output.contains("Coffee"));
    }

    #[test]
    fn test_run_with_importer_not_found() {
        let dir = tempfile::tempdir().unwrap();

        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            "[[importers]]\nname = \"other\"\naccount = \"Assets:Bank\"\n",
        )
        .unwrap();

        let csv_path = dir.path().join("statement.csv");
        std::fs::write(&csv_path, "Date,Description,Amount\n").unwrap();

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--importer",
            "nonexistent",
            "--config",
            config_path.to_str().unwrap(),
        ]);

        let err = run(&args, &csv_path).unwrap_err();
        assert!(err.to_string().contains("not found"));
        assert!(err.to_string().contains("other"));
    }

    #[test]
    fn test_run_with_importer_no_config_file() {
        let dir = tempfile::tempdir().unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(&csv_path, "Date,Description,Amount\n").unwrap();

        // Point --config to a non-existent file
        let config_path = dir.path().join("nonexistent.toml");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--importer",
            "mybank",
            "--config",
            config_path.to_str().unwrap(),
        ]);

        let err = run(&args, &csv_path).unwrap_err();
        assert!(err.to_string().contains("Importers config not found"));
    }

    #[test]
    fn test_run_stdout_output() {
        // Test the stdout path (no -o flag) — just ensure it doesn't error
        let dir = tempfile::tempdir().unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,5.00\n",
        )
        .unwrap();

        let args = Args::parse_from(["extract", csv_path.to_str().unwrap()]);
        // Should succeed writing to stdout
        run(&args, &csv_path).unwrap();
    }

    #[test]
    fn test_run_with_optional_cli_args() {
        let dir = tempfile::tempdir().unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Payee,Description,Debit,Credit\n\
             2024-01-15,Store,Coffee,5.00,\n\
             2024-01-16,Employer,Salary,,1000.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--payee-column",
            "Payee",
            "--debit-column",
            "Debit",
            "--credit-column",
            "Credit",
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();

        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("2024-01-15"));
        assert!(output.contains("Coffee"));
    }

    #[test]
    fn test_load_existing_transactions_nonexistent_file() {
        let result = load_existing_transactions(Path::new("/nonexistent/ledger.beancount"));
        assert!(result.is_err());
    }

    #[test]
    fn test_load_existing_transactions_with_non_txn_directives() {
        let dir = tempfile::tempdir().unwrap();
        let ledger_path = dir.path().join("ledger.beancount");
        std::fs::write(
            &ledger_path,
            r#"2024-01-01 open Assets:Bank:Checking USD

2024-01-15 * "Coffee"
  Assets:Bank:Checking  -5.00 USD
  Expenses:Food          5.00 USD

2024-01-31 balance Assets:Bank:Checking 1000.00 USD
"#,
        )
        .unwrap();

        let txns = load_existing_transactions(&ledger_path).unwrap();
        // Only the transaction should be loaded, not open/balance
        assert_eq!(txns.len(), 1);
    }

    #[test]
    fn test_end_to_end_dedup_no_duplicates() {
        let dir = tempfile::tempdir().unwrap();

        let ledger_path = dir.path().join("ledger.beancount");
        std::fs::write(
            &ledger_path,
            r#"2024-01-10 * "Old transaction"
  Assets:Bank:Checking  10.00 USD
  Expenses:Unknown     -10.00 USD
"#,
        )
        .unwrap();

        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,5.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--existing",
            ledger_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();

        let output = std::fs::read_to_string(&output_path).unwrap();
        // No duplicates, so Coffee should remain
        assert!(output.contains("Coffee"));
    }

    #[test]
    fn test_run_with_importers_config_alias() {
        // Test that --importers-config alias still works
        let dir = tempfile::tempdir().unwrap();

        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            r#"
[[importers]]
name = "test"
account = "Assets:Bank"
currency = "USD"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"
"#,
        )
        .unwrap();

        let csv_path = dir.path().join("statement.csv");
        std::fs::write(&csv_path, "Date,Description,Amount\n2024-01-15,Test,5.00\n").unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--importer",
            "test",
            "--importers-config",
            config_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();

        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("Assets:Bank"));
    }

    #[test]
    fn test_run_with_ofx_file() {
        let dir = tempfile::tempdir().unwrap();
        let ofx_path = dir.path().join("statement.ofx");
        std::fs::write(
            &ofx_path,
            r"OFXHEADER:100
DATA:OFXSGML
VERSION:102
SECURITY:NONE
ENCODING:USASCII
CHARSET:1252
COMPRESSION:NONE
OLDFILEUID:NONE
NEWFILEUID:NONE

<OFX>
<SIGNONMSGSRSV1>
<SONRS>
<STATUS>
<CODE>0
<SEVERITY>INFO
</STATUS>
<DTSERVER>20240115120000
<LANGUAGE>ENG
</SONRS>
</SIGNONMSGSRSV1>
<BANKMSGSRSV1>
<STMTTRNRS>
<TRNUID>1001
<STATUS>
<CODE>0
<SEVERITY>INFO
</STATUS>
<STMTRS>
<CURDEF>USD
<BANKACCTFROM>
<BANKID>123456789
<ACCTID>987654321
<ACCTTYPE>CHECKING
</BANKACCTFROM>
<BANKTRANLIST>
<DTSTART>20240101
<DTEND>20240131
<STMTTRN>
<TRNTYPE>DEBIT
<DTPOSTED>20240115
<TRNAMT>-50.00
<FITID>2024011501
<NAME>GROCERY STORE
<MEMO>Weekly groceries
</STMTTRN>
</BANKTRANLIST>
<LEDGERBAL>
<BALAMT>5000.00
<DTASOF>20240131
</LEDGERBAL>
</STMTRS>
</STMTTRNRS>
</BANKMSGSRSV1>
</OFX>",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            ofx_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &ofx_path).unwrap();
        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("2024-01-15"));
        assert!(output.contains("GROCERY STORE"));
    }

    #[test]
    fn test_run_with_amount_format_arg() {
        let dir = tempfile::tempdir().unwrap();
        let csv_path = dir.path().join("statement.tsv");
        // Use tab delimiter to avoid conflict with comma decimal separator
        std::fs::write(
            &csv_path,
            "Date\tDescription\tAmount\n2024-01-15\tCoffee\t1.234,56\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--amount-format",
            "#,##0.00",
            "--amount-locale",
            "de_DE",
            "--delimiter",
            "\t",
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();
        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("Coffee"));
        // `,` and `.` in the pattern are the grouping and decimal places;
        // de_DE fills them with `.` and `,`. The `#.##0,00` this test used
        // to pass read the cell as 1.23456 under format_num_pattern 0.9.
        assert!(output.contains("1234.56 USD"), "got: {output}");
    }

    #[test]
    fn test_run_with_amount_locale_arg() {
        let dir = tempfile::tempdir().unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,5.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--amount-locale",
            "en_US",
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();
        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("5.00"));
    }

    #[test]
    fn test_run_with_invalid_locale() {
        let dir = tempfile::tempdir().unwrap();
        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,5.00\n",
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--amount-locale",
            "invalid_LOCALE_xyz",
        ]);

        let err = run(&args, &csv_path).unwrap_err();
        assert!(err.to_string().contains("not a valid locale"));
    }

    #[test]
    fn test_run_with_csv_that_generates_warnings() {
        let dir = tempfile::tempdir().unwrap();
        let csv_path = dir.path().join("statement.csv");
        // Include a row with an invalid date to trigger a warning
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n\
             2024-01-15,Coffee,5.00\n\
             not-a-date,Bad Row,10.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        // Should succeed — bad row generates warning but doesn't fail
        run(&args, &csv_path).unwrap();
        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("Coffee"));
    }

    #[test]
    fn test_run_auto_select_sole_importer() {
        let dir = tempfile::tempdir().unwrap();

        // Config with exactly one importer — should auto-select
        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            r#"
[[importers]]
name = "mybank"
account = "Assets:Bank:Auto"
currency = "USD"
date_column = "Date"
narration_column = "Description"
amount_column = "Amount"
"#,
        )
        .unwrap();

        let csv_path = dir.path().join("statement.csv");
        std::fs::write(
            &csv_path,
            "Date,Description,Amount\n2024-01-15,Coffee,-5.00\n",
        )
        .unwrap();

        let output_path = dir.path().join("output.beancount");

        // No --importer flag, but --config points to a single-importer file
        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--config",
            config_path.to_str().unwrap(),
            "-o",
            output_path.to_str().unwrap(),
        ]);

        run(&args, &csv_path).unwrap();

        let output = std::fs::read_to_string(&output_path).unwrap();
        assert!(output.contains("Assets:Bank:Auto"));
        assert!(output.contains("Coffee"));
    }

    #[test]
    fn test_run_auto_select_errors_on_multiple_importers() {
        let dir = tempfile::tempdir().unwrap();

        // Both importers have filename patterns that match "statement.csv"
        let config_path = dir.path().join("importers.toml");
        std::fs::write(
            &config_path,
            r#"
[[importers]]
name = "checking"
account = "Assets:Bank:Checking"
filename_pattern = "*.csv"

[[importers]]
name = "credit"
account = "Liabilities:CreditCard"
filename_pattern = "statement*"
"#,
        )
        .unwrap();

        let csv_path = dir.path().join("statement.csv");
        std::fs::write(&csv_path, "Date,Description,Amount\n").unwrap();

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--config",
            config_path.to_str().unwrap(),
        ]);

        let err = run(&args, &csv_path).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("Multiple importers"));
        assert!(msg.contains("checking"));
        assert!(msg.contains("credit"));
    }

    /// Petemounce's two Starling statements (#2295): one filename shape,
    /// told apart only by the currency in the amount and balance headers.
    const STARLING_EUR: &str = "Date,Counter Party,Reference,Type,Amount (EUR),Balance (EUR),Spending Category,Notes\n\
        06/01/2026,Lidl,REF2,CARD,-9.99,100.00,GROCERIES,\n";
    const STARLING_GBP: &str = "Date,Counter Party,Reference,Type,Amount (GBP),Balance (GBP),Spending Category,Notes\n\
        05/01/2026,Tesco,REF1,CARD,-12.34,200.00,GROCERIES,\n";

    fn starling_entry(name: &str, currency: &str, extra: &str) -> String {
        format!(
            "[[importers]]\nname = \"{name}\"\nfilename_pattern = \"StarlingStatement_*.csv\"\n\
             account = \"Assets:Starling\"\ncurrency = \"{currency}\"\ndate_column = \"Date\"\n\
             date_format = \"%d/%m/%Y\"\npayee_column = \"Counter Party\"\n\
             narration_column = \"Reference\"\n{extra}\n"
        )
    }

    /// Resolve the entry for a statement named like Starling's, holding
    /// `csv`, under `config`. Returns the entry's name or the error text.
    fn resolve_starling(config: &str, csv: &str) -> std::result::Result<Option<String>, String> {
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("importers.toml");
        std::fs::write(&config_path, config).unwrap();
        let file = dir
            .path()
            .join("StarlingStatement_2022-05-14_2023-05-13.csv");
        std::fs::write(&file, csv).unwrap();
        let args = Args::parse_from(["extract", file.to_str().unwrap()]);
        let importers = load_importers_config(&config_path).unwrap();
        resolve_config_entry(
            &args,
            &importers,
            &file,
            "StarlingStatement_2022-05-14_2023-05-13.csv",
        )
        .map(|e| e.map(|e| e.name.clone()))
        .map_err(|e| format!("{e:#}"))
    }

    fn starling_config() -> String {
        starling_entry("starling-gbp", "GBP", "amount_column = \"Amount (GBP)\"")
            + &starling_entry("starling-eur", "EUR", "amount_column = \"Amount (EUR)\"")
    }

    /// #2295: two entries match by filename; the header's `Amount (...)`
    /// column picks the one whose columns are all there, for either file.
    #[test]
    fn the_header_picks_between_entries_matching_one_filename() {
        let config = starling_config();
        assert_eq!(
            resolve_starling(&config, STARLING_GBP).unwrap().as_deref(),
            Some("starling-gbp")
        );
        assert_eq!(
            resolve_starling(&config, STARLING_EUR).unwrap().as_deref(),
            Some("starling-eur")
        );
    }

    /// #2295 end to end: the selected entry's currency is what the rows carry.
    #[test]
    fn a_header_selected_entry_imports_in_its_currency() {
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("importers.toml");
        std::fs::write(&config_path, starling_config()).unwrap();
        for (csv, want) in [(STARLING_EUR, "-9.99 EUR"), (STARLING_GBP, "-12.34 GBP")] {
            let file = dir
                .path()
                .join("StarlingStatement_2022-05-14_2023-05-13.csv");
            std::fs::write(&file, csv).unwrap();
            let args = Args::parse_from([
                "extract",
                file.to_str().unwrap(),
                "--config",
                config_path.to_str().unwrap(),
            ]);
            let mut out = Vec::new();
            run_with_writer(&args, &file, &mut out, None, &mut std::io::sink()).unwrap();
            let out = String::from_utf8(out).unwrap();
            assert!(out.contains(want), "{want}: {out}");
        }
    }

    /// #2295: when the header rules out every candidate, the refusal stays,
    /// and says per entry which configured columns the header lacks.
    #[test]
    fn no_entry_fitting_the_header_lists_missing_columns_per_entry() {
        let usd = STARLING_GBP.replace("(GBP)", "(USD)");
        let err = resolve_starling(&starling_config(), &usd).unwrap_err();
        assert!(
            err.contains("Multiple importers match file 'StarlingStatement_2022-05-14_2023-05-13.csv': starling-gbp, starling-eur"),
            "{err}"
        );
        assert!(
            err.contains("'starling-gbp': header has no amount_column \"Amount (GBP)\""),
            "{err}"
        );
        assert!(
            err.contains("'starling-eur': header has no amount_column \"Amount (EUR)\""),
            "{err}"
        );
    }

    /// #2295: entries that both fit the header are still ambiguous.
    #[test]
    fn several_entries_fitting_the_header_are_still_refused() {
        let config = starling_entry("a", "GBP", "amount_column = \"Amount (GBP)\"")
            + &starling_entry("b", "EUR", "amount_column = \"Amount (GBP)\"");
        let err = resolve_starling(&config, STARLING_GBP).unwrap_err();
        assert!(err.contains("Multiple importers match"), "{err}");
        assert!(err.contains("'a': has every column it names"), "{err}");
        assert!(err.contains("'b': has every column it names"), "{err}");
    }

    /// #2295: what the header cannot judge is never ruled out: an index-only
    /// entry, a headerless one, an OFX one and a `preprocess` one all stay
    /// candidates beside the entry the header fits, so the refusal stands
    /// and says why for each.
    #[test]
    fn entries_the_header_cannot_judge_are_kept() {
        let fits = starling_entry("fits", "GBP", "amount_column = \"Amount (GBP)\"");
        let cases = [
            (
                "[[importers]]\nname = \"other\"\nfilename_pattern = \"StarlingStatement_*.csv\"\n\
                 account = \"Assets:X\"\ncurrency = \"GBP\"\ndate_column = 0\namount_column = 4\n",
                "names no columns by name",
            ),
            (
                "[[importers]]\nname = \"other\"\nfilename_pattern = \"StarlingStatement_*.csv\"\n\
                 account = \"Assets:X\"\ncurrency = \"GBP\"\nskip_header = true\ndate_column = 0\n\
                 amount_column = \"Nope\"\n",
                "no header row",
            ),
            (
                "[[importers]]\nname = \"other\"\ntype = \"ofx\"\n\
                 filename_pattern = \"StarlingStatement_*.csv\"\naccount = \"Assets:X\"\n",
                "is not a CSV entry",
            ),
            (
                "[[importers]]\nname = \"other\"\nfilename_pattern = \"StarlingStatement_*.csv\"\n\
                 account = \"Assets:X\"\ncurrency = \"GBP\"\namount_column = \"Nope\"\n\
                 preprocess = [\"cat\", \"{input}\"]\n",
                "runs `preprocess`",
            ),
        ];
        for (other, reason) in cases {
            let err = resolve_starling(&format!("{fits}{other}"), STARLING_GBP).unwrap_err();
            assert!(err.contains("Multiple importers match"), "{reason}: {err}");
            assert!(err.contains("'other': "), "{reason}: {err}");
            assert!(err.contains(reason), "{reason}: {err}");
        }
    }

    /// #2295: a single filename match is used as before, even when its
    /// columns are not in the header (extraction then reports that).
    #[test]
    fn a_single_filename_match_is_not_checked_against_the_header() {
        let config = starling_entry("only", "EUR", "amount_column = \"Amount (EUR)\"")
            + "[[importers]]\nname = \"elsewhere\"\nfilename_pattern = \"*.ofx\"\naccount = \"Assets:Y\"\n";
        assert_eq!(
            resolve_starling(&config, STARLING_GBP).unwrap().as_deref(),
            Some("only")
        );
    }

    #[test]
    fn test_run_auto_select_errors_on_empty_config() {
        let dir = tempfile::tempdir().unwrap();

        let config_path = dir.path().join("importers.toml");
        std::fs::write(&config_path, "importers = []\n").unwrap();

        let csv_path = dir.path().join("statement.csv");
        std::fs::write(&csv_path, "Date,Description,Amount\n").unwrap();

        let args = Args::parse_from([
            "extract",
            csv_path.to_str().unwrap(),
            "--config",
            config_path.to_str().unwrap(),
        ]);

        let err = run(&args, &csv_path).unwrap_err();
        assert!(err.to_string().contains("No importers defined"));
    }

    // ===== build_registry / WASM discovery integration tests =====

    /// Wrapper around the shared
    /// [`rustledger_importer::test_fixtures::metadata_wat`] helper so
    /// tests below can write WAT bytes in one call. Single source of
    /// truth for the WAT shape lives in `rustledger-importer`; the
    /// CLI tests just consume it.
    #[cfg(feature = "python-plugin-wasm")]
    fn wasm_importer_with_name(name: &str) -> Vec<u8> {
        let wat = rustledger_importer::test_fixtures::metadata_wat(name);
        wat::parse_str(&wat).expect("WAT parses")
    }

    #[test]
    fn build_registry_defaults_to_builtins_only() {
        // No --wasm-importer, no --wasm-importer-dir, no toml.
        let args = Args::parse_from(["extract"]);
        let registry = build_registry(&args).expect("builds");
        // OFX + CSV.
        assert_eq!(registry.len(), 2);
        assert!(registry.find_by_name("CSV").is_some());
        assert!(registry.find_by_name("OFX").is_some());
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_loads_cli_wasm_importer_ahead_of_builtins() {
        let tmp = tempfile::tempdir().unwrap();
        let wasm_path = tmp.path().join("ad-hoc.wasm");
        std::fs::write(&wasm_path, wasm_importer_with_name("usr")).unwrap();

        let args = Args::parse_from(["extract", "--wasm-importer", wasm_path.to_str().unwrap()]);
        let registry = build_registry(&args).expect("builds");
        // 1 user-WASM + 2 built-ins.
        assert_eq!(registry.len(), 3);
        assert!(registry.find_by_name("usr").is_some());
        // Built-ins still present so CSV/OFX dispatch keeps working.
        assert!(registry.find_by_name("CSV").is_some());
        assert!(registry.find_by_name("OFX").is_some());
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_scans_directory_from_cli_flag() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::write(tmp.path().join("aaa.wasm"), wasm_importer_with_name("aaa")).unwrap();
        std::fs::write(tmp.path().join("bbb.wasm"), wasm_importer_with_name("bbb")).unwrap();

        let args = Args::parse_from([
            "extract",
            "--wasm-importer-dir",
            tmp.path().to_str().unwrap(),
        ]);
        let registry = build_registry(&args).expect("builds");
        // 2 scanned + 2 built-ins.
        assert_eq!(registry.len(), 4);
        assert!(registry.find_by_name("aaa").is_some());
        assert!(registry.find_by_name("bbb").is_some());
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_reads_wasm_importer_dir_from_importers_toml() {
        // Two temp dirs: one for the .wasm modules, one for the
        // importers.toml that points at the wasm dir.
        let wasm_dir = tempfile::tempdir().unwrap();
        std::fs::write(
            wasm_dir.path().join("xyz.wasm"),
            wasm_importer_with_name("xyz"),
        )
        .unwrap();

        let cfg_dir = tempfile::tempdir().unwrap();
        let cfg_path = cfg_dir.path().join("importers.toml");
        std::fs::write(
            &cfg_path,
            format!("wasm_importer_dir = \"{}\"\n", wasm_dir.path().display()),
        )
        .unwrap();

        let args = Args::parse_from(["extract", "--config", cfg_path.to_str().unwrap()]);
        let registry = build_registry(&args).expect("builds");
        assert!(
            registry.find_by_name("xyz").is_some(),
            "xyz should be loaded via importers.toml's wasm_importer_dir"
        );
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_cli_dir_flag_overrides_importers_toml_setting() {
        // toml setting points at a dir with 'tom.wasm'; CLI flag
        // points at a different dir with 'cli.wasm'. Only the CLI one
        // should load.
        let toml_only_dir = tempfile::tempdir().unwrap();
        std::fs::write(
            toml_only_dir.path().join("tom.wasm"),
            wasm_importer_with_name("tom"),
        )
        .unwrap();

        let cli_dir = tempfile::tempdir().unwrap();
        std::fs::write(
            cli_dir.path().join("cli.wasm"),
            wasm_importer_with_name("cli"),
        )
        .unwrap();

        let cfg_dir = tempfile::tempdir().unwrap();
        let cfg_path = cfg_dir.path().join("importers.toml");
        std::fs::write(
            &cfg_path,
            format!(
                "wasm_importer_dir = \"{}\"\n",
                toml_only_dir.path().display()
            ),
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--config",
            cfg_path.to_str().unwrap(),
            "--wasm-importer-dir",
            cli_dir.path().to_str().unwrap(),
        ]);
        let registry = build_registry(&args).expect("builds");
        assert!(
            registry.find_by_name("cli").is_some(),
            "CLI-flag dir should be scanned"
        );
        assert!(
            registry.find_by_name("tom").is_none(),
            "toml-setting dir should be skipped when CLI flag is set"
        );
    }

    #[test]
    fn build_registry_propagates_cli_wasm_importer_load_errors() {
        let tmp = tempfile::tempdir().unwrap();
        let bad_path = tmp.path().join("bogus.wasm");
        std::fs::write(&bad_path, b"not valid wasm").unwrap();

        let args = Args::parse_from(["extract", "--wasm-importer", bad_path.to_str().unwrap()]);
        // ImporterRegistry doesn't impl Debug, so destructure manually
        // instead of `.expect_err`.
        let Err(err) = build_registry(&args) else {
            panic!("bogus wasm should fail to load");
        };
        let msg = format!("{err:#}");
        assert!(
            msg.contains("bogus.wasm"),
            "error should name the failing path: {msg}"
        );
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_scans_multiple_cli_dirs_in_order() {
        // --wasm-importer-dir is repeatable; both dirs should be
        // scanned, with registration order = arg order.
        let dir_a = tempfile::tempdir().unwrap();
        std::fs::write(
            dir_a.path().join("aaa.wasm"),
            wasm_importer_with_name("aaa"),
        )
        .unwrap();
        let dir_b = tempfile::tempdir().unwrap();
        std::fs::write(
            dir_b.path().join("bbb.wasm"),
            wasm_importer_with_name("bbb"),
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--wasm-importer-dir",
            dir_a.path().to_str().unwrap(),
            "--wasm-importer-dir",
            dir_b.path().to_str().unwrap(),
        ]);
        let registry = build_registry(&args).expect("builds");
        assert!(registry.find_by_name("aaa").is_some(), "first dir loaded");
        assert!(registry.find_by_name("bbb").is_some(), "second dir loaded");
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_accepts_toml_dir_as_list() {
        // wasm_importer_dir = ["a", "b"] in importers.toml.
        let dir_a = tempfile::tempdir().unwrap();
        std::fs::write(
            dir_a.path().join("one.wasm"),
            wasm_importer_with_name("one"),
        )
        .unwrap();
        let dir_b = tempfile::tempdir().unwrap();
        std::fs::write(
            dir_b.path().join("two.wasm"),
            wasm_importer_with_name("two"),
        )
        .unwrap();

        let cfg_dir = tempfile::tempdir().unwrap();
        let cfg_path = cfg_dir.path().join("importers.toml");
        std::fs::write(
            &cfg_path,
            format!(
                "wasm_importer_dir = [\"{}\", \"{}\"]\n",
                dir_a.path().display(),
                dir_b.path().display()
            ),
        )
        .unwrap();

        let args = Args::parse_from(["extract", "--config", cfg_path.to_str().unwrap()]);
        let registry = build_registry(&args).expect("builds");
        assert!(registry.find_by_name("one").is_some());
        assert!(registry.find_by_name("two").is_some());
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_skip_and_collect_loads_good_modules_past_failures() {
        // Mix one valid and one invalid .wasm in a scanned dir. The
        // valid one should still register; the failure is logged to
        // stderr (not asserted here — we just check the registry
        // didn't abort).
        let tmp = tempfile::tempdir().unwrap();
        std::fs::write(tmp.path().join("good.wasm"), wasm_importer_with_name("aaa")).unwrap();
        std::fs::write(tmp.path().join("bad-zzz.wasm"), b"not valid wasm").unwrap();

        let args = Args::parse_from([
            "extract",
            "--wasm-importer-dir",
            tmp.path().to_str().unwrap(),
        ]);
        let registry = build_registry(&args).expect("scan continues past failure");
        assert!(
            registry.find_by_name("aaa").is_some(),
            "good module loaded despite sibling failure"
        );
    }

    // Loads WASM importers: needs the runtime.
    #[cfg(feature = "python-plugin-wasm")]
    #[test]
    fn build_registry_cli_wasm_importer_wins_over_dir_scanned_same_name() {
        // Duplicate metadata.name from a CLI flag vs a scanned dir.
        // CLI registration is first, so find_by_name returns it. The
        // dir-scanned same-named module is also registered (both
        // exist in the list) but unreachable via find_by_name.
        let cli_dir = tempfile::tempdir().unwrap();
        let cli_path = cli_dir.path().join("cli.wasm");
        std::fs::write(&cli_path, wasm_importer_with_name("dup")).unwrap();

        let scan_dir = tempfile::tempdir().unwrap();
        std::fs::write(
            scan_dir.path().join("scanned.wasm"),
            wasm_importer_with_name("dup"),
        )
        .unwrap();

        let args = Args::parse_from([
            "extract",
            "--wasm-importer",
            cli_path.to_str().unwrap(),
            "--wasm-importer-dir",
            scan_dir.path().to_str().unwrap(),
        ]);
        let registry = build_registry(&args).expect("builds");
        // Both registered.
        assert_eq!(registry.len(), 4, "1 CLI + 1 dir-scanned + 2 builtins");
        // CLI one wins find_by_name because it's first.
        assert!(registry.find_by_name("dup").is_some());
        // Two entries with the same name in list_importers.
        let dup_count = registry
            .list_importers()
            .iter()
            .filter(|(name, _)| *name == "dup")
            .count();
        assert_eq!(dup_count, 2, "both same-named modules are registered");
    }

    #[test]
    #[cfg(feature = "python-plugin-wasm")]
    fn expand_tilde_resolves_tilde_prefix() {
        use super::config::expand_tilde;
        if let Some(home) = dirs::home_dir() {
            assert_eq!(expand_tilde(Path::new("~")), home);
            assert_eq!(
                expand_tilde(Path::new("~/foo/bar")),
                home.join("foo").join("bar")
            );
        }
        // No leading tilde → identity.
        assert_eq!(expand_tilde(Path::new("/abs/path")), Path::new("/abs/path"));
        assert_eq!(expand_tilde(Path::new("rel/path")), Path::new("rel/path"));
        // ~user is not supported — left as-is.
        assert_eq!(
            expand_tilde(Path::new("~other/foo")),
            Path::new("~other/foo")
        );
    }

    // ===== Payee rewriting (#2550) =====

    /// Run `extract` on `statement` (written as `name`) with `importers.toml`
    /// = `config` passed by `--config`, plus `extra` args. Returns
    /// (stdout, stderr) or the error.
    fn extract_with_payees(
        config: &str,
        name: &str,
        statement: &str,
        extra: &[&str],
    ) -> Result<(String, String)> {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("importers.toml");
        std::fs::write(&config_path, config).unwrap();
        let file = dir.path().join(name);
        std::fs::write(&file, statement).unwrap();
        let mut argv = vec![
            "extract".to_string(),
            "--config".to_string(),
            config_path.to_str().unwrap().to_string(),
        ];
        argv.extend(extra.iter().map(|a| (*a).to_string()));
        argv.push(file.to_str().unwrap().to_string());
        let args = Args::parse_from(argv);
        let (mut out, mut err) = (Vec::new(), Vec::new());
        run_with_writer(&args, &file, &mut out, None, &mut err)?;
        Ok((
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        ))
    }

    const HOFER_ENTRY: &str = r#"
[[importers]]
name = "bank"
filename_pattern = "*.csv"
account = "Assets:Bank"
currency = "EUR"
date_column = "Date"
payee_column = "Payee"
narration_column = "Description"
amount_column = "Amount"

[importers.mappings]
"HOFER DANKT" = "Expenses:Groceries"
"#;

    /// The CSV importer's payee is rewritten; the narration keeps the
    /// bank's text, and the account mapping still matched the RAW payee
    /// (`"HOFER DANKT"` would not match `Hofer`).
    #[test]
    fn payees_rewrite_csv_output_and_mappings_still_match_raw_text() {
        let config = format!("[payees]\n\"Hofer Dankt\" = \"Hofer\"\n{HOFER_ENTRY}");
        let (out, _) = extract_with_payees(
            &config,
            "statement.csv",
            "Date,Payee,Description,Amount\n2024-01-15,HOFER DANKT,Card 0815 Wien,-12.50\n",
            &[],
        )
        .unwrap();
        assert!(
            out.contains("2024-01-15 * \"Hofer\" \"Card 0815 Wien\""),
            "payee rewritten, narration kept:\n{out}"
        );
        assert!(
            out.contains("Expenses:Groceries"),
            "the account mapping matches the raw payee:\n{out}"
        );
        assert!(
            !out.contains("HOFER DANKT"),
            "no copy of the original:\n{out}"
        );
    }

    /// With no payee column, the narration is matched, and the payee is set.
    #[test]
    fn payees_match_the_narration_when_there_is_no_payee() {
        let config = "[payees]\n\"/^hofer\\\\b/\" = \"Hofer\"\n\
            [[importers]]\nname = \"bank\"\naccount = \"Assets:Bank\"\ncurrency = \"EUR\"\n\
            date_column = \"Date\"\nnarration_column = \"Description\"\namount_column = \"Amount\"\n";
        let (out, _) = extract_with_payees(
            config,
            "statement.csv",
            "Date,Description,Amount\n2024-01-15,HOFER DANKT 0815,-12.50\n",
            &[],
        )
        .unwrap();
        assert!(
            out.contains("2024-01-15 * \"Hofer\" \"HOFER DANKT 0815\""),
            "{out}"
        );
    }

    /// OFX output goes through the same step: the shared table applies to a
    /// statement no `[[importers]]` entry describes.
    #[test]
    fn payees_rewrite_ofx_output() {
        let ofx = "OFXHEADER:100\n<OFX><BANKMSGSRSV1><STMTTRNRS><STMTRS><CURDEF>EUR\n\
             <BANKTRANLIST><STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20240115<TRNAMT>-12.50\
             <FITID>t1<NAME>HOFER DANKT 0815</STMTTRN></BANKTRANLIST>\n\
             </STMTRS></STMTTRNRS></BANKMSGSRSV1></OFX>";
        let (out, _) = extract_with_payees(
            "[payees]\n\"hofer dankt\" = \"Hofer\"\n",
            "bank.ofx",
            ofx,
            &["--account", "Assets:Bank", "--currency", "EUR"],
        )
        .unwrap();
        // The OFX `NAME` is both payee and narration; only the payee changes.
        assert!(
            out.contains("2024-01-15 * \"Hofer\" \"HOFER DANKT 0815\""),
            "{out}"
        );
    }

    /// An entry's `[importers.payees]` is tried before the shared table, and
    /// within a table the first pattern written wins, even when a later one
    /// is longer (mappings would pick the longer one).
    #[test]
    fn payees_per_entry_first_then_shared_first_match_in_file_order() {
        let config = format!(
            "[payees]\n\"hofer\" = \"Shared Hofer\"\n\"zebra\" = \"Zebra\"\n\
             {HOFER_ENTRY}\n[importers.payees]\n\"hofer\" = \"Entry Hofer\"\n\
             \"hofer dankt\" = \"Longer Pattern\"\n"
        );
        let (out, _) = extract_with_payees(
            &config,
            "statement.csv",
            "Date,Payee,Description,Amount\n\
             2024-01-15,HOFER DANKT,a,-1.00\n\
             2024-01-16,ZEBRA LTD,b,-2.00\n",
            &[],
        )
        .unwrap();
        assert!(out.contains("2024-01-15 * \"Entry Hofer\" \"a\""), "{out}");
        // The shared table still applies to what the entry's does not match.
        assert!(out.contains("2024-01-16 * \"Zebra\" \"b\""), "{out}");
    }

    /// The table keeps FILE order, not the sorted order `toml` hands keys
    /// over in: `"dankt"` is written first, and wins over `"/d.nkt/"`, which
    /// sorts first (`/` is before `d`).
    #[test]
    fn payees_keep_file_order_across_regex_and_substring() {
        let config = format!(
            "[payees]\n\"dankt\" = \"By Substring\"\n\"/d.nkt/\" = \"By Regex\"\n{HOFER_ENTRY}"
        );
        let (out, _) = extract_with_payees(
            &config,
            "statement.csv",
            "Date,Payee,Description,Amount\n2024-01-15,HOFER DANKT,a,-1.00\n",
            &[],
        )
        .unwrap();
        assert!(out.contains("\"By Substring\""), "{out}");
    }

    /// `--existing` compares the canonical payee: a ledger that already
    /// holds the row under `Amazon` absorbs the re-import. Without the
    /// rewrite, `amzn mktp de*4z81t lastschrift` shares no word with
    /// `amazon books`, and the row is imported twice; with it, `amazon` is
    /// half the words, the fuzzy threshold.
    #[test]
    fn payees_dedup_matches_a_ledger_using_the_canonical_name() {
        let dir = tempfile::tempdir().unwrap();
        let ledger = dir.path().join("ledger.beancount");
        std::fs::write(
            &ledger,
            "2024-01-01 open Assets:Bank EUR\n\
             2024-01-15 * \"Amazon\" \"Books\"\n  Assets:Bank  -12.50 EUR\n  Expenses:Books\n",
        )
        .unwrap();
        let config = format!("[payees]\n\"/^amzn mktp/\" = \"Amazon\"\n{HOFER_ENTRY}");
        let (out, err) = extract_with_payees(
            &config,
            "statement.csv",
            "Date,Payee,Description,Amount\n\
             2024-01-15,AMZN Mktp DE*4Z81T,Lastschrift,-12.50\n\
             2024-01-16,AMZN Mktp DE*9Q22X,Lastschrift,-3.00\n",
            &["--existing", ledger.to_str().unwrap()],
        )
        .unwrap();
        assert!(!out.contains("2024-01-15"), "already in the ledger:\n{out}");
        assert!(
            out.contains("2024-01-16 * \"Amazon\" \"Lastschrift\""),
            "{out}"
        );
        assert!(err.contains("Filtered 1 duplicate"), "{err}");
    }

    /// A bad pattern is a config error naming the table it is in, reported
    /// before anything is imported, and by `--list-importers` too.
    #[test]
    fn payees_invalid_regex_is_a_config_error_naming_the_entry() {
        use clap::Parser;
        let csv = "Date,Payee,Description,Amount\n2024-01-15,X,a,-1.00\n";
        let config = format!("{HOFER_ENTRY}\n[importers.payees]\n\"/(/\" = \"X\"\n");
        let err = format!(
            "{:#}",
            extract_with_payees(&config, "statement.csv", csv, &[]).unwrap_err()
        );
        assert!(
            err.contains("importer 'bank': [importers.payees]")
                && err.contains("\"/(/\" is not a valid regular expression"),
            "{err}"
        );

        let config = format!("[payees]\n\"/[/\" = \"X\"\n{HOFER_ENTRY}");
        let err = format!(
            "{:#}",
            extract_with_payees(&config, "statement.csv", csv, &[]).unwrap_err()
        );
        assert!(
            err.contains("the top-level [payees] table")
                && err.contains("\"/[/\" is not a valid regular expression"),
            "{err}"
        );

        // Config validation: listing the importers reads the file and says so.
        let (dir, path) = write_temp_config(&config);
        let args = Args::parse_from(["extract", "--config", path.to_str().unwrap()]);
        let err = list_importers_with_writer(&args, &mut Vec::new(), None, &mut std::io::sink())
            .unwrap_err();
        assert!(
            format!("{err:#}").contains("the top-level [payees] table"),
            "{err:#}"
        );
        drop(dir);
    }

    /// `--list-importers` accepts a file using both tables.
    #[test]
    fn payees_tables_are_accepted_by_list_importers() {
        use clap::Parser;
        let (_dir, path) = write_temp_config(&format!(
            "[payees]\n\"a\" = \"A\"\n{HOFER_ENTRY}\n[importers.payees]\n\"/b/\" = \"B\"\n"
        ));
        let args = Args::parse_from(["extract", "--config", path.to_str().unwrap()]);
        let mut out = Vec::new();
        list_importers_with_writer(&args, &mut out, None, &mut std::io::sink()).unwrap();
        assert!(
            String::from_utf8(out)
                .unwrap()
                .contains("bank (pattern: *.csv)")
        );
    }

    /// The shared table applies on a run that names no config and no entry
    /// (`--auto`), from an `importers.toml` found in the working directory.
    #[cfg(unix)]
    #[test]
    fn payees_apply_on_the_auto_path_from_a_discovered_config() {
        use clap::Parser;
        let dir = tempfile::tempdir().unwrap();
        let csv = dir.path().join("statement.csv");
        std::fs::write(
            &csv,
            "Date,Description,Amount\n2026-07-01,HOFER DANKT,-4.50\n",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("importers.toml"),
            "[payees]\n\"hofer\" = \"Hofer\"\n",
        )
        .unwrap();
        let args = Args::parse_from(["extract", "--auto", csv.to_str().unwrap()]);
        let mut out = Vec::new();
        with_cwd(dir.path(), || {
            run_with_writer(&args, &csv, &mut out, None, &mut std::io::sink())
        })
        .unwrap();
        let out = String::from_utf8(out).unwrap();
        assert!(out.contains("* \"Hofer\" \"HOFER DANKT\""), "{out}");
    }
}
