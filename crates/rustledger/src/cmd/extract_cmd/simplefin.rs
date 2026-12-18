//! `rledger extract` for a saved `SimpleFIN` response (#3397).
//!
//! The input is recognized by its structure ([`rustledger_importer::simplefin::detect`]):
//! the raw Bridge response, a `simplefin` CLI per-account file or
//! `accounts.json`, or a directory in the CLI layout. `-i simplefin`, an
//! `importers.toml` entry with `type = "simplefin"`, or a `--ledger` profile
//! with `importer: "simplefin"` forces it.
//!
//! The pipeline is the feed pipeline every feed source shares:
//!
//! 1. read the input ([`rustledger_importer::simplefin::read_path`]) and turn
//!    it into a feed snapshot record ([`rustledger_importer::simplefin::to_feed_snapshot`]);
//! 2. map its accounts to ledger accounts from `simplefin-…` metadata on the
//!    ledger's `open` directives ([`rustledger_ops::feed::FeedAccountMap`]);
//!    the ledger is `--ledger`, else `--existing`;
//! 3. convert the snapshot to provisional entries
//!    ([`rustledger_importer::feed_convert::feed_to_entries`]);
//! 4. apply payee rewrites, drop what `--existing` already holds (per ledger
//!    account), pair the legs of transfers between mapped accounts
//!    ([`rustledger_ops::feed::pair_feed_transfers`], decision 29), and
//!    suggest categories, as for any statement;
//! 5. check each fresh feed balance against the ledger with this import, as a
//!    warning only ([`rustledger_ops::feed::check_soft_balance`]): a feed
//!    never writes a `balance` assertion. A mismatch says whether it arises
//!    before the feed's window or inside it
//!    ([`rustledger_ops::feed::locate_balance_difference`]).

use super::{
    Args, ImporterEntry, Messages, find_importers_config, ledger_profile, ledgers::Ledgers,
    load_importers_config, resolve_payee_rules, suggest, warning_codes, write_directives,
};
use crate::cmd::report_cmd::Diagnostic;
use anyhow::{Context, Result, anyhow, bail};
use rustledger_core::{Directive, Transaction};
use rustledger_importer::feed_convert::{ContraSource, ConvertOptions, feed_to_entries};
use rustledger_importer::simplefin::{self, Detected};
use rustledger_importer::toml_entry::EntryFormat;
use rustledger_importer::{ImportCode, ImportDiagnostic};
use rustledger_loader::source_edit::FileEdit;
use rustledger_ops::feed::{
    FeedAccountMap, PendingReading, SIMPLEFIN_SOURCE, TransferLeg, check_soft_balance, feed_update,
    locate_balance_difference, pair_feed_transfers,
};
use rustledger_parser::header_edit::FlagChange;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::Path;

/// The name `-i` / `importer:` takes to force `SimpleFIN`.
pub(super) const IMPORTER_NAME: &str = "simplefin";

/// Why this run reads `SimpleFIN`.
pub(super) struct Selection {
    /// The `importers.toml` entry that configures it, if any.
    entry: Option<ImporterEntry>,
    /// What detection found; `None` when forced on an input it does not
    /// recognize (reading it then says why).
    detected: Option<Detected>,
}

/// Whether this run reads `file` as `SimpleFIN`, and with which entry.
///
/// `Ok(None)` hands the file to the other importers: an `--importer` that
/// names an entry of another type, or an input that is not `SimpleFIN`.
///
/// # Errors
///
/// When several `importers.toml` entries have `type = "simplefin"` and none
/// is named, so which one applies would be a guess.
pub(super) fn select(args: &Args, file: &Path, ledgers: &mut Ledgers) -> Result<Option<Selection>> {
    // Read tolerantly: a config this run would not otherwise read must not
    // fail it; the other importers' paths report a broken one.
    let entries: Vec<ImporterEntry> = find_importers_config(args.config.as_deref())
        .ok()
        .flatten()
        .and_then(|path| load_importers_config(&path).ok())
        .map(|f| f.importers)
        .unwrap_or_default();
    let is_simplefin = |e: &ImporterEntry| matches!(e.entry_format(), Ok(EntryFormat::Simplefin));
    let only_simplefin_entry = || -> Result<Option<ImporterEntry>> {
        let typed: Vec<&ImporterEntry> = entries.iter().filter(|e| is_simplefin(e)).collect();
        match typed.as_slice() {
            [] => Ok(None),
            [one] => Ok(Some((*one).clone())),
            many => bail!(
                "importers.toml has {} entries with type = \"simplefin\" ({}); \
                 name the one to use with --importer",
                many.len(),
                many.iter()
                    .map(|e| e.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    };
    let detected = simplefin::detect(file);

    if let Some(name) = &args.importer {
        if let Some(entry) = entries.iter().find(|e| e.name == *name) {
            return Ok(is_simplefin(entry).then(|| Selection {
                entry: Some(entry.clone()),
                detected,
            }));
        }
        if name.eq_ignore_ascii_case(IMPORTER_NAME) {
            return Ok(Some(Selection {
                entry: only_simplefin_entry()?,
                detected,
            }));
        }
        return Ok(None);
    }

    // A `--ledger` profile that names the built-in. Its errors are the other
    // path's to report.
    if let Some(ledger) = args.ledger.as_deref() {
        let filename = file
            .file_name()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or_default();
        let forced = ledger_profile::load_profiles(ledgers, ledger)
            .ok()
            .and_then(|profiles| ledger_profile::match_profile(&profiles, filename).ok())
            .flatten()
            .is_some_and(|p| p.importer.eq_ignore_ascii_case(IMPORTER_NAME));
        if forced {
            return Ok(Some(Selection {
                entry: only_simplefin_entry()?,
                detected,
            }));
        }
    }

    match detected {
        Some(_) => Ok(Some(Selection {
            entry: only_simplefin_entry()?,
            detected,
        })),
        None => Ok(None),
    }
}

/// Parse a `--timezone` / `timezone =` value: an IANA name, `UTC`, or a UTC
/// offset (`-05:00`, `+0530`, `UTC+12`, `-10`).
pub(super) fn parse_time_zone(text: &str) -> Result<jiff::tz::TimeZone> {
    let s = text.trim();
    if s.eq_ignore_ascii_case("utc") || s == "Z" {
        return Ok(jiff::tz::TimeZone::UTC);
    }
    let offset = s
        .strip_prefix("UTC")
        .or_else(|| s.strip_prefix("GMT"))
        .unwrap_or(s);
    if let Some(sign) = offset.chars().next().filter(|c| *c == '+' || *c == '-') {
        let digits = &offset[1..];
        let (hours, minutes) = match digits.split_once(':') {
            Some((h, m)) => (h, m),
            None if digits.len() == 4 => digits.split_at(2),
            None => (digits, "0"),
        };
        let hours: i32 = hours.parse().map_err(|_| bad_zone(text))?;
        let minutes: i32 = minutes.parse().map_err(|_| bad_zone(text))?;
        if hours > 25 || minutes > 59 {
            return Err(bad_zone(text));
        }
        let seconds = (hours * 3600 + minutes * 60) * if sign == '-' { -1 } else { 1 };
        let offset = jiff::tz::Offset::from_seconds(seconds).map_err(|_| bad_zone(text))?;
        return Ok(jiff::tz::TimeZone::fixed(offset));
    }
    jiff::tz::TimeZone::get(s).map_err(|e| anyhow!("{}: {e}", bad_zone(text)))
}

fn bad_zone(text: &str) -> anyhow::Error {
    anyhow!(
        "invalid time zone {text:?}: use an IANA name such as America/New_York, \
         UTC, or an offset such as -05:00"
    )
}

/// Run `extract` on a `SimpleFIN` input (see the module docs).
pub(super) fn run<W: Write>(
    args: &Args,
    file: &Path,
    selection: &Selection,
    out: &mut W,
    err_out: &mut Messages<'_>,
    ledgers: &mut Ledgers,
) -> Result<()> {
    if args.balance.is_some() {
        bail!(
            "--balance writes a `balance` assertion, and a SimpleFIN feed never produces \
             one: its balance is provisional, so extract checks it against the ledger \
             as a warning instead (#3397)"
        );
    }
    for (set, flag, instead) in [
        (
            args.account.is_some(),
            "--account",
            "`simplefin-id:` on each `open`",
        ),
        (
            args.currency.is_some(),
            "--currency",
            "the feed's currency, or `simplefin-currency:`",
        ),
        (
            args.invert_sign,
            "--invert-sign",
            "`simplefin-invert: TRUE` on the `open`",
        ),
    ] {
        if set {
            err_out.warn(
                warning_codes::SIMPLEFIN_FLAG_IGNORED,
                format!("{flag} does not apply to SimpleFIN and is ignored; it uses {instead}"),
            );
        }
    }

    let doc = simplefin::read_path(file).map_err(|e| {
        let e = anyhow!(e);
        match selection.detected {
            Some(_) => e,
            None => e.context(format!(
                "{} was read as SimpleFIN because it was forced, but it is not one",
                file.display()
            )),
        }
    })?;
    let _ = writeln!(
        err_out,
        "Detected SimpleFIN ({}): {} account(s), {} transaction(s)",
        doc.detected,
        doc.accounts.len(),
        doc.transaction_count()
    );
    for repair in &doc.repairs {
        err_out.warn(warning_codes::FEED_INPUT_REPAIRED, repair.as_str());
    }
    let snapshot = simplefin::to_feed_snapshot(&doc);

    // The ledger the accounts are mapped from, and the one the feed's
    // balances are checked against.
    let map_path = args
        .ledger
        .as_deref()
        .or(args.existing.as_deref())
        .ok_or_else(|| {
            anyhow!(
                "SimpleFIN accounts are mapped to ledger accounts by `simplefin-id:` on their \
             `open` directives; pass the ledger with --existing (or --ledger)"
            )
        })?;
    let (map, account_types, opened) = {
        let ledger = ledgers
            .get(map_path)
            .as_ref()
            .map_err(|e| anyhow!("failed to load ledger {}: {e}", map_path.display()))?;
        if let Some(first) = ledger
            .errors
            .iter()
            .find(|e| e.severity == rustledger_loader::ErrorSeverity::Error)
        {
            bail!(
                "ledger {} has errors, so its `open` directives cannot be read reliably \
                 to map SimpleFIN accounts; first: [{}] {}",
                map_path.display(),
                first.code,
                first.message
            );
        }
        let opened: BTreeSet<String> = ledger
            .directives
            .iter()
            .filter_map(|s| match &s.value {
                Directive::Open(o) => Some(o.account.as_str().to_string()),
                _ => None,
            })
            .collect();
        (
            FeedAccountMap::from_directives(
                SIMPLEFIN_SOURCE,
                ledger.directives.iter().map(|s| &s.value),
            ),
            ledger.options.to_account_types(),
            opened,
        )
    };
    if !map.problems.is_empty() {
        bail!(
            "the SimpleFIN account mapping in {} has problems:\n  {}",
            map_path.display(),
            map.problems.join("\n  ")
        );
    }

    let entry = selection.entry.as_ref();
    let zone_text = args
        .timezone
        .as_deref()
        .or_else(|| entry.and_then(|e| e.timezone.as_deref()));
    let time_zone = match zone_text {
        Some(text) => parse_time_zone(text)?,
        None => jiff::tz::TimeZone::system(),
    };
    let today = args
        .today
        .unwrap_or_else(|| time_zone.to_datetime(jiff::Timestamp::now()).date());

    // The entry's rules, through the canonical builders the CSV path uses.
    let csv = match entry {
        Some(e) => {
            let config = rustledger_importer::toml_entry::build_config_from_entry(e)?;
            let rustledger_importer::config::ImporterType::Csv(csv) = config.importer_type;
            csv
        }
        None => rustledger_importer::config::CsvConfig::default(),
    };
    let mut csv = csv;
    if args.use_merchant_dict {
        csv.use_merchant_dict = true;
    }
    let rules = rustledger_importer::csv_importer::CsvImporter::build_rules_engine(&csv);
    let mut options = ConvertOptions::new(time_zone, today);
    options.include_pending = args.include_pending;
    if let Some(account) = &csv.default_expense {
        options.default_expense.clone_from(account);
    }
    if let Some(account) = &csv.default_income {
        options.default_income.clone_from(account);
    }
    if let Some(account) = args
        .transfer_account
        .as_ref()
        .or_else(|| entry.and_then(|e| e.transfer_account.as_ref()))
    {
        options.transfer_account.clone_from(account);
    }
    options.account_types = account_types;
    let transfer_window = args
        .transfer_window
        .or_else(|| entry.and_then(|e| e.transfer_window_days))
        .unwrap_or(rustledger_ops::feed::DEFAULT_TRANSFER_WINDOW_DAYS);

    let conversion = feed_to_entries(&snapshot, &map, &options, Some(&rules));
    // The conversion's notes, through the path the statement importers'
    // diagnostics take (#3398): skipped transactions are one `note:` per
    // reason, and `ag-rledger` gets a coded record for each note, with the
    // account and date it concerns.
    let shown: Vec<(
        &rustledger_importer::feed_convert::FeedNote,
        ImportDiagnostic,
    )> = conversion
        .notes
        .iter()
        // The unmapped accounts are one line, the same every run; `-v` lists
        // each with what to add to import it (finding 12).
        .filter(|note| args.verbose || note.code != ImportCode::AccountUnmappedDetail)
        .map(|note| {
            let message = if note.code == ImportCode::AccountUnmapped && !args.verbose {
                format!("{}; -v lists what to add to import each", note.message)
            } else {
                note.message.clone()
            };
            let diagnostic = ImportDiagnostic::new(note.code, message);
            let diagnostic = match &note.source {
                Some(source) => diagnostic.at(source.clone()),
                None => diagnostic,
            };
            (note, diagnostic)
        })
        .collect();
    let outcomes = shown
        .iter()
        .map(|(note, diagnostic)| super::outcomes::Outcome {
            diagnostic,
            record: Diagnostic {
                code: Some(note.code.code().to_string()),
                date: note.date,
                account: note.account.clone(),
                ..Diagnostic::message(diagnostic.message.clone())
            },
            warning: note.is_warning(),
        })
        .collect();
    super::outcomes::report_outcomes(outcomes, super::outcomes::Input::Feed, err_out);
    if !conversion.errors.is_empty() {
        bail!(
            "cannot import this SimpleFIN snapshot:\n  {}",
            conversion.errors.join("\n  ")
        );
    }

    // Every posted transaction the feed reports, per account, before dedup:
    // what the feed's balance implies the ledger held before its window.
    let mut posted: BTreeMap<String, Vec<(rustledger_core::NaiveDate, rust_decimal::Decimal)>> =
        BTreeMap::new();
    for e in &conversion.entries {
        if let Directive::Transaction(t) = &e.directive
            && t.flag == '*'
            && let Some(number) = t
                .postings
                .first()
                .and_then(|p| p.units.as_ref())
                .and_then(rustledger_core::IncompleteAmount::number)
        {
            posted
                .entry(e.account.clone())
                .or_default()
                .push((t.date, number));
        }
    }

    let payee_rules = resolve_payee_rules(args, entry.map(|e| e.name.as_str()), err_out)?;
    let mut accounts: Vec<String> = Vec::with_capacity(conversion.entries.len());
    let mut directives: Vec<Directive> = Vec::with_capacity(conversion.entries.len());
    let mut contras: Vec<ContraSource> = Vec::with_capacity(conversion.entries.len());
    for e in conversion.entries {
        accounts.push(e.account);
        directives.push(e.directive);
        contras.push(e.contra);
    }
    payee_rules.apply(&mut directives);

    // The ledger the balances are checked against: the one dedup reads, else
    // the mapping ledger. Its balance view (pads expanded) is taken before
    // dedup takes the ledger.
    let balance_path = args.existing.as_deref().unwrap_or(map_path);
    let (balance_view, tolerance_multiplier) = {
        let ledger = ledgers
            .get(balance_path)
            .as_ref()
            .map_err(|e| anyhow!("failed to load ledger {}: {e}", balance_path.display()))?;
        (
            ledger.balance_view(),
            ledger.options.inferred_tolerance_multiplier,
        )
    };

    // In-place updates of `--existing` entries the import matched (decision
    // 18), planned while dedup reads the ledger.
    let mut updates: Vec<rustledger_loader::source_edit::FileEdit> = Vec::new();
    let directives = if let Some(existing_path) = args.existing.as_deref() {
        let ledger = ledgers.get(existing_path).as_ref().map_err(|e| {
            anyhow!(
                "Failed to load existing ledger {}: {e}",
                existing_path.display()
            )
        })?;
        let (existing, existing_at) =
            super::duplicate::existing_with_indices(ledger, existing_path);
        if let Some(warning) = &existing.warning {
            err_out.warn(warning_codes::EXISTING_LEDGER_INCOMPLETE, warning.as_str());
        }
        let locations = super::existing::existing_locations(ledger, &existing_at);
        // A feed transaction's handle is its feed id (`TRN-…`).
        let handles: Vec<String> = directives
            .iter()
            .enumerate()
            .map(|(i, d)| match d {
                Directive::Transaction(t) => super::existing::import_handle(t, None, i),
                _ => String::new(),
            })
            .collect();
        let account_refs: Vec<&str> = accounts.iter().map(String::as_str).collect();
        let found = super::existing::existing_matches(
            args,
            &directives,
            &account_refs,
            &handles,
            &existing.transactions,
            &locations,
            args.verbose,
            err_out,
        );
        let mut entry_edits: Vec<rustledger_loader::source_edit::EntryEdit> = Vec::new();
        for (i, m, sole) in &found.matches {
            let Directive::Transaction(new) = &directives[*i] else {
                continue;
            };
            let old = &existing.transactions[m.existing_index];
            if let Some(update) = feed_update(new, old, &m.reason, *sole) {
                entry_edits.push(rustledger_loader::source_edit::EntryEdit {
                    index: existing_at[m.existing_index],
                    date: update.date,
                    flag: update.settle_flag.then_some(FlagChange {
                        expect: '!',
                        to: '*',
                    }),
                    links: update.links,
                    remove_meta: update.remove_meta,
                    ..Default::default()
                });
            }
        }
        let dropped = found.dropped;
        let kept_contras: Vec<ContraSource> = contras
            .iter()
            .zip(&dropped)
            .filter_map(|(c, gone)| (!gone).then_some(*c))
            .collect();
        let mut kept: Vec<Directive> = directives
            .into_iter()
            .zip(dropped)
            .filter_map(|(d, gone)| (!gone).then_some(d))
            .collect();
        // Decision 29: the other leg of a transfer may already be in the
        // ledger; it gains the shared link in place, like any update.
        for (at, link) in pair_transfers(
            &map,
            &mut kept,
            &kept_contras,
            &existing.transactions,
            &locations,
            &options,
            transfer_window,
            err_out,
        ) {
            let index = existing_at[at];
            match entry_edits.iter_mut().find(|e| e.index == index) {
                Some(e) if !e.links.contains(&link) => e.links.push(link),
                Some(_) => {}
                None => entry_edits.push(rustledger_loader::source_edit::EntryEdit {
                    index,
                    date: None,
                    flag: None,
                    links: vec![link],
                    ..Default::default()
                }),
            }
        }
        updates = rustledger_loader::source_edit::plan_edits(
            &ledger.directives,
            &ledger.source_map,
            &entry_edits,
        )
        .context("cannot plan the in-place updates of the --existing ledger")?;
        if args.suggest_categories {
            suggest::apply_ml_suggestions_with_summary(
                &mut kept,
                &existing.transactions,
                &[
                    options.default_expense.clone(),
                    options.default_income.clone(),
                ],
                err_out,
            )?;
        }
        kept
    } else {
        let mut directives = directives;
        let _ = pair_transfers(
            &map,
            &mut directives,
            &contras,
            &[],
            &[],
            &options,
            transfer_window,
            err_out,
        );
        directives
    };

    // The transfer account must be one the ledger opens, or every entry
    // written to it fails `check`.
    let transfer = options.transfer_account.as_str();
    let on_transfer: Vec<rustledger_core::NaiveDate> = directives
        .iter()
        .filter_map(|d| match d {
            Directive::Transaction(t)
                if t.postings.iter().any(|p| p.account.as_str() == transfer) =>
            {
                Some(t.date)
            }
            _ => None,
        })
        .collect();
    if let Some(first) = on_transfer.iter().min()
        && !opened.contains(transfer)
    {
        bail!(
            "{} entr{} post to the transfer account {transfer} (a payment onto a liability, or \
             a leg of a transfer between two mapped accounts), but {} does not open it; add \
             `{first} open {transfer}` (or any earlier date) to the ledger, or name another \
             account with --transfer-account or `transfer_account` in importers.toml",
            on_transfer.len(),
            if on_transfer.len() == 1 { "y" } else { "ies" },
            map_path.display()
        );
    }

    // The soft balance checks, against the ledger with this import. When
    // nothing new is written, it is the ledger as it stands.
    let importing = directives
        .iter()
        .any(|d| matches!(d, Directive::Transaction(_)));
    for balance in &conversion.balances {
        let check = check_soft_balance(
            balance,
            balance_view.iter().chain(directives.iter()),
            tolerance_multiplier,
        );
        let entries = |n: usize| if n == 1 { "entry" } else { "entries" };
        if check.holds {
            // Whether the feed's balance counts pending transactions is the
            // institution's choice (finding 6): say which reading agreed.
            let reading = match check.reading {
                Some(PendingReading::WithoutPending { count }) => format!(
                    ", leaving out the ledger's {count} pending {}: the feed's balance \
                     excludes pending transactions",
                    entries(count)
                ),
                Some(PendingReading::WithFeedPending { count, total }) => format!(
                    ", counting the feed's {count} pending transaction(s) ({total} {}): the \
                     feed's balance includes pending transactions",
                    balance.currency
                ),
                Some(PendingReading::AsIs) | None => String::new(),
            };
            let _ = writeln!(
                err_out,
                "note: {} agrees with the feed's balance of {} {} on {}{reading}",
                balance.account, balance.amount, balance.currency, balance.date
            );
        } else {
            let holds = if importing {
                format!(
                    "{} holds {} {} at the end of {} with this import",
                    balance.account, check.ledger, balance.currency, balance.date
                )
            } else {
                format!(
                    "the ledger holds {} {} on {} at the end of {}",
                    check.ledger, balance.currency, balance.account, balance.date
                )
            };
            let located = posted.get(&balance.account).and_then(|p| {
                locate_balance_difference(
                    balance,
                    &check,
                    p,
                    balance_view.iter().chain(directives.iter()),
                )
            });
            // Pending transactions were counted both ways and neither
            // agrees: say so, so they are not suspected.
            let (ledger_pending, _) = check.ledger_pending;
            let pending = if ledger_pending > 0 || !balance.pending.is_empty() {
                format!(
                    " (checked with and without pending transactions: the ledger holds \
                     {ledger_pending} pending {}, the feed reports {})",
                    entries(ledger_pending),
                    balance.pending.len()
                )
            } else {
                String::new()
            };
            let message = format!(
                "{holds}, but the feed says {} {} (difference {}){pending}; a feed balance is \
                 only checked, never asserted{}",
                balance.amount,
                balance.currency,
                check.difference,
                located
                    .map(|l| where_the_difference_arises(&l, &balance.currency))
                    .unwrap_or_default()
            );
            err_out.emit_as(
                Diagnostic {
                    code: Some(warning_codes::FEED_BALANCE_MISMATCH.to_string()),
                    date: Some(balance.date),
                    account: Some(balance.account.clone()),
                    ..Diagnostic::message(message.clone())
                },
                format_args!("warning: {message}"),
            );
        }
    }

    // The in-place updates of the `--existing` ledger: shown as a diff, and
    // written only with `--update-existing`. Before the new entries are
    // written, so a failed update leaves both untouched.
    if let Some(existing_path) = args.existing.as_deref() {
        show_or_apply_updates(args, existing_path, &updates, err_out)?;
    }

    if accounts.is_empty() {
        let _ = writeln!(err_out, "No transactions to import from {}", file.display());
        return Ok(());
    }
    write_directives(args, &directives, file, out, err_out)
        .with_context(|| format!("writing the entries from {}", file.display()))
}

/// Where a balance mismatch arises (finding 11), as a clause to append to
/// the warning: before the feed's window, inside it, or partly each.
fn where_the_difference_arises(
    l: &rustledger_ops::feed::DifferenceLocation,
    currency: &str,
) -> String {
    let start = l.window_start;
    let eve = start
        .yesterday()
        .map_or_else(|_| format!("before {start}"), |d| d.to_string());
    let before_text = format!(
        "entries before {start} are missing; only a statement can settle this: the ledger \
         holds {} {currency} on {eve}, the feed implies {} {currency}",
        l.ledger_opening, l.implied_opening
    );
    match (l.before_agrees, l.inside_agrees) {
        (false, true) => format!(
            ". The {} {currency} difference is before the feed window ({before_text})",
            l.before
        ),
        (true, _) => format!(
            ". The difference arises inside the feed window, from {start} (an import or \
             matching problem): on {eve} the ledger agrees with the {} {currency} the feed \
             implies",
            l.implied_opening
        ),
        (false, false) => format!(
            ". {} {currency} of it is before the feed window ({before_text}), and {} \
             {currency} arises inside it (an import or matching problem)",
            l.before, l.inside
        ),
    }
}

/// Pair the legs of transfers between mapped accounts in `directives` (and
/// with `existing`), decision 29: each new leg's contra becomes the transfer
/// account and both legs get the shared `^transfer-…` link. A leg a rule
/// categorized is left alone. Returns the existing legs to link in place
/// (index into `existing`, link), for the caller's header edits.
#[allow(
    clippy::too_many_arguments,
    reason = "both callers pass the same pieces of the run"
)]
fn pair_transfers(
    map: &FeedAccountMap,
    directives: &mut [Directive],
    contras: &[ContraSource],
    existing: &[Transaction],
    locations: &[String],
    options: &ConvertOptions,
    window_days: u32,
    err_out: &mut Messages<'_>,
) -> Vec<(usize, String)> {
    let transfer_account = options.transfer_account.as_str();
    let candidates: Vec<usize> = (0..directives.len())
        .filter(|&i| {
            contras.get(i).is_some_and(|c| *c != ContraSource::Rule)
                && matches!(directives[i], Directive::Transaction(_))
        })
        .collect();
    let new: Vec<&Transaction> = candidates
        .iter()
        .filter_map(|&i| match &directives[i] {
            Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .collect();
    let existing_refs: Vec<&Transaction> = existing.iter().collect();
    // An existing leg qualifies only while its contra is uncategorized
    // (finding 4): a contra the user chose says it is not a transfer leg.
    let uncategorized = [
        transfer_account,
        options.default_expense.as_str(),
        options.default_income.as_str(),
    ];
    let pairs = pair_feed_transfers(map, &new, &existing_refs, &uncategorized, window_days);

    let mut new_links: Vec<(usize, String)> = Vec::new();
    let mut existing_links: Vec<(usize, String)> = Vec::new();
    for p in &pairs {
        let txn = |leg: TransferLeg| match leg {
            TransferLeg::New(k) => new[k],
            TransferLeg::Existing(e) => &existing[e],
        };
        let describe = |leg: TransferLeg| {
            let t = txn(leg);
            let account = t.postings.first().map_or("", |p| p.account.as_str());
            match leg {
                TransferLeg::New(_) => format!("{account} on {}", t.date),
                TransferLeg::Existing(e) => format!(
                    "{account} on {} (existing entry{})",
                    t.date,
                    locations
                        .get(e)
                        .filter(|l| !l.is_empty())
                        .map(|l| format!(" at {l}"))
                        .unwrap_or_default()
                ),
            }
        };
        let amount = txn(p.to)
            .postings
            .first()
            .and_then(|q| q.units.as_ref())
            .map(|u| {
                format!(
                    "{} {}",
                    u.number().unwrap_or_default(),
                    u.currency().unwrap_or_default()
                )
            })
            .unwrap_or_default();
        let _ = writeln!(
            err_out,
            "note: transfer of {amount} from {} to {}: both post to {transfer_account}, \
             linked ^{}",
            describe(p.from),
            describe(p.to),
            p.link
        );
        for leg in [p.from, p.to] {
            match leg {
                TransferLeg::New(k) => new_links.push((candidates[k], p.link.clone())),
                TransferLeg::Existing(e) => {
                    existing_links.push((e, p.link.clone()));
                    // The existing leg keeps its postings; if its contra is not
                    // the transfer account, the account cannot net to zero.
                    let t = &existing[e];
                    if let Some(other) = t
                        .postings
                        .iter()
                        .skip(1)
                        .map(|q| q.account.as_str())
                        .find(|a| *a != transfer_account)
                    {
                        let message = format!(
                            "the existing leg {} posts its contra to {other}, not \
                             {transfer_account}; change it to {transfer_account} so the \
                             transfer nets to zero (extract adds only the link)",
                            describe(leg)
                        );
                        err_out.emit_as(
                            Diagnostic {
                                code: Some(warning_codes::TRANSFER_EXISTING_CONTRA.to_string()),
                                date: Some(t.date),
                                account: t.postings.first().map(|q| q.account.as_str().to_string()),
                                ..Diagnostic::message(message.clone())
                            },
                            format_args!("warning: {message}"),
                        );
                    }
                }
            }
        }
    }
    drop(new);
    for (i, link) in new_links {
        if let Directive::Transaction(t) = &mut directives[i] {
            t.links_mut()
                .insert(rustledger_core::Link::from(link.as_str()));
            if let Some(contra) = t.postings.get_mut(1) {
                *contra = rustledger_core::Spanned::synthesized(rustledger_core::Posting::auto(
                    transfer_account,
                ));
            }
        }
    }
    existing_links
}

/// Show the in-place updates of the `--existing` ledger as a unified diff,
/// and with `--update-existing` write them (decision 18).
///
/// Before anything is written, each edited file is parsed before and after
/// ([`only_headers_changed`]): an edited transaction may only have changed
/// its date, its guarded flag, added links and lost its pending marker;
/// every other transaction must be unchanged. The write is settle's
/// all-or-nothing swap (`swap::replace_files`): every original backed up,
/// every new file staged and re-checked against the bytes it was planned
/// from, then renamed into place. Then the ledger is loaded from disk again;
/// a load error it did not have, like a failing rename, restores every
/// original.
fn show_or_apply_updates(
    args: &Args,
    existing_path: &Path,
    updates: &[FileEdit],
    err_out: &mut Messages<'_>,
) -> Result<()> {
    if updates.is_empty() {
        return Ok(());
    }
    // The directory of the ledger as the loader resolved it (absolute), so
    // the diff names files relative to it and the backup lands beside it.
    let base = existing_path
        .canonicalize()
        .ok()
        .and_then(|p| p.parent().map(Path::to_path_buf))
        .or_else(|| updates[0].path.parent().map(Path::to_path_buf))
        .unwrap_or_default();
    let entries: usize = updates.iter().map(|e| e.edit.outcomes.len()).sum();
    let _ = writeln!(
        err_out,
        "In-place updates of {entries} existing entr{} (the facts the bank owns: date, `!` -> `*`, the new feed or transfer link, the pending marker):",
        if entries == 1 { "y" } else { "ies" }
    );
    for e in updates {
        let name = e.path.strip_prefix(&base).unwrap_or(&e.path);
        crate::cmd::settle::write_diff(err_out, &name.display().to_string(), e)?;
        only_headers_changed(e)?;
    }
    if !args.update_existing {
        let _ = writeln!(
            err_out,
            "Dry run: {} is unchanged. Run with --update-existing to apply these updates.",
            existing_path.display()
        );
        return Ok(());
    }
    let before = load_errors(existing_path)?;
    let files = updates
        .iter()
        .map(|e| {
            (
                e.path.clone(),
                e.original.clone().into_bytes(),
                e.edit.text.clone(),
            )
        })
        .collect();
    let applied = crate::cmd::swap::replace_files(
        files,
        base,
        "extract",
        "the check of the updated ledger failed",
        |phase| match phase {
            crate::cmd::swap::Phase::BackedUp => Ok(()),
            crate::cmd::swap::Phase::Swapped => {
                let after = load_errors(existing_path)?;
                let new: Vec<&String> = after.difference(&before).collect();
                if new.is_empty() {
                    Ok(())
                } else {
                    bail!(
                        "the updated ledger has errors it did not have; this should be \
                         impossible, please report it:\n  {}",
                        new.iter()
                            .map(|s| s.as_str())
                            .collect::<Vec<_>>()
                            .join("\n  ")
                    )
                }
            }
        },
    )
    .context("extract did not update the --existing ledger")?;
    let _ = writeln!(
        err_out,
        "Updated {entries} existing entr{} in place.",
        if entries == 1 { "y" } else { "ies" },
    );
    // As `rledger settle` says it (decision 60): where the originals are,
    // or, when git holds them and no backup was written, how to undo.
    if let Some(dir) = &applied.backup_dir {
        let _ = writeln!(
            err_out,
            "The original files are backed up in {}.",
            dir.display()
        );
    }
    if let Some(undo) = &applied.git_undo {
        let _ = writeln!(err_out, "No backup written: {undo}");
    }
    Ok(())
}

/// The errors of the ledger at `path`, loaded from disk as dedup loads it.
fn load_errors(path: &Path) -> Result<std::collections::BTreeSet<String>> {
    let ledger = rustledger_loader::load(path, &super::ledgers::load_options())
        .map_err(|e| anyhow!("cannot load {}: {e}", path.display()))?;
    Ok(ledger
        .errors
        .iter()
        .filter(|e| e.severity == rustledger_loader::ErrorSeverity::Error)
        .map(|e| format!("[{}] {}", e.code, e.message))
        .collect())
}

/// Refuse an edit that changed anything but, on each edited transaction,
/// its date, its flag, added links and the removal of an importer-owned
/// `<key>: TRUE` marker line (decision 24). A transaction the edit did not
/// target must come back exactly as it was. The header edit cannot do
/// otherwise, by construction; this makes the promise checkable where the
/// file is written.
fn only_headers_changed(e: &FileEdit) -> Result<()> {
    let txns = |text: &str| -> Vec<(usize, rustledger_core::Transaction)> {
        rustledger_parser::parse(text)
            .directives
            .into_iter()
            .filter_map(|d| match d.value {
                Directive::Transaction(t) => Some((d.span.start(), t)),
                _ => None,
            })
            .collect()
    };
    let (before, after) = (txns(&e.original), txns(&e.edit.text));
    let kept = before.len() == after.len()
        && before.iter().zip(&after).all(|((at, b), (_, a))| {
            let postings = |t: &rustledger_core::Transaction| -> Vec<rustledger_core::Posting> {
                t.postings.iter().map(|p| (**p).clone()).collect()
            };
            let Some(outcome) = e.edit.outcomes.iter().find(|o| o.at == *at) else {
                // Not edited: the same in every part (spans aside).
                return b.date == a.date
                    && b.flag == a.flag
                    && b.payee == a.payee
                    && b.narration == a.narration
                    && b.tags() == a.tags()
                    && b.links() == a.links()
                    && b.meta == a.meta
                    && postings(b) == postings(a);
            };
            let mut meta = b.meta.clone();
            for key in &outcome.meta_removed {
                if !matches!(
                    meta.remove(key.as_str()),
                    Some(rustledger_core::MetaValue::Bool(true))
                ) {
                    return false;
                }
            }
            postings(b) == postings(a)
                && b.payee == a.payee
                && b.narration == a.narration
                && b.tags() == a.tags()
                && meta == a.meta
                && b.links().iter().all(|l| a.links().contains(l))
        });
    if kept {
        Ok(())
    } else {
        bail!(
            "{}: the in-place update would change more than a header's date, flag and links \
             and the pending marker; this should be impossible, please report it",
            e.path.display()
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn test_parse_time_zone_offsets_and_names() {
        let at = jiff::Timestamp::from_second(1_796_167_800).unwrap(); // 2026-12-01T23:30:00Z
        let date = |tz: &str| {
            parse_time_zone(tz)
                .unwrap()
                .to_datetime(at)
                .date()
                .to_string()
        };
        assert_eq!(date("UTC"), "2026-12-01");
        assert_eq!(date("+01:00"), "2026-12-02");
        assert_eq!(date("UTC+12"), "2026-12-02");
        assert_eq!(date("-10"), "2026-12-01");
        assert_eq!(date("+0530"), "2026-12-02");
        assert!(parse_time_zone("Mars/Olympus").is_err());
        assert!(parse_time_zone("+99").is_err());
    }

    /// A two-file ledger: a feed entry in the main file and one in an
    /// included file, each still pending.
    fn two_file_ledger(dir: &Path) -> PathBuf {
        std::fs::write(
            dir.join("sub.beancount"),
            "2026-12-07 ! \"In the include\" ^simplefin-card/TRN-a ; keep\r\n  \
             rledger-transacted: 2026-12-07\r\n  Liabilities:Card  -5.00 USD\r\n  Expenses:Unknown\r\n",
        )
        .unwrap();
        let main = dir.join("main.beancount");
        std::fs::write(
            &main,
            "include \"sub.beancount\"\n\
             2020-01-01 open Liabilities:Card USD\n2020-01-01 open Expenses:Unknown\n\n\
             2026-12-07 ! \"In main\" ^simplefin-card/TRN-b\n  rledger-transacted: 2026-12-07\n  \
             Liabilities:Card  -7.00 USD\n  Expenses:Unknown\n",
        )
        .unwrap();
        main
    }

    /// The posting-date, flag and link update of every transaction.
    fn plan_all(main: &Path) -> Vec<FileEdit> {
        let ledger = rustledger_loader::load(main, &super::super::ledgers::load_options()).unwrap();
        let edits: Vec<rustledger_loader::source_edit::EntryEdit> = ledger
            .directives
            .iter()
            .enumerate()
            .filter(|(_, d)| matches!(d.value, Directive::Transaction(_)))
            .map(|(index, _)| rustledger_loader::source_edit::EntryEdit {
                index,
                date: Some("2026-12-09".parse().unwrap()),
                flag: Some(FlagChange {
                    expect: '!',
                    to: '*',
                }),
                links: vec![format!("simplefin-card/TRN-posted-{index}")],
                remove_meta: vec!["rledger-pending".to_string()],
                ..Default::default()
            })
            .collect();
        rustledger_loader::source_edit::plan_edits(&ledger.directives, &ledger.source_map, &edits)
            .unwrap()
    }

    fn args(main: &Path, write: bool) -> Args {
        use clap::Parser as _;
        let main = main.display().to_string();
        let mut argv = vec!["extract", "feed.json", "--existing", main.as_str()];
        if write {
            argv.push("--update-existing");
        }
        Args::parse_from(argv)
    }

    fn contents(dir: &Path) -> Vec<Vec<u8>> {
        ["main.beancount", "sub.beancount"]
            .iter()
            .map(|n| std::fs::read(dir.join(n)).unwrap())
            .collect()
    }

    #[test]
    fn test_show_or_apply_updates_dry_run_writes_nothing() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let before = contents(dir.path());
        let updates = plan_all(&main);
        assert_eq!(updates.len(), 2);
        let mut err = Vec::new();
        show_or_apply_updates(
            &args(&main, false),
            &main,
            &updates,
            &mut Messages::new(&mut err, None),
        )
        .unwrap();
        let err = String::from_utf8(err).unwrap();
        assert!(err.contains("Dry run: "), "{err}");
        assert!(err.contains("+2026-12-09 * \"In main\""), "{err}");
        assert_eq!(contents(dir.path()), before);
        assert!(!dir.path().join(".rledger-backup").exists());
    }

    #[test]
    fn test_show_or_apply_updates_writes_every_file() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let updates = plan_all(&main);
        let mut err = Vec::new();
        show_or_apply_updates(
            &args(&main, true),
            &main,
            &updates,
            &mut Messages::new(&mut err, None),
        )
        .unwrap();
        let sub = std::fs::read_to_string(dir.path().join("sub.beancount")).unwrap();
        assert!(
            sub.starts_with(
                "2026-12-09 * \"In the include\" ^simplefin-card/TRN-a ^simplefin-card/TRN-posted-"
            ),
            "{sub}"
        );
        assert!(
            sub.contains(" ; keep\r\n  rledger-transacted: 2026-12-07\r\n"),
            "{sub}"
        );
        // Planned again on the written files, there is nothing left to do.
        assert!(plan_all(&main).is_empty());
        // Not in git: the originals are backed up, and the run says where.
        let err = String::from_utf8(err).unwrap();
        assert!(
            err.contains("The original files are backed up in "),
            "{err}"
        );
        assert!(!err.contains("No backup written"), "{err}");
    }

    fn git(dir: &Path, args: &[&str]) -> Option<String> {
        let out = std::process::Command::new("git")
            .args(args)
            .current_dir(dir)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .output()
            .ok()?;
        out.status
            .success()
            .then(|| String::from_utf8_lossy(&out.stdout).into_owned())
    }

    #[test]
    fn test_show_or_apply_updates_clean_git_repo_prints_the_undo() {
        // Decision 60, as `rledger settle` does it: git holds the originals,
        // so no backup is written and the undo command is printed.
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let committed = git(dir.path(), &["init", "-q"]).is_some()
            && git(dir.path(), &["add", "-A"]).is_some()
            && git(
                dir.path(),
                &[
                    "-c",
                    "user.name=t",
                    "-c",
                    "user.email=t@example.com",
                    "commit",
                    "-q",
                    "-m",
                    "ledger",
                ],
            )
            .is_some();
        assert!(committed, "git must run for this test");
        let head = git(dir.path(), &["rev-parse", "--short", "HEAD"]).unwrap();
        let updates = plan_all(&main);
        let mut err = Vec::new();
        show_or_apply_updates(
            &args(&main, true),
            &main,
            &updates,
            &mut Messages::new(&mut err, None),
        )
        .unwrap();
        let err = String::from_utf8(err).unwrap();
        let root = std::fs::canonicalize(dir.path()).unwrap();
        assert!(
            err.contains(&format!(
                "No backup written: originals are in git (HEAD {}); undo with: git -C {} \
                 checkout -- main.beancount sub.beancount",
                head.trim(),
                root.display()
            )),
            "{err}"
        );
        assert!(!dir.path().join(crate::cmd::swap::BACKUP_ROOT).exists());
    }

    #[test]
    fn test_show_or_apply_updates_rename_failing_part_way_restores_every_file() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let before = contents(dir.path());
        let updates = plan_all(&main);
        let mut renames = 0;
        let _hook = crate::cmd::swap::inject(move |point| {
            if let crate::cmd::swap::Fault::Rename(target) = point {
                renames += 1;
                if renames == 2 {
                    anyhow::bail!("injected rename failure on {}", target.display());
                }
            }
            Ok(())
        });
        let mut err = Vec::new();
        let failed = show_or_apply_updates(
            &args(&main, true),
            &main,
            &updates,
            &mut Messages::new(&mut err, None),
        )
        .unwrap_err();
        assert!(
            format!("{failed:#}").contains("injected rename failure"),
            "{failed:#}"
        );
        // The file already renamed into place was restored from the backup.
        assert_eq!(contents(dir.path()), before);
    }
}
