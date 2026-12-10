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
//!    account), and suggest categories, as for any statement;
//! 5. check each fresh feed balance against the ledger with this import, as a
//!    warning only ([`rustledger_ops::feed::check_soft_balance`]): a feed
//!    never writes a `balance` assertion.

use super::{
    Args, ImporterEntry, Messages, find_importers_config, ledger_profile, ledgers::Ledgers,
    load_importers_config, report_existing_duplicates, resolve_payee_rules, suggest, warning_codes,
    write_directives,
};
use crate::cmd::report_cmd::Diagnostic;
use anyhow::{Context, Result, anyhow, bail};
use rustledger_core::Directive;
use rustledger_importer::feed_convert::{ConvertOptions, feed_to_entries};
use rustledger_importer::simplefin::{self, Detected};
use rustledger_importer::toml_entry::EntryFormat;
use rustledger_ops::feed::{FeedAccountMap, SIMPLEFIN_SOURCE, check_soft_balance};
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
    let map = {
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
        FeedAccountMap::from_directives(
            SIMPLEFIN_SOURCE,
            ledger.directives.iter().map(|s| &s.value),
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

    let conversion = feed_to_entries(&snapshot, &map, &options, Some(&rules));
    for note in &conversion.notes {
        if note.kind.is_warning() {
            err_out.emit_as(
                Diagnostic {
                    code: Some(note.kind.code().to_string()),
                    date: note.date,
                    account: note.account.clone(),
                    ..Diagnostic::message(note.message.clone())
                },
                format_args!("warning: {}", note.message),
            );
        } else {
            let _ = writeln!(err_out, "note: {}", note.message);
        }
    }
    if !conversion.errors.is_empty() {
        bail!(
            "cannot import this SimpleFIN snapshot:\n  {}",
            conversion.errors.join("\n  ")
        );
    }

    let payee_rules = resolve_payee_rules(args, entry.map(|e| e.name.as_str()), err_out)?;
    let (accounts, mut directives): (Vec<String>, Vec<Directive>) = conversion
        .entries
        .into_iter()
        .map(|e| (e.account, e.directive))
        .unzip();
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

    let directives = if let Some(existing_path) = args.existing.as_deref() {
        let existing = super::duplicate::load_existing(ledgers, existing_path)?;
        if let Some(warning) = &existing.warning {
            err_out.warn(warning_codes::EXISTING_LEDGER_INCOMPLETE, warning.as_str());
        }
        // Per ledger account: each one's entries are compared with what the
        // ledger holds on that account, as one statement's would be.
        let mut dropped = vec![false; directives.len()];
        let mut names: Vec<&String> = accounts.iter().collect();
        names.sort();
        names.dedup();
        for account in names {
            let indices: Vec<usize> = (0..directives.len())
                .filter(|&i| accounts[i] == *account)
                .collect();
            let new: Vec<&rustledger_core::Transaction> = indices
                .iter()
                .filter_map(|&i| match &directives[i] {
                    Directive::Transaction(t) => Some(t),
                    _ => None,
                })
                .collect();
            let flags = report_existing_duplicates(&new, &existing.transactions, account, err_out);
            for (&i, gone) in indices.iter().zip(flags) {
                dropped[i] = gone;
            }
        }
        let mut kept: Vec<Directive> = directives
            .into_iter()
            .zip(dropped)
            .filter_map(|(d, gone)| (!gone).then_some(d))
            .collect();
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
        directives
    };

    // The soft balance checks, against the ledger with this import.
    for balance in &conversion.balances {
        let check = check_soft_balance(
            balance,
            balance_view.iter().chain(directives.iter()),
            tolerance_multiplier,
        );
        if check.holds {
            let _ = writeln!(
                err_out,
                "note: {} agrees with the feed's balance of {} {} on {}",
                balance.account, balance.amount, balance.currency, balance.date
            );
        } else {
            let message = format!(
                "{} holds {} {} at the end of {} with this import, but the feed says {} {} \
                 (difference {}); a feed balance is only checked, never asserted",
                balance.account,
                check.ledger,
                balance.currency,
                balance.date,
                balance.amount,
                balance.currency,
                check.difference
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

    if accounts.is_empty() {
        let _ = writeln!(err_out, "No transactions to import from {}", file.display());
        return Ok(());
    }
    write_directives(args, &directives, file, out, err_out)
        .with_context(|| format!("writing the entries from {}", file.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
