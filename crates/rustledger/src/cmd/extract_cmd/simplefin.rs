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
    load_importers_config, report_existing_matches, resolve_payee_rules, suggest, warning_codes,
    write_directives,
};
use crate::cmd::report_cmd::Diagnostic;
use anyhow::{Context, Result, anyhow, bail};
use rustledger_core::Directive;
use rustledger_importer::feed_convert::{ConvertOptions, feed_to_entries};
use rustledger_importer::simplefin::{self, Detected};
use rustledger_importer::toml_entry::EntryFormat;
use rustledger_loader::source_edit::FileEdit;
use rustledger_ops::feed::{FeedAccountMap, SIMPLEFIN_SOURCE, check_soft_balance, feed_update};
use rustledger_parser::header_edit::FlagChange;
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
        // Where each existing transaction is, for a near-date check line.
        let cwd = std::env::current_dir().ok();
        let locations: Vec<String> = existing_at
            .iter()
            .map(|&i| {
                let spanned = &ledger.directives[i];
                if !rustledger_core::is_source_file_id(spanned.file_id) {
                    return String::new();
                }
                ledger
                    .source_map
                    .get(spanned.file_id.into())
                    .map(|file| {
                        let path = cwd
                            .as_deref()
                            .and_then(|c| file.path.strip_prefix(c).ok())
                            .unwrap_or(&file.path);
                        format!(
                            "{}:{}",
                            path.display(),
                            file.line_col(spanned.span.start()).0
                        )
                    })
                    .unwrap_or_default()
            })
            .collect();
        let report_options = super::MatchReport {
            config: rustledger_ops::dedup::FuzzyDedupConfig {
                date_tolerance_days: args.date_tolerance,
                ..rustledger_ops::dedup::FuzzyDedupConfig::default()
            },
            list_id_links: args.verbose,
            locations: Some(&locations),
        };
        // `--force-import`: the named feed transactions skip the duplicate
        // check, unless the ledger already holds their very link.
        let forced: Vec<bool> = directives
            .iter()
            .map(|d| match d {
                Directive::Transaction(t) => args
                    .force_import
                    .iter()
                    .any(|id| rustledger_ops::feed::names_feed_transaction(t, id)),
                _ => false,
            })
            .collect();
        for id in &args.force_import {
            if !directives.iter().any(|d| {
                matches!(d, Directive::Transaction(t)
                    if rustledger_ops::feed::names_feed_transaction(t, id))
            }) {
                err_out.warn(
                    warning_codes::FORCE_IMPORT_UNUSED,
                    format!("--force-import {id}: no transaction of this feed has that id"),
                );
            }
        }
        // Per ledger account: each one's entries are compared with what the
        // ledger holds on that account, as one statement's would be.
        let mut dropped = vec![false; directives.len()];
        for (i, d) in directives.iter().enumerate() {
            let Directive::Transaction(t) = d else {
                continue;
            };
            if !forced[i] {
                continue;
            }
            let held = existing.transactions.iter().any(|e| {
                e.links().iter().any(|l| {
                    rustledger_ops::settlement::is_feed_link(l.as_str()) && t.links().contains(l)
                })
            });
            let id = rustledger_ops::feed::feed_ids(t)
                .first()
                .copied()
                .unwrap_or_default()
                .to_string();
            if held {
                dropped[i] = true;
                err_out.warn(
                    warning_codes::FORCE_IMPORT_UNUSED,
                    format!("--force-import {id}: the ledger already holds it (same id link); not imported again"),
                );
            } else {
                let _ = writeln!(
                    err_out,
                    "note: importing {id} on {} as asked (--force-import)",
                    accounts[i]
                );
            }
        }
        let mut entry_edits: Vec<rustledger_loader::source_edit::EntryEdit> = Vec::new();
        let mut names: Vec<&String> = accounts.iter().collect();
        names.sort();
        names.dedup();
        for account in names {
            let indices: Vec<usize> = (0..directives.len())
                .filter(|&i| accounts[i] == *account && !forced[i])
                .collect();
            let new: Vec<&rustledger_core::Transaction> = indices
                .iter()
                .filter_map(|&i| match &directives[i] {
                    Directive::Transaction(t) => Some(t),
                    _ => None,
                })
                .collect();
            for m in report_existing_matches(
                &new,
                &existing.transactions,
                account,
                err_out,
                &report_options,
            ) {
                dropped[indices[m.new_index]] = true;
                let old = &existing.transactions[m.existing_index];
                if let Some(update) = feed_update(new[m.new_index], old, &m.reason) {
                    entry_edits.push(rustledger_loader::source_edit::EntryEdit {
                        index: existing_at[m.existing_index],
                        date: update.date,
                        flag: update.settle_flag.then_some(FlagChange {
                            expect: '!',
                            to: '*',
                        }),
                        links: update.links,
                        remove_meta: update.remove_meta,
                    });
                }
            }
        }
        updates = rustledger_loader::source_edit::plan_edits(
            &ledger.directives,
            &ledger.source_map,
            &entry_edits,
        )
        .context("cannot plan the in-place updates of the --existing ledger")?;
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
        if check.holds {
            let _ = writeln!(
                err_out,
                "note: {} agrees with the feed's balance of {} {} on {}",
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
            let message = format!(
                "{holds}, but the feed says {} {} (difference {}); a feed balance is only \
                 checked, never asserted",
                balance.amount, balance.currency, check.difference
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
        "In-place updates of {entries} existing entr{} (the facts the bank owns: date, `!` -> `*`, the new feed link, the pending marker):",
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
    let applied = crate::cmd::swap::replace_files(files, base, "extract", |phase| match phase {
        crate::cmd::swap::Phase::BackedUp => Ok(()),
        crate::cmd::swap::Phase::Swapped => {
            let after = load_errors(existing_path)?;
            let new: Vec<&String> = after.difference(&before).collect();
            if new.is_empty() {
                Ok(())
            } else {
                bail!(
                    "the updated ledger has errors it did not have; this should be impossible, \
                     please report it:\n  {}",
                    new.iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join("\n  ")
                )
            }
        }
    })
    .context("extract did not update the --existing ledger")?;
    let _ = writeln!(
        err_out,
        "Updated {entries} existing entr{} in place{}",
        if entries == 1 { "y" } else { "ies" },
        applied
            .backup_dir
            .map(|d| format!("; the originals are backed up in {}", d.display()))
            .unwrap_or_default()
    );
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
             transacted: 2026-12-07\r\n  Liabilities:Card  -5.00 USD\r\n  Expenses:Unknown\r\n",
        )
        .unwrap();
        let main = dir.join("main.beancount");
        std::fs::write(
            &main,
            "include \"sub.beancount\"\n\
             2020-01-01 open Liabilities:Card USD\n2020-01-01 open Expenses:Unknown\n\n\
             2026-12-07 ! \"In main\" ^simplefin-card/TRN-b\n  transacted: 2026-12-07\n  \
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
                remove_meta: vec!["simplefin-pending".to_string()],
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
            sub.contains(" ; keep\r\n  transacted: 2026-12-07\r\n"),
            "{sub}"
        );
        // Planned again on the written files, there is nothing left to do.
        assert!(plan_all(&main).is_empty());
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
