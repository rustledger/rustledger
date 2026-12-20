//! Matching a run's transactions against the `--existing` ledger, for every
//! importer (decision 28): CSV, OFX, WASM and `SimpleFIN` all go through
//! [`existing_matches`], so all use the shared date-and-amount rule with
//! `--date-tolerance`, and all honor `--force-import`.
//!
//! A transaction is named for `--force-import` by its **handle**
//! ([`import_handle`]): a feed transaction by its feed id (`TRN-123`), any
//! other by its id link (`ofx-…`, `csv-…`, `wasm-<importer>/…`), and one
//! with no id at all by its input row (`row:<n>`, the 1-based data row of a
//! CSV file or the Nth OFX transaction, as the importer's warnings count
//! them; for an importer that does not say, its position in what it
//! returned). The `-- check:` line of a near-date match prints the handle, so
//! the user can copy it.
//!
//! A feed id is unique only within its account, so when one run has the same
//! feed id on more than one account, each of those transactions' handle is
//! its whole feed link (`simplefin-<key>/<id>`), and a bare id that names
//! transactions on more than one account forces none of them: the warning
//! lists the links to use instead.

use super::{Args, MatchReport, Messages, report_existing_matches, warning_codes};
use rustledger_core::{Directive, Transaction};
use rustledger_ops::dedup::ImportDuplicate;
use std::io::Write;

/// The handle `--force-import` names `txn` by (see the module docs). `source`
/// is the importer's input row for it, when known; `position` its 0-based
/// place in what the importer returned, used when not.
pub(super) fn import_handle(
    txn: &Transaction,
    source: Option<&rustledger_importer::SourceRef>,
    position: usize,
) -> String {
    if let Some(id) = rustledger_ops::feed::feed_ids(txn).first() {
        return (*id).to_string();
    }
    if let Some(link) = txn
        .links()
        .iter()
        .map(rustledger_core::Link::as_str)
        .find(|l| rustledger_ops::dedup::is_id_link(l))
    {
        return link.to_string();
    }
    // The CSV data-row ordinal (`SourceRef::Row`'s `row`, the number in a
    // warning's `Row <n>:`) or the OFX transaction's 1-based index.
    match source {
        Some(source) => format!("row:{}", source.ordinal()),
        None => format!("row:{}", position + 1),
    }
}

/// Whether `--force-import <given>` names the transaction with this handle:
/// the handle itself, any of its id links (with or without `^`), or, for a
/// feed transaction, its id as the feed gives it.
fn names(txn: &Transaction, handle: &str, given: &str) -> bool {
    let given = given.trim().trim_start_matches('^');
    given == handle
        || txn.links().iter().any(|l| l.as_str() == given)
        || rustledger_ops::feed::names_feed_transaction(txn, given)
}

/// `handles`, with each feed id that more than one transaction of the run
/// has (on different accounts: a feed id is unique only within its account)
/// replaced by that transaction's whole feed link, which names one account.
fn scoped_handles(directives: &[Directive], handles: &[String]) -> Vec<String> {
    let mut count: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    for h in handles {
        *count.entry(h.as_str()).or_default() += 1;
    }
    directives
        .iter()
        .zip(handles)
        .map(|(d, h)| {
            let feed_link = match d {
                Directive::Transaction(t) if count.get(h.as_str()).copied().unwrap_or(0) > 1 => t
                    .links()
                    .iter()
                    .map(rustledger_core::Link::as_str)
                    .find(|l| rustledger_ops::settlement::is_feed_link(l))
                    .map(str::to_string),
                _ => None,
            };
            feed_link.unwrap_or_else(|| h.clone())
        })
        .collect()
}

/// Each existing transaction's place, `file:line`, relative to the current
/// directory where it can be (for the check line of a near-date match).
/// `existing_at` is each one's index in `ledger.directives`.
pub(super) fn existing_locations(
    ledger: &rustledger_loader::Ledger,
    existing_at: &[usize],
) -> Vec<String> {
    let cwd = std::env::current_dir().ok();
    existing_at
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
        .collect()
}

/// What [`existing_matches`] found.
pub(super) struct ExistingMatches {
    /// Per directive: the ledger already holds it, or it is a near-dated
    /// possible duplicate; either way it is not written.
    pub(super) dropped: Vec<bool>,
    /// Each match, with the index of its directive, and whether it is the
    /// only pairing possible on the money
    /// ([`rustledger_ops::dedup::sole_matches`]).
    pub(super) matches: Vec<(usize, ImportDuplicate, bool)>,
}

/// Match `directives` (each scoped to its ledger account, `accounts[i]`)
/// against the `--existing` ledger's transactions, reporting as
/// [`report_existing_matches`] does, per account. `--force-import` takes the
/// named transactions out of the check, unless the ledger already holds one
/// of their id links. `list_id_links` lists each id-link match rather than
/// counting them per account.
#[allow(
    clippy::too_many_arguments,
    reason = "one call per importer path; the arguments are what the report needs"
)]
pub(super) fn existing_matches(
    args: &Args,
    directives: &[Directive],
    accounts: &[&str],
    handles: &[String],
    existing: &[Transaction],
    locations: &[String],
    list_id_links: bool,
    err_out: &mut Messages<'_>,
) -> ExistingMatches {
    let txn = |i: usize| match &directives[i] {
        Directive::Transaction(t) => Some(t),
        _ => None,
    };
    let handles = &scoped_handles(directives, handles);
    let mut dropped = vec![false; directives.len()];
    let mut forced = vec![false; directives.len()];
    for given in &args.force_import {
        let named: Vec<usize> = (0..directives.len())
            .filter(|&i| txn(i).is_some_and(|t| names(t, &handles[i], given)))
            .collect();
        if named.is_empty() {
            err_out.warn(
                warning_codes::FORCE_IMPORT_UNUSED,
                format!("--force-import {given}: no transaction of this import has that id"),
            );
        }
        let mut distinct: Vec<&str> = named.iter().map(|&i| handles[i].as_str()).collect();
        distinct.sort_unstable();
        distinct.dedup();
        if distinct.len() > 1 {
            // The same feed id on several accounts: which one is meant is a
            // guess, so none is forced.
            err_out.warn(
                warning_codes::FORCE_IMPORT_UNUSED,
                format!(
                    "--force-import {given}: transactions on {} accounts have that id; \
                     nothing forced. Name one by its link: {}",
                    distinct.len(),
                    distinct
                        .iter()
                        .map(|h| format!("--force-import {h}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            );
            continue;
        }
        for i in named {
            forced[i] = true;
        }
    }
    for i in (0..directives.len()).filter(|&i| forced[i]) {
        let Some(t) = txn(i) else { continue };
        let held = existing.iter().any(|e| {
            e.links()
                .iter()
                .any(|l| rustledger_ops::dedup::is_id_link(l.as_str()) && t.links().contains(l))
        });
        if held {
            dropped[i] = true;
            err_out.warn(
                warning_codes::FORCE_IMPORT_UNUSED,
                format!(
                    "--force-import {}: the ledger already holds it (same id link); \
                     not imported again",
                    handles[i]
                ),
            );
        } else {
            let _ = writeln!(
                err_out,
                "note: importing {} on {} as asked (--force-import)",
                handles[i], accounts[i]
            );
        }
    }

    let mut matches = Vec::new();
    let existing_refs: Vec<&Transaction> = existing.iter().collect();
    let mut names: Vec<&str> = accounts.to_vec();
    names.sort_unstable();
    names.dedup();
    for account in names {
        let indices: Vec<usize> = (0..directives.len())
            .filter(|&i| accounts[i] == account && !forced[i] && txn(i).is_some())
            .collect();
        let new: Vec<&Transaction> = indices.iter().filter_map(|&i| txn(i)).collect();
        let account_handles: Vec<String> = indices.iter().map(|&i| handles[i].clone()).collect();
        let options = MatchReport {
            config: rustledger_ops::dedup::FuzzyDedupConfig {
                date_tolerance_days: args.date_tolerance,
                ..rustledger_ops::dedup::FuzzyDedupConfig::default()
            },
            list_id_links,
            locations: Some(locations),
            handles: Some(&account_handles),
        };
        let dups = report_existing_matches(&new, existing, account, err_out, &options);
        let sole = rustledger_ops::dedup::sole_matches(&new, &existing_refs, Some(account), &dups);
        for (m, sole) in dups.into_iter().zip(sole) {
            let i = indices[m.new_index];
            dropped[i] = true;
            matches.push((i, m, sole));
        }
    }
    ExistingMatches { dropped, matches }
}
