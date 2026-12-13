//! `rledger settle`: link the entries a bank statement settles.
//! **Experimental** (#3399, stacked on the read-only `rledger verify`).
//!
//! settle is verify plus writing. It runs the same check
//! (`verify::verify_file`, so [`rustledger_ops::settlement`]'s
//! matching, all-or-nothing rule, tolerance and report), prints the same
//! report, and for each statement in scope that **would settle** adds the
//! statement's link to the header line of every entry it settles that does
//! not already carry it. Nothing else changes: a statement that would not
//! settle is reported as verify reports it, and none of its entries is
//! touched.
//!
//! - Without `--write` it prints the change as a unified diff per file and
//!   writes nothing (the ledger is loaded without the parse cache, as verify
//!   loads it).
//! - With `--write` it plans the edits with
//!   [`rustledger_loader::source_edit`] (only the files that need a link)
//!   and writes them all or nothing through the swap `rledger split` and
//!   `merge` use: every original backed up, every new file staged, every
//!   original re-checked by content hash, then all renamed into place. It
//!   then loads and verifies the ledger again and confirms each settled
//!   statement reports every one of its entries linked and that the ledger
//!   has no new error. A failed rename or confirmation restores every
//!   original and is an error (exit 2).
//! - It never writes a statement's `document` or closing `balance`
//!   assertion: when one is missing, the report says what to add.
//!
//! Exit codes, as verify's: 0 when everything in scope verifies (settled or
//! would settle), 1 when anything does not, 2 when settle cannot run.

use anyhow::{Context, Result, bail};
use clap::Parser;
use rustledger_core::Directive;
use rustledger_loader::source_edit::{self, EntryEdit, FileEdit};
use rustledger_ops::settlement::{self, StatementReport, VerifyReport};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use super::swap;
use super::verify::{self, Verified};

/// Arguments of `rledger settle` (experimental; its help text is on the
/// `settle` subcommand in `bin/rledger.rs`).
#[derive(Parser, Debug)]
#[command(author, version = crate::VERSION, long_about = None)]
pub struct Args {
    /// The beancount file to settle (uses the config's default if not given)
    #[arg(value_name = "FILE")]
    pub file: Option<PathBuf>,

    /// Settle only this account's statements
    #[arg(long, value_name = "ACCOUNT")]
    pub account: Option<String>,

    /// Settle only the statement this statement-record file stands for (by
    /// its document's path, else by period), reading its lines from it
    #[arg(long, value_name = "FILE")]
    pub statement: Option<PathBuf>,

    /// Days a statement line's date may differ from its entry's
    #[arg(long, value_name = "DAYS", default_value_t = settlement::DEFAULT_DATE_TOLERANCE_DAYS)]
    pub date_tolerance: u32,

    /// Add the links. Without it, settle prints the change as a diff and
    /// writes nothing
    #[arg(long)]
    pub write: bool,

    /// Also remove the feed links (`^simplefin-…`) from the entries the
    /// statements settle (decision 55): only from an entry settled for every
    /// feed account it posts to, and only on its header line
    #[arg(long)]
    pub prune_feed_links: bool,
}

/// Exit code when something in scope does not verify, or a statement that
/// would settle could not be linked.
const NOT_SETTLED: u8 = 1;

/// What `--prune-feed-links` would remove, and what it keeps.
#[derive(Debug, Default)]
struct PruneSummary {
    /// Whether `--prune-feed-links` was given.
    asked: bool,
    /// Feed links removed.
    links: usize,
    /// Entries they are removed from.
    entries: usize,
    /// Settled entries whose feed links stay: not yet settled for every feed
    /// account they post to.
    held_back: usize,
    /// Feed links that stay because they are on a continuation line.
    kept_on_continuation: usize,
    /// Settled entries whose feed links stay because the entry cannot be
    /// edited (a plugin made or changed it).
    not_editable: usize,
}

/// A statement that would settle but is not linked, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused {
    /// The statement's link.
    pub link: String,
    /// Why: which of its entries cannot be edited, and where it is.
    pub reason: String,
}

/// What settling would do: the verified ledger, and the edit per file.
pub struct Plan {
    verified: Verified,
    /// The planned edits, one per file that changes.
    edits: Vec<FileEdit>,
    /// Per statement that settles: its link and how many of its entries get
    /// it now.
    linking: Vec<(String, usize)>,
    /// Every settling statement one of whose entries the write edits (to
    /// add its link, or to remove feed links): the check after writing
    /// confirms each of them.
    touched: Vec<String>,
    /// Statements that would settle but are not linked, because one of
    /// their entries cannot be edited.
    refused: Vec<Refused>,
    /// Per entry the write edits: the feed links that leave it.
    removed: BTreeMap<usize, Vec<String>>,
    /// What `--prune-feed-links` removes.
    pruning: PruneSummary,
    /// The ledger's directory, which paths are shown relative to.
    base: PathBuf,
    args: verify::Args,
}

impl Plan {
    /// Whether settling changes any file.
    #[must_use]
    pub const fn changes_files(&self) -> bool {
        !self.edits.is_empty()
    }

    /// The verify report the plan was made from.
    #[must_use]
    pub const fn report(&self) -> &VerifyReport {
        &self.verified.report
    }

    /// The planned edits, one per file that changes.
    #[must_use]
    pub fn edits(&self) -> &[FileEdit] {
        &self.edits
    }

    /// The statements that would settle but are not linked.
    #[must_use]
    pub fn refused(&self) -> &[Refused] {
        &self.refused
    }
}

/// Run `rledger settle`, writing the report to stdout.
///
/// # Errors
///
/// When settle cannot run: the ledger is missing or does not load, the
/// `--statement` file cannot be used, a file to edit changed since it was
/// loaded, a write fails, or the check after writing fails.
pub fn run(args: &Args) -> Result<ExitCode> {
    let mut stdout = std::io::stdout().lock();
    run_with_writer(args, &mut stdout)
}

/// [`run`], writing the report to `out`.
///
/// # Errors
///
/// As [`run`].
pub fn run_with_writer<W: Write>(args: &Args, out: &mut W) -> Result<ExitCode> {
    let plan = plan(args)?;
    let title = if args.write {
        "rledger settle (experimental)"
    } else {
        "rledger settle (experimental, dry run)"
    };
    verify::write_text(out, plan.report(), title)?;
    write_plan(out, &plan)?;
    let ok = if args.write && plan.changes_files() {
        let settled = apply(&plan)?;
        writeln!(out, "\n{}", written_summary(&plan))?;
        if let Some(dir) = &settled.backup_dir {
            writeln!(
                out,
                "The original files are backed up in {}.",
                dir.display()
            )?;
        }
        if let Some(undo) = &settled.git_undo {
            writeln!(out, "No backup written: {undo}")?;
        }
        settled.report.ok
    } else {
        if plan.changes_files() {
            let what = if plan.pruning.links > 0 {
                "make these changes"
            } else {
                "add these links"
            };
            writeln!(
                out,
                "\nDry run: nothing written. Run with --write to {what}."
            )?;
        }
        plan.report().ok
    };
    Ok(if ok && plan.refused.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(NOT_SETTLED)
    })
}

/// The line after a write: what was written, and what the check after it
/// confirmed.
fn written_summary(plan: &Plan) -> String {
    let links: usize = plan.linking.iter().map(|(_, n)| n).sum();
    let mut did = Vec::new();
    if links > 0 {
        did.push(format!("Wrote {links} link(s)"));
    }
    if plan.pruning.links > 0 {
        let verb = if did.is_empty() { "Removed" } else { "removed" };
        did.push(format!("{verb} {} feed link(s)", plan.pruning.links));
    }
    let checked = if plan.touched.is_empty() {
        "no new error".to_string()
    } else {
        format!(
            "{}, every entry linked{}; no new error",
            plan.touched
                .iter()
                .map(|l| format!("^{l} settled"))
                .collect::<Vec<_>>()
                .join(", "),
            if plan.pruning.links > 0 {
                ", the feed links gone"
            } else {
                ""
            }
        )
    };
    format!(
        "{} in {} file(s). Checked again: {checked}.",
        did.join(" and "),
        plan.edits.len()
    )
}

/// The verify arguments `args` stands for.
fn verify_args(args: &Args) -> verify::Args {
    verify::Args {
        file: args.file.clone(),
        account: args.account.clone(),
        statement: args.statement.clone(),
        feed: None,
        date_tolerance: args.date_tolerance,
        format: verify::OutputFormat::Text,
    }
}

/// The statements of `report` in scope: every one, or only `only`.
fn in_scope<'r>(
    report: &'r VerifyReport,
    only: Option<&'r str>,
) -> impl Iterator<Item = &'r StatementReport> {
    report
        .accounts
        .iter()
        .flat_map(|a| &a.statements)
        .filter(move |s| only.is_none_or(|l| s.link == l))
}

/// One edit per entry: each `(entry, link to add)` merged, in entry order.
fn link_edits(targets: impl IntoIterator<Item = (usize, String)>) -> Vec<EntryEdit> {
    let mut per_entry: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (index, link) in targets {
        per_entry.entry(index).or_default().push(link);
    }
    per_entry
        .into_iter()
        .map(|(index, links)| EntryEdit {
            index,
            links,
            ..EntryEdit::default()
        })
        .collect()
}

/// The `(entry, link)` pairs settling `s` adds: its entries that do not
/// carry its link yet.
fn links_to_add(s: &StatementReport) -> impl Iterator<Item = (usize, String)> + '_ {
    s.settles()
        .into_iter()
        .filter(|e| !e.links.contains(&s.link))
        .map(|e| (e.index, s.link.clone()))
}

/// Why an entry of a statement cannot be edited, its file shown relative to
/// the ledger's directory.
fn refusal_reason(e: &source_edit::SourceEditError, base: &Path) -> String {
    match e {
        source_edit::SourceEditError::NotTheTransaction { path, line } => format!(
            "{}:{line}: a plugin changed the transaction there, so it cannot be linked",
            path.strip_prefix(base).unwrap_or(path).display()
        ),
        other => other.to_string(),
    }
}

/// Verify the ledger and plan the links: every entry each statement in
/// scope that would settle settles, and does not yet link to it.
///
/// Settling is all or nothing per statement (decision 7), and so is a
/// statement one of whose entries cannot be edited (a plugin made or
/// changed it): it is reported in [`Plan::refused`] and not linked, and the
/// other statements are.
///
/// # Errors
///
/// When the ledger cannot be verified (as `rledger verify`).
pub fn plan(args: &Args) -> Result<Plan> {
    let vargs = verify_args(args);
    let verified = verify::verify_file(&vargs)?;
    let only = verified.statement.as_deref();
    let ledger = &verified.ledger;
    let base = ledger
        .source_map
        .files()
        .first()
        .and_then(|f| f.path.parent())
        .map_or_else(PathBuf::new, Path::to_path_buf);
    let try_plan = |edits: &[EntryEdit]| {
        source_edit::plan_edits(&ledger.directives, &ledger.source_map, edits)
    };

    // Planned together first; one statement at a time only when that
    // fails, to find which cannot be linked.
    let settling: Vec<&StatementReport> = in_scope(&verified.report, only)
        .filter(|s| s.would_settle)
        .collect();
    let mut refused = Vec::new();
    let kept: Vec<&StatementReport> =
        if try_plan(&link_edits(settling.iter().flat_map(|s| links_to_add(s)))).is_ok() {
            settling
        } else {
            settling
                .into_iter()
                .filter(|s| match try_plan(&link_edits(links_to_add(s))) {
                    Ok(_) => true,
                    Err(e) => {
                        refused.push(Refused {
                            link: s.link.clone(),
                            reason: refusal_reason(&e, &base),
                        });
                        false
                    }
                })
                .collect()
        };

    // Per entry: the statement links to add (in statement order).
    let mut adding: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut settled: BTreeSet<usize> = BTreeSet::new();
    let mut linking = Vec::new();
    for s in &kept {
        let mut added = 0;
        for e in s.settles() {
            settled.insert(e.index);
            if !e.links.contains(&s.link) {
                adding.entry(e.index).or_default().push(s.link.clone());
                added += 1;
            }
        }
        if added > 0 {
            linking.push((s.link.clone(), added));
        }
    }
    let mut pruning = if args.prune_feed_links {
        prune_plan(ledger, &settled, &adding)
    } else {
        Pruning::default()
    };
    let entry_edits = |pruning: &Pruning| -> Vec<EntryEdit> {
        settled
            .iter()
            .map(|&index| EntryEdit {
                index,
                links: adding.get(&index).cloned().unwrap_or_default(),
                remove_links: pruning.remove.get(&index).cloned().unwrap_or_default(),
                ..EntryEdit::default()
            })
            .filter(|e| !e.links.is_empty() || !e.remove_links.is_empty())
            .collect()
    };
    let mut planned = entry_edits(&pruning);
    let mut not_editable = 0;
    let edits = match try_plan(&planned) {
        Ok(edits) => edits,
        Err(_) => {
            // Every kept statement's links plan, so only a feed-link removal
            // can fail: an entry that only loses feed links and cannot be
            // edited keeps them.
            pruning.remove.retain(|&index, links| {
                let alone = EntryEdit {
                    index,
                    remove_links: links.clone(),
                    ..EntryEdit::default()
                };
                let ok = try_plan(std::slice::from_ref(&alone)).is_ok();
                if !ok {
                    not_editable += 1;
                }
                ok
            });
            planned = entry_edits(&pruning);
            try_plan(&planned).context("cannot add the statement links")?
        }
    };

    // What each edit removes for good: a feed link also on a continuation
    // line stays a link of the entry.
    let at_of = |index: usize| {
        let d = &ledger.directives[index];
        ledger
            .source_map
            .get(usize::from(d.file_id))
            .map(|f| (f.path.clone(), d.span.start()))
    };
    let mut removed = BTreeMap::new();
    for e in &planned {
        let Some((path, at)) = at_of(e.index) else {
            continue;
        };
        let Some(o) = edits
            .iter()
            .filter(|f| f.path == path)
            .flat_map(|f| &f.edit.outcomes)
            .find(|o| o.at == at)
        else {
            continue;
        };
        let gone: Vec<String> = o
            .links_removed
            .iter()
            .filter(|l| !o.links_kept.contains(l))
            .cloned()
            .collect();
        if !gone.is_empty() {
            removed.insert(e.index, gone);
        }
    }
    let kept_on_continuation: usize = edits
        .iter()
        .flat_map(|e| &e.edit.outcomes)
        .map(|o| o.links_kept.len())
        .sum();
    let edited: BTreeSet<usize> = planned.iter().map(|e| e.index).collect();
    let touched = kept
        .iter()
        .filter(|s| s.settles().iter().any(|e| edited.contains(&e.index)))
        .map(|s| s.link.clone())
        .collect();
    Ok(Plan {
        edits,
        linking,
        touched,
        refused,
        removed,
        pruning: PruneSummary {
            asked: args.prune_feed_links,
            links: pruning.remove.values().map(Vec::len).sum(),
            entries: pruning.remove.len(),
            held_back: pruning.held_back,
            kept_on_continuation,
            not_editable,
        },
        base,
        args: vargs,
        verified,
    })
}

/// The feed links `--prune-feed-links` removes.
#[derive(Default)]
struct Pruning {
    /// Per entry, its feed links to remove.
    remove: BTreeMap<usize, Vec<String>>,
    /// Settled entries whose feed links stay because the entry is not yet
    /// settled for every feed account it posts to.
    held_back: usize,
}

/// Decision 55, workflow C: the feed links to remove from the settled
/// entries.
///
/// A feed link does not say which account it is for, so an entry loses its
/// feed links only when, with this run's links, it is settled for every
/// feed account it posts to ([`settlement::feed_accounts`], judged by
/// [`settlement::StatementIndex::settling`], the rule verify judges by): a
/// transfer settled on one side keeps the other side's provisional link.
fn prune_plan(
    ledger: &rustledger_loader::Ledger,
    settled: &BTreeSet<usize>,
    adding: &BTreeMap<usize, Vec<String>>,
) -> Pruning {
    let entries: Vec<&Directive> = ledger.directives.iter().map(|s| &s.value).collect();
    let index = settlement::find_statements(&entries);
    let feed_accounts = settlement::feed_accounts(&entries);
    let mut out = Pruning::default();
    for &i in settled {
        let Some(Directive::Transaction(txn)) = entries.get(i) else {
            continue;
        };
        let feed_links: Vec<String> = txn
            .links()
            .iter()
            .map(|l| l.as_str().to_string())
            .filter(|l| settlement::is_feed_link(l))
            .collect();
        if feed_links.is_empty() {
            continue;
        }
        let links_after: Vec<&str> = txn
            .links()
            .iter()
            .map(rustledger_core::Link::as_str)
            .chain(adding.get(&i).into_iter().flatten().map(String::as_str))
            .collect();
        let settled_everywhere = txn
            .postings
            .iter()
            .map(|p| p.account.as_str())
            .filter(|a| feed_accounts.contains(*a))
            .all(|account| {
                index
                    .settling(links_after.iter().copied(), account)
                    .is_some()
            });
        if settled_everywhere {
            out.remove.insert(i, feed_links);
        } else {
            out.held_back += 1;
        }
    }
    out
}

/// What `--write` did.
#[derive(Debug)]
pub struct Settled {
    /// The verify report of the ledger as written.
    pub report: VerifyReport,
    /// Where the originals were backed up, when they were (decision 60:
    /// not when git can restore them all).
    pub backup_dir: Option<PathBuf>,
    /// How to undo the write with git, when git holds every original.
    pub git_undo: Option<String>,
}

/// Write the plan's edits all or nothing, then confirm the result.
///
/// The write goes through the swap `rledger split` and `merge` use
/// (`swap::replace_files`): every original backed up, every new file staged,
/// every original re-checked by content hash, then all renamed into place.
/// Then the ledger is loaded and verified again; a failing confirmation, like
/// a failing rename, restores every original.
///
/// # Errors
///
/// When a file changed since it was loaded or a write fails (nothing is
/// changed then), or the confirmation fails (the originals are restored):
/// the ledger no longer loads, a statement the write touched no longer
/// settles, does not report every entry linked, or still carries a feed
/// link the write removed, or the ledger has an error it did not have.
pub fn apply(plan: &Plan) -> Result<Settled> {
    let files = plan
        .edits
        .iter()
        .map(|e| {
            (
                e.path.clone(),
                e.original.clone().into_bytes(),
                e.edit.text.clone(),
            )
        })
        .collect();
    let mut report = None;
    let applied = swap::replace_files(
        files,
        plan.base.clone(),
        "settle",
        "the check of the ledger as written failed",
        |phase| match phase {
            swap::Phase::BackedUp => Ok(()),
            swap::Phase::Swapped => {
                report = Some(confirm(plan)?);
                Ok(())
            }
        },
    )
    .context("settle did not add the links")?;
    let report = report.context("the written ledger was not checked")?;
    Ok(Settled {
        report,
        backup_dir: applied.backup_dir,
        git_undo: applied.git_undo,
    })
}

/// Load and verify the ledger as written, and confirm that every statement
/// the write touched settles with every entry linked, that the feed links
/// it removed are gone, and that the ledger has no new error.
fn confirm(plan: &Plan) -> Result<VerifyReport> {
    let after = verify::verify_file(&plan.args).context(
        "the ledger as written no longer loads; this should be impossible, please report it",
    )?;
    let mut problems = Vec::new();
    for link in &plan.touched {
        match in_scope(&after.report, Some(link)).next() {
            Some(s) if s.would_settle => {
                let settles = s.settles();
                let unlinked = settles.iter().filter(|e| !e.links.contains(link)).count();
                if unlinked > 0 || s.already_linked != settles.len() {
                    problems.push(format!(
                        "^{link}: {unlinked} of its {} entries are not linked",
                        settles.len()
                    ));
                }
                for e in &settles {
                    let left: Vec<String> = plan
                        .removed
                        .get(&e.index)
                        .into_iter()
                        .flatten()
                        .filter(|l| e.links.contains(l))
                        .map(|l| format!("^{l}"))
                        .collect();
                    if !left.is_empty() {
                        problems.push(format!(
                            "^{link}: its entry on {} still carries {}",
                            e.date,
                            left.join(" ")
                        ));
                    }
                }
            }
            Some(_) => problems.push(format!("^{link} no longer settles")),
            None => problems.push(format!("^{link} is no longer reported")),
        }
    }
    let errors = |v: &Verified| -> BTreeSet<String> {
        v.ledger
            .errors
            .iter()
            .map(super::lint::load::describe_error)
            .collect()
    };
    let before = errors(&plan.verified);
    for new in errors(&after).difference(&before) {
        problems.push(format!("new error: {new}"));
    }
    if !problems.is_empty() {
        bail!(
            "checking the ledger as written failed; this should be impossible, please report it:\n  {}",
            problems.join("\n  ")
        );
    }
    Ok(after.report)
}

/// The plan: what each settling statement links, and the diff.
fn write_plan<W: Write>(out: &mut W, plan: &Plan) -> std::io::Result<()> {
    if let Some(only) = &plan.verified.statement {
        writeln!(out, "\nSettling ^{only} only (--statement).")?;
    }
    if !plan.refused.is_empty() {
        writeln!(out)?;
        for r in &plan.refused {
            writeln!(
                out,
                "^{}: would settle, but is not linked: {}",
                r.link, r.reason
            )?;
        }
    }
    if !plan.changes_files() {
        let settling = in_scope(plan.report(), plan.verified.statement.as_deref())
            .filter(|s| s.would_settle && !plan.refused.iter().any(|r| r.link == s.link))
            .count();
        writeln!(
            out,
            "\nNothing to {}: {}.",
            if plan.pruning.asked { "change" } else { "link" },
            match (settling, plan.refused.is_empty()) {
                (0, true) => "no statement in scope would settle",
                (0, false) => "no other statement in scope would settle",
                _ => "every entry of each settling statement already carries its link",
            }
        )?;
        write_pruning(out, &plan.pruning)?;
        return Ok(());
    }
    writeln!(out)?;
    for (link, n) in &plan.linking {
        writeln!(
            out,
            "^{link}: link {n} entr{}",
            if *n == 1 { "y" } else { "ies" }
        )?;
    }
    write_pruning(out, &plan.pruning)?;
    for e in &plan.edits {
        writeln!(out)?;
        let name = e.path.strip_prefix(&plan.base).unwrap_or(&e.path);
        write_diff(out, &name.display().to_string(), e)?;
    }
    Ok(())
}

/// What `--prune-feed-links` removes and keeps.
fn write_pruning<W: Write>(out: &mut W, p: &PruneSummary) -> std::io::Result<()> {
    let entries = |n: usize| format!("{n} entr{}", if n == 1 { "y" } else { "ies" });
    if !p.asked {
        return Ok(());
    }
    if p.links > 0 {
        writeln!(
            out,
            "feed links: remove {} from {}",
            p.links,
            entries(p.entries)
        )?;
    }
    if p.held_back > 0 {
        writeln!(
            out,
            "feed links: kept on {}, not yet settled for every feed account they post to",
            entries(p.held_back)
        )?;
    }
    if p.kept_on_continuation > 0 {
        writeln!(
            out,
            "feed links: {} kept, on a tag-and-link continuation line",
            p.kept_on_continuation
        )?;
    }
    if p.not_editable > 0 {
        writeln!(
            out,
            "feed links: kept on {}, which a plugin made or changed and so cannot be edited",
            entries(p.not_editable)
        )?;
    }
    Ok(())
}

/// A unified diff of one file's edit, one line of context.
fn write_diff<W: Write>(out: &mut W, name: &str, e: &FileEdit) -> std::io::Result<()> {
    let diff = similar::TextDiff::from_lines(e.original.as_str(), e.edit.text.as_str());
    write!(
        out,
        "{}",
        diff.unified_diff().context_radius(1).header(name, name)
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    /// A two-file ledger in `dir` whose one balance-only statement settles
    /// an entry in each file: the main file and an included one.
    fn two_file_ledger(dir: &Path) -> PathBuf {
        fs::create_dir_all(dir.join("statements")).unwrap();
        fs::write(
            dir.join("statements/bank-2026-11.json"),
            r#"{
  "version": "rustledger-record/0.1-draft",
  "kind": "statement",
  "account": {"source": "manual", "account": "bank"},
  "period": {"start": "2026-11-01", "end": "2026-11-30"},
  "opening_balance": {"amount": "0.00", "currency": "USD"},
  "closing_balance": {"amount": "30.00", "currency": "USD"}
}
"#,
        )
        .unwrap();
        fs::write(
            dir.join("sub.beancount"),
            "2026-11-20 * \"In the include\" ; keep\r\n  Assets:Bank  20.00 USD\r\n  Income:Other\r\n",
        )
        .unwrap();
        let main = dir.join("main.beancount");
        fs::write(
            &main,
            "include \"sub.beancount\"\n\
             2026-01-01 open Assets:Bank USD\n\
             2026-01-01 open Income:Other\n\n\
             2026-11-10 * \"In main\"\n  Assets:Bank  10.00 USD\n  Income:Other\n\n\
             2026-11-30 document Assets:Bank \"statements/bank-2026-11.json\" ^stmt-bank-2026-11\n  \
               rledger-statement-start: 2026-11-01\n\n\
             2026-12-01 balance Assets:Bank  30.00 USD\n  \
               rledger-statement: \"stmt-bank-2026-11\"\n",
        )
        .unwrap();
        main
    }

    fn write_args(main: &Path) -> Args {
        Args {
            file: Some(main.to_path_buf()),
            account: None,
            statement: None,
            date_tolerance: 3,
            write: true,
            prune_feed_links: false,
        }
    }

    /// Every ledger file's bytes.
    fn contents(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
        ["main.beancount", "sub.beancount"]
            .iter()
            .map(|n| (dir.join(n), fs::read(dir.join(n)).unwrap()))
            .collect()
    }

    /// The files in `dir` other than the ledger, its statements and the
    /// backup: temporaries left behind.
    fn strays(dir: &Path) -> Vec<String> {
        fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|n| {
                !matches!(
                    n.as_str(),
                    "main.beancount" | "sub.beancount" | "statements" | ".rledger-backup"
                )
            })
            .collect()
    }

    #[test]
    fn test_apply_writes_every_file() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let plan = plan(&write_args(&main)).unwrap();
        assert_eq!(plan.edits().len(), 2);
        let settled = apply(&plan).unwrap();
        assert!(settled.report.ok);
        assert!(settled.backup_dir.is_some());
        let main_text = fs::read_to_string(&main).unwrap();
        assert!(
            main_text.contains("\"In main\" ^stmt-bank-2026-11\n"),
            "{main_text}"
        );
        let sub_text = fs::read_to_string(dir.path().join("sub.beancount")).unwrap();
        assert!(
            sub_text.contains("\"In the include\" ^stmt-bank-2026-11 ; keep\r\n"),
            "{sub_text}"
        );
        assert!(strays(dir.path()).is_empty(), "{:?}", strays(dir.path()));
    }

    #[test]
    fn test_apply_file_changed_after_staging_writes_nothing() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let before = contents(dir.path());
        let plan = plan(&write_args(&main)).unwrap();
        let sub = dir.path().join("sub.beancount");
        let changed = format!(
            "{}; edited meanwhile\r\n",
            fs::read_to_string(&sub).unwrap()
        );
        let hook_sub = sub.clone();
        let hook_text = changed.clone();
        let _hook = swap::inject(move |point| {
            if matches!(point, swap::Fault::BeforeRename) {
                fs::write(&hook_sub, &hook_text).unwrap();
            }
            Ok(())
        });
        let err = apply(&plan).unwrap_err();
        assert!(format!("{err:#}").contains("changed on disk"), "{err:#}");
        // Nothing of settle's was written: the main file is byte-identical
        // to the original, and the include keeps the outside edit.
        assert_eq!(fs::read(&main).unwrap(), before[0].1);
        assert_eq!(fs::read_to_string(&sub).unwrap(), changed);
        assert!(strays(dir.path()).is_empty(), "{:?}", strays(dir.path()));
    }

    #[test]
    fn test_apply_rename_failing_part_way_restores_every_file() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let before = contents(dir.path());
        let plan = plan(&write_args(&main)).unwrap();
        // The first rename succeeds, the second fails.
        let mut renames = 0;
        let _hook = swap::inject(move |point| {
            if let swap::Fault::Rename(target) = point {
                renames += 1;
                if renames == 2 {
                    anyhow::bail!("injected rename failure on {}", target.display());
                }
            }
            Ok(())
        });
        let err = apply(&plan).unwrap_err();
        assert!(
            format!("{err:#}").contains("injected rename failure"),
            "{err:#}"
        );
        // The file already renamed into place was restored from the backup.
        assert_eq!(contents(dir.path()), before);
        assert!(strays(dir.path()).is_empty(), "{:?}", strays(dir.path()));
    }

    /// `git` run in `dir`, or `None` when git cannot be run here.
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
    fn test_apply_backup_ignores_itself_in_git() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let in_git = git(dir.path(), &["init", "-q"]).is_some();
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        let backup = settled.backup_dir.expect("a backup");
        assert!(backup.starts_with(dir.path().join(swap::BACKUP_ROOT)));
        assert_eq!(
            fs::read_to_string(dir.path().join(swap::BACKUP_ROOT).join(".gitignore")).unwrap(),
            "*\n"
        );
        if in_git {
            let status = git(
                dir.path(),
                &["status", "--porcelain", "--untracked-files=all"],
            )
            .expect("git status");
            assert!(
                !status.contains(swap::BACKUP_ROOT),
                "the backup shows up in git:\n{status}"
            );
            // The ledger itself still does.
            assert!(status.contains("main.beancount"), "{status}");
        }
    }

    #[test]
    fn test_apply_keeps_an_existing_backup_gitignore() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let root = dir.path().join(swap::BACKUP_ROOT);
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join(".gitignore"), "# mine\n*.bak\n").unwrap();
        apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert_eq!(
            fs::read_to_string(root.join(".gitignore")).unwrap(),
            "# mine\n*.bak\n"
        );
    }

    /// `git init` and commit everything in `dir`; `false` when git cannot
    /// run here.
    fn commit_all(dir: &Path) -> bool {
        git(dir, &["init", "-q"]).is_some()
            && git(dir, &["add", "-A"]).is_some()
            && git(
                dir,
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
            .is_some()
    }

    #[test]
    fn test_apply_clean_git_repo_writes_no_backup() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        assert!(commit_all(dir.path()), "git must run for this test");
        let head = git(dir.path(), &["rev-parse", "--short", "HEAD"]).unwrap();
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert_eq!(settled.backup_dir, None);
        let root = fs::canonicalize(dir.path()).unwrap();
        assert_eq!(
            settled.git_undo.as_deref(),
            Some(
                format!(
                    "originals are in git (HEAD {}); undo with: git -C {} checkout -- main.beancount sub.beancount",
                    head.trim(),
                    root.display()
                )
                .as_str()
            )
        );
        assert!(!dir.path().join(swap::BACKUP_ROOT).exists());
        // The undo works.
        let undo = settled.git_undo.unwrap();
        run_undo(&undo, &tempfile::tempdir().unwrap());
        assert_eq!(
            git(dir.path(), &["status", "--porcelain"]).unwrap(),
            "",
            "checkout restored the originals"
        );
    }

    /// Run the command of an undo line (`... undo with: <command>`) through
    /// the shell in `cwd`, as a user pasting it would.
    fn run_undo(undo: &str, cwd: &tempfile::TempDir) {
        let (_, command) = undo.split_once("undo with: ").expect("an undo command");
        if cfg!(unix) {
            let status = std::process::Command::new("sh")
                .args(["-c", command])
                .current_dir(cwd.path())
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .status()
                .unwrap();
            assert!(status.success(), "{command}");
        }
    }

    #[test]
    fn test_apply_undo_hint_works_from_another_directory() {
        // The repository's root holds the ledger directory and a file of
        // the same name as the ledger's main file, with an uncommitted
        // change: the undo, run from the root (or anywhere), restores the
        // ledger's files and leaves that one alone.
        let repo = tempfile::tempdir().unwrap();
        let dir = repo.path().join("ledger");
        let main = two_file_ledger(&dir);
        fs::write(repo.path().join("main.beancount"), "; root file\n").unwrap();
        assert!(commit_all(repo.path()), "git must run for this test");
        fs::write(repo.path().join("main.beancount"), "; root file, edited\n").unwrap();
        let before = contents(&dir);
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        let undo = settled.git_undo.expect("no backup in a clean repository");
        assert!(
            undo.ends_with(" checkout -- ledger/main.beancount ledger/sub.beancount"),
            "{undo}"
        );
        assert_ne!(contents(&dir), before);
        for cwd in [
            tempfile::tempdir().unwrap(),
            tempfile::tempdir_in(repo.path()).unwrap(),
        ] {
            fs::write(&main, "changed again\n").unwrap();
            run_undo(&undo, &cwd);
            if cfg!(unix) {
                assert_eq!(contents(&dir), before);
            }
        }
        assert_eq!(
            fs::read_to_string(repo.path().join("main.beancount")).unwrap(),
            "; root file, edited\n"
        );
    }

    #[test]
    fn test_apply_hidden_local_edit_is_backed_up() {
        // `skip-worktree` and `assume-unchanged` hide a local edit from `git
        // status`; git cannot restore it, so a backup is written.
        for flag in ["--skip-worktree", "--assume-unchanged"] {
            let dir = tempfile::tempdir().unwrap();
            let main = two_file_ledger(dir.path());
            assert!(commit_all(dir.path()), "git must run for this test");
            git(dir.path(), &["update-index", flag, "sub.beancount"]).unwrap();
            let sub = dir.path().join("sub.beancount");
            let local = fs::read_to_string(&sub)
                .unwrap()
                .replace("In the include", "my local edit");
            fs::write(&sub, &local).unwrap();
            assert_eq!(git(dir.path(), &["status", "--porcelain"]).unwrap(), "");
            let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
            assert_eq!(settled.git_undo, None, "{flag}");
            let backup = settled.backup_dir.expect("a backup");
            assert_eq!(
                fs::read_to_string(backup.join("sub.beancount.bak")).unwrap(),
                local,
                "{flag}"
            );
        }

        // The flag alone, the file unchanged: `git checkout` would skip a
        // skip-worktree path, so a backup is written too.
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        assert!(commit_all(dir.path()), "git must run for this test");
        git(
            dir.path(),
            &["update-index", "--skip-worktree", "sub.beancount"],
        )
        .unwrap();
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert!(settled.backup_dir.is_some() && settled.git_undo.is_none());
    }

    #[test]
    fn test_apply_runs_no_repository_configured_program() {
        // `core.fsmonitor` and a clean filter would run under `git status`;
        // the plumbing settle runs starts neither.
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        assert!(commit_all(dir.path()), "git must run for this test");
        let marker = dir.path().join("RAN");
        let touch = format!("touch '{}'; false", marker.display());
        git(dir.path(), &["config", "core.fsmonitor", &touch]).unwrap();
        git(
            dir.path(),
            &[
                "config",
                "filter.x.clean",
                &format!("touch '{}'; cat", marker.display()),
            ],
        )
        .unwrap();
        fs::create_dir_all(dir.path().join(".git/info")).unwrap();
        fs::write(dir.path().join(".git/info/attributes"), "* filter=x\n").unwrap();
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert!(settled.git_undo.is_some(), "{settled:?}");
        assert!(!marker.exists(), "git ran a repository-configured program");
    }

    #[test]
    fn test_apply_modified_file_in_git_is_backed_up() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        assert!(commit_all(dir.path()), "git must run for this test");
        // An uncommitted change: git cannot restore what is on disk now.
        let sub = dir.path().join("sub.beancount");
        let text = fs::read_to_string(&sub).unwrap();
        fs::write(&sub, format!("; my note\r\n{text}")).unwrap();
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert_eq!(settled.git_undo, None);
        let backup = settled.backup_dir.expect("a backup");
        assert!(backup.starts_with(dir.path().join(swap::BACKUP_ROOT)));
    }

    #[test]
    fn test_apply_staged_change_in_git_is_backed_up() {
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        assert!(commit_all(dir.path()), "git must run for this test");
        // Staged but not committed: the index differs from HEAD.
        let sub = dir.path().join("sub.beancount");
        let text = fs::read_to_string(&sub).unwrap();
        fs::write(&sub, format!("; staged\r\n{text}")).unwrap();
        git(dir.path(), &["add", "sub.beancount"]).unwrap();
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert!(settled.backup_dir.is_some() && settled.git_undo.is_none());
    }

    #[test]
    fn test_apply_without_git_is_backed_up() {
        // Not a repository (the temporary directory is outside any).
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert!(settled.backup_dir.is_some() && settled.git_undo.is_none());

        // A clean repository, but git missing from PATH.
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        assert!(commit_all(dir.path()), "git must run for this test");
        let _git = swap::use_git(dir.path().join("no-such-git"));
        let settled = apply(&plan(&write_args(&main)).unwrap()).unwrap();
        assert!(settled.backup_dir.is_some() && settled.git_undo.is_none());
    }

    #[test]
    fn test_apply_rolls_back_without_a_backup() {
        // No backup (clean git repo): a rename failing part way still
        // restores every original, from the plan's bytes.
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        assert!(commit_all(dir.path()), "git must run for this test");
        let before = contents(dir.path());
        let plan = plan(&write_args(&main)).unwrap();
        let mut renames = 0;
        let _hook = swap::inject(move |point| {
            if let swap::Fault::Rename(_) = point {
                renames += 1;
                if renames == 2 {
                    anyhow::bail!("injected rename failure");
                }
            }
            Ok(())
        });
        apply(&plan).unwrap_err();
        assert_eq!(contents(dir.path()), before);
        assert!(!dir.path().join(swap::BACKUP_ROOT).exists());
    }

    /// Append `text` to the file at `path`.
    fn append(path: &Path, text: &str) {
        let mut f = fs::OpenOptions::new().append(true).open(path).unwrap();
        f.write_all(text.as_bytes()).unwrap();
    }

    /// [`run_with_writer`]: exit code and report.
    fn run_settle(args: &Args) -> (ExitCode, String) {
        let mut out = Vec::new();
        let code = run_with_writer(args, &mut out).unwrap();
        (code, String::from_utf8(out).unwrap())
    }

    #[test]
    fn test_plan_two_statements_claiming_the_same_entries_link_neither() {
        // The month declared twice: verify reports both as not settling,
        // and settle plans nothing, so `--write` cannot fail its own check.
        let dir = tempfile::tempdir().unwrap();
        let main = two_file_ledger(dir.path());
        append(
            &main,
            "\n2026-11-30 document Assets:Bank \"statements/bank-2026-11.json\" ^stmt-bank-2026-11b\n  \
               rledger-statement-start: 2026-11-01\n\n\
             2026-12-01 balance Assets:Bank  30.00 USD\n  \
               rledger-statement: \"stmt-bank-2026-11b\"\n",
        );
        let before = contents(dir.path());
        let plan = plan(&write_args(&main)).unwrap();
        assert!(!plan.changes_files());
        let verified = verify::verify_file(&plan.args).unwrap();
        for report in [plan.report(), &verified.report] {
            let statements: Vec<&StatementReport> = in_scope(report, None).collect();
            assert_eq!(statements.len(), 2);
            for s in statements {
                assert!(!s.would_settle, "{s:?}");
                assert!(
                    s.issues.iter().any(|i| i.contains("resolve the overlap")),
                    "{:?}",
                    s.issues
                );
            }
        }
        let (code, out) = run_settle(&write_args(&main));
        assert_eq!(code, ExitCode::from(NOT_SETTLED), "{out}");
        assert!(out.contains("Nothing to link"), "{out}");
        assert_eq!(contents(dir.path()), before);
    }

    /// A ledger whose card statement settles an entry the `forecast`
    /// plugin makes, and whose bank statement settles a plain entry.
    fn plugin_entry_ledger(dir: &Path) -> PathBuf {
        let record = |closing: &str, line: &str| {
            format!(
                r#"{{"version": "rustledger-record/0.1-draft", "kind": "statement",
  "account": {{"source": "manual", "account": "x"}},
  "period": {{"start": "2026-11-01", "end": "2026-11-30"}},
  "opening_balance": {{"amount": "0", "currency": "USD"}},
  "closing_balance": {{"amount": "{closing}", "currency": "USD"}},
  "lines": [{line}]}}"#
            )
        };
        fs::create_dir_all(dir.join("statements")).unwrap();
        fs::write(
            dir.join("statements/card.json"),
            record(
                "-40.00",
                r#"{"date": "2026-11-10", "amount": "-40.00", "currency": "USD", "description": "Gym"}"#,
            ),
        )
        .unwrap();
        fs::write(
            dir.join("statements/bank.json"),
            record(
                "100.00",
                r#"{"date": "2026-11-12", "amount": "100.00", "currency": "USD", "description": "Pay"}"#,
            ),
        )
        .unwrap();
        let main = dir.join("main.beancount");
        fs::write(
            &main,
            "plugin \"forecast\"\n\
             2026-01-01 open Liabilities:Card USD\n\
             2026-01-01 open Assets:Bank USD\n\
             2026-01-01 open Expenses:Gym\n\
             2026-01-01 open Income:Job\n\n\
             2026-11-10 # \"Gym [MONTHLY REPEAT 1 TIMES]\"\n  Liabilities:Card  -40.00 USD\n  Expenses:Gym\n\n\
             2026-11-12 * \"Pay\"\n  Assets:Bank  100.00 USD\n  Income:Job\n\n\
             2026-11-30 document Liabilities:Card \"statements/card.json\" ^stmt-card-2026-11\n  \
               rledger-statement-start: 2026-11-01\n\
             2026-12-01 balance Liabilities:Card  -40.00 USD\n  \
               rledger-statement: \"stmt-card-2026-11\"\n\n\
             2026-11-30 document Assets:Bank \"statements/bank.json\" ^stmt-bank-2026-11\n  \
               rledger-statement-start: 2026-11-01\n\
             2026-12-01 balance Assets:Bank  100.00 USD\n  \
               rledger-statement: \"stmt-bank-2026-11\"\n",
        )
        .unwrap();
        main
    }

    #[test]
    fn test_plan_entry_a_plugin_made_refuses_only_its_statement() {
        let dir = tempfile::tempdir().unwrap();
        let main = plugin_entry_ledger(dir.path());
        let plan = plan(&write_args(&main)).unwrap();
        assert_eq!(
            plan.refused(),
            [Refused {
                link: "stmt-card-2026-11".into(),
                reason: "main.beancount:7: a plugin changed the transaction there, so it cannot be linked"
                    .into(),
            }]
        );
        assert_eq!(plan.linking, vec![("stmt-bank-2026-11".to_string(), 1)]);
        let (code, out) = run_settle(&write_args(&main));
        assert_eq!(code, ExitCode::from(NOT_SETTLED), "{out}");
        assert!(
            out.contains("^stmt-card-2026-11: would settle, but is not linked: main.beancount:7:"),
            "{out}"
        );
        let text = fs::read_to_string(&main).unwrap();
        assert!(text.contains("\"Pay\" ^stmt-bank-2026-11\n"), "{text}");
        assert!(
            !text.contains("^stmt-card-2026-11\n  Liabilities"),
            "{text}"
        );
    }

    /// A ledger whose statement already links its entries, which still
    /// carry their feed links: `--prune-feed-links` only removes.
    fn prune_only_ledger(dir: &Path) -> PathBuf {
        let main = two_file_ledger(dir);
        let text = fs::read_to_string(&main)
            .unwrap()
            .replace(
                "open Assets:Bank USD\n",
                "open Assets:Bank USD\n  simplefin-id: \"ACT-1\"\n",
            )
            .replace(
                "\"In main\"\n",
                "\"In main\" ^stmt-bank-2026-11 ^simplefin-1\n",
            );
        fs::write(&main, text).unwrap();
        let sub = dir.join("sub.beancount");
        let text = fs::read_to_string(&sub).unwrap().replace(
            "\"In the include\" ;",
            "\"In the include\" ^stmt-bank-2026-11 ^simplefin-2 ;",
        );
        fs::write(&sub, text).unwrap();
        main
    }

    #[test]
    fn test_run_prune_only_write_reports_what_it_removed_and_checked() {
        let dir = tempfile::tempdir().unwrap();
        let main = prune_only_ledger(dir.path());
        let args = Args {
            prune_feed_links: true,
            ..write_args(&main)
        };
        let plan = plan(&args).unwrap();
        assert!(plan.linking.is_empty());
        assert_eq!(plan.touched, vec!["stmt-bank-2026-11".to_string()]);
        let (code, out) = run_settle(&args);
        assert_eq!(code, ExitCode::SUCCESS, "{out}");
        assert!(
            out.contains(
                "\nRemoved 2 feed link(s) in 2 file(s). Checked again: ^stmt-bank-2026-11 settled, every entry linked, the feed links gone; no new error.\n"
            ),
            "{out}"
        );
        assert!(!out.contains("Wrote 0"), "{out}");
        for name in ["main.beancount", "sub.beancount"] {
            let text = fs::read_to_string(dir.path().join(name)).unwrap();
            assert!(!text.contains("^simplefin-"), "{text}");
        }
    }

    #[test]
    fn test_confirm_prune_left_a_feed_link_fails() {
        // The check after a prune-only write confirms the feed links are
        // gone, not only that no error is new.
        let dir = tempfile::tempdir().unwrap();
        let main = prune_only_ledger(dir.path());
        let plan = plan(&Args {
            prune_feed_links: true,
            ..write_args(&main)
        })
        .unwrap();
        // Write every planned file but the main file.
        for e in plan.edits() {
            if e.path.file_name() != main.file_name() {
                fs::write(&e.path, &e.edit.text).unwrap();
            }
        }
        let err = confirm(&plan).unwrap_err();
        assert!(
            format!("{err:#}").contains("still carries ^simplefin-1"),
            "{err:#}"
        );
    }
}
