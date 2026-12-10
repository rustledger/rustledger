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

/// Exit code when something in scope does not verify.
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
}

/// What settling would do: the verified ledger, and the edit per file.
pub struct Plan {
    verified: Verified,
    /// The planned edits, one per file that changes.
    edits: Vec<FileEdit>,
    /// Per statement that settles: its link and how many of its entries get
    /// it now.
    linking: Vec<(String, usize)>,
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
        let files = plan.edits.len();
        let links: usize = plan.linking.iter().map(|(_, n)| n).sum();
        writeln!(
            out,
            "\nWrote {links} link(s) to {files} file(s).{} Checked again: {}, every entry linked; no new error.",
            if plan.pruning.links > 0 {
                format!(" Removed {} feed link(s).", plan.pruning.links)
            } else {
                String::new()
            },
            plan.linking
                .iter()
                .map(|(l, _)| format!("^{l} settled"))
                .collect::<Vec<_>>()
                .join(", ")
        )?;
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
    Ok(if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(NOT_SETTLED)
    })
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

/// Verify the ledger and plan the links: every entry each statement in
/// scope that would settle settles, and does not yet link to it.
///
/// # Errors
///
/// When the ledger cannot be verified (as `rledger verify`), or an entry
/// cannot be edited (see [`source_edit::plan_links`]).
pub fn plan(args: &Args) -> Result<Plan> {
    let vargs = verify_args(args);
    let verified = verify::verify_file(&vargs)?;
    let only = verified.statement.as_deref();
    // Per entry: the statement links to add (in statement order).
    let mut adding: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut settled: BTreeSet<usize> = BTreeSet::new();
    let mut linking = Vec::new();
    for s in in_scope(&verified.report, only) {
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
    let ledger = &verified.ledger;
    let pruning = if args.prune_feed_links {
        prune_plan(ledger, &settled, &adding)
    } else {
        Pruning::default()
    };
    let edits: Vec<EntryEdit> = settled
        .iter()
        .map(|&index| EntryEdit {
            index,
            links: adding.get(&index).cloned().unwrap_or_default(),
            remove_links: pruning.remove.get(&index).cloned().unwrap_or_default(),
            ..EntryEdit::default()
        })
        .filter(|e| !e.links.is_empty() || !e.remove_links.is_empty())
        .collect();
    let edits = source_edit::plan_edits(&ledger.directives, &ledger.source_map, &edits)
        .context("cannot add the statement links")?;
    let kept_on_continuation: usize = edits
        .iter()
        .flat_map(|e| &e.edit.outcomes)
        .map(|o| o.links_kept.len())
        .sum();
    let base = ledger
        .source_map
        .files()
        .first()
        .and_then(|f| f.path.parent())
        .map_or_else(PathBuf::new, Path::to_path_buf);
    Ok(Plan {
        verified,
        edits,
        linking,
        pruning: PruneSummary {
            asked: args.prune_feed_links,
            links: pruning.remove.values().map(Vec::len).sum(),
            entries: pruning.remove.len(),
            held_back: pruning.held_back,
            kept_on_continuation,
        },
        base,
        args: vargs,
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
/// feed account it posts to (an account whose `open` maps a `SimpleFIN` id):
/// a transfer settled on one side keeps the other side's provisional link.
fn prune_plan(
    ledger: &rustledger_loader::Ledger,
    settled: &BTreeSet<usize>,
    adding: &BTreeMap<usize, Vec<String>>,
) -> Pruning {
    let entries: Vec<&Directive> = ledger.directives.iter().map(|s| &s.value).collect();
    let index = settlement::find_statements(&entries);
    let feed_accounts: BTreeSet<&str> = entries
        .iter()
        .filter_map(|d| match d {
            Directive::Open(o) if o.meta.contains_key(settlement::SIMPLEFIN_ID_KEY) => {
                Some(o.account.as_str())
            }
            _ => None,
        })
        .collect();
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
            .filter(|a| feed_accounts.contains(a))
            .all(|account| {
                links_after
                    .iter()
                    .any(|l| index.by_link(l).is_some_and(|s| s.account == account))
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
/// the ledger no longer loads, a settled statement does not report every
/// entry linked, or the ledger has an error it did not have.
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
    let applied = swap::replace_files(files, plan.base.clone(), "settle", |phase| match phase {
        swap::Phase::BackedUp => Ok(()),
        swap::Phase::Swapped => {
            report = Some(confirm(plan)?);
            Ok(())
        }
    })
    .context("settle did not add the links")?;
    let report = report.context("the written ledger was not checked")?;
    Ok(Settled {
        report,
        backup_dir: applied.backup_dir,
        git_undo: applied.git_undo,
    })
}

/// Load and verify the ledger as written, and confirm each settled
/// statement reports every entry linked and the ledger has no new error.
fn confirm(plan: &Plan) -> Result<VerifyReport> {
    let after = verify::verify_file(&plan.args).context(
        "the ledger with the links no longer loads; this should be impossible, please report it",
    )?;
    let mut problems = Vec::new();
    for (link, _) in &plan.linking {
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
            "checking the ledger with the links failed; this should be impossible, please report it:\n  {}",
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
    if !plan.changes_files() {
        let settling = in_scope(plan.report(), plan.verified.statement.as_deref())
            .filter(|s| s.would_settle)
            .count();
        writeln!(
            out,
            "\nNothing to {}: {}.",
            if plan.pruning.asked { "change" } else { "link" },
            if settling == 0 {
                "no statement in scope would settle"
            } else {
                "every entry of each settling statement already carries its link"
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
    Ok(())
}

/// A unified diff of one file's edit, one line of context.
pub(crate) fn write_diff<W: Write>(out: &mut W, name: &str, e: &FileEdit) -> std::io::Result<()> {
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
        assert_eq!(
            settled.git_undo.as_deref(),
            Some(
                format!(
                    "originals are in git (HEAD {}); undo with: git checkout -- main.beancount sub.beancount",
                    head.trim()
                )
                .as_str()
            )
        );
        assert!(!dir.path().join(swap::BACKUP_ROOT).exists());
        // The undo works.
        git(
            dir.path(),
            &["checkout", "--", "main.beancount", "sub.beancount"],
        )
        .unwrap();
        assert_eq!(
            git(dir.path(), &["status", "--porcelain"]).unwrap(),
            "",
            "checkout restored the originals"
        );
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
}
