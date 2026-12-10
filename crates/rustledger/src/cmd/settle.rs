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
//! - With `--write` it applies the change through
//!   [`rustledger_loader::source_edit`]: only the files that need a link,
//!   each written atomically, all refused if any changed since it was
//!   loaded. It then loads and verifies the ledger again and confirms each
//!   settled statement now reports every one of its entries linked and that
//!   the ledger has no new error. A failed confirmation is an error (exit 2).
//! - It never writes a statement's `document` or closing `balance`
//!   assertion: when one is missing, the report says what to add.
//!
//! Exit codes, as verify's: 0 when everything in scope verifies (settled or
//! would settle), 1 when anything does not, 2 when settle cannot run.

use anyhow::{Context, Result, bail};
use clap::Parser;
use rustledger_loader::source_edit::{self, FileLinkEdit};
use rustledger_ops::settlement::{self, StatementReport, VerifyReport};
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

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
}

/// Exit code when something in scope does not verify.
const NOT_SETTLED: u8 = 1;

/// What settling would do: the verified ledger, and the edit per file.
pub struct Plan {
    verified: Verified,
    /// The planned edits, one per file that changes.
    edits: Vec<FileLinkEdit>,
    /// Per statement that settles: its link and how many of its entries get
    /// it now.
    linking: Vec<(String, usize)>,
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
    pub fn edits(&self) -> &[FileLinkEdit] {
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
        let after = apply(&plan)?;
        let files = plan.edits.len();
        let links: usize = plan.linking.iter().map(|(_, n)| n).sum();
        writeln!(
            out,
            "\nWrote {links} link(s) to {files} file(s). Checked again: {}, every entry linked; no new error.",
            plan.linking
                .iter()
                .map(|(l, _)| format!("^{l} settled"))
                .collect::<Vec<_>>()
                .join(", ")
        )?;
        after.ok
    } else {
        if plan.changes_files() {
            writeln!(
                out,
                "\nDry run: nothing written. Run with --write to add these links."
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
    let mut targets: Vec<(usize, &str)> = Vec::new();
    let mut linking = Vec::new();
    for s in in_scope(&verified.report, only) {
        let missing: Vec<usize> = s
            .settles()
            .iter()
            .filter(|e| !e.links.contains(&s.link))
            .map(|e| e.index)
            .collect();
        if !missing.is_empty() {
            linking.push((s.link.clone(), missing.len()));
            targets.extend(missing.into_iter().map(|i| (i, s.link.as_str())));
        }
    }
    let ledger = &verified.ledger;
    let edits = source_edit::plan_links(&ledger.directives, &ledger.source_map, &targets)
        .context("cannot add the statement links")?;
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
        base,
        args: vargs,
    })
}

/// Write the plan's edits, then load and verify the ledger again and
/// confirm the result. Returns the report after writing.
///
/// # Errors
///
/// When a file changed since it was loaded (nothing is written then), a
/// write fails, or the confirmation fails: a settled statement no longer
/// reports every entry linked, or the ledger has an error it did not have.
pub fn apply(plan: &Plan) -> Result<VerifyReport> {
    source_edit::write_planned(&plan.edits).context("settle wrote nothing")?;
    let after = verify::verify_file(&plan.args).context(
        "settle wrote the links, but the ledger no longer loads; this should be impossible, please report it",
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
            "settle wrote the links, but checking the ledger again failed; this should be impossible, please report it:\n  {}",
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
            "\nNothing to link: {}.",
            if settling == 0 {
                "no statement in scope would settle"
            } else {
                "every entry of each settling statement already carries its link"
            }
        )?;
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
    for e in &plan.edits {
        writeln!(out)?;
        let name = e.path.strip_prefix(&plan.base).unwrap_or(&e.path);
        write_diff(out, &name.display().to_string(), e)?;
    }
    Ok(())
}

/// A unified diff of one file's edit, one line of context.
fn write_diff<W: Write>(out: &mut W, name: &str, e: &FileLinkEdit) -> std::io::Result<()> {
    let diff = similar::TextDiff::from_lines(e.original.as_str(), e.edit.text.as_str());
    write!(
        out,
        "{}",
        diff.unified_diff().context_radius(1).header(name, name)
    )
}
