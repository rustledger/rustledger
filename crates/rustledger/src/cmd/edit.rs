//! `rledger edit`: change one entry of a file and leave every other byte as
//! it is (ADR-0014, `rustledger-edit`).
//!
//! The entry is named by any line of it (`--line`). The file is rewritten
//! only if the edit certifies: the result parses to the original entries with
//! exactly the requested change.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use clap::{Args as ClapArgs, Parser, Subcommand};
use rustledger_core::{Amount, Directive, IncompleteAmount, MetaValue};
use rustledger_edit::beancount::BeancountEdit;
use rustledger_edit::{At, Beancount, Edit, Grammar, Line, apply};

/// Edit one entry of a beancount file in place, keeping every other byte.
#[derive(Parser, Debug)]
#[command(author, version = crate::VERSION, about, long_about = None)]
pub struct Args {
    /// What to change.
    #[command(subcommand)]
    pub op: Op,
}

/// The file, the entry, and whether to write.
#[derive(ClapArgs, Debug, Clone)]
pub struct Target {
    /// The beancount file holding the entry.
    #[arg(value_name = "FILE")]
    pub file: PathBuf,

    /// Any line of the entry to edit (1-based).
    #[arg(long, value_name = "N")]
    pub line: usize,

    /// Print the edited file instead of writing it.
    #[arg(short = 'n', long)]
    pub dry_run: bool,
}

/// An edit.
#[derive(Subcommand, Debug)]
pub enum Op {
    /// Set an entry-level metadata key (rewritten in place if present, else
    /// added after the entry's metadata).
    SetMeta {
        /// The file and the entry.
        #[command(flatten)]
        target: Target,
        /// The key, without its colon.
        key: String,
        /// The value, written as in a ledger: `"text"` (quotes included),
        /// `12.5`, `2024-01-31`, `TRUE`, `Assets:Cash`, `10 USD`. With
        /// `--string`, the text as it is.
        value: String,
        /// Take VALUE as a string, as it is.
        #[arg(short, long)]
        string: bool,
    },
    /// Remove an entry-level metadata key.
    RemoveMeta {
        /// The file and the entry.
        #[command(flatten)]
        target: Target,
        /// The key, without its colon.
        key: String,
    },
    /// Set the amount of a transaction's posting. Only the amount's text is
    /// rewritten.
    SetAmount {
        /// The file and the entry.
        #[command(flatten)]
        target: Target,
        /// The amount, as in a ledger: `-12.50 USD`.
        #[arg(allow_hyphen_values = true)]
        amount: String,
        /// Which posting (1-based). Default: the posting on `--line`.
        #[arg(long, value_name = "N")]
        posting: Option<usize>,
    },
    /// Delete the entry's own lines (the comments above it stay).
    Delete {
        /// The file and the entry.
        #[command(flatten)]
        target: Target,
    },
}

/// Run `edit`, writing to stdout.
///
/// # Errors
///
/// The file is missing or unreadable, a value does not parse, or the edit is
/// refused (`rustledger_edit::EditError`).
pub fn run(args: &Args) -> Result<ExitCode> {
    run_with_writer(args, &mut std::io::stdout().lock())
}

/// [`run`] with an explicit output stream.
///
/// # Errors
///
/// As [`run`].
pub fn run_with_writer(args: &Args, out: &mut dyn Write) -> Result<ExitCode> {
    let target = match &args.op {
        Op::SetMeta { target, .. }
        | Op::RemoveMeta { target, .. }
        | Op::SetAmount { target, .. }
        | Op::Delete { target } => target,
    };
    crate::cmd::InputNotFound::check(&target.file)?;
    let source = read_source(&target.file)?;
    let edit = build_edit(&args.op, &source, target.line)?;
    let edited = apply(
        &Beancount::default(),
        &source,
        At::Entry(Line(target.line)),
        &edit,
    )?;
    if target.dry_run {
        out.write_all(edited.text.as_bytes())?;
    } else {
        write_atomically(&target.file, &edited.text)?;
        let first = source[..edited.old_range.start].matches('\n').count() + 1;
        writeln!(out, "Edited {} at line {first}", target.file.display())?;
    }
    Ok(ExitCode::SUCCESS)
}

fn build_edit(op: &Op, source: &str, line: usize) -> Result<BeancountEdit> {
    Ok(match op {
        Op::SetMeta {
            key, value, string, ..
        } => Edit::SetMeta {
            key: key.clone(),
            value: if *string {
                MetaValue::String(value.as_str().into())
            } else {
                parse_meta_value(value)?
            },
        },
        Op::RemoveMeta { key, .. } => Edit::RemoveMeta { key: key.clone() },
        Op::SetAmount {
            amount, posting, ..
        } => Edit::SetPostingAmount {
            posting: match posting {
                Some(0) => bail!("--posting counts from 1"),
                Some(n) => n - 1,
                None => posting_on_line(source, line)?,
            },
            amount: parse_amount(amount)?,
        },
        Op::Delete { .. } => Edit::Delete,
    })
}

/// The value a ledger would read for `text` written after a metadata key.
fn parse_meta_value(text: &str) -> Result<MetaValue> {
    let probe = format!("2000-01-01 open Assets:Probe\n  value: {text}\n");
    let parsed = rustledger_parser::parse(&probe);
    match parsed.directives.first().map(|d| d.value.meta()) {
        Some(meta) if parsed.errors.is_empty() && meta.len() == 1 => meta
            .get("value")
            .cloned()
            .context("the value did not parse"),
        _ => bail!(
            "`{text}` is not a metadata value as a ledger writes one; quote text (`'\"{text}\"'`) or pass --string"
        ),
    }
}

/// The amount a ledger would read for `text` as a posting's units.
fn parse_amount(text: &str) -> Result<Amount> {
    let probe = format!("2000-01-01 *\n  Assets:Probe  {text}\n");
    let parsed = rustledger_parser::parse(&probe);
    let units = parsed
        .directives
        .first()
        .and_then(|d| d.value.as_transaction())
        .and_then(|t| t.postings.first())
        .and_then(|p| p.value.units.clone());
    match units {
        Some(IncompleteAmount::Complete(a)) if parsed.errors.is_empty() => Ok(a),
        _ => bail!("`{text}` is not an amount (a number and a currency, `-12.50 USD`)"),
    }
}

/// The index of the posting written on `line` of the entry that holds it.
fn posting_on_line(source: &str, line: usize) -> Result<usize> {
    let doc = Beancount::default().parse(source)?;
    let at = rustledger_edit::Address::resolve(&Line(line), &doc)?;
    let start = line_offset(source, line);
    let end = source[start..]
        .find('\n')
        .map_or(source.len(), |i| start + i);
    if let Some(Directive::Transaction(txn)) = doc.directives().get(at)
        && let Some(i) = txn
            .postings
            .iter()
            .position(|p| p.span.start() <= end && start < p.span.end())
    {
        return Ok(i);
    }
    bail!("line {line} is not a posting; pass --posting N to name one")
}

fn line_offset(source: &str, line: usize) -> usize {
    if line <= 1 {
        return 0;
    }
    source
        .match_indices('\n')
        .nth(line - 2)
        .map_or(source.len(), |(i, _)| i + 1)
}

fn read_source(path: &Path) -> Result<String> {
    if rustledger_loader::FileSystem::is_encrypted(&rustledger_loader::DiskFileSystem, path) {
        bail!(
            "{} is encrypted; refusing to edit it (the result would be written in plain text)",
            path.display()
        );
    }
    let bytes =
        std::fs::read(path).with_context(|| format!("failed to read {}", path.display()))?;
    String::from_utf8(bytes)
        .map_err(|_| anyhow::anyhow!("{} is not valid UTF-8; refusing to edit it", path.display()))
}

/// Write `text` to `path` through a temporary file beside it and a rename,
/// so a crash leaves the old file or the new one, never half of one. The
/// file keeps its permissions, and a symlink stays a symlink (its target is
/// what is rewritten).
fn write_atomically(path: &Path, text: &str) -> Result<()> {
    let path = &path
        .canonicalize()
        .with_context(|| format!("failed to resolve {}", path.display()))?;
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let tmp = dir.join(format!(".{name}.rledger-edit.tmp"));
    std::fs::write(&tmp, text).with_context(|| format!("failed to write {}", tmp.display()))?;
    if let Ok(meta) = std::fs::metadata(path) {
        let _ = std::fs::set_permissions(&tmp, meta.permissions());
    }
    std::fs::rename(&tmp, path).with_context(|| {
        let _ = std::fs::remove_file(&tmp);
        format!("failed to replace {}", path.display())
    })
}
