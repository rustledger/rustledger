//! `rledger format` — opinionated whole-file formatter.
//!
//! Routes every input file through the canonical CST-backed formatter
//! ([`rustledger_parser::format::format_source`]). One canonical form per AST
//! shape, no knobs: see the canonical-form spec in the formatter's
//! rustdoc and in the PR-4 decision comment on #1262.

use crate::cmd::completions::ShellType;
use anyhow::{Context, Result};
use clap::Parser;
use rustledger_parser::format::{
    FormatOptions, GroupingStyle, LineEnding, format_source_with_options, try_format_source_grouped,
};
use std::collections::HashMap;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// Format beancount files in the canonical opinionated form.
#[derive(Parser, Debug)]
#[command(author, version = crate::VERSION, about, long_about = None)]
pub struct Args {
    /// The beancount file(s) to format (uses config default if not specified)
    #[arg(value_name = "FILE")]
    pub files: Vec<PathBuf>,

    /// Generate shell completions and exit
    #[arg(long, value_name = "SHELL", hide = true)]
    pub generate_completions: Option<ShellType>,

    /// Output file (only valid with single input file, default: stdout)
    #[arg(short = 'o', long, value_name = "OUTPUT")]
    pub output: Option<PathBuf>,

    /// Format file(s) in place
    #[arg(short = 'i', long)]
    pub in_place: bool,

    /// Check if file is formatted (exit 1 if not)
    #[arg(long)]
    pub check: bool,

    /// Show diff when using --check
    #[arg(long, requires = "check")]
    pub diff: bool,

    /// Ledger root to read display declarations from (`option
    /// "render_commas"`, per-commodity `render_commas:`).
    ///
    /// `format` is a per-file text transform: the declarations usually live in
    /// the root while the postings live in an `include`d file, and the root
    /// it finds on its own is bounded by the file's project. Naming the root
    /// explicitly reaches one anywhere, applies to every file given, and is
    /// deterministic regardless of which files are listed or in what order —
    /// which matters because pre-commit hooks pass whichever files changed.
    ///
    /// This locates the declarations; it does not choose a style. Without it,
    /// `format` looks for a root itself (see `--no-ledger`); a root that
    /// declares nothing gives the same output as no root.
    #[arg(long, value_name = "ROOT", conflicts_with = "no_ledger")]
    pub ledger: Option<PathBuf>,

    /// Do not look for a ledger root; format as a standalone text transform.
    ///
    /// Without this, `format` finds the nearest root journal at or above each
    /// file, within the file's repository (`.git`/`.hg`/`.jj` below `$HOME`)
    /// or else its own directory, and honors its declarations, matching what
    /// the editor does on save. Pass this where output must depend only on the file's own bytes —
    /// a hook that must behave identically whatever surrounds a checkout.
    #[arg(long)]
    pub no_ledger: bool,

    /// Show verbose output
    #[arg(short, long)]
    pub verbose: bool,
}

/// Run the format command with the given arguments, writing formatted
/// output to stdout.
///
/// Thin wrapper over [`run_with_writer`] for the synchronous `rledger`
/// binary; `ag-rledger` calls `run_with_writer` with a buffer.
pub fn run(args: &Args) -> Result<ExitCode> {
    let mut stdout = io::stdout().lock();
    // `rledger` exits once this returns, so the last file's parses are left
    // to the process exit rather than freed (see `format_file`).
    run_formatting(args, &mut stdout, &mut io::stderr(), true)
}

/// Run the format command, writing any stdout-bound formatted output to
/// `out`.
///
/// Only the default "print formatted file to stdout" path is redirected
/// to `out`; `--in-place` and `--output <file>` still write to disk.
/// `--diff` hunks, parse errors and verbose notes go to `err_out`, which
/// `rledger` points at stderr. `ag-rledger` passes a buffer for its
/// envelope: on the process's stderr, `ag-rledger format --check --diff`
/// returned the exit status and dropped the diff (#2546).
pub fn run_with_writer<W: Write>(
    args: &Args,
    out: &mut W,
    err_out: &mut dyn Write,
) -> Result<ExitCode> {
    run_formatting(args, out, err_out, false)
}

/// [`run_with_writer`]; `exits` says the process exits once this returns
/// (`rledger`, not an embedder such as `ag-rledger`).
fn run_formatting<W: Write>(
    args: &Args,
    out: &mut W,
    err_out: &mut dyn Write,
    exits: bool,
) -> Result<ExitCode> {
    if args.files.is_empty() {
        anyhow::bail!("FILE is required (or set default.file in config)");
    }

    if args.output.is_some() && args.files.len() > 1 {
        anyhow::bail!(
            "--output can only be used with a single input file. Use --in-place for multiple files."
        );
    }

    if args.output.is_some() && args.in_place {
        anyhow::bail!("--output and --in-place cannot be used together");
    }

    // Which ledger's declarations govern each file. Resolved before any
    // loading so the roots can be de-duplicated: formatting twenty files of
    // one ledger loads it once.
    let roots: Vec<Option<PathBuf>> = args
        .files
        .iter()
        .map(|file| resolve_root(file, args))
        .collect();

    let explicit = args.ledger.is_some();
    let mut ledgers: HashMap<PathBuf, Option<Ledger>> = HashMap::new();
    for root in roots.iter().flatten() {
        if !ledgers.contains_key(root) {
            let ledger = load_ledger_declarations(root, explicit, args.verbose, err_out)?;
            ledgers.insert(root.clone(), ledger);
        }
    }

    let mut any_needs_formatting = false;

    for (i, (file, root)) in args.files.iter().zip(&roots).enumerate() {
        let ledger = root
            .as_ref()
            .and_then(|r| ledgers.get(r))
            .and_then(Option::as_ref);
        let style = ledger
            .filter(|l| l.governs(file))
            .map_or_else(GroupingStyle::default, |l| {
                GroupingStyle::from_context(&l.display_context)
            });
        let at_exit = exits && i + 1 == args.files.len();
        let result = format_file(file, args, style, at_exit, out, err_out)?;
        if result == ExitCode::from(1) {
            any_needs_formatting = true;
        }
    }

    if args.check && any_needs_formatting {
        Ok(ExitCode::from(1))
    } else {
        Ok(ExitCode::SUCCESS)
    }
}

/// A ledger root's display declarations, plus which files it actually spans.
struct Ledger {
    display_context: rustledger_core::DisplayContext,
    /// Canonicalized paths of the root and everything it includes.
    files: std::collections::HashSet<PathBuf>,
    /// Whether the user named this root explicitly.
    explicit: bool,
}

impl Ledger {
    /// Whether this ledger's declarations govern `file`.
    ///
    /// An explicitly named root always governs: the user pointed at it, and
    /// obeying that is not our call to second-guess even for a file the ledger
    /// does not include.
    ///
    /// A DISCOVERED root has to earn it. Discovery is a guess made from
    /// directory layout, so it is confirmed against the files the ledger really
    /// spans. Without that check, a stray `.beancount` sitting beside someone's
    /// journal — a scratch file, a vendor export, a fixture — would be
    /// reformatted to a ledger that has never heard of it.
    fn governs(&self, file: &Path) -> bool {
        if self.explicit {
            return true;
        }
        canonical(file).is_some_and(|c| self.files.contains(&c))
    }
}

/// Canonicalize for comparison, matching how the ledger's own files were
/// recorded. Falls back to the path as given when the file cannot be resolved.
fn canonical(path: &Path) -> Option<PathBuf> {
    path.canonicalize()
        .ok()
        .or_else(|| Some(path.to_path_buf()))
}

/// Which ledger root, if any, should supply `file`'s display declarations.
///
/// `--ledger` wins outright; `--no-ledger` disables the search. Otherwise the
/// nearest root journal at or above the file, looking no higher than its
/// project: the nearest `.git`/`.hg`/`.jj` strictly below `$HOME`, or else the
/// file's own directory, and never above `$HOME`
/// ([`rustledger_loader::root_search_ceiling`] with no workspace). That is the
/// language server's rule for a file outside every workspace folder, so a
/// file formats the same on save as it does in a pre-commit hook. A root
/// above that is used only when named with `--ledger`.
fn resolve_root(file: &Path, args: &Args) -> Option<PathBuf> {
    if args.no_ledger {
        return None;
    }
    if let Some(explicit) = &args.ledger {
        return Some(explicit.clone());
    }
    let dir = file.parent().filter(|p| !p.as_os_str().is_empty());
    let start = match dir {
        Some(d) => d.to_path_buf(),
        None => std::env::current_dir().ok()?,
    };
    // Absolute, so the walk and the `$HOME` comparison see real ancestors
    // rather than stopping at the end of a relative path.
    let start = std::path::absolute(&start).ok()?;
    let home = std::env::home_dir();
    let ceiling = rustledger_loader::root_search_ceiling(&start, &[], home.as_deref());
    rustledger_loader::discover_journal_upward_within(&start, &ceiling)
}

/// Load `root` purely to obtain its resolved display declarations.
///
/// Takes the RAW load and stops there — no booking, no plugins. `process`
/// forwards `display_context` from the raw result untouched, so the extra work
/// cannot change the answer, and skipping it means a ledger that fails to book
/// still formats. That is the point: `format` must keep working on a ledger
/// that does not yet `check` clean, which is often exactly when you reach for
/// it. A missing `include`, an unbalanced transaction or a failed assertion all
/// still yield a usable display context.
///
/// Goes through the shared cached loader for the same reason every other
/// command does — a pre-commit hook invoking `format` should not re-parse the
/// whole ledger on each run.
///
/// A root that cannot be READ fails only when the user NAMED it: they pointed
/// at a file to take declarations from, so silently substituting defaults would
/// format their ledger the wrong way and say nothing. A DISCOVERED root that
/// will not load is not an error — nobody asked for it — so it degrades to no
/// declarations, exactly as if none had been found.
fn load_ledger_declarations(
    root: &Path,
    explicit: bool,
    verbose: bool,
    err_out: &mut dyn Write,
) -> Result<Option<Ledger>> {
    match crate::cmd::loadcache::load_result_cached(root, false, verbose, true, err_out) {
        Ok((raw, _from_cache)) => {
            let files = raw
                .source_map
                .files()
                .iter()
                .filter_map(|f| canonical(&f.path))
                .collect();
            Ok(Some(Ledger {
                display_context: raw.display_context,
                files,
                explicit,
            }))
        }
        Err(e) if explicit => {
            Err(e.context(format!("failed to read ledger root {}", root.display())))
        }
        Err(e) => {
            if verbose {
                let _ = writeln!(
                    err_out,
                    "note: ignoring discovered ledger {} ({e}); formatting without declarations",
                    root.display()
                );
            }
            Ok(None)
        }
    }
}

fn format_file<W: Write>(
    file: &PathBuf,
    args: &Args,
    style: GroupingStyle<'_>,
    at_exit: bool,
    out: &mut W,
    err_out: &mut dyn Write,
) -> Result<ExitCode> {
    // A missing input exits 2 in every command (#3240).
    crate::cmd::InputNotFound::check(file)?;

    // Read tolerantly to match the loader/cache (rustledger-loader `vfs.rs`,
    // `cache.rs`), which decode with `from_utf8_lossy`. Otherwise a ledger that
    // `rledger check` accepts — e.g. one with stray invalid-UTF-8 bytes, which
    // beancount also accepts — would fail to `format` with a hard read error.
    let bytes = fs::read(file).with_context(|| format!("failed to read {}", file.display()))?;
    // Track whether the input was valid UTF-8. If not, `from_utf8_lossy`
    // replaced bytes with U+FFFD, so writing the formatted output would rewrite
    // the file even if the formatted text equals the lossy-decoded original —
    // `--check` must report that as "needs formatting" (see below). Valid
    // UTF-8 (nearly every ledger) is validated once and taken as it is, not
    // validated again and copied by the lossy decode.
    let (original_content, had_invalid_utf8) = match String::from_utf8(bytes) {
        Ok(text) => (text, false),
        Err(e) => (String::from_utf8_lossy(e.as_bytes()).into_owned(), true),
    };

    // On the last file before `rledger` exits, the parses are not freed: the
    // exit frees them for nothing, where dropping them walks every
    // directive and tree node of the input and of the formatted output.
    let formatted = if at_exit {
        rustledger_parser::format::__try_format_source_grouped_at_exit(&original_content, style)
    } else {
        try_format_source_grouped(&original_content, style)
    };
    let formatted = match formatted {
        Ok(out) => out,
        Err(errors) => {
            for error in &errors {
                let _ = writeln!(err_out, "error: {error}");
            }
            anyhow::bail!("file has parse errors, cannot format");
        }
    };

    if args.check {
        // Byte-exact comparison: --check must report the same diff
        // --in-place would actually write. A trim-based comparison
        // masks trailing-blank-line / leading-blank-line differences
        // that the canonical form rewrites (an added final newline,
        // stripped trailing whitespace, a dropped BOM).
        // Invalid UTF-8 always counts as "needs formatting": `--in-place`
        // would rewrite the offending bytes to U+FFFD, so reporting "already
        // formatted" here would let CI miss a real rewrite.
        if formatted == original_content && !had_invalid_utf8 {
            if args.verbose {
                let _ = writeln!(err_out, "File is already formatted: {}", file.display());
            }
            Ok(ExitCode::SUCCESS)
        } else {
            if args.verbose {
                let _ = writeln!(err_out, "File needs formatting: {}", file.display());
            }
            if args.diff {
                emit_diff(file, &original_content, &formatted, style, err_out);
            }
            Ok(ExitCode::from(1))
        }
    } else if args.in_place {
        fs::write(file, &formatted)
            .with_context(|| format!("failed to write {}", file.display()))?;
        if args.verbose {
            let _ = writeln!(err_out, "Formatted: {}", file.display());
        }
        Ok(ExitCode::SUCCESS)
    } else if let Some(ref output_path) = args.output {
        fs::write(output_path, &formatted)
            .with_context(|| format!("failed to write {}", output_path.display()))?;
        if args.verbose {
            let _ = writeln!(
                err_out,
                "Formatted {} -> {}",
                file.display(),
                output_path.display()
            );
        }
        Ok(ExitCode::SUCCESS)
    } else {
        out.write_all(formatted.as_bytes())
            .context("failed to write to stdout")?;
        Ok(ExitCode::SUCCESS)
    }
}

/// Render a `--diff` block for a non-canonical file.
///
/// Handles four cases beyond the obvious per-line replacement:
///
/// - **Whitespace-only normalization.** The canonical form strips
///   the leading BOM, folds CR-bearing line endings to LF outside
///   strings, and emits exactly one trailing LF. If the file's
///   delta is fully explained by one or more of those passes, we
///   surface the cause explicitly instead of producing a per-line
///   diff that just shows BOMs and `\r`s.
/// - **Line-by-line replacements.** Otherwise emit `@@ line N @@`
///   per-line diff hunks.
fn emit_diff(
    file: &PathBuf,
    original: &str,
    formatted: &str,
    style: GroupingStyle<'_>,
    err_out: &mut dyn Write,
) {
    let _ = writeln!(err_out, "--- {}", file.display());
    let _ = writeln!(err_out, "+++ {} (formatted)", file.display());

    // Compare the original, its BOM dropped, with the canonical form written
    // in the original's own line endings (the formatter writes CRLF on
    // request, so no text is rescanned here), both without their trailing
    // line endings. If the bodies match, the file's delta is entirely
    // explainable by canonical normalization; surface the specific cause so
    // the user knows what to expect from `--in-place`.
    let original_no_bom = original.strip_prefix('\u{FEFF}').unwrap_or(original);
    let had_bom = original_no_bom.len() < original.len();
    let crlf = original_no_bom.contains("\r\n");
    let in_crlf = crlf.then(|| {
        format_source_with_options(
            original,
            FormatOptions {
                grouping: style,
                line_ending: LineEnding::Crlf,
            },
        )
    });
    let canonical = in_crlf.as_deref().unwrap_or(formatted);
    let line_ends = ['\r', '\n'];
    let orig_body = original_no_bom.trim_end_matches(line_ends);
    let fmt_body = canonical.trim_end_matches(line_ends);
    if orig_body == fmt_body {
        let mut causes: Vec<&'static str> = Vec::new();
        if had_bom {
            causes.push("leading BOM (dropped)");
        }
        // The bodies match in CRLF and the LF output differs from it: the
        // line endings are the change. (A `\r\n` only inside a string
        // literal is the string's, written either way, so it is no cause.)
        if in_crlf.as_deref().is_some_and(|c| c != formatted) {
            causes.push("CRLF line endings (written as LF)");
        }
        let newlines = |s: &str| s.matches('\n').count();
        let orig_trailing = newlines(&original_no_bom[orig_body.len()..]);
        let fmt_trailing = newlines(&formatted[formatted.trim_end_matches(line_ends).len()..]);
        match orig_trailing.cmp(&fmt_trailing) {
            std::cmp::Ordering::Less => causes.push("missing final newline (added)"),
            std::cmp::Ordering::Greater => causes.push("extra trailing newlines (collapsed)"),
            std::cmp::Ordering::Equal => {}
        }
        if causes.is_empty() {
            // Bodies equal AND no whitespace-noise cause — this
            // can only happen on byte-identical input, which the
            // caller already gates against. Defensive message in
            // case a future caller invokes emit_diff regardless.
            let _ = writeln!(
                err_out,
                "  (no per-line content change; the difference is in \
                 leading/trailing whitespace that `.lines()` strips)"
            );
        } else {
            let _ = writeln!(
                err_out,
                "  (no per-line content change; canonical normalization: {} — \
                 run `rledger format -i` to rewrite)",
                causes.join(", "),
            );
        }
        return;
    }

    let orig_lines: Vec<&str> = original.lines().collect();
    let fmt_lines: Vec<&str> = formatted.lines().collect();
    for (i, (orig, fmt)) in orig_lines.iter().zip(fmt_lines.iter()).enumerate() {
        if orig != fmt {
            let _ = writeln!(err_out, "@@ line {} @@", i + 1);
            let _ = writeln!(err_out, "-{orig}");
            let _ = writeln!(err_out, "+{fmt}");
        }
    }
    if orig_lines.len() != fmt_lines.len() {
        let min_len = orig_lines.len().min(fmt_lines.len());
        for (i, line) in orig_lines.iter().skip(min_len).enumerate() {
            let _ = writeln!(err_out, "@@ line {} (removed) @@", min_len + i + 1);
            let _ = writeln!(err_out, "-{line}");
        }
        for (i, line) in fmt_lines.iter().skip(min_len).enumerate() {
            let _ = writeln!(err_out, "@@ line {} (added) @@", min_len + i + 1);
            let _ = writeln!(err_out, "+{line}");
        }
    }
}
