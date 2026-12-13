//! `rledger verify` — check ledger periods against bank statements.
//! **Experimental** (the read-only first step of #3399).
//!
//! A statement is a `document` with `rledger-statement-start:` (or a `custom "rledger-statement"`). For each one, verify
//! reads the statement's lines from its file (a draft statement-record JSON
//! file, #3398), matches them one to one against the period's entries on
//! the statement's account, checks the closing balance, and reports what
//! would settle, what is missing, extra or ambiguous. It also checks that
//! each account's statements chain, and, given a `SimpleFIN` feed, that the
//! feed reaches back to the last statement.
//!
//! The matching and the report are [`rustledger_ops::settlement`]; this
//! module loads the ledger, finds and reads the statement files, and prints.
//!
//! Read-only: verify never writes a file, and loads the ledger without the
//! parse cache (which `check` writes).
//!
//! Exit codes, as `check`'s: 0 when everything verifies, 1 when anything
//! does not (or there is no statement to verify), 2 when verify cannot run
//! (missing ledger, load errors, an unreadable `--statement` or `--feed`).

use anyhow::{Context, Result, bail};
use clap::{Parser, ValueEnum};
use rustledger_core::Directive;
use rustledger_importer::simplefin_window::read_feed_window;
use rustledger_importer::statement_record::{
    StatementRecord, StatementRecordError, read_statement_record,
};
use rustledger_loader::Ledger;
use rustledger_ops::settlement::{
    self, AccountIdCheck, AccountReport, ChainIssue, EntryRef, FeedCheck, FeedCoverage,
    FeedWindowStart, LineRef, MissingClosing, StatementDoc, StatementEvidence, StatementReport,
    VerifyOptions, VerifyReport, WindowSource,
};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// Output format of `rledger verify`.
#[derive(Debug, Clone, Copy, Default, ValueEnum)]
pub enum OutputFormat {
    /// Human-readable text (default).
    #[default]
    Text,
    /// JSON: the whole report as one object.
    Json,
}

/// Arguments of `rledger verify` (experimental; its help text is on the
/// `verify` subcommand in `bin/rledger.rs`).
#[derive(Parser, Debug)]
#[command(author, version = crate::VERSION, long_about = None)]
pub struct Args {
    /// The beancount file to verify (uses the config's default if not given)
    #[arg(value_name = "FILE")]
    pub file: Option<PathBuf>,

    /// Verify only this account's statements
    #[arg(long, value_name = "ACCOUNT")]
    pub account: Option<String>,

    /// Read this statement-record file instead of the one its `document`
    /// names (matched to the document by path, else by period)
    #[arg(long, value_name = "FILE")]
    pub statement: Option<PathBuf>,

    /// A saved `SimpleFIN` feed (file or directory), to report, for each
    /// account, the days between its last statement and its own feed window
    #[arg(long, value_name = "PATH")]
    pub feed: Option<PathBuf>,

    /// Days a statement line's date may differ from its entry's
    #[arg(long, value_name = "DAYS", default_value_t = settlement::DEFAULT_DATE_TOLERANCE_DAYS)]
    pub date_tolerance: u32,

    /// Output format
    #[arg(long, short = 'f', value_enum, default_value_t = OutputFormat::Text)]
    pub format: OutputFormat,
}

/// Exit code when something does not verify.
const NOT_VERIFIED: u8 = 1;

/// Run `rledger verify`, writing the report to stdout.
///
/// # Errors
///
/// When verify cannot run: the ledger is missing or does not load, or the
/// `--statement` or `--feed` file cannot be used.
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
    let Verified { report, .. } = verify_file(args)?;
    match args.format {
        OutputFormat::Json => writeln!(out, "{}", super::to_json_pretty(&report)?)?,
        OutputFormat::Text => write_text(out, &report, "rledger verify (experimental, read-only)")?,
    }
    Ok(if report.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(NOT_VERIFIED)
    })
}

/// A verified ledger: what `verify` prints, and what `settle` acts on.
pub(crate) struct Verified {
    /// The ledger, as loaded (booked, plugins and validation run).
    pub(crate) ledger: Ledger,
    /// The report, its entry locations filled in.
    pub(crate) report: VerifyReport,
    /// The link of the statement `--statement` stands for, when given.
    pub(crate) statement: Option<String>,
}

/// Load `args.file`, read each statement's evidence (or `--statement`'s),
/// and verify: [`run`] without the printing. `args.format` is not read.
///
/// # Errors
///
/// As [`run`].
pub(crate) fn verify_file(args: &Args) -> Result<Verified> {
    let Some(file) = args.file.as_deref() else {
        bail!("FILE is required (or set default.file in config)");
    };
    super::InputNotFound::check(file)?;
    // The lints' loader: uncached (so nothing is written), and it refuses
    // load errors and booking or plugin failures. Validation errors, such
    // as a failing statement balance, stay in the ledger for verify to
    // explain.
    let ledger = super::lint::load::load_booked(file)?;
    let entries: Vec<&Directive> = ledger.directives.iter().map(|s| &s.value).collect();
    let balance_view = ledger.balance_view();

    if let Some(account) = &args.account
        && !entries
            .iter()
            .any(|d| matches!(d, Directive::Open(o) if o.account.as_str() == account))
    {
        bail!("account {account} is not opened in {}", file.display());
    }

    let index = settlement::find_statements(&entries);
    let validation_options = rustledger_validate::ValidationOptions::default()
        .with_document_source_dirs(rustledger_loader::document_source_dirs(&ledger.source_map));
    let resolve = |stmt: &StatementDoc| {
        rustledger_validate::resolve_document_path(
            &stmt.path,
            Some(ledger.directives[stmt.index].file_id),
            &validation_options,
        )
    };

    let mut options = VerifyOptions {
        date_tolerance_days: args.date_tolerance,
        account: args.account.clone(),
        tolerance_multiplier: ledger.options.inferred_tolerance_multiplier,
    };
    let mut evidence: Vec<Result<StatementEvidence, String>> = index
        .statements
        .iter()
        .map(|stmt| match resolve(stmt) {
            _ if stmt.path.is_empty() => Err(format!(
                "the statement names no statement-record file (`{}:`)",
                settlement::STATEMENT_RECORD_KEY
            )),
            Some(path) => read_statement_record(&path)
                .map(|r| r.to_evidence())
                .map_err(|e| describe_record_error(&e)),
            None => Err("the statement document's path cannot be resolved".into()),
        })
        .collect();

    let statement = if let Some(path) = &args.statement {
        super::InputNotFound::check(path)?;
        let record = read_statement_record(path)?;
        let i = statement_for_file(
            &index.statements,
            path,
            &record,
            args.account.as_deref(),
            resolve,
        )
        .map_err(|e| match e {
            NoStatement::Error(e) => e,
            NoStatement::Uncovered => anyhow::anyhow!(missing_document(
                &entries,
                file,
                path,
                &record,
                args.account.as_deref()
            )),
        })?;
        evidence[i] = Ok(record.to_evidence());
        options.account = Some(index.statements[i].account.clone());
        Some(index.statements[i].link.clone())
    } else {
        None
    };

    let feed = match &args.feed {
        Some(path) => {
            super::InputNotFound::check(path)?;
            let window = read_feed_window(path)?;
            // Each account's window is its own earliest posted date. No
            // shape the reader accepts records the request window
            // (`start-date`), so none is ever `RequestWindow` yet.
            let windows = window
                .accounts
                .iter()
                .filter_map(|(id, own)| {
                    own.earliest_posted.map(|start| {
                        (
                            id.clone(),
                            FeedWindowStart {
                                start,
                                source: WindowSource::EarliestTransaction,
                            },
                        )
                    })
                })
                .collect();
            Some(FeedCoverage {
                start: window.earliest_posted,
                account_ids: window.account_ids,
                windows,
            })
        }
        None => None,
    };

    let mut report = settlement::verify(
        &entries,
        &balance_view,
        &index,
        &evidence,
        feed.as_ref(),
        &options,
    );
    fill_locations(&mut report, &ledger, file);
    check_pdfs(&mut report, &index, &ledger, &validation_options);
    report
        .warnings
        .extend(discovered_twice(&index, &ledger, file, &resolve));
    for w in &mut report.warnings {
        w.location = location(&ledger, &ledger_base(&ledger, file), w.index);
    }

    Ok(Verified {
        ledger,
        report,
        statement,
    })
}

/// Why no statement document stands for a `--statement` file.
enum NoStatement {
    /// No document covers the record's period: the user must add one.
    Uncovered,
    /// Anything else.
    Error(anyhow::Error),
}

/// The refusal for a `--statement` record no `document` covers, naming the
/// directive to add: the record's period, its file, and the account
/// (`--account`, else the one whose `open` maps the record's `SimpleFIN`
/// account id). The link is a suggestion; any unique link will do.
fn missing_document(
    entries: &[&Directive],
    ledger: &Path,
    path: &Path,
    record: &StatementRecord,
    account: Option<&str>,
) -> String {
    let account = account.map(str::to_string).or_else(|| {
        entries.iter().find_map(|d| match d {
            Directive::Open(o)
                if record.account.source == "simplefin"
                    && matches!(
                        o.meta.get(settlement::SIMPLEFIN_ID_KEY),
                        Some(rustledger_core::MetaValue::String(id)) if *id == record.account.account
                    ) =>
            {
                Some(o.account.as_str().to_string())
            }
            _ => None,
        })
    });
    let base = ledger.parent().unwrap_or_else(|| Path::new(""));
    let shown = path.strip_prefix(base).unwrap_or(path);
    let leaf = account
        .as_deref()
        .and_then(|a| a.rsplit(':').next())
        .unwrap_or("account")
        .to_lowercase();
    format!(
        "no statement{} covers {} to {}; declare it first, for example with a `document` (a `custom \"{}\"` works too):\n\n  {} document {} \"{}\" ^stmt-{leaf}-{}\n    {}: {}\n",
        account
            .as_deref()
            .map(|a| format!(" of {a}"))
            .unwrap_or_default(),
        record.period.start,
        record.period.end,
        settlement::CUSTOM_STATEMENT_TYPE,
        record.period.end,
        account.as_deref().unwrap_or("<ACCOUNT>"),
        shown.display(),
        record.period.end.strftime("%Y-%m"),
        settlement::STATEMENT_START_KEY,
        record.period.start,
    )
}

/// The statement `--statement <path>` stands for: the document whose file
/// is `path`, else the one statement (of `account`, when given) with the
/// record's period.
fn statement_for_file(
    statements: &[StatementDoc],
    path: &Path,
    record: &StatementRecord,
    account: Option<&str>,
    resolve: impl Fn(&StatementDoc) -> Option<PathBuf>,
) -> Result<usize, NoStatement> {
    let wanted = std::fs::canonicalize(path)
        .with_context(|| format!("cannot resolve {}", path.display()))
        .map_err(NoStatement::Error)?;
    let in_scope = |s: &StatementDoc| account.is_none_or(|a| s.account == a);
    if let Some(i) = statements.iter().position(|s| {
        in_scope(s)
            && resolve(s)
                .and_then(|p| std::fs::canonicalize(p).ok())
                .is_some_and(|p| p == wanted)
    }) {
        return Ok(i);
    }
    let by_period: Vec<usize> = statements
        .iter()
        .enumerate()
        .filter(|(_, s)| {
            in_scope(s) && s.start == record.period.start && s.end == record.period.end
        })
        .map(|(i, _)| i)
        .collect();
    match by_period.as_slice() {
        [i] => Ok(*i),
        [] => Err(NoStatement::Uncovered),
        _ => Err(NoStatement::Error(anyhow::anyhow!(
            "{} statements cover {} to {}; choose one with --account",
            by_period.len(),
            record.period.start,
            record.period.end
        ))),
    }
}

/// Why a statement document's file could not be used, without its
/// resolved path (the report already names the document's own path).
fn describe_record_error(e: &StatementRecordError) -> String {
    match e {
        StatementRecordError::UnsupportedType { kind, .. } => format!(
            "unsupported statement file type: {kind}; only statement-record JSON files are supported for now"
        ),
        StatementRecordError::Io { source, .. } => {
            format!("cannot read the statement file: {source}")
        }
        StatementRecordError::Invalid { message, .. } => {
            format!("not a valid statement record: {message}")
        }
    }
}

/// Whether each custom statement's PDF exists (`rledger-statement-pdf:`,
/// resolved like a `document` path). Reported, not failed: decision 46's
/// required-or-optional policy is not implemented yet.
fn check_pdfs(
    report: &mut VerifyReport,
    index: &settlement::StatementIndex,
    ledger: &Ledger,
    options: &rustledger_validate::ValidationOptions,
) {
    for s in report
        .accounts
        .iter_mut()
        .flat_map(|a| a.statements.iter_mut())
    {
        let (Some(pdf), Some(stmt)) = (s.pdf.as_deref(), index.by_link(&s.link)) else {
            continue;
        };
        let resolved = rustledger_validate::resolve_document_path(
            pdf,
            Some(ledger.directives[stmt.index].file_id),
            options,
        );
        s.pdf_present = Some(resolved.is_some_and(|p| p.exists()));
    }
}

/// Decision 57: a statement `document` whose file lies inside an
/// `option "documents"` folder may be discovered by Beancount as a second
/// `document`. Warn, and say how to fix it.
fn discovered_twice(
    index: &settlement::StatementIndex,
    ledger: &Ledger,
    file: &Path,
    resolve: &dyn Fn(&StatementDoc) -> Option<PathBuf>,
) -> Vec<settlement::DocumentProblem> {
    let base = ledger_base(ledger, file);
    let roots: Vec<PathBuf> =
        rustledger_loader::resolve_document_dirs(&ledger.options.documents, Some(&base))
            .into_iter()
            .filter_map(|r| std::fs::canonicalize(r).ok())
            .collect();
    if roots.is_empty() {
        return Vec::new();
    }
    index
        .statements
        .iter()
        .filter(|s| index.form(s) == settlement::StatementForm::Document)
        .filter_map(|s| {
            let path = std::fs::canonicalize(resolve(s)?).ok()?;
            roots.iter().any(|r| path.starts_with(r)).then(|| settlement::DocumentProblem {
                index: s.index,
                location: None,
                account: s.account.clone(),
                message: format!(
                    "the statement file {} is referenced by this `document` and also lies inside an `option \"documents\"` folder, so Beancount may discover it as a second `document`; move the file out of that folder, or drop this `document` and declare the statement with `custom \"{}\"` instead",
                    s.path,
                    settlement::CUSTOM_STATEMENT_TYPE
                ),
            })
        })
        .collect()
}

/// The directory of the main ledger file.
fn ledger_base(ledger: &Ledger, file: &Path) -> PathBuf {
    let main = ledger
        .source_map
        .files()
        .first()
        .map_or_else(|| file.to_path_buf(), |f| f.path.clone());
    main.parent().map(Path::to_path_buf).unwrap_or_default()
}

/// `file:line` of directive `index`, the file relative to the ledger's
/// directory where it is under it.
fn location(ledger: &Ledger, base: &Path, index: usize) -> Option<String> {
    let spanned = ledger.directives.get(index)?;
    let file = ledger.source_map.get(usize::from(spanned.file_id))?;
    let (line, _) = file.line_col(spanned.span.start());
    let path = file.path.strip_prefix(base).unwrap_or(&file.path);
    Some(format!("{}:{line}", path.display()))
}

fn fill_locations(report: &mut VerifyReport, ledger: &Ledger, file: &Path) {
    let main = ledger
        .source_map
        .files()
        .first()
        .map_or_else(|| file.to_path_buf(), |f| f.path.clone());
    let base = main.parent().unwrap_or_else(|| Path::new(""));
    let fill = |e: &mut EntryRef| e.location = location(ledger, base, e.index);
    for p in &mut report.problems {
        p.location = location(ledger, base, p.index);
    }
    for account in &mut report.accounts {
        for s in &mut account.statements {
            s.matched.iter_mut().for_each(|m| fill(&mut m.entry));
            s.extra.iter_mut().for_each(fill);
            s.not_covered.iter_mut().for_each(fill);
            for n in &mut s.near_misses {
                fill(&mut n.entry);
            }
            s.by_sum.iter_mut().for_each(fill);
            for g in &mut s.ambiguous {
                g.entries.iter_mut().for_each(fill);
            }
        }
    }
}

/// The text report, headed `title`.
pub(crate) fn write_text<W: Write>(
    out: &mut W,
    report: &VerifyReport,
    title: &str,
) -> std::io::Result<()> {
    let statements: usize = report.accounts.iter().map(|a| a.statements.len()).sum();
    let settle: usize = report
        .accounts
        .iter()
        .flat_map(|a| &a.statements)
        .filter(|s| s.would_settle)
        .count();
    // No feed date here: each account's own feed window is on its `feed:`
    // line, and the earliest date of the whole feed said nothing about any
    // one account (finding 12). The JSON keeps `feed_start`.
    writeln!(
        out,
        "{title}: date tolerance {} days",
        report.date_tolerance_days
    )?;
    for w in &report.warnings {
        writeln!(
            out,
            "\nwarning: {}: {}: {}",
            w.location.as_deref().unwrap_or("?"),
            w.account,
            w.message
        )?;
    }
    for p in &report.problems {
        // A declaration too malformed to name its account has none to print.
        let account = if p.account.is_empty() {
            String::new()
        } else {
            format!("{}: ", p.account)
        };
        writeln!(
            out,
            "\nproblem: {}: {account}{}",
            p.location.as_deref().unwrap_or("?"),
            p.message
        )?;
    }
    for account in &report.accounts {
        write_account(out, account)?;
    }
    writeln!(out)?;
    if statements == 0 {
        writeln!(out, "No statement to verify.")?;
    } else {
        writeln!(
            out,
            "{settle} of {statements} statement(s) would settle; {}.",
            if report.ok {
                "everything verifies".to_string()
            } else {
                let failing = report.accounts.iter().filter(|a| !a.ok).count();
                format!("{failing} account(s) do not verify")
            }
        )?;
    }
    Ok(())
}

fn write_account<W: Write>(out: &mut W, a: &AccountReport) -> std::io::Result<()> {
    writeln!(
        out,
        "\n{}  {}",
        a.account,
        if a.ok { "ok" } else { "DOES NOT VERIFY" }
    )?;
    let s = &a.status;
    writeln!(
        out,
        "  entries: {} settled, {} provisional, {} unaccounted ({} before the first statement)",
        s.settled, s.provisional, s.unaccounted, s.before_statements
    )?;
    if a.statements.is_empty() {
        writeln!(out, "  no statement documents")?;
    }
    for stmt in &a.statements {
        write_statement(out, stmt)?;
    }
    for issue in &a.chain {
        match issue {
            ChainIssue::Gap {
                after,
                before,
                from,
                to,
            } => writeln!(
                out,
                "  chain: gap {from}..{to} between ^{after} and ^{before} (missing statement?)"
            )?,
            ChainIssue::Overlap { first, second } => {
                writeln!(out, "  chain: ^{first} and ^{second} overlap")?;
            }
            ChainIssue::OpeningMismatch {
                statement,
                commodity,
                previous,
                expected,
                actual,
                difference,
            } => {
                writeln!(
                    out,
                    "  chain: ^{statement} opens at {actual} {commodity}, ^{previous} closed at {expected} {commodity} (difference {difference})"
                )?;
            }
        }
    }
    match &a.feed {
        Some(FeedCheck::Covered { window }) => writeln!(
            out,
            "  feed: reaches the last statement (window from {}, {})",
            window.start,
            window.source.describe()
        )?,
        Some(check @ FeedCheck::Gap { from, to, window }) if check.fails() => writeln!(
            out,
            "  feed: gap {from}..{to}: neither a statement nor the feed covers these days (window from {}, {})",
            window.start,
            window.source.describe()
        )?,
        // Decision 26: the window only says when the account was last
        // active, so the gap is a warning.
        Some(FeedCheck::Gap { from, to, window }) => writeln!(
            out,
            "  feed: warning: possible gap {from}..{to} (window from {}, {}; a quiet account is normal, so this does not fail)",
            window.start,
            window.source.describe()
        )?,
        Some(FeedCheck::NoTransactions) => writeln!(
            out,
            "  feed: no transactions in feed; gap cannot be bounded"
        )?,
        Some(FeedCheck::NotInFeed) => writeln!(out, "  feed: account not in the feed")?,
        None => {}
    }
    Ok(())
}

fn write_statement<W: Write>(out: &mut W, s: &StatementReport) -> std::io::Result<()> {
    let lines = match s.lines {
        Some(0) => "balance only".to_string(),
        Some(1) => "1 line".to_string(),
        Some(n) => format!("{n} lines"),
        None => "no lines read".to_string(),
    };
    let verdict = if s.would_settle {
        if s.already_linked > 0 {
            format!("would settle ({} entries already linked)", s.already_linked)
        } else {
            "would settle".to_string()
        }
    } else {
        "would NOT settle".to_string()
    };
    let form = match s.declared_by {
        settlement::StatementForm::Document => "",
        settlement::StatementForm::Custom => " [custom]",
    };
    writeln!(
        out,
        "  ^{}{form}  {}..{}  {}  {lines}  {verdict}",
        s.link, s.start, s.end, s.document
    )?;
    if let Some(e) = &s.error {
        writeln!(out, "    error: {e}")?;
    }
    if let Some(pdf) = &s.pdf {
        match s.pdf_present {
            Some(false) => writeln!(out, "    pdf: {pdf} absent (pin not verifiable)")?,
            _ => writeln!(out, "    pdf: {pdf}")?,
        }
    }
    if !s.matched.is_empty() {
        let identical = s.matched.iter().filter(|m| m.interchangeable).count();
        if identical > 0 {
            writeln!(
                out,
                "    matched: {} ({identical} identical lines paired with identical entries; any pairing links the same entries)",
                s.matched.len()
            )?;
        } else {
            writeln!(out, "    matched: {}", s.matched.len())?;
        }
    }
    let line_text = |l: &LineRef| {
        format!(
            "{}  {:>10} {}  {} (statement line {})",
            l.date, l.amount, l.commodity, l.description, l.line
        )
    };
    let entry_text = |e: &EntryRef| {
        format!(
            "{}  {:>10} {}  {}  {}",
            e.date,
            e.amount,
            e.commodity,
            e.description,
            e.location.as_deref().unwrap_or("?")
        )
    };
    for l in &s.missing {
        writeln!(out, "    missing:   {}", line_text(l))?;
    }
    for e in &s.extra {
        writeln!(out, "    extra:     {}", entry_text(e))?;
    }
    for n in &s.near_misses {
        writeln!(
            out,
            "    hint: statement line {} and {} are probably the same transaction, {} days apart \u{2014} raise --date-tolerance or correct the date",
            n.line.line,
            n.entry.location.as_deref().unwrap_or("the extra entry"),
            n.days_apart.abs()
        )?;
    }
    for e in &s.not_covered {
        writeln!(out, "    not covered: {}", entry_text(e))?;
    }
    for g in &s.ambiguous {
        writeln!(
            out,
            "    ambiguous: {} line(s), {} entries:",
            g.lines.len(),
            g.entries.len()
        )?;
        for l in &g.lines {
            writeln!(out, "      line   {}", line_text(l))?;
        }
        for e in &g.entries {
            writeln!(out, "      entry  {}", entry_text(e))?;
        }
    }
    for b in &s.balances {
        if b.holds {
            writeln!(out, "    balance: {} {} holds", b.expected, b.currency)?;
        } else {
            writeln!(
                out,
                "    balance: statement {} {c}, ledger {} {c}, difference {} {c} (tolerance {})",
                b.expected,
                b.actual,
                b.difference,
                b.tolerance,
                c = b.currency
            )?;
        }
    }
    match &s.account_id {
        AccountIdCheck::Agrees { key, id } => {
            writeln!(out, "    account id: {id} agrees with `{key}:`")?;
        }
        AccountIdCheck::Skipped { reason } if s.error.is_none() => {
            writeln!(out, "    account id: not checked, {reason}")?;
        }
        // A mismatch is the error printed above.
        AccountIdCheck::Skipped { .. } | AccountIdCheck::Mismatch { .. } => {}
    }
    for issue in &s.issues {
        writeln!(out, "    issue: {issue}")?;
    }
    for m in &s.missing_closing {
        write_missing_closing(out, m)?;
    }
    Ok(())
}

/// What to add for a missing closing assertion, ready to paste.
fn write_missing_closing<W: Write>(out: &mut W, m: &MissingClosing) -> std::io::Result<()> {
    let key = settlement::STATEMENT_BALANCE_KEY;
    if m.unnamed {
        return writeln!(
            out,
            "    to add: `{key}: \"{}\"` on the {} balance assertion of {}",
            m.link, m.date, m.account
        );
    }
    let amount = match (&m.amount, &m.currency) {
        (Some(a), Some(c)) => format!("{a} {c}"),
        _ => "<closing balance> <currency>".to_string(),
    };
    writeln!(out, "    to add:")?;
    writeln!(out, "      {} balance {}  {amount}", m.date, m.account)?;
    writeln!(out, "        {key}: \"{}\"", m.link)
}
