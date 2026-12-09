//! rledger query - Query beancount files with BQL.
//!
//! This is the primary rustledger command for querying ledgers.
//! For backwards compatibility with Python beancount, `bean-query` is also available.
//!
//! # Usage
//!
//! ```bash
//! rledger query ledger.beancount "SELECT account, SUM(position) GROUP BY account"
//! rledger query ledger.beancount -F query.bql
//! rledger query ledger.beancount < query.bql  # stdin, read whole as one query
//! rledger query ledger.beancount  # Interactive mode (stdin is a terminal)
//! ```

mod interactive;
mod output;
mod text;

use crate::cmd::completions::ShellType;
use anyhow::{Context, Result};
use clap::Parser;
use rustledger_booking::merge_with_padding_spanned;
use rustledger_core::DisplayContext;
use rustledger_loader::LoadOptions;
use rustledger_validate::is_advisory_only_code;
use std::fs;
use std::io::{self, IsTerminal, Read};
use std::path::PathBuf;
/// System tables available in BQL queries (prefixed with #).
const SYSTEM_TABLES: &[&str] = &[
    "#accounts",
    "#balances",
    "#commodities",
    "#documents",
    "#entries",
    "#events",
    "#notes",
    "#postings",
    "#prices",
    "#transactions",
];

/// Query beancount files with BQL.
#[derive(Parser, Debug)]
#[command(name = "query")]
#[command(author, version = crate::VERSION, about, long_about = None)]
pub struct Args {
    /// The beancount file to query (uses config default if not specified)
    #[arg(value_name = "FILE")]
    pub file: Option<PathBuf>,

    /// Generate shell completions and exit
    #[arg(long, value_name = "SHELL", hide = true)]
    pub generate_completions: Option<ShellType>,

    /// BQL query to execute (if not provided: read from stdin when stdin is
    /// not a terminal, otherwise enters interactive mode)
    #[arg(value_name = "QUERY", trailing_var_arg = true, num_args = 0..)]
    pub query: Vec<String>,

    /// Read query from file
    #[arg(short = 'F', long = "query-file", value_name = "QUERY_FILE")]
    pub query_file: Option<PathBuf>,

    /// Output file (default: stdout)
    #[arg(short = 'o', long, value_name = "OUTPUT_FILE")]
    pub output: Option<PathBuf>,

    /// Output format (text, csv, json, beancount)
    #[arg(short = 'f', long)]
    pub format: Option<OutputFormat>,

    /// Numberify output (remove currencies, output raw numbers)
    #[arg(short = 'm', long)]
    pub numberify: bool,

    /// Do not report ledger validation errors on load
    #[arg(short = 'q', long = "no-errors")]
    pub no_errors: bool,

    /// Show verbose output
    #[arg(short, long)]
    pub verbose: bool,

    /// Disable the on-disk parse cache (always re-parse)
    #[arg(long = "no-cache")]
    pub no_cache: bool,
}

/// Output format for query results.
#[derive(Debug, Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum OutputFormat {
    /// Plain text output (default).
    Text,
    /// CSV output.
    Csv,
    /// JSON output.
    Json,
    /// Beancount directive output.
    Beancount,
}

impl From<OutputFormat> for rustledger_core::OutputSurface {
    /// Which consumer each query output format is written for.
    ///
    /// Exhaustive on purpose: a new output format must state whether it is
    /// read by a person, parsed by a program, or ledger text, rather than
    /// silently inheriting whatever the previous arm did (#1892).
    fn from(f: OutputFormat) -> Self {
        match f {
            OutputFormat::Text => Self::Human,
            OutputFormat::Csv | OutputFormat::Json => Self::Machine,
            OutputFormat::Beancount => Self::LedgerText,
        }
    }
}

impl std::fmt::Display for OutputFormat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Text => write!(f, "text"),
            Self::Csv => write!(f, "csv"),
            Self::Json => write!(f, "json"),
            Self::Beancount => write!(f, "beancount"),
        }
    }
}

/// Run the query command, writing results to stdout.
///
/// Thin wrapper over [`run_with_writer`] for the synchronous `rledger`
/// binary. Batch queries (a query string or `--query-file`) stream their
/// output through the writer; the interactive REPL still uses stdout
/// directly since it has no agent-native equivalent.
pub fn run(args: &Args) -> Result<()> {
    // Buffered: stdout is line-buffered, so a table went out one `write` per
    // line, and each of the writers' small writes went through the line
    // buffer's newline search. Flushed before an error is returned, so what
    // was written still precedes the error message. The REPL writes to
    // stdout itself, leaving this buffer empty.
    //
    // The loaded ledger is left to the process exit (see `query`): the
    // `rledger` binary returns from `main` right after this.
    let mut stdout = io::BufWriter::new(io::stdout());
    let result = query(args, &mut stdout, None, &mut io::stderr(), true);
    let flushed = io::Write::flush(&mut stdout);
    result?;
    Ok(flushed?)
}

/// Run the query command with the given arguments, writing batch query
/// results to `out`.
///
/// A `--output` file still takes precedence over `out`, and interactive
/// mode (no query text) is unchanged.
///
/// The ledger's diagnostics go to `diagnostics` when one is given, one
/// record per diagnostic, and otherwise to `err` as the lines `bean-query`
/// prints. `err` also receives the `--verbose` progress lines. `rledger`
/// passes `None` and the process's stderr; `ag-rledger` passes its own
/// sinks, because it emits a single JSON envelope and the process's stderr
/// is not part of it. Written straight to stderr, an agent reading the
/// envelope saw a clean result for a ledger with a failing balance (#2546).
pub fn run_with_writer<W: io::Write>(
    args: &Args,
    out: &mut W,
    diagnostics: Option<&mut dyn crate::cmd::report_cmd::Diagnostics>,
    err: &mut dyn io::Write,
) -> Result<()> {
    query(args, out, diagnostics, err, false)
}

/// [`run_with_writer`], which also leaves the loaded ledger and the query's
/// state to the process exit when `at_exit` and a batch query succeeded.
///
/// Freeing them walks every directive just before the process exits and
/// hands the same memory back to the OS. They are plain owned data (the
/// directives, the source map, the executor's tables), nothing with a `Drop`
/// that acts outside the process's memory, and they are forgotten only after
/// the results are written and `out` is flushed; a `--output` file is
/// flushed and closed before. Only `run` (the `rledger` binary) sets it, as
/// `rledger check` does (see `check::run`); `ag-rledger`, tests and the REPL
/// free as before.
fn query<W: io::Write>(
    args: &Args,
    out: &mut W,
    diagnostics: Option<&mut dyn crate::cmd::report_cmd::Diagnostics>,
    err: &mut dyn io::Write,
    at_exit: bool,
) -> Result<()> {
    // File is required (the --generate-completions flag is only for standalone bean-query)
    let Some(file) = args.file.as_ref() else {
        anyhow::bail!("FILE is required");
    };

    // A missing input exits 2 in every command (#3240).
    crate::cmd::InputNotFound::check(file)?;

    // Load and fully process the file (parse → book → plugins).
    // Validation is ON. It is what computes `#balances.discrepancy` -- the
    // balance checker's difference per failing assertion, which cannot be
    // derived from the directive (#2180). Measured at load-dominated cost:
    // on the largest corpus file a full query runs in the same ~0.1s either
    // way. Diagnostics go to stderr, so stdout is byte-identical, and
    // bean-query likewise reports a failing assertion before its results.
    let options = LoadOptions {
        validate: true,
        plugin_max_time_secs: crate::plugin_budget::max_time_secs(),
        plugin_max_memory_mb: crate::plugin_budget::max_memory_mb(),
        // BQL answers and the `code: message` diagnostics below never read
        // the source text (snippets are `check`'s job), and the text of a
        // large ledger dwarfs everything else a query holds (173 MB on the
        // 1M-beancount workload). Error locations are resolved while the
        // text is still held, so `LedgerError` locations stay exact even
        // with the text dropped.
        retain_source_text: false,
        ..Default::default()
    };

    // Parse via the shared on-disk cache: `parse()` dominates load cost
    // and is identical run-to-run for an unchanged file, so a repeated
    // `query` (or a `query` after `check`/`report`) skips the parse. The
    // cached `LoadResult` is the parsed (pre-booking) stream with a
    // rebuilt display context (`CacheEntry::into_load_result`), so
    // booking and the display-context-dependent BQL output below are
    // identical to the uncached path. Disable with `--no-cache` or
    // `BEANCOUNT_DISABLE_LOAD_CACHE`.
    let (raw, _from_cache) =
        crate::cmd::loadcache::load_result_cached(file, args.no_cache, args.verbose, true, err)?;
    // Deliberate deviation from bean-query (#1908): see `bail_on_load_errors`.
    crate::cmd::loadcache::bail_on_load_errors(&raw, file)?;
    let ledger = rustledger_loader::process(raw, &options)
        .with_context(|| format!("failed to load {}", file.display()))?;

    // A booking failure leaves directives unbooked in this same stream; every
    // figure below would be derived from them.
    //
    // OUTSIDE the `--no-errors` guard, which Copilot caught this sitting
    // inside. `--no-errors` suppresses the printing of diagnostics; it is not
    // permission to compute figures from a ledger that did not book. Nested,
    // `rledger query --no-errors x.beancount BALANCES` returned the dangling
    // `-5 AAPL` row and exited 0 — the exact bug this change exists to fix,
    // reachable through a flag about verbosity.
    crate::cmd::loadcache::bail_on_booking_errors(&ledger, file)?;

    // Report diagnostics to stderr (matching bean-query behavior), then
    // continue with the directives that loaded rather than bailing.
    //
    // The option diagnostics (E7001 unknown option, E7002 bad value, ...) come
    // first, as in `check` and bean-query. They live on `options.warnings`,
    // not `errors`, so this loop never printed them: a misspelled option was
    // reported by `check` and bean-query and passed over in silence here.
    //
    // Advisory-only codes are skipped, as `check` skips them: beancount does
    // not flag closing an account that still holds a balance (E1004), so
    // bean-query prints nothing for it. They are `rledger lint`'s to report.
    // #2238 turned validation on here without this skip, so `query` printed
    // an E1004 that `check` and bean-query both stay silent on.
    // The option diagnostics go through the loader's canonical mapping, so
    // each carries its option's file and line, as in `check` (#2925).
    let option_errors = rustledger_loader::option_warnings_to_errors(&ledger.options.warnings);
    let reported: Vec<(&str, &str, Option<(String, usize)>)> = option_errors
        .iter()
        .map(|e| {
            let site = e
                .location
                .as_ref()
                .map(|loc| (loc.file.display().to_string(), loc.line));
            (e.code.as_str(), e.message.as_str(), site)
        })
        .chain(
            ledger
                .errors
                .iter()
                .filter(|err| !is_advisory_only_code(&err.code))
                .map(|err| (err.code.as_str(), err.message.as_str(), None)),
        )
        .collect();
    if !reported.is_empty() && !args.no_errors {
        if let Some(sink) = diagnostics {
            for (code, message, site) in reported {
                let (file, line) = site.unzip();
                sink.emit(crate::cmd::report_cmd::Diagnostic {
                    code: Some(code.to_string()),
                    file,
                    line,
                    ..crate::cmd::report_cmd::Diagnostic::message(message)
                });
            }
        } else {
            // A failed write to the diagnostics stream must not cost the
            // reader the query's results.
            for (code, message, site) in reported {
                let location = site.map_or_else(String::new, |(file, line)| {
                    format!(
                        "{}:{line}: ",
                        rustledger_plugin::escape_untrusted_line(&file)
                    )
                });
                // A message quotes the ledger's option keys and values, and a
                // terminal reads this line, so it is escaped as
                // `Diagnostic::to_line` escapes the sink's (#2538).
                let message = rustledger_plugin::escape_untrusted_text(message);
                let _ = writeln!(err, "{location}{code}: {message}");
            }
            let _ = writeln!(err);
        }
    }

    // Merge pad-synthesized transactions into the directive stream
    // (BQL is a balance-computing consumer). The span-preserving variant keeps
    // each directive's source `Spanned` wrapper so the query engine can resolve
    // the `filename`/`lineno` columns (a pad-synthesized transaction is located
    // at its `pad` and its postings at the `balance`, as beancount locates
    // them, #2825). `merge_with_padding_spanned` preserves
    // the original Pad directives in the output so `FROM #entries WHERE type =
    // 'pad'` audits still enumerate them, AND handles multi-pad shadowing
    // (#1300) correctly by construction via `process_pads`.
    // The ledger's padding (`Options::padding`): none in raw mode unless the
    // file declares `beancount.ops.pad`, as bean-query pads none (#3239).
    let directives = padded_directives(&ledger.directives, ledger.options.padding());

    // Source map + display context from the loaded ledger (used for source-
    // location columns and number formatting respectively).
    let source_map = ledger.source_map;
    let display_context = ledger.display_context;

    if args.verbose {
        let _ = writeln!(err, "Loaded {} directives", directives.len());
    }

    // The QUERY positional is `trailing_var_arg` (so an unquoted query works),
    // which means a flag placed *after* the query is captured as a query token
    // rather than parsed as a flag. Catch that early with an actionable error
    // instead of a baffling "unexpected token"/"column not found" from the BQL
    // parser. Only a long flag (`--format`) or a bare short flag (exactly `-`
    // plus one letter, e.g. `-m`) is treated as misplaced; `-5` (a negative
    // number) and `-number` (BQL unary negation of a column) are left alone.
    if let Some(flag) = args.query.iter().find(|t| {
        t.starts_with("--")
            || (t.len() == 2 && t.starts_with('-') && t.as_bytes()[1].is_ascii_alphabetic())
    }) {
        anyhow::bail!(
            "'{flag}' looks like a command-line flag but was parsed as part of the query.\n  \
             Flags must come before the query, e.g. `rledger query <file> {flag} … \"<query>\"`."
        );
    }

    // Determine query source
    let balance_discrepancies = ledger.balance_discrepancies.clone();

    // One settings value for both modes, built from the loaded ledger.
    let settings = ShellSettings::from_args(
        args,
        display_context,
        ledger.options.to_account_types(),
        ledger.booking_method,
        rustledger_query::executor::SummaryAccounts::from_options(&ledger.options),
        balance_discrepancies,
    );

    let query_str = if !args.query.is_empty() {
        args.query.join(" ")
    } else if let Some(ref query_file) = args.query_file {
        fs::read_to_string(query_file)
            .with_context(|| format!("failed to read query file {}", query_file.display()))?
    } else if !io::stdin().is_terminal() {
        // Piped or redirected stdin is ONE query, read whole, as bean-query
        // reads it (`query = sys.stdin.read()` when stdin is not a TTY). It
        // went to the interactive shell, which ran it line by line, so a
        // query spread over lines failed or ran in pieces (#2578).
        let mut query = String::new();
        io::stdin()
            .read_to_string(&mut query)
            .context("failed to read the query from stdin")?;
        // Nothing but whitespace and comments is no query: bean-query's
        // shell does nothing with an empty line, and neither does this.
        if rustledger_query::parser::strip_comments(&query)
            .is_ok_and(|stripped| stripped.trim().is_empty())
        {
            return Ok(());
        }
        query
    } else {
        // Interactive mode: a terminal, and no query given.
        return interactive::run_interactive(file, &directives, &source_map, settings);
    };

    // Batch query: no pager (matching Python bean-query behavior).
    // Pager is only used in interactive REPL mode.
    let mut executor = output::session_executor(&directives, &source_map, &settings);
    let result = if let Some(ref output_path) = settings.output_file {
        let file = fs::File::create(output_path)
            .with_context(|| format!("failed to create output file {}", output_path.display()))?;
        // Unbuffered, a table was one `write` syscall per cell and padding run.
        let mut file = io::BufWriter::new(file);
        let result = output::execute_query(&query_str, &mut executor, &settings, &mut file);
        let flushed = io::Write::flush(&mut file)
            .with_context(|| format!("failed to write output file {}", output_path.display()));
        result?;
        flushed
    } else {
        output::execute_query(&query_str, &mut executor, &settings, out)
    };
    if at_exit && result.is_ok() {
        // `run` flushes `out` again, which by then has nothing to write.
        out.flush()?;
        std::mem::forget(executor);
        std::mem::forget(directives);
        std::mem::forget(source_map);
        std::mem::forget(settings);
        std::mem::forget(ledger.directives);
    }
    result
}

/// The directives BQL reads: the ledger's, with the pad-synthesized
/// transactions merged in by [`merge_with_padding_spanned`].
///
/// Borrowed when that merge would return the ledger unchanged, which is a
/// ledger already in date order with no `pad` directive or no padding
/// inserted (`padding`, raw mode): every padding transaction comes from a
/// `pad` (`PadResult::padding_origins` locates each
/// one at its pad), and the merge's date sort leaves a date-ordered stream as
/// it is. The merge itself always copies every directive, about 5% of a
/// query on a 10k-transaction ledger, to hand back that same stream. Any
/// ledger outside this case still goes through the merge.
fn padded_directives(
    directives: &[rustledger_core::Spanned<rustledger_core::Directive>],
    padding: rustledger_booking::Padding,
) -> std::borrow::Cow<'_, [rustledger_core::Spanned<rustledger_core::Directive>]> {
    let pads = padding.is_inserted()
        && directives
            .iter()
            .any(|s| matches!(s.value, rustledger_core::Directive::Pad(_)));
    if !pads && directives.is_sorted_by_key(|s| s.value.date()) {
        return std::borrow::Cow::Borrowed(directives);
    }
    std::borrow::Cow::Owned(merge_with_padding_spanned(directives, padding))
}

/// Shell settings for query output and interactive mode.
struct ShellSettings {
    format: OutputFormat,
    numberify: bool,
    pager: bool,
    output_file: Option<PathBuf>,
    display_context: DisplayContext,
    /// Config-aware account types from the loaded ledger (L5: `POSSIGN` /
    /// `ACCOUNT_SORTKEY` must honor `name_*` renames like beanquery).
    account_types: rustledger_core::AccountTypes,
    /// The ledger's effective booking method, the default `BALANCES` and
    /// `account_balance` realize with (#2386).
    booking_method: rustledger_core::BookingMethod,
    /// The ledger's `account_previous_*` accounts, which `FROM ... OPEN ON`
    /// summarizes into (#2401).
    summary_accounts: rustledger_query::executor::SummaryAccounts,
    /// The balance checker's computed difference per FAILING assertion, from
    /// the validating load. Backs `#balances.discrepancy`.
    balance_discrepancies: Vec<rustledger_loader::BalanceDiscrepancy>,
}

impl ShellSettings {
    fn from_args(
        args: &Args,
        display_context: DisplayContext,
        account_types: rustledger_core::AccountTypes,
        booking_method: rustledger_core::BookingMethod,
        summary_accounts: rustledger_query::executor::SummaryAccounts,
        balance_discrepancies: Vec<rustledger_loader::BalanceDiscrepancy>,
    ) -> Self {
        Self {
            format: args.format.unwrap_or(OutputFormat::Text),
            numberify: args.numberify,
            pager: true,
            output_file: args.output.clone(),
            display_context,
            account_types,
            booking_method,
            summary_accounts,
            balance_discrepancies,
        }
    }
}

impl OutputFormat {
    /// Parse from a string (for config file values).
    #[must_use]
    pub fn from_str_config(s: &str) -> Option<Self> {
        match s.to_lowercase().as_str() {
            "text" => Some(Self::Text),
            "csv" => Some(Self::Csv),
            "json" => Some(Self::Json),
            "beancount" => Some(Self::Beancount),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn directives(source: &str) -> Vec<rustledger_core::Spanned<rustledger_core::Directive>> {
        let parsed = rustledger_parser::parse(source);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        parsed.directives
    }

    const NO_PAD: &str = "2024-01-01 open Assets:Bank\n2024-01-01 open Equity:Opening\n\
        2024-01-02 * \"x\"\n  Assets:Bank  10 USD\n  Equity:Opening\n\
        2024-01-03 balance Assets:Bank 10 USD\n";
    const PAD: &str = "2024-01-01 open Assets:Bank\n2024-01-01 open Equity:Opening\n\
        2024-01-01 pad Assets:Bank Equity:Opening\n\
        2024-01-03 balance Assets:Bank 10 USD\n";
    const OUT_OF_ORDER: &str = "2024-01-03 balance Assets:Bank 0 USD\n\
        2024-01-01 open Assets:Bank\n";

    #[test]
    fn test_padded_directives_matches_the_merge() {
        let raw = rustledger_booking::Padding::new(
            rustledger_booking::DEFAULT_TOLERANCE_MULTIPLIER,
            false,
        );
        for padding in [rustledger_booking::Padding::DEFAULT, raw] {
            for source in [NO_PAD, PAD, OUT_OF_ORDER] {
                let input = directives(source);
                assert_eq!(
                    &*padded_directives(&input, padding),
                    merge_with_padding_spanned(&input, padding).as_slice(),
                    "{source}"
                );
            }
        }
    }

    #[test]
    fn test_padded_directives_borrows_a_ledger_without_pads() {
        let tolerance = rustledger_booking::Padding::DEFAULT;
        let input = directives(NO_PAD);
        assert!(matches!(
            padded_directives(&input, tolerance),
            std::borrow::Cow::Borrowed(_)
        ));
        let input = directives(PAD);
        let merged = padded_directives(&input, tolerance);
        assert!(matches!(merged, std::borrow::Cow::Owned(_)));
        assert_eq!(merged.len(), input.len() + 1, "the pad's transaction");
        // Raw mode inserts no padding (#3239): borrowed, pads and all.
        let raw = rustledger_booking::Padding::new(
            rustledger_booking::DEFAULT_TOLERANCE_MULTIPLIER,
            false,
        );
        assert!(matches!(
            padded_directives(&input, raw),
            std::borrow::Cow::Borrowed(_)
        ));
    }

    /// `run` leaves the ledger to the process exit; what a batch query writes
    /// is what `run_with_writer`, which frees it, writes.
    #[test]
    fn test_query_at_exit_matches_run_with_writer() {
        use std::io::Write as _;
        let mut f = tempfile::Builder::new()
            .suffix(".beancount")
            .tempfile()
            .unwrap();
        // A pad, so BQL reads a merged copy, and a failing balance, so a
        // diagnostic goes to `err`.
        f.write_all(PAD.as_bytes()).unwrap();
        f.write_all(b"2024-01-04 balance Assets:Bank 11 USD\n")
            .unwrap();
        f.flush().unwrap();
        let path = f.path().to_str().unwrap();
        for extra in [&[][..], &["-f", "csv"], &["-f", "json"]] {
            let mut argv = vec!["query", "--no-cache", path];
            argv.extend_from_slice(extra);
            argv.push("SELECT date, account, position, balance");
            let args = Args::parse_from(argv);
            let run = |at_exit| {
                let (mut out, mut err) = (Vec::new(), Vec::new());
                let result = query(&args, &mut out, None, &mut err, at_exit);
                (result.map_err(|e| format!("{e:#}")), out, err)
            };
            let (result, out, err) = run(true);
            assert!(result.is_ok(), "{result:?}");
            assert!(!out.is_empty() && !err.is_empty(), "{extra:?}");
            assert_eq!((result, out, err), run(false), "{extra:?}");
        }
    }
}
