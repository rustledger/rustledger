//! rledger report - Generate financial reports from beancount files.
//!
//! This is the primary rustledger command for generating reports.
//! For backwards compatibility with Python beancount, `bean-report` is also available.
//!
//! # Usage
//!
//! ```bash
//! rledger report balances ledger.beancount
//! rledger report income ledger.beancount
//! rledger report ledger.beancount holdings   # the file may also come first
//! ```
//!
//! # Reports
//!
//! - `balances` - Show account balances
//! - `accounts` - List all accounts
//! - `commodities` - List all commodities
//! - `prices` - Show price history
//! - `stats` - Show ledger statistics

// Allow inner helper functions after statements for cleaner report code organization
#![allow(clippy::items_after_statements)]

mod accounts;
mod balances;
mod balsheet;
mod budget;
mod capgains;
mod commodities;
pub mod fava_time;
mod holdings;
mod income;
mod journal;
mod networth;
mod prices;
mod returns;
mod stats;
pub mod window;

pub use window::DateWindow;

use crate::cmd::completions::ShellType;
use anyhow::{Context, Result};
use clap::{Parser, Subcommand};
use rust_decimal::Decimal;
use rustledger_core::{AmountNumberFormat, DisplayContext, NaiveDate, UnitsNumberFormat};
use rustledger_loader::LoadOptions;
use std::cell::RefCell;
use std::io;
use std::path::PathBuf;
/// Generate reports from beancount files.
#[derive(Parser, Debug)]
#[command(name = "report")]
#[command(author, version = crate::VERSION, about, long_about = None)]
pub struct Args {
    /// Generate shell completions and exit
    #[arg(long, value_name = "SHELL", hide = true)]
    generate_completions: Option<ShellType>,

    /// The beancount file to process, before or after the report name
    /// (`rledger report balances FILE` or `rledger report FILE balances`).
    //
    // Not a `///` paragraph: clap prints every doc paragraph in `--help`.
    // Global, so clap accepts it after the report subcommand too: the
    // subcommands take no positionals of their own, so the two orders
    // cannot be confused.
    #[arg(value_name = "FILE", global = true)]
    pub file: Option<PathBuf>,

    /// The report to generate
    #[command(subcommand)]
    pub report: Option<Report>,

    /// Show verbose output
    #[arg(short, long, global = true)]
    pub verbose: bool,

    /// Output format (text, csv, json)
    #[arg(short = 'f', long, global = true)]
    pub format: Option<OutputFormat>,

    /// Disable pager for output
    #[arg(long, global = true)]
    pub no_pager: bool,

    /// Disable the on-disk parse cache (always re-parse)
    #[arg(long = "no-cache", global = true)]
    pub no_cache: bool,
}

/// Output format for reports.
#[derive(Clone, Debug, Default, clap::ValueEnum)]
pub enum OutputFormat {
    /// Plain text output.
    #[default]
    Text,
    /// CSV output.
    Csv,
    /// JSON output.
    Json,
}

impl From<&OutputFormat> for rustledger_core::OutputSurface {
    /// Which consumer each report output format is written for.
    ///
    /// Exhaustive on purpose: a new format must state whether it is read by a
    /// person or parsed by a program (#1892).
    fn from(f: &OutputFormat) -> Self {
        match f {
            OutputFormat::Text => Self::Human,
            OutputFormat::Csv | OutputFormat::Json => Self::Machine,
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
            _ => None,
        }
    }
}

/// Net worth report grouping period.
#[derive(Clone, Copy, Debug, Default, clap::ValueEnum)]
pub enum NetworthPeriod {
    /// Group by calendar day.
    Daily,
    /// Group by ISO week.
    Weekly,
    /// Group by calendar month.
    #[default]
    Monthly,
    /// Group by calendar year.
    Yearly,
}

/// The CLI spelling (clap's name), used for the report heading and the default.
impl std::fmt::Display for NetworthPeriod {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use clap::ValueEnum as _;
        self.to_possible_value()
            .map_or(Ok(()), |p| f.write_str(p.get_name()))
    }
}

/// Available report types.
#[derive(Subcommand, Debug)]
pub enum Report {
    /// Show account balances
    ///
    /// With a window (`--from`/`--to`/`--year`/`--time`), the balances at the
    /// window's end, with earlier activity summarized into opening balances.
    Balances {
        /// Filter to accounts matching this prefix
        #[arg(short, long)]
        account: Option<String>,
        /// The date window (`--from`, `--to`, `--year`, `--time`).
        #[command(flatten)]
        window: DateWindow,
    },
    /// Balance sheet (Assets, Liabilities, Equity)
    ///
    /// With a window, the balance sheet at the window's end.
    #[command(alias = "bal")]
    Balsheet {
        /// The date window (`--from`, `--to`, `--year`, `--time`).
        #[command(flatten)]
        window: DateWindow,
    },
    /// Income statement (Income and Expenses)
    ///
    /// With a window, the income and expenses within it.
    #[command(alias = "is")]
    Income {
        /// The date window (`--from`, `--to`, `--year`, `--time`).
        #[command(flatten)]
        window: DateWindow,
    },
    /// Transaction journal
    ///
    /// With a window, the transactions within it, after one opening-balance
    /// transaction per account carrying in what came before.
    Journal {
        /// Filter to accounts matching this prefix
        #[arg(short, long)]
        account: Option<String>,
        /// Limit number of entries
        #[arg(short, long)]
        limit: Option<usize>,
        /// Show the running-balance column
        #[arg(long)]
        running: bool,
        /// The date window (`--from`, `--to`, `--year`, `--time`).
        #[command(flatten)]
        window: DateWindow,
    },
    /// Transaction register (the journal with running balances)
    ///
    /// With a window, the transactions within it, after one opening-balance
    /// transaction per account carrying in what came before.
    Register {
        /// Filter to accounts matching this prefix
        #[arg(short, long)]
        account: Option<String>,
        /// Limit number of entries
        #[arg(short, long)]
        limit: Option<usize>,
        /// The date window (`--from`, `--to`, `--year`, `--time`).
        #[command(flatten)]
        window: DateWindow,
    },
    /// Investment holdings with cost basis
    ///
    /// With a window, the holdings at the window's end.
    Holdings {
        /// Filter to accounts matching this prefix
        #[arg(short, long)]
        account: Option<String>,
        /// The date window (`--from`, `--to`, `--year`, `--time`).
        #[command(flatten)]
        window: DateWindow,
    },
    /// Net worth over time
    Networth {
        /// Group by period
        #[arg(short, long, default_value_t = NetworthPeriod::default())]
        period: NetworthPeriod,
        /// Filter to specific currency (e.g., USD, EUR)
        #[arg(short, long)]
        currency: Option<String>,
        /// Filter to accounts matching this prefix
        #[arg(short, long)]
        account: Option<String>,
        /// Hide zero balances
        #[arg(long)]
        no_zero: bool,
    },
    /// List all accounts
    Accounts,
    /// List all commodities/currencies
    Commodities,
    /// Show ledger statistics
    Stats,
    /// Show price entries
    Prices {
        /// Filter to specific commodity
        #[arg(short, long)]
        commodity: Option<String>,
    },
    /// Investment returns (money-weighted / XIRR) for an account scope
    Returns {
        /// Account prefix(es) holding the investment (repeatable). Required;
        /// defines the portfolio boundary, e.g. `Assets:Investments`.
        #[arg(short, long, required = true)]
        investments: Vec<String>,
        /// Account prefix(es) for the investment's income and expenses —
        /// dividends, realized gains, and broker fees (repeatable), e.g.
        /// `Income:Dividends`. These are the P&L generated by the investment,
        /// kept out of the external cash flows.
        #[arg(short = 'n', long)]
        income: Vec<String>,
        /// Reporting currency for the return. Defaults to the ledger's first
        /// `operating_currency` option.
        #[arg(short, long)]
        currency: Option<String>,
        /// Valuation date (the horizon and terminal-value date), `YYYY-MM-DD`.
        /// Defaults to today.
        #[arg(short, long)]
        end: Option<String>,
        /// Add one row per `returns-group:` group (declared on `open`
        /// directives), each an independent sub-portfolio, alongside the
        /// whole-portfolio total. Grouping is opt-in so the default output shape
        /// is unchanged.
        #[arg(long)]
        by_group: bool,
    },
    /// Realized capital gains/losses per tax lot (short vs long term)
    Capgains {
        /// Filter to disposals from accounts under this prefix (default: all).
        #[arg(short, long)]
        account: Option<String>,
        /// Only disposals in this calendar/tax year (`YYYY`).
        #[arg(short, long)]
        year: Option<i32>,
        /// Exclude disposals after this date (`YYYY-MM-DD`).
        #[arg(short, long)]
        end: Option<String>,
        /// Override the long-term threshold with a fixed day count: a lot held
        /// strictly more than this many days is long-term. The default (unset)
        /// uses the calendar rule — long-term when the sale is more than one year
        /// after acquisition — which is leap-year correct (the US "> 1 year" rule),
        /// unlike any fixed day count.
        #[arg(long)]
        long_term_days: Option<i64>,
        /// Add the annualized realized return (IRR) of each closed lot, plus a
        /// pooled IRR per term and currency. This is a **realized-only**
        /// money-weighted return over lots you actually closed; for the
        /// total-portfolio return including what you still hold, use
        /// `report returns`.
        #[arg(long)]
        irr: bool,
    },
    /// Budgeted vs actual spending, from Fava-compatible `custom "budget"` directives
    ///
    /// Without `--to`, the window ends tomorrow, so that it includes today.
    /// Without `--from`, it starts on January 1 of the year `--to` falls in, so
    /// narrowing `--to` narrows the window with it rather than reporting from
    /// January of the CURRENT year against an older `--to`.
    Budget {
        /// Only accounts under this prefix (default: all budgeted accounts).
        #[arg(short, long)]
        account: Option<String>,
        /// The date window (`--from`, `--to`, `--year`, `--time`).
        #[command(flatten)]
        window: DateWindow,
        /// Count spending in subaccounts toward a parent's budget, summing the
        /// parent's own budget with any child budgets. Off by default, matching
        /// Fava: a budget on `Expenses:Food` covers only that exact account.
        #[arg(long)]
        children: bool,
    },
}

/// Run the report command with the given arguments.
///
/// Loads and processes the file FIRST, then — only on a successful load —
/// builds a pager writer (for text output, unless `--no-pager`) or a plain
/// stdout writer and renders into it. The agent-native `ag-rledger` binary
/// instead calls [`run_with_writer`] with its own buffer so it can capture
/// the report.
///
/// Ordering matters: the load must happen before the pager is created.
/// Creating the pager first would flash the alternate screen (and on a
/// failed load, leave the terminal in pager mode with no output) for an
/// existing-but-invalid ledger. By loading first we never spawn the pager
/// unless we actually have a report to show.
pub fn run(
    file: &PathBuf,
    report: &Report,
    verbose: bool,
    format: &OutputFormat,
    no_pager: bool,
    no_cache: bool,
) -> Result<()> {
    // Existence check → load → (only now) create pager → render → finish.
    // Both the load and any render error surface BEFORE the pager exists,
    // so a bad file never flashes the alternate screen.
    let loaded = load(
        file,
        report,
        verbose,
        no_cache,
        &mut DiagnosticsToWriter(io::stderr()),
        &mut io::stderr(),
    )?;

    let use_pager = !no_pager && matches!(format, OutputFormat::Text);
    let pager_cmd = if use_pager {
        crate::config::Config::load()
            .ok()
            .and_then(|l| l.config.output.pager)
    } else {
        None
    };
    let writer = if use_pager {
        crate::pager::create_pager(pager_cmd.as_deref())
    } else {
        crate::pager::PagerWriter::Stdout(io::stdout().lock())
    };

    // Stdout is line-buffered: unbuffered, every line of the report was its
    // own `write` syscall (two, for a line written in pieces). A report's
    // length follows the chart of accounts, not the ledger, so that was a
    // near-fixed ~20 ms of `report balances` on 10,000 transactions and on
    // 100,000 alike. A pager is left unbuffered (capacity 0 writes straight
    // through): it is interactive, and its quit-early handling sees each
    // write as before.
    let capacity = match writer {
        crate::pager::PagerWriter::Stdout(_) => REPORT_BUFFER,
        crate::pager::PagerWriter::Pager { .. } => 0,
    };
    let out = RefCell::new(io::BufWriter::with_capacity(capacity, writer));

    // Always restore the terminal (drop the pager) even if rendering fails,
    // so a write error mid-report doesn't leave the terminal stuck in pager
    // mode.
    let result = // The terminal path sends diagnostics to stderr, where they
    // interleave with the table above them: the sink flushes the report
    // written so far before each one, so the buffer cannot reorder them.
    render(
        &loaded,
        report,
        file,
        format,
        &mut SharedOut(&out),
        &mut DiagnosticsAfterOut {
            out: &out,
            sink: DiagnosticsToWriter(io::stderr()),
        },
    );
    let mut out = out.into_inner();
    // Flushed before `main` prints any error, so a partial report still
    // precedes it. A failed flush is the report's failure only when
    // rendering itself succeeded (a broken pipe is then a silent exit 0).
    let flushed = io::Write::flush(&mut out);
    let (mut writer, _) = out.into_parts();
    writer.finish();
    let result = result.and(flushed.map_err(anyhow::Error::from));
    // The pager has exited and the report is written: leave the loaded
    // directives to the process exit, which the `rledger` binary reaches
    // right after this, instead of freeing them (see `check::run`). They are
    // plain owned data, nothing with a `Drop` that acts outside the process's
    // memory. `run_with_writer` (`ag-rledger`) frees them as before.
    if result.is_ok() {
        std::mem::forget(loaded);
    }
    result
}

/// The terminal report's stdout buffer: the size `register` used on its own
/// (#3215) before every report shared it.
const REPORT_BUFFER: usize = 64 * 1024;

/// The buffered report writer [`run`] hands to [`render`], shared with
/// [`DiagnosticsAfterOut`] so a diagnostic can flush what precedes it.
struct SharedOut<'a, W: io::Write>(&'a RefCell<io::BufWriter<W>>);

impl<W: io::Write> io::Write for SharedOut<'_, W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.borrow_mut().write(buf)
    }

    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        self.0.borrow_mut().write_all(buf)
    }

    // One borrow per `write!`, not one per formatted piece: the default
    // `write_fmt` calls `write_all` for every literal and argument.
    fn write_fmt(&mut self, args: std::fmt::Arguments<'_>) -> io::Result<()> {
        self.0.borrow_mut().write_fmt(args)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.borrow_mut().flush()
    }
}

/// A diagnostics sink that first flushes the buffered report, so a warning
/// emitted mid-report reaches the terminal where it did when stdout was
/// unbuffered: after the rows written before it.
struct DiagnosticsAfterOut<'a, W: io::Write, E: io::Write> {
    out: &'a RefCell<io::BufWriter<W>>,
    sink: DiagnosticsToWriter<E>,
}

impl<W: io::Write, E: io::Write> Diagnostics for DiagnosticsAfterOut<'_, W, E> {
    fn emit(&mut self, diagnostic: Diagnostic) {
        // A failed flush resurfaces at the report's next write or its final
        // flush; the warning is written either way.
        let _ = io::Write::flush(&mut *self.out.borrow_mut());
        self.sink.emit(diagnostic);
    }
}

/// Run the report command, writing report output to the injected `out`
/// writer (no pager).
///
/// This is the writer-injectable entry point used by `ag-rledger`: it
/// produces exactly the same report bytes `run()` would emit to a
/// non-paged stdout, but routed to `out` so the caller can buffer them
/// into a JSON envelope. Verbose progress and load errors still go to
/// stderr. The on-disk parse cache stays enabled: the load phase is always
/// invoked with `no_cache = false` (this entry point takes no `no_cache`
/// parameter).
/// One thing a report needs to tell the reader that its figures cannot.
///
/// STRUCTURED, not a formatted line. Each surface decides how to show it: the
/// terminal writes `warning: <date>: <message>` to stderr, and `ag-rledger`
/// emits a JSON object per diagnostic. A text sink forced the agent surface to
/// reconstruct records by splitting on newlines, which a message carrying its
/// own newline (the "no budgets declared" note quotes an example directive)
/// silently broke into two.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// The error code, for diagnostics that have one (`E11001`, `E0001`).
    pub code: Option<String>,
    /// The date the diagnostic is about, not the date it was produced.
    pub date: Option<NaiveDate>,
    /// The account it concerns, when it can be attributed to one.
    pub account: Option<String>,
    /// The source file it is located in, when it has a location (a
    /// ledger error passed through as a warning).
    pub file: Option<String>,
    /// The 1-based line in [`Self::file`].
    pub line: Option<usize>,
    /// What is wrong, phrased for a human.
    pub message: String,
}

impl Diagnostic {
    /// A diagnostic with only prose — what most report warnings are.
    pub fn message(message: impl Into<String>) -> Self {
        Self {
            code: None,
            date: None,
            account: None,
            file: None,
            line: None,
            message: message.into(),
        }
    }

    /// The terminal rendering: what `rledger` writes to stderr.
    #[must_use]
    pub fn to_line(&self) -> String {
        let mut out = String::from("warning: ");
        if let Some(code) = &self.code {
            out.push_str(code);
            out.push_str(": ");
        }
        if let Some(date) = self.date {
            out.push_str(&date.to_string());
            out.push_str(": ");
        }
        // A message can quote the ledger's text; a terminal reads this line
        // (#2538). The record keeps the message as it is.
        out.push_str(&rustledger_plugin::escape_untrusted_text(&self.message));
        out
    }
}

/// Where a report's diagnostics go.
///
/// A trait rather than a writer so the agent surface can keep the fields. The
/// CLI's implementation formats to stderr; `ag-rledger`'s collects records.
pub trait Diagnostics {
    /// Record one diagnostic.
    fn emit(&mut self, diagnostic: Diagnostic);
}

/// Writes each diagnostic as a line — the terminal's behavior.
pub struct DiagnosticsToWriter<W: io::Write>(pub W);

impl<W: io::Write> Diagnostics for DiagnosticsToWriter<W> {
    fn emit(&mut self, diagnostic: Diagnostic) {
        // A failed WARNING write must never cost the reader the REPORT.
        let _ = writeln!(self.0, "{}", diagnostic.to_line());
    }
}

/// Each currency's [`AmountNumberFormat`] for one report (or one query result,
/// whose CSV and text writers render a number per lot per row), resolved from the
/// report's [`DisplayContext`] the first time the currency is shown.
///
/// Resolving a format looks the currency up in three maps and walks its
/// precision histogram; a balance report shows a number per account and
/// currency, over a handful of currencies, so that lookup was most of the
/// per-number cost left once the number itself is written directly
/// ([`AmountNumberFormat::push_to`]). The format is the context's own, kept:
/// a number shows exactly as `ctx.format_amount_number` shows it.
pub(crate) struct NumberFormats<'c, 'k> {
    ctx: &'c DisplayContext,
    /// The currency last asked for (rows run in one currency), checked before
    /// the map.
    last: Option<(&'k str, AmountNumberFormat)>,
    /// The currency asked for before `last`, checked next: a position held at
    /// cost alternates two currencies (units, then cost), which would miss
    /// `last` every time.
    prev: Option<(&'k str, AmountNumberFormat)>,
    seen: rustc_hash::FxHashMap<&'k str, AmountNumberFormat>,
    /// Each currency's [`UnitsNumberFormat`], for the held quantities a
    /// report shows ([`Self::push_units`]).
    units: rustc_hash::FxHashMap<&'k str, UnitsNumberFormat>,
}

impl<'c, 'k> NumberFormats<'c, 'k> {
    /// No currency resolved yet.
    pub(crate) fn new(ctx: &'c DisplayContext) -> Self {
        Self {
            ctx,
            last: None,
            prev: None,
            seen: rustc_hash::FxHashMap::default(),
            units: rustc_hash::FxHashMap::default(),
        }
    }

    /// How `currency`'s numbers are shown: `ctx.amount_number_format(currency)`.
    pub(crate) fn get(&mut self, currency: &'k str) -> AmountNumberFormat {
        if let Some((last, format)) = self.last
            && last == currency
        {
            return format;
        }
        let format = if let Some((prev, format)) = self.prev
            && prev == currency
        {
            format
        } else if let Some(&format) = self.seen.get(currency) {
            format
        } else {
            let format = self.ctx.amount_number_format(currency);
            self.seen.insert(currency, format);
            format
        };
        self.prev = self.last;
        self.last = Some((currency, format));
        format
    }

    /// Append `number` in `currency`, as `ctx.format_amount_number` shows it.
    pub(crate) fn push(&mut self, number: Decimal, currency: &'k str, out: &mut String) {
        self.get(currency).push_to(number, out);
    }

    /// How a held quantity of `currency` is shown:
    /// `ctx.units_number_format(currency)`.
    fn get_units(&mut self, currency: &'k str) -> UnitsNumberFormat {
        let ctx = self.ctx;
        *self
            .units
            .entry(currency)
            .or_insert_with(|| ctx.units_number_format(currency))
    }

    /// Append a held quantity `number` of `currency`, as
    /// `ctx.format_units_number` shows it: the places it has are kept, where
    /// [`Self::push`] rounds them to the display precision (#3359). For the
    /// units of rledger's own reports, never for BQL's, which stays at
    /// bean-query's display precision.
    pub(crate) fn push_units(&mut self, number: Decimal, currency: &'k str, out: &mut String) {
        self.get_units(currency).push_to(number, out);
    }

    /// [`Self::push_units`] right-aligned to `width` chars (see
    /// [`push_number_right`]).
    pub(super) fn push_units_right(
        &mut self,
        number: Decimal,
        currency: &'k str,
        width: usize,
        out: &mut String,
    ) {
        let format = self.get_units(currency).format_for(number);
        push_number_right(format, number, width, out);
    }
}

/// Append `number` shown in `format`, right-aligned to `width` chars.
///
/// As `{:>width$}` of the `String` `ctx.format_amount_number` returns shows it,
/// without that `String`: the number is written in place, then the padding
/// inserted in front of it.
pub(super) fn push_number_right(
    format: AmountNumberFormat,
    number: Decimal,
    width: usize,
    out: &mut String,
) {
    let start = out.len();
    format.push_to(number, out);
    let mut fill = width.saturating_sub(out[start..].chars().count());
    while fill > 0 {
        let k = fill.min(SPACES.len());
        out.insert_str(start, &SPACES[..k]);
        fill -= k;
    }
}

/// The widest currency held in any of a report's sections, in `char`s: the
/// width the `balsheet` and `income` text reports pad every currency to, so
/// the column after it lines up across all their sections.
///
/// `Currency`'s `Display` ignores a format width (`{currency:>4}` pads
/// nothing), so the width is applied by hand to its `&str`.
pub(super) fn currency_width<const N: usize>(
    sections: [&std::collections::BTreeMap<rustledger_core::Account, rustledger_core::Inventory>;
        N],
) -> usize {
    sections
        .iter()
        .flat_map(|section| section.values())
        .flat_map(rustledger_core::Inventory::positions)
        .map(|position| position.units.currency.as_str().chars().count())
        .max()
        .unwrap_or(0)
}

/// Append `s` padded with spaces to `width` chars, as `{:width$}` (or, with
/// `right`, `{:>width$}`) would: the width counts `char`s, and a longer `s`
/// is never cut.
pub(super) fn push_padded(out: &mut String, s: &str, width: usize, right: bool) {
    let fill = width.saturating_sub(s.chars().count());
    if right {
        push_spaces(out, fill);
    }
    out.push_str(s);
    if !right {
        push_spaces(out, fill);
    }
}

/// Spaces to pad with, a slice at a time rather than a `char` at a time.
const SPACES: &str = "                                                                ";

/// Append `n` spaces, a slice at a time rather than a `char` at a time.
pub(super) fn push_spaces(out: &mut String, mut n: usize) {
    while n > 0 {
        let k = n.min(SPACES.len());
        out.push_str(&SPACES[..k]);
        n -= k;
    }
}

/// Keeps the records, for a caller that will serialize them.
#[derive(Default)]
pub struct CollectedDiagnostics(pub Vec<Diagnostic>);

impl Diagnostics for CollectedDiagnostics {
    fn emit(&mut self, diagnostic: Diagnostic) {
        self.0.push(diagnostic);
    }
}

/// `warnings` receives the report's diagnostics — budgets on accounts that are
/// never opened, figures too large to represent, and the like.
///
/// A parameter rather than `eprintln!` because a report's warnings are part of
/// its answer, and the caller decides where they belong. The CLI sends them to
/// stderr, where a terminal interleaves them with the table. `ag-rledger`
/// buffers them into its JSON envelope, which drops the process's real stderr —
/// so before this, an agent asking for a text or CSV budget report received a
/// tidy `0.0%`-used row for a budget on a misspelled account with nothing
/// saying so. That is the silent misreport the diagnostics exist to catch,
/// reintroduced on the one surface that cannot see past it.
///
/// `no_cache` is `rledger report --no-cache`: load without the parse cache.
/// It was hardwired to `false` here, so `ag-rledger report --no-cache` was
/// accepted and ignored (#2522).
///
/// `err` receives the rest of what `rledger` writes to stderr: the parse
/// cache's `--verbose` progress lines.
pub fn run_with_writer<W: io::Write>(
    file: &PathBuf,
    report: &Report,
    verbose: bool,
    no_cache: bool,
    format: &OutputFormat,
    out: &mut W,
    warnings: &mut dyn Diagnostics,
    err: &mut dyn io::Write,
) -> Result<()> {
    // Existence-check → load → render(buffer): the same two-phase split the
    // production `run()` uses, minus the pager. Producing identical report
    // bytes is guaranteed because both paths funnel through `load` + `render`.
    let loaded = load(file, report, verbose, no_cache, warnings, err)?;
    render(&loaded, report, file, format, out, warnings)
}

/// Loaded directive views, the output of the load phase of a report.
///
/// Splitting the report into a load phase ([`load`]) that returns this and a
/// render phase ([`render`]) lets the production `run()` perform the load —
/// and surface any load error — BEFORE it creates the pager, so an
/// existing-but-invalid ledger never flashes the alternate screen.
struct LoadedReport {
    /// Source-faithful directive stream (pads remain `Pad`). Used by
    /// reports that count/list source directive kinds.
    directives: Vec<rustledger_core::Directive>,
    /// Realized capital gains captured by the loader's canonical booking pass,
    /// consumed by the capgains report. Empty for every other report.
    capital_gains: Vec<rustledger_booking::CapitalGain>,
    /// Sales without a sale price whose gain booking could not attribute,
    /// counted by the capgains report (#3358). Empty for every other report.
    unclassified_disposals: Vec<rustledger_booking::UnclassifiedDisposal>,
    /// Config-aware account-type classifier (honors `name_*` renames).
    /// Reports must route/sign accounts through this, never by hardcoded
    /// root-prefix matching — renamed ledgers otherwise misroute (L5:
    /// empty income statement under `option "name_income" "Revenue"`).
    account_types: rustledger_core::AccountTypes,
    /// Pad-expanded view, present only when the ledger has pads AND the
    /// report is balance-computing. `None` means "use `directives`".
    balance_view: Option<Vec<rustledger_core::Directive>>,
    /// Every account's inventory as booking left it (`Ledger::booked_balances`),
    /// when it is what replaying `balance_input` would give: present only for a
    /// whole-ledger `balances`, `balsheet`, `income` or `holdings` on a ledger
    /// with no pads (the pad-expanded view adds transactions booking never
    /// applied) whose stream no regular plugin changed. `None` means "replay".
    booked_balances: Option<rustledger_booking::Balances>,
    /// Per-currency display precision inferred by the loader (plus
    /// `display_precision` overrides and `render_commas`). Balance-style
    /// reports render numbers through this — the same context BQL output
    /// uses — instead of raw `Decimal` `Display`, whose precision is an
    /// artifact of booking arithmetic rather than ledger convention (U4).
    display_context: rustledger_core::DisplayContext,
    /// The ledger's effective booking method (`Ledger::booking_method`), the
    /// default the balance reports realize with (#2386).
    booking_method: rustledger_core::BookingMethod,
    /// The ledger's `operating_currency` option values, in declaration order.
    /// The returns report uses the first as the default reporting currency
    /// (overridable with `--currency`); other reports ignore it.
    operating_currency: Vec<String>,
    /// The classifier and summary accounts a date window clamps with: the
    /// ledger's own `account_previous_balances` / `account_previous_earnings`,
    /// as rustfava's `session.clamp` uses them.
    clamp_accounts: rustledger_ops::clamp::ClampAccounts,
    /// `account_current_earnings` and `account_current_conversions`, resolved
    /// under the equity root: where the balance sheet books the period's net
    /// income and its conversion residual so that it balances.
    current_earnings: String,
    current_conversions: String,
}

/// Load and fully process the file (parse → book → plugins), producing the
/// directive views the render phase needs.
///
/// This is the load phase shared by [`run`] and [`run_with_writer`]. It
/// performs the existence check, loads via the on-disk cache, processes, and
/// computes the (optional) pad-expanded balance view — but renders nothing.
fn load(
    file: &PathBuf,
    report: &Report,
    verbose: bool,
    no_cache: bool,
    warnings: &mut dyn Diagnostics,
    err: &mut dyn io::Write,
) -> Result<LoadedReport> {
    // A missing input exits 2 in every command (#3240).
    crate::cmd::InputNotFound::check(file)?;

    // Load and fully process the file (parse → book → plugins).
    // Verbose progress (incl. the "Loading ..." / cache-hit lines) is
    // emitted by `load_result_cached`, so don't pre-log here - that
    // would double up on a miss and mislead on a cache hit.
    let options = LoadOptions {
        validate: false, // Reports don't need validation
        // Only the capgains report reads `Ledger::capital_gains`; opt in so no other
        // report pays to retain the vector.
        collect_capital_gains: matches!(report, Report::Capgains { .. }),
        // The whole-ledger balance reports read booking's own inventories
        // (`Ledger::booked_balances`) instead of replaying the stream; a window
        // realizes a clamped stream, which booking never saw. A fast path
        // (`FastPath::BalancesReuse`): off, every report replays.
        retain_balances: matches!(
            report,
            Report::Balances { window, .. }
                | Report::Balsheet { window }
                | Report::Income { window }
                | Report::Holdings { window, .. }
                if !window.is_set()
        ) && rustledger_core::fast_paths::on(
            rustledger_core::fast_paths::FastPath::BalancesReuse,
        ),
        plugin_max_time_secs: crate::plugin_budget::max_time_secs(),
        plugin_max_memory_mb: crate::plugin_budget::max_memory_mb(),
        ..Default::default()
    };

    // Parse via the shared on-disk cache: `parse()` dominates load
    // cost and is identical run-to-run for an unchanged file, so a
    // repeated `report` (or a `report` after `check`) skips the parse
    // entirely. The cached `LoadResult` is the parsed (pre-booking)
    // stream; `process` books it exactly as the uncached `load` did.
    // Disable with `--no-cache` or `BEANCOUNT_DISABLE_LOAD_CACHE`.
    let (raw, _from_cache) =
        crate::cmd::loadcache::load_result_cached(file, no_cache, verbose, true, err)?;
    // Deliberate deviation from bean-query (#1908): see `bail_on_load_errors`.
    crate::cmd::loadcache::bail_on_load_errors(&raw, file)?;
    let ledger = rustledger_loader::process(raw, &options)
        .with_context(|| format!("failed to load {}", file.display()))?;

    // To the caller's sink, like every other diagnostic. These are the ones an
    // agent can least afford to miss: a parse failure means recovery may have
    // dropped directives, so the report below is computed over less than the
    // ledger says. Left on `eprintln!`, they reached the terminal and nothing
    // else — a confident, complete-looking report over a file that did not
    // parse, which is the failure the sink was introduced to end.
    // A booking failure leaves directives unbooked in this same stream; every
    // figure below would be derived from them. Checked before the diagnostics
    // loop so the message the user acts on is the last thing printed.
    crate::cmd::loadcache::bail_on_booking_errors(&ledger, file)?;

    for err in &ledger.errors {
        warnings.emit(Diagnostic {
            code: Some(err.code.clone()),
            ..Diagnostic::message(err.message.clone())
        });
    }

    // Two views of the directive stream, chosen per-report below:
    //
    // - `directives` (source-faithful): pads remain as `Pad`.
    //   Used by reports that count or list source directive kinds:
    //   stats, journal, accounts, commodities, prices.
    // - `balance_view` (pad-expanded): pads merged with synthesized
    //   P-flag transactions. Used by reports that maintain running
    //   inventories and ask "what is the balance": balances,
    //   balsheet, income, holdings, networth (#1288).
    //
    // The split mirrors the architectural rule documented on
    // `rustledger_loader::Ledger.directives`. `balance_view` is
    // expensive (an O(n) clone + `process_pads` walk + re-sort), so
    // compute it only when the chosen report actually needs it AND
    // the ledger actually has `pad` directives. With no pads there
    // are no synth transactions to merge, so the pad-expanded view
    // is byte-for-byte the source stream — building it would clone
    // and re-sort the whole stream to produce an identical result.
    // Most ledgers have no pads, so the balance reports fall through
    // to the borrowed source directly (no clone). Run both checks
    // BEFORE consuming `ledger.directives` so the borrow checker is
    // happy.
    let needs_balance_view = matches!(
        report,
        Report::Balances { .. }
            | Report::Balsheet { .. }
            | Report::Income { .. }
            | Report::Holdings { .. }
            | Report::Networth { .. }
            // Returns extraction requires the booked, pad-expanded stream (its
            // terminal valuation realizes inventory, including pad-seeded lots).
            | Report::Returns { .. }
            // Budget sums postings over a window, so pad-synthesized postings are
            // spending like any other — without this the budget report disagreed
            // with `balances`/`income` on the same ledger.
            | Report::Budget { .. }
    ) || matches!(
        // A windowed journal clamps the pad-expanded view, so the opening
        // balances it carries in include what pads put there. A running total
        // (`register`, `journal --running`) is balance-computing with or
        // without a window: it lists the pad's synthesized transaction, so
        // the total after the last row is the account's balance (#3579).
        report,
        Report::Journal { window, .. } if window.is_set()
    ) || matches!(
        report,
        Report::Register { .. } | Report::Journal { running: true, .. }
    );
    let has_pads = needs_balance_view
        && ledger
            .directives
            .iter()
            .any(|s| matches!(&s.value, rustledger_core::Directive::Pad(_)));
    let balance_view = if has_pads {
        Some(ledger.balance_view())
    } else {
        None
    };
    let account_types = ledger.options.to_account_types();
    let clamp_accounts = rustledger_ops::clamp::ClampAccounts {
        types: account_types.clone(),
        previous_balances: ledger.options.previous_balances_account(),
        previous_earnings: ledger.options.previous_earnings_account(),
        booking_method: ledger.booking_method,
        current_conversions: ledger.options.current_conversions_account(),
        conversion_currency: ledger.options.conversion_currency_or_default(),
    };
    let current_earnings = ledger.options.current_earnings_account();
    let current_conversions = ledger.options.current_conversions_account();
    let display_context = ledger.display_context.clone();
    let operating_currency = ledger.options.operating_currency.clone();
    let capital_gains = ledger.capital_gains;
    let unclassified_disposals = ledger.unclassified_disposals;
    let booking_method = ledger.booking_method;
    // Booking's inventories describe the booked stream, not the pad-expanded
    // view: with pads the report replays the view.
    let booked_balances = if has_pads {
        None
    } else {
        ledger.booked_balances
    };
    let directives: Vec<_> = ledger.directives.into_iter().map(|s| s.value).collect();

    Ok(LoadedReport {
        directives,
        capital_gains,
        unclassified_disposals,
        account_types,
        balance_view,
        booked_balances,
        display_context,
        booking_method,
        operating_currency,
        clamp_accounts,
        current_earnings,
        current_conversions,
    })
}

/// The journal/register rows from a windowed or whole ledger.
///
/// With a window they are the window's CLAMPED transactions (the
/// opening-balance summaries, then the window's own), clamped from the
/// pad-expanded view so the opening summaries include what pads put there.
///
/// A running total (`register`, `journal --running`) is balance-computing:
/// it reads the pad-expanded view (`balance_input`, the canonical
/// `Ledger::balance_view`) and keeps the pads' synthesized `P` transactions
/// as rows, as bean-query's `JOURNAL` and Fava's journal list them, so the
/// total after the last row is the account's balance whether the pad is
/// before, on or inside the window (#3579). Without them a pad inside the
/// report moved no total at all.
///
/// The plain journal is source-faithful (#1302): it lists what the file
/// says, so the clamp's synthesized pad transactions are dropped again and
/// an unwindowed journal reads the source stream untouched.
fn journal_rows<'a>(
    clamped: Option<Vec<rustledger_core::Directive>>,
    directives: &'a [rustledger_core::Directive],
    balance_input: &'a [rustledger_core::Directive],
    running: bool,
) -> std::borrow::Cow<'a, [rustledger_core::Directive]> {
    match (clamped, running) {
        (Some(entries), true) => std::borrow::Cow::Owned(entries),
        (None, true) => std::borrow::Cow::Borrowed(balance_input),
        (Some(entries), false) => std::borrow::Cow::Owned(
            entries
                .into_iter()
                .filter(|d| {
                    !matches!(d, rustledger_core::Directive::Transaction(t)
                        if rustledger_booking::is_synthesized_pad(t))
                })
                .collect(),
        ),
        (None, false) => std::borrow::Cow::Borrowed(directives),
    }
}

/// Render the already-loaded report into `writer`.
///
/// This is the render phase shared by [`run`] and [`run_with_writer`]; it
/// touches no files and never spawns a pager. The caller owns writer setup
/// (pager vs. plain stdout vs. agent buffer) and any post-write `finish()`.
/// `file` is only used by the `stats` report (for the file-size line).
fn render<W: io::Write>(
    loaded: &LoadedReport,
    report: &Report,
    file: &PathBuf,
    format: &OutputFormat,
    writer: &mut W,
    warnings: &mut dyn Diagnostics,
) -> Result<()> {
    let directives = &loaded.directives;

    // Thousands separators are resolved ONCE for the surface being written:
    // they belong in a rendered table, never in CSV/JSON a program parses
    // (#1892). Every renderer below takes this context rather than the raw
    // ledger one.
    let display_context = loaded.display_context.for_surface(format.into());

    // Balance-computing reports read the pad-expanded view when one
    // was built (the ledger has pads), otherwise the source stream
    // directly. `unwrap_or` makes the no-pad fast path explicit: same
    // directives, no clone.
    let balance_input: &[rustledger_core::Directive] =
        loaded.balance_view.as_deref().unwrap_or(directives);

    // The date window (#2643), for the reports that take one: resolved once,
    // against the local "today" Fava's relative forms read, and applied by
    // clamping `balance_input`. `None` = no window flag, the whole ledger.
    let windowed = |window: &DateWindow,
                    warnings: &mut dyn Diagnostics|
     -> Result<Option<Vec<rustledger_core::Directive>>> {
        if !window.is_set() {
            return Ok(None);
        }
        let resolved = resolve_window(window, directives, warnings)?;
        Ok(Some(window::clamp_to_window(
            balance_input,
            resolved,
            &loaded.clamp_accounts,
        )?))
    };

    // Generate the requested report into the caller-provided writer.
    // Balance-computing reports get `balance_input` (the pad-expanded
    // view when the ledger has pads, otherwise the borrowed source
    // stream); source-faithful reports get `&directives`.
    match report {
        Report::Balances { account, window } => {
            let clamped = windowed(window, warnings)?;
            balances::report_balances(
                &*report_balances_of(loaded, clamped.as_deref(), balance_input)?,
                account.as_deref(),
                &display_context,
                format,
                writer,
            )?;
        }
        Report::Balsheet { window } => {
            let clamped = windowed(window, warnings)?;
            balsheet::report_balsheet(
                &*report_balances_of(loaded, clamped.as_deref(), balance_input)?,
                &loaded.account_types,
                &balsheet::CapAccounts {
                    current_earnings: &loaded.current_earnings,
                    current_conversions: &loaded.current_conversions,
                },
                &display_context,
                format,
                writer,
            )?;
        }
        Report::Income { window } => {
            let clamped = windowed(window, warnings)?;
            income::report_income(
                &*report_balances_of(loaded, clamped.as_deref(), balance_input)?,
                &loaded.account_types,
                &display_context,
                format,
                writer,
            )?;
        }
        Report::Journal {
            account,
            limit,
            window,
            running,
        } => {
            let clamped = windowed(window, warnings)?;
            let rows = journal_rows(clamped, directives, balance_input, *running);
            journal::report_journal(
                &rows,
                account.as_deref(),
                &display_context,
                *limit,
                format,
                *running,
                "Transaction Journal",
                writer,
            )?;
        }
        Report::Register {
            account,
            limit,
            window,
        } => {
            let clamped = windowed(window, warnings)?;
            let rows = journal_rows(clamped, directives, balance_input, true);
            journal::report_journal(
                &rows,
                account.as_deref(),
                &display_context,
                *limit,
                format,
                true,
                "Transaction Register",
                writer,
            )?;
        }
        Report::Holdings { account, window } => {
            let clamped = windowed(window, warnings)?;
            holdings::report_holdings(
                &*report_balances_of(loaded, clamped.as_deref(), balance_input)?,
                &loaded.account_types,
                account.as_deref(),
                &display_context,
                format,
                writer,
            )?;
        }
        Report::Networth {
            period,
            currency,
            account,
            no_zero,
        } => {
            networth::report_networth(
                balance_input,
                &loaded.account_types,
                &display_context,
                *period,
                currency.as_deref(),
                account.as_deref(),
                *no_zero,
                format,
                writer,
            )?;
        }
        Report::Accounts => {
            accounts::report_accounts(directives, format, writer)?;
        }
        Report::Commodities => {
            commodities::report_commodities(directives, format, writer)?;
        }
        Report::Stats => {
            stats::report_stats(directives, file, format, writer)?;
        }
        Report::Prices { commodity } => {
            prices::report_prices(directives, commodity.as_deref(), format, writer)?;
        }
        Report::Returns {
            investments,
            income,
            currency,
            end,
            by_group,
        } => {
            let outcome = returns::report_returns(
                balance_input,
                &loaded.operating_currency,
                investments,
                income,
                currency.as_deref(),
                end.as_deref(),
                *by_group,
                &display_context,
                format,
                writer,
                warnings,
            )?;
            // The report is already written. A partial `--by-group` report exits
            // non-zero so a pipeline gating on exit status does not treat an
            // incomplete report as a success. The exit-code policy lives here, at
            // the CLI boundary, not inside the report producer.
            if let returns::ReturnsOutcome::Partial { unvaluable, total } = outcome {
                anyhow::bail!(
                    "returns report is incomplete: {unvaluable} of {total} {} could not be valued \
                     (see the n/a rows and the warnings above)",
                    if total == 1 { "scope" } else { "scopes" },
                );
            }
        }
        Report::Capgains {
            account,
            year,
            end,
            long_term_days,
            irr,
        } => {
            if let Some(n) = long_term_days
                && *n < 0
            {
                anyhow::bail!("--long-term-days must be non-negative (got {n})");
            }
            let end_date: Option<NaiveDate> = end
                .as_deref()
                .map(|s| {
                    s.parse()
                        .with_context(|| format!("invalid --end date {s:?} (expected YYYY-MM-DD)"))
                })
                .transpose()?;
            let filter = capgains::CapgainsFilter {
                account: account.as_deref(),
                year: *year,
                end: end_date,
            };
            capgains::report_capgains(
                &loaded.capital_gains,
                &loaded.unclassified_disposals,
                &filter,
                *long_term_days,
                *irr,
                &display_context,
                format,
                writer,
                warnings,
            )?;
        }
        Report::Budget {
            account,
            window,
            children,
        } => {
            // The shared window flags (#2643), resolved by the same code every
            // other windowed report uses; `--from`/`--to` keep the meaning and
            // messages they always had here. Budget sums postings inside the
            // window itself, so it reads only the bounds and does not clamp.
            let resolved = resolve_window(window, directives, warnings)?;
            // Default window: the current year to date. `to` is exclusive, so the
            // default end is today + 1 day — otherwise today's own spending would
            // be silently excluded from its own budget.
            // Same clock source the returns report uses for its default horizon.
            let today = jiff::ZonedDateTime::now().date();
            let to_date = match resolved.to {
                Some(d) => d,
                None => today
                    .checked_add(jiff::Span::new().days(1))
                    .unwrap_or(today),
            };
            // The default start is the first of the year *being reported on*, not
            // of the current year: `--to 2025-01-01` asks about 2024, and
            // anchoring the start to wall-clock `now` made that hard-error with
            // an empty window. The sibling horizon-taking reports (returns,
            // capgains) likewise derive their window from the supplied endpoint.
            let from_date = match resolved.from {
                Some(d) => d,
                None => to_date
                    .checked_sub(jiff::Span::new().days(1))
                    .unwrap_or(to_date)
                    .first_of_year(),
            };
            // `--to` is exclusive, so `--from X --to X` is an empty window, not a
            // single day. Rendering it produced a full table of authoritative
            // all-zero rows, indistinguishable from "you budgeted nothing and
            // spent nothing" — and `--from X --to X` is exactly what a user types
            // for one day, since most CLIs read such a pair as inclusive.
            if from_date >= to_date {
                anyhow::bail!(
                    "--from ({from_date}) is not before --to ({to_date}); the window is empty \
                     (--to is EXCLUSIVE, so a single day is --from {from_date} --to <the next day>)"
                );
            }
            let filter = budget::BudgetFilter {
                account: account.as_deref(),
                from: from_date,
                to: to_date,
                children: *children,
            };
            budget::report_budget(
                balance_input,
                &filter,
                &loaded.account_types,
                &display_context,
                format,
                writer,
                warnings,
            )?;
        }
    }

    Ok(())
}

/// Resolve a report's window flags: `--time`'s relative forms against the
/// local date (Fava's `datetime.date.today()`), and its fiscal forms against
/// the ledger's `fiscal-year-end` Fava option.
///
/// The ledger's fiscal-year-end is read only when `--time` is given, and an
/// invalid one (which Fava reports as an option error and ignores) is said so
/// in `warnings`, since it changes what `FY2024` means.
fn resolve_window(
    window: &DateWindow,
    directives: &[rustledger_core::Directive],
    warnings: &mut dyn Diagnostics,
) -> Result<window::ResolvedWindow> {
    let fye = if window.time.is_some() {
        let (fye, ignored) = fava_time::fiscal_year_end_from_directives(directives);
        for (date, message) in ignored {
            warnings.emit(Diagnostic {
                date: Some(date),
                ..Diagnostic::message(message)
            });
        }
        fye
    } else {
        fava_time::END_OF_YEAR
    };
    window.resolve(fye, jiff::ZonedDateTime::now().date())
}

/// What each account holds: every balance-computing report (`balances`,
/// `balsheet`, `income`, …) is a *view* over this map, and none re-derives
/// balances itself (#1726, where copies drifted between reports).
///
/// The realization lives in [`rustledger_booking::account_balances`], so the
/// semantic differential's snapshot (`rustledger-loader`'s
/// `semantic_snapshot` example), which cannot reach this crate, reads the
/// same one; see it for what it does and why.
///
/// # Errors
///
/// When replaying a transaction fails, or a running balance leaves
/// `rust_decimal`'s range (#1863). Reports print these inventories as exact
/// totals, so an unrepresentable one must abort the report rather than
/// render a clamped figure.
pub(super) fn account_balances(
    directives: &[rustledger_core::Directive],
    booking_method: rustledger_core::BookingMethod,
) -> anyhow::Result<std::collections::BTreeMap<rustledger_core::Account, rustledger_core::Inventory>>
{
    Ok(rustledger_booking::account_balances(
        directives,
        booking_method,
    )?)
}

/// The balances `balances`, `balsheet`, `income` and `holdings` show:
/// [`account_balances`] of what the report covers, read from booking when
/// booking already holds it.
///
/// - A window (`clamped`): the clamped stream is the window's own, booking
///   never saw it, so it is replayed.
/// - Otherwise booking's inventories (`LoadedReport::booked_balances`), when
///   the loader kept them: its engine applied every transaction of this very
///   stream, so they are what the replay would compute, without the second
///   pass over every transaction. Debug builds and verify mode replay anyway
///   and require the two to agree, scale included, so every debug test of
///   these reports is a drift guard.
/// - Otherwise (pads, a plugin that changed the stream) `balance_input` is
///   replayed.
///
/// # Errors
///
/// As [`account_balances`].
fn report_balances_of<'a>(
    loaded: &'a LoadedReport,
    clamped: Option<&[rustledger_core::Directive]>,
    balance_input: &[rustledger_core::Directive],
) -> anyhow::Result<std::borrow::Cow<'a, rustledger_booking::Balances>> {
    use std::borrow::Cow;
    match (clamped, &loaded.booked_balances) {
        (Some(clamped), _) => Ok(Cow::Owned(account_balances(
            clamped,
            loaded.booking_method,
        )?)),
        (None, Some(booked)) => {
            if rustledger_core::fast_paths::checking() {
                let replayed = account_balances(balance_input, loaded.booking_method)?;
                // `Debug`, not `==`: `Decimal`'s equality ignores scale, and
                // the scale is what the report prints.
                rustledger_core::verify_assert_eq!(
                    rustledger_core::fast_paths::FastPath::BalancesReuse,
                    format!("{booked:?}"),
                    format!("{replayed:?}"),
                    "booking's inventories drifted from the replay of the booked stream"
                );
            }
            Ok(Cow::Borrowed(booked))
        }
        (None, None) => Ok(Cow::Owned(account_balances(
            balance_input,
            loaded.booking_method,
        )?)),
    }
}

// CSV/JSON escaping: single-sourced in core. `escape_json` is the RFC-8259
// string escaper — the required escapes plus `\uXXXX` for every other C0
// control byte — so report JSON stays valid even when a field carries a raw
// control char (e.g. from metadata). Do NOT revert this to `escape_string`
// (the beancount-source escaper leaves control bytes other than \n\t\r raw,
// which is invalid JSON).
pub(super) use rustledger_core::format::escape_csv as csv_escape;
pub(super) use rustledger_core::format::escape_json as json_escape;

/// A ledger string as text output shows it: every control character (newline
/// and tab included), bidi control and line separator escaped as `\u{..}`,
/// with [`rustledger_plugin::escape_untrusted_line`].
///
/// The text renderers lay rows out by column width, with no quoting of their
/// own — CSV and JSON escape their fields, but text does not. A label carrying a
/// raw newline therefore splits its row and can forge a convincing extra line in
/// the table, including a fake `TOTAL`, and an escape sequence acts on the
/// reader's terminal (#2538). Ledger-derived text reaches these renderers from
/// places that accept arbitrary strings (narrations, metadata, the budget
/// report's quoted-account form), so escaping is the renderer's job. The escape
/// is visible, so `\u{1b}` in the output says what the ledger holds.
///
/// Text output only: CSV and JSON keep the value as it is.
pub(super) fn sanitize_display(s: &str) -> String {
    rustledger_plugin::escape_untrusted_line(s).into_owned()
}

/// Truncate a label to fit a text column, keeping the informative **tail**.
///
/// Account names share their head (`Expenses:Home:Improvements:…`), so cutting
/// the tail is what makes two distinct accounts render as identical rows; the
/// leading `…` marks the elision instead. Always sanitized first (see
/// [`sanitize_display`]).
pub(super) fn truncate_label(s: &str, width: usize) -> String {
    let s = sanitize_display(s);
    if s.chars().count() <= width {
        return s;
    }
    // A zero-width column holds nothing, not an ellipsis: the fallback below
    // returns "…" for `width == 0`, which is one character wider than the
    // column it was asked to fit.
    if width == 0 {
        return String::new();
    }
    let tail: String = s
        .chars()
        .rev()
        .take(width.saturating_sub(1))
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();
    format!("…{tail}")
}

#[cfg(test)]
mod tests {
    use super::{Diagnostic, DiagnosticsAfterOut, DiagnosticsToWriter, SharedOut};
    use super::{Diagnostics, REPORT_BUFFER};
    use std::cell::RefCell;
    use std::io::{self, Write};

    /// [`NumberFormats`] shows a number exactly as the context's own
    /// formatters do: `push` as `ctx.format_amount_number`, `push_units_right`
    /// as `format!("{:>width$}", ctx.format_units_number(number, currency))`
    /// (the form the reports wrote before, now keeping a held quantity's
    /// places, #3359): each currency's own format (the cached one, whichever
    /// order currencies come in), the padding counted in `char`s, a number
    /// wider than its column never cut.
    #[test]
    fn test_number_formats_push_units_right_matches_format_units_number() {
        use super::NumberFormats;
        use rust_decimal_macros::dec;
        use rustledger_core::DisplayContext;

        let mut ctx = DisplayContext::new();
        ctx.update(dec!(1.00), "USD");
        ctx.update(dec!(2.00), "USD");
        ctx.update(dec!(1.2345), "USD");
        ctx.update(dec!(1.234), "EUR");
        ctx.update(dec!(1), "JPY");
        ctx.update(dec!(2), "JPY");
        ctx.update(dec!(1.5), "JPY");
        ctx.set_render_commas_for("EUR", true);
        let mut formats = NumberFormats::new(&ctx);
        let numbers = [
            dec!(0),
            dec!(-0.004),
            dec!(0.125),
            dec!(-1234567.891),
            dec!(123456789012345678901234),
            dec!(7.5),
            dec!(25.50),
        ];
        for currency in ["USD", "EUR", "USD", "GBP", "JPY", "EUR", "GBP"] {
            for number in numbers {
                for width in [0, 4, 12, 15, 40] {
                    let mut out = String::from("> ");
                    formats.push_units_right(number, currency, width, &mut out);
                    let want = ctx.format_units_number(number, currency);
                    assert_eq!(out, format!("> {want:>width$}"), "{number} {currency}");
                }
                let mut out = String::new();
                formats.push(number, currency, &mut out);
                assert_eq!(out, ctx.format_amount_number(number, currency));
            }
        }
    }

    /// One stream both writers append to, as a terminal shows stdout and
    /// stderr.
    struct Terminal<'a>(&'a RefCell<Vec<u8>>);

    impl Write for Terminal<'_> {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.0.borrow_mut().extend_from_slice(buf);
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn test_diagnostics_after_out_flushes_the_rows_before_a_warning() {
        let terminal = RefCell::new(Vec::new());
        let out = RefCell::new(io::BufWriter::with_capacity(
            REPORT_BUFFER,
            Terminal(&terminal),
        ));
        let mut writer = SharedOut(&out);
        let mut warnings = DiagnosticsAfterOut {
            out: &out,
            sink: DiagnosticsToWriter(Terminal(&terminal)),
        };

        writeln!(writer, "row 1").unwrap();
        // Buffered: nothing has reached the terminal yet.
        assert!(terminal.borrow().is_empty());
        warnings.emit(Diagnostic::message("mid-report"));
        writeln!(writer, "row 2").unwrap();
        out.borrow_mut().flush().unwrap();

        assert_eq!(
            String::from_utf8(terminal.take()).unwrap(),
            format!(
                "row 1\n{}\nrow 2\n",
                Diagnostic::message("mid-report").to_line()
            ),
        );
    }

    #[test]
    fn test_shared_out_capacity_zero_writes_straight_through() {
        // The pager's writer: every write reaches it at once, unbuffered.
        let terminal = RefCell::new(Vec::new());
        let out = RefCell::new(io::BufWriter::with_capacity(0, Terminal(&terminal)));
        let mut writer = SharedOut(&out);
        write!(writer, "a").unwrap();
        assert_eq!(*terminal.borrow(), b"a");
        writeln!(writer, " line").unwrap();
        assert_eq!(*terminal.borrow(), b"a line\n");
    }

    /// `SharedOut` is the whole `io::Write` of the buffer it shares, not only
    /// `write!` and `write_all`, which are all the reports call today: `write`
    /// takes the bytes and says so, and `flush` empties the buffer into the
    /// writer underneath.
    #[test]
    fn test_shared_out_write_and_flush_reach_the_shared_buffer() {
        let terminal = RefCell::new(Vec::new());
        let out = RefCell::new(io::BufWriter::with_capacity(
            REPORT_BUFFER,
            Terminal(&terminal),
        ));
        let mut writer = SharedOut(&out);
        assert_eq!(writer.write(b"abc").unwrap(), 3);
        assert_eq!(out.borrow().buffer(), b"abc", "buffered, not dropped");
        assert!(terminal.borrow().is_empty());
        writer.flush().unwrap();
        assert_eq!(*terminal.borrow(), b"abc");
        assert!(out.borrow().buffer().is_empty());
    }

    /// The whole-ledger `balances`, `balsheet`, `income` and `holdings` read
    /// booking's own inventories (#3226), and a windowed one or any other
    /// report does not. `holdings` reads the same `report_balances_of` since
    /// #3466 but was left out of the opt-in, so it booked every transaction a
    /// second time. Dropping the opt-in changes no output, since
    /// `report_balances_of` falls back to the replay, so only this sees it: it
    /// would also turn off the debug build's drift guard between the two,
    /// which runs only when the booked inventories are there.
    #[test]
    fn test_load_keeps_booked_balances_only_for_whole_ledger_balance_reports() {
        use super::{DateWindow, Report, load};
        let mut file = tempfile::Builder::new()
            .suffix(".beancount")
            .tempfile()
            .unwrap();
        file.write_all(
            b"2024-01-01 open Assets:Cash\n2024-01-01 open Income:Pay\n\
              2024-01-02 * \"pay\"\n  Assets:Cash  10 USD\n  Income:Pay\n",
        )
        .unwrap();
        let path = file.path().to_path_buf();
        let booked = |report: &Report| {
            load(
                &path,
                report,
                false,
                true,
                &mut DiagnosticsToWriter(io::sink()),
                &mut io::sink(),
            )
            .unwrap()
            .booked_balances
            .is_some()
        };
        let whole = DateWindow::default();
        let windowed = DateWindow {
            year: Some("2024".to_string()),
            ..DateWindow::default()
        };
        for (report, kept) in [
            (
                Report::Balances {
                    account: None,
                    window: whole.clone(),
                },
                true,
            ),
            (
                Report::Balsheet {
                    window: whole.clone(),
                },
                true,
            ),
            (
                Report::Income {
                    window: whole.clone(),
                },
                true,
            ),
            (
                Report::Holdings {
                    account: None,
                    window: whole,
                },
                true,
            ),
            (
                Report::Income {
                    window: windowed.clone(),
                },
                false,
            ),
            (
                Report::Holdings {
                    account: None,
                    window: windowed,
                },
                false,
            ),
            (Report::Accounts, false),
        ] {
            assert_eq!(booked(&report), kept, "{report:?}");
        }
    }
}
