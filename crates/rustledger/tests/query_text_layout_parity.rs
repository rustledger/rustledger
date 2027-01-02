//! `rledger query`'s text table is bean-query's, byte for byte.
//!
//! The text renderer (`src/cmd/query/text.rs`) is a port of beanquery
//! 0.2.0's `render_text`. This pins it two ways, against the same recorded
//! outputs (`tests/fixtures/query_text_layout/<ledger>.expected`, one
//! `### QUERY: <query>` section per query holding bean-query's exact stdout):
//!
//! - `test_query_text_matches_recorded_bean_query_output` runs `rledger query`
//!   on every (ledger, query) and compares its stdout with the recording. It
//!   needs no Python and runs everywhere.
//! - `test_recorded_outputs_are_what_bean_query_prints` runs bean-query itself
//!   and compares ITS stdout with the recording, so the recording cannot drift
//!   from what bean-query prints. It needs bean-query (beanquery 0.2.0 on
//!   beancount 3.2.3, from `RLEDGER_BEAN_QUERY` or `PATH`) and skips without
//!   it, printing [`SKIP_MARKER`]; the `python-gated-cargo-tests` CI job sets
//!   `RLEDGER_REQUIRE_BEAN_QUERY=1`, which turns the skip into a failure, and
//!   also fails on the marker.
//!
//! To re-record after changing the ledgers or the queries:
//! `RLEDGER_BLESS_QUERY_TEXT=1 RLEDGER_BEAN_QUERY=/path/to/bean-query cargo
//! test -p rustledger --test query_text_layout_parity`.
//!
//! The queries are chosen for the layout, so every one is ordered (or returns
//! rows in an order both tools share) and avoids the known VALUE divergences,
//! which `scripts/compat-bql-test.py` tracks: a byte comparison cannot tell a
//! value difference from a layout one.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// Printed when bean-query is unavailable; the `python-gated-cargo-tests` CI
/// job fails on it.
const SKIP_MARKER: &str = "Skipping: bean-query not available";

/// The bean-query the recordings were made with: its `--version` line.
const BEAN_QUERY_VERSION: &str = "beanquery 0.2.0, beancount 3.2.3";

/// The ledgers, under `tests/fixtures/query_text_layout/`.
const LEDGERS: &[&str] = &["broker", "metadata", "mixed", "precision", "wide_scale"];

/// The queries, run on every ledger.
///
/// Covered: positions with and without a cost, a cost label and date,
/// inventories in the table form (up to five positions per row) and the list
/// form (more), mixed precisions and currency widths, negative numbers and a
/// negative zero, `display_precision`, naked numbers at different scales,
/// integers (right-aligned), booleans, dates, sets, NULLs, long and empty
/// strings, non-ASCII text, headers cut to a narrow column, an empty result,
/// aggregates, and the `JOURNAL` / `BALANCES` shorthands; metadata columns
/// holding values of every type (bean-query's `object` type, rendered by the
/// column's type rather than its first value's, #3622), and `convert` of an
/// inventory, which stays an inventory whether it holds one position, two or
/// none (#3622).
const QUERIES: &[&str] = &[
    "SELECT account, position ORDER BY date, account, currency, number",
    "SELECT account, position, cost(position), units(position) ORDER BY date, account, currency, number",
    "SELECT date, flag, payee, narration, account, position ORDER BY date, account, currency, number",
    "SELECT date, account, number, currency ORDER BY date, account, currency, number",
    "SELECT account, sum(position) GROUP BY account ORDER BY account",
    "SELECT account, sum(position) AS total GROUP BY account ORDER BY account",
    "SELECT sum(position)",
    "SELECT currency, sum(number) GROUP BY currency ORDER BY currency",
    "SELECT account, count(*) GROUP BY account ORDER BY account",
    "SELECT tags, links, narration ORDER BY date, account, currency, number",
    "SELECT date, year, month, day ORDER BY date",
    "SELECT payee, narration WHERE payee = '' ORDER BY date, account, currency, number",
    "SELECT account, account ~ 'Expenses' AS is_expense, account ~ 'Assets' AS a ORDER BY account",
    "SELECT number, number * 2, -number ORDER BY date, account, currency, number",
    "SELECT account, cost_number, cost_currency, cost_date, cost_label ORDER BY date, account, currency, number",
    "SELECT meta('meta1'), entry_meta('meta1') ORDER BY date, account, currency, number",
    "SELECT account, units(sum(position)), cost(sum(position)) GROUP BY account ORDER BY account",
    "SELECT date, narration WHERE FALSE",
    "SELECT length(narration), narration ORDER BY date, account, currency, number",
    "SELECT 1.5, 10, -3.25, 0.001 LIMIT 1",
    "SELECT first(date), last(date), min(number), max(number)",
    "SELECT account, first(position), last(position) GROUP BY account ORDER BY account",
    "SELECT account, number ORDER BY number, account",
    "SELECT parent(account), root(account, 1), leaf(account) ORDER BY date, account, currency, number",
    "SELECT account, sum(position) WHERE account ~ 'Expenses|Assets:Crypto' GROUP BY account ORDER BY account",
    "SELECT account, sum(position) WHERE account ~ 'Expenses' GROUP BY account ORDER BY account",
    "SELECT date, account, units(position), cost(position) WHERE cost_number IS NOT NULL ORDER BY date, account, currency, number",
    "SELECT account, sum(units(position)) GROUP BY account ORDER BY account",
    "SELECT narration, number WHERE number < 0 ORDER BY number, narration",
    "SELECT date, cost_date, cost_label ORDER BY date, account, currency, number",
    "SELECT str(number), currency ORDER BY currency, number",
    "SELECT DISTINCT currency ORDER BY currency",
    "SELECT * FROM #prices",
    "SELECT date, entry_meta('nn') AS n ORDER BY date, account, currency, number",
    "SELECT meta('pm'), any_meta('nn'), entry_meta('lineno') AS l, account ORDER BY date, account, currency, number",
    "SELECT n, d FROM (SELECT entry_meta('nn') AS n, date AS d) ORDER BY d",
    "SELECT account, convert(sum(position), 'USD') AS c, sum(position) AS s GROUP BY account ORDER BY account",
    "SELECT convert(sum(position), 'USD') AS c WHERE account = 'Assets:Empty' GROUP BY account",
    "BALANCES",
    "BALANCES AT cost",
    "JOURNAL 'Assets'",
];

/// Queries whose HEADER line rledger names differently, compared from the
/// separator down: bean-query heads a shorthand's columns with the
/// expression it desugars to (`SUM((position))`, `MAXWIDTH(payee, 48)`),
/// rledger with the plain names. A column-naming question, not layout
/// (#2221; `KNOWN_HEADER_DIVERGENCES` in `scripts/compat-bql-test.py`).
/// The column widths, and so the separator, still agree.
const HEADER_NAMED_DIFFERENTLY: &[&str] = &["BALANCES", "BALANCES AT cost", "JOURNAL 'Assets'"];

/// The section header that opens each query's recorded output.
const SECTION: &str = "### QUERY: ";

fn fixtures() -> PathBuf {
    common::test_fixtures_dir().join("query_text_layout")
}

/// Parse a recording into `(query, output)` pairs, in file order.
fn parse_recording(text: &str) -> Vec<(String, String)> {
    let mut sections = Vec::new();
    for chunk in text.split(SECTION).skip(1) {
        let (query, output) = chunk.split_once('\n').unwrap_or((chunk, ""));
        sections.push((query.to_string(), output.to_string()));
    }
    sections
}

/// Render `(query, output)` pairs as a recording.
fn render_recording(sections: &[(String, String)]) -> String {
    let mut out = String::new();
    for (query, output) in sections {
        out.push_str(SECTION);
        out.push_str(query);
        out.push('\n');
        out.push_str(output);
    }
    out
}

/// The recording of `ledger`, checked to hold exactly [`QUERIES`], in order.
fn recording(ledger: &str) -> Vec<(String, String)> {
    let path = fixtures().join(format!("{ledger}.expected"));
    let text =
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    let sections = parse_recording(&text);
    let recorded: Vec<&str> = sections.iter().map(|(q, _)| q.as_str()).collect();
    assert_eq!(
        recorded,
        QUERIES,
        "{} does not record exactly QUERIES; re-record it (see the module docs)",
        path.display()
    );
    sections
}

/// Copy `ledger` into a fresh temp dir, so nothing a run writes lands in the
/// checkout, and return the dir and the copy's path.
fn ledger_copy(ledger: &str) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join(format!("{ledger}.beancount"));
    std::fs::copy(fixtures().join(format!("{ledger}.beancount")), &path).expect("copy ledger");
    (dir, path)
}

/// Run `bin` with `args` and return its stdout, failing on a non-zero exit.
fn stdout_of(mut command: Command, what: &str) -> String {
    let output = command
        .output()
        .unwrap_or_else(|e| panic!("run {what}: {e}"));
    assert!(
        output.status.success(),
        "{what} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap_or_else(|e| panic!("{what}: non-UTF-8 stdout: {e}"))
}

fn rledger_query(dir: &Path, ledger: &Path, query: &str) -> String {
    let mut command = Command::new(common::rledger_binary());
    command
        .args(["query", "--no-errors"])
        .arg(ledger)
        .arg(query)
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .env("PROGRAMDATA", dir);
    stdout_of(command, &format!("rledger query {query:?}"))
}

/// `expected` and `actual` compared as the test compares them: whole, or
/// from the separator down for a query in [`HEADER_NAMED_DIFFERENTLY`].
fn comparable<'a>(query: &str, output: &'a str) -> &'a str {
    if HEADER_NAMED_DIFFERENTLY.contains(&query) {
        output.split_once('\n').map_or("", |(_, rest)| rest)
    } else {
        output
    }
}

#[test]
fn test_query_text_matches_recorded_bean_query_output() {
    let mut mismatches = Vec::new();
    let mut compared = 0;
    for ledger in LEDGERS {
        let (dir, path) = ledger_copy(ledger);
        for (query, expected) in recording(ledger) {
            let actual = rledger_query(dir.path(), &path, &query);
            compared += 1;
            if comparable(&query, &actual) != comparable(&query, &expected) {
                mismatches.push(format!(
                    "{ledger}: {query}\n--- bean-query\n{expected}--- rledger\n{actual}"
                ));
            }
        }
    }
    assert_eq!(compared, LEDGERS.len() * QUERIES.len());
    assert!(
        mismatches.is_empty(),
        "{} of {compared} query outputs differ from bean-query's:\n\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

/// The bean-query to run: `RLEDGER_BEAN_QUERY`, else `bean-query` on `PATH`,
/// if it is the version the recordings were made with. `None` (after
/// printing [`SKIP_MARKER`]) when there is none, unless
/// `RLEDGER_REQUIRE_BEAN_QUERY` is set, which panics instead.
fn bean_query() -> Option<PathBuf> {
    let bin = std::env::var_os("RLEDGER_BEAN_QUERY")
        .map_or_else(|| PathBuf::from("bean-query"), PathBuf::from);
    let required = std::env::var_os("RLEDGER_REQUIRE_BEAN_QUERY").is_some();
    let version = Command::new(&bin)
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
    let problem = match version {
        None => format!("{} cannot be run", bin.display()),
        Some(v) if v != BEAN_QUERY_VERSION => {
            format!("{} is `{v}`, not `{BEAN_QUERY_VERSION}`", bin.display())
        }
        Some(_) => return Some(bin),
    };
    assert!(!required, "RLEDGER_REQUIRE_BEAN_QUERY is set but {problem}");
    eprintln!("{SKIP_MARKER} ({problem})");
    None
}

#[test]
fn test_recorded_outputs_are_what_bean_query_prints() {
    let Some(bin) = bean_query() else {
        return;
    };
    let bless = std::env::var_os("RLEDGER_BLESS_QUERY_TEXT").is_some();
    let mut mismatches = Vec::new();
    for ledger in LEDGERS {
        let (dir, path) = ledger_copy(ledger);
        let live: Vec<(String, String)> = QUERIES
            .iter()
            .map(|query| {
                let mut command = Command::new(&bin);
                command.arg(&path).arg(query).current_dir(dir.path());
                let output = stdout_of(command, &format!("bean-query {query:?}"));
                ((*query).to_string(), output)
            })
            .collect();
        if bless {
            let target = fixtures().join(format!("{ledger}.expected"));
            std::fs::write(&target, render_recording(&live)).expect("write recording");
            continue;
        }
        for ((query, recorded), (_, printed)) in recording(ledger).iter().zip(&live) {
            if recorded != printed {
                mismatches.push(format!(
                    "{ledger}: {query}\n--- recorded\n{recorded}--- bean-query\n{printed}"
                ));
            }
        }
    }
    assert!(
        mismatches.is_empty(),
        "the recordings are not what bean-query prints; re-record them (see the module docs):\n\n{}",
        mismatches.join("\n")
    );
}

/// The recording format round-trips, empty outputs and trailing spaces
/// included, so a recording read back is the bytes bean-query printed.
#[test]
fn test_recording_round_trips() {
    let sections = vec![
        ("SELECT a".to_string(), "a  \n-  \nx  \n".to_string()),
        ("SELECT b WHERE FALSE".to_string(), String::new()),
        ("SELECT c".to_string(), "c\n-\n \n".to_string()),
    ];
    assert_eq!(parse_recording(&render_recording(&sections)), sections);
}
