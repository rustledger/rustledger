//! `rledger report register` and `report journal --running` (#2741): the
//! running-balance column.
//!
//! The running total is the mixed inventory of the postings `--account`
//! matched (every posting when there is no filter), shown after each
//! posting. It is computed over the whole report before `--limit` drops rows
//! from the top, and a windowed report's opening-balance summaries sort
//! first among same-date rows so the totals carry the pre-window balances
//! in from the first row.

mod common;

use std::io::Write;
use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

const LEDGER: &str = r#"option "operating_currency" "USD"

2024-01-01 open Assets:Bank USD
2024-01-01 open Assets:Euro EUR
2024-01-01 open Expenses:Food USD
2024-01-01 open Income:Salary USD

2024-01-05 * "salary"
  Assets:Bank  1000.00 USD
  Income:Salary

2024-01-06 * "groceries"
  Expenses:Food  50.00 USD
  Assets:Bank

2024-01-07 * "fx"
  Assets:Euro  200.00 EUR @@ 220.00 USD
  Assets:Bank  -220.00 USD

2024-01-08 * "lunch"
  Expenses:Food  12.50 USD
  Assets:Bank
"#;

fn write_fixture(source: &str) -> tempfile::NamedTempFile {
    let mut f = tempfile::Builder::new()
        .prefix("report-register-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    f
}

fn run_raw(binary: &PathBuf, args: &[&str]) -> std::process::Output {
    Command::new(binary)
        .args(args)
        .arg("--no-pager")
        .output()
        .unwrap_or_else(|e| panic!("run rledger {args:?}: {e}"))
}

fn run(binary: &PathBuf, args: &[&str]) -> String {
    let out = run_raw(binary, args);
    assert!(
        out.status.success(),
        "rledger {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn json(binary: &PathBuf, args: &[&str]) -> Value {
    let stdout = run(binary, args);
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("not JSON ({e}): {stdout}"))
}

/// `(account, running_total)` for every posting row, in order.
fn running_rows(v: &Value) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for txn in v.as_array().expect("journal is an array") {
        for p in txn["postings"].as_array().expect("postings array") {
            out.push((
                p["account"].as_str().expect("account").to_string(),
                p["running_total"]
                    .as_str()
                    .expect("running_total field")
                    .to_string(),
            ));
        }
    }
    out
}

fn rows(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
    pairs
        .iter()
        .map(|(a, r)| (a.to_string(), r.to_string()))
        .collect()
}

#[test]
fn register_is_the_journal_plus_the_running_column() {
    let bin = require_rledger!();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();

    // No payee in this ledger, so the description lines never contain the
    // payee/narration separator and a `|` can only be the column's.
    let journal = run(&bin, &["report", path, "journal"]);
    assert!(journal.starts_with("Transaction Journal"), "{journal}");
    assert!(
        !journal.contains(" | "),
        "plain journal must stay columnless: {journal}"
    );

    let register = run(&bin, &["report", path, "register"]);
    assert!(register.starts_with("Transaction Register"), "{register}");
    assert!(
        register.contains(" | 1000.00 USD"),
        "register must carry the running column: {register}"
    );
    // The exact rendered line pins the columns (#2741): account padded to
    // 50, the number right-aligned in 12, the currency left-aligned in the
    // widest one shown (3 here), then the total after `| `.
    assert!(
        register.contains(
            "  Assets:Bank                                             -220.00 USD | 200.00 EUR, -220.00 USD"
        ),
        "{register}"
    );
    // An empty total leaves the bare `|` last, and no posting line ends in
    // the whitespace `trim_end` is there to eat.
    let posting_lines: Vec<&str> = register.lines().filter(|l| l.starts_with("  ")).collect();
    assert!(
        posting_lines.iter().any(|l| l.ends_with('|')),
        "a zero running total must leave the bare `|` last: {register}"
    );
    assert!(
        posting_lines.iter().all(|l| *l == l.trim_end()),
        "no posting line may end in whitespace: {register:?}"
    );

    let journal_running = run(&bin, &["report", path, "journal", "--running"]);
    assert!(
        journal_running.starts_with("Transaction Journal"),
        "{journal_running}"
    );
    assert!(
        journal_running.contains(" | 1000.00 USD"),
        "journal --running must carry the running column: {journal_running}"
    );
}

#[test]
fn running_total_is_the_mixed_inventory_of_every_posting_shown() {
    let bin = require_rledger!();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();

    let v = json(&bin, &["report", path, "-f", "json", "register"]);
    // Unfiltered, every posting moves the total — so a balanced ledger's
    // column zigzags back to zero like hledger's, and stays non-zero only
    // where a cost/price conversion changed the currency mix (the fx row).
    assert_eq!(
        running_rows(&v),
        rows(&[
            ("Assets:Bank", "1000.00 USD"),
            ("Income:Salary", ""),
            ("Expenses:Food", "50.00 USD"),
            ("Assets:Bank", ""),
            ("Assets:Euro", "200.00 EUR"),
            ("Assets:Bank", "200.00 EUR, -220.00 USD"),
            ("Expenses:Food", "200.00 EUR, -207.50 USD"),
            ("Assets:Bank", "200.00 EUR, -220.00 USD"),
        ])
    );
}

#[test]
fn running_total_counts_only_the_postings_the_account_filter_matched() {
    let bin = require_rledger!();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();

    // The journal filter keeps whole transactions, so both legs of each are
    // shown — but only the matched legs move the total, which is what makes
    // `--account Assets:Bank` read as the bank balance over time.
    let v = json(
        &bin,
        &[
            "report",
            path,
            "-f",
            "json",
            "register",
            "--account",
            "Assets:Bank",
        ],
    );
    assert_eq!(
        running_rows(&v),
        rows(&[
            ("Assets:Bank", "1000.00 USD"),
            ("Income:Salary", "1000.00 USD"),
            ("Expenses:Food", "1000.00 USD"),
            ("Assets:Bank", "950.00 USD"),
            ("Assets:Euro", "950.00 USD"),
            ("Assets:Bank", "730.00 USD"),
            ("Expenses:Food", "730.00 USD"),
            ("Assets:Bank", "717.50 USD"),
        ])
    );
}

#[test]
fn the_total_as_of_each_row_survives_limit_dropping_rows() {
    let bin = require_rledger!();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();

    // `--limit` drops rows from the top: the two rows it keeps are fx and
    // lunch, and their totals still carry salary and groceries.
    let v = json(
        &bin,
        &["report", path, "-f", "json", "register", "--limit", "2"],
    );
    assert_eq!(
        running_rows(&v),
        rows(&[
            ("Assets:Euro", "200.00 EUR"),
            ("Assets:Bank", "200.00 EUR, -220.00 USD"),
            ("Expenses:Food", "200.00 EUR, -207.50 USD"),
            ("Assets:Bank", "200.00 EUR, -220.00 USD"),
        ])
    );
}

#[test]
fn windowed_register_carries_the_opening_balances_in() {
    let bin = require_rledger!();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();

    // The window starts on fx's own date, which is where an opening-balance
    // summary and a real transaction collide: the summary sorts first (it IS
    // the pre-window history), so even the first row's total is the bank's
    // carried-in 950.00 USD and not zero.
    let v = json(
        &bin,
        &[
            "report",
            path,
            "-f",
            "json",
            "register",
            "--from",
            "2024-01-07",
            "--account",
            "Assets:Bank",
        ],
    );
    let txns = v.as_array().expect("journal is an array");
    assert_eq!(txns[0]["flag"], "S", "{v}");
    assert_eq!(txns[0]["narration"], "Opening balance", "{v}");
    assert_eq!(
        running_rows(&v),
        rows(&[
            ("Assets:Bank", "950.00 USD"),
            ("Equity:Opening-Balances", "950.00 USD"),
            ("Assets:Euro", "950.00 USD"),
            ("Assets:Bank", "730.00 USD"),
            ("Expenses:Food", "730.00 USD"),
            ("Assets:Bank", "717.50 USD"),
        ])
    );
}

#[test]
fn csv_carries_the_running_total_column_and_quotes_it() {
    let bin = require_rledger!();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();

    let csv = run(&bin, &["report", path, "-f", "csv", "register"]);
    assert_eq!(
        csv.lines().next(),
        Some("date,flag,payee,narration,account,amount,currency,running_total"),
        "{csv}"
    );
    // The mixed total contains a comma, so the field must be escaped.
    assert!(
        csv.contains(",\"200.00 EUR, -220.00 USD\""),
        "the running total must be CSV-escaped: {csv}"
    );

    let plain = run(&bin, &["report", path, "-f", "csv", "journal"]);
    assert_eq!(
        plain.lines().next(),
        Some("date,flag,payee,narration,account,amount,currency"),
        "{plain}"
    );
}

#[test]
fn json_running_total_only_when_asked_for() {
    let bin = require_rledger!();
    let f = write_fixture(LEDGER);
    let path = f.path().to_str().unwrap();

    let v = json(&bin, &["report", path, "-f", "json", "journal"]);
    for txn in v.as_array().expect("journal is an array") {
        for p in txn["postings"].as_array().expect("postings array") {
            assert!(
                p.get("running_total").is_none(),
                "plain journal must stay columnless: {v}"
            );
        }
    }
}

/// Three currencies, one of which (`CHF`, the widest) moves only in the first
/// transaction and `EUR` returns to zero and comes back: the shape that pins
/// the running column's per-currency rendering (each currency is rendered
/// when it moves and reused while it does not).
const MIXED: &str = r#"
2024-01-01 open Assets:Bank
2024-01-01 open Assets:Euro
2024-01-01 open Assets:Franc
2024-01-01 open Equity:Opening

2024-01-02 * "open"
  Assets:Franc   5.5 CHF
  Equity:Opening  -5.5 CHF

2024-01-03 * "Shop" "euros in"
  Assets:Euro   10.00 EUR
  Assets:Bank  -11.00 USD

2024-01-04 * "euros out"
  Assets:Euro  -10.00 EUR
  Assets:Bank   11.00 USD

2024-01-05 * "euros back"
  Assets:Euro    2.50 EUR
  Assets:Bank   -3.00 USD
"#;

#[test]
fn register_text_is_exact_for_a_mixed_currency_ledger() {
    let bin = require_rledger!();
    let f = write_fixture(MIXED);
    let path = f.path().to_str().unwrap();

    let register = run(&bin, &["report", path, "register"]);
    let expected = "\
Transaction Register
================================================================================

2024-01-02 * open
  Assets:Franc                                                5.5 CHF | 5.5 CHF
  Equity:Opening                                             -5.5 CHF |

2024-01-03 * Shop | euros in
  Assets:Euro                                               10.00 EUR | 10.00 EUR
  Assets:Bank                                              -11.00 USD | 10.00 EUR, -11.00 USD

2024-01-04 * euros out
  Assets:Euro                                              -10.00 EUR | -11.00 USD
  Assets:Bank                                               11.00 USD |

2024-01-05 * euros back
  Assets:Euro                                                2.50 EUR | 2.50 EUR
  Assets:Bank                                               -3.00 USD | 2.50 EUR, -3.00 USD

";
    assert_eq!(register, expected);
}

#[test]
fn a_currency_that_moved_only_in_rows_limit_dropped_still_shows_its_total() {
    let bin = require_rledger!();
    let f = write_fixture(MIXED);
    let path = f.path().to_str().unwrap();

    // `--account Assets` keeps CHF's only move (the dropped first row) in the
    // total; the rows shown move EUR and USD alone, so CHF's figure is the
    // one the hidden row left.
    let v = json(
        &bin,
        &[
            "report",
            path,
            "-f",
            "json",
            "register",
            "--account",
            "Assets",
            "--limit",
            "2",
        ],
    );
    assert_eq!(
        running_rows(&v),
        rows(&[
            ("Assets:Euro", "5.5 CHF, -11.00 USD"),
            ("Assets:Bank", "5.5 CHF"),
            ("Assets:Euro", "5.5 CHF, 2.50 EUR"),
            ("Assets:Bank", "5.5 CHF, 2.50 EUR, -3.00 USD"),
        ])
    );
}

#[test]
fn a_running_total_past_the_ceiling_writes_no_partial_report() {
    let bin = require_rledger!();
    // The first transaction's rows are fine; the second's total overflows.
    // The report is refused before its first row, not cut off after it.
    let f = write_fixture(
        "2024-01-01 open Assets:A\n\
         2024-01-01 open Assets:B\n\
         2024-01-01 open Equity:E1\n\
         2024-01-01 open Equity:E2\n\
         2024-01-15 * \"small\"\n\
        \x20 Assets:A    1 USD\n\
        \x20 Equity:E1  -1 USD\n\
         2024-02-01 * \"two big asset legs\"\n\
        \x20 Assets:A    40000000000000000000000000000 USD\n\
        \x20 Assets:B    40000000000000000000000000000 USD\n\
        \x20 Equity:E1  -40000000000000000000000000000 USD\n\
        \x20 Equity:E2  -40000000000000000000000000000 USD\n",
    );
    let path = f.path().to_str().unwrap();
    for args in [
        &["report", path, "register"][..],
        &["report", path, "-f", "csv", "register"][..],
        &["report", path, "-f", "json", "register"][..],
    ] {
        let out = run_raw(&bin, args);
        assert!(!out.status.success(), "{args:?} must fail");
        assert!(
            out.stdout.is_empty(),
            "{args:?} wrote a partial report: {}",
            String::from_utf8_lossy(&out.stdout)
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("exceeds the representable range"),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
