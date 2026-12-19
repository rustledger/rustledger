//! #3458: `report holdings` grouped positions by account and units currency
//! only, took the cost currency from the first lot it saw, and added up the
//! cost bases of lots held in different currencies (`10 EUR` + `20 USD` was
//! shown as `30 EUR`).
//!
//! It now reads the account inventories every balance report reads
//! (`report_balances_of`) and lists one row per account, units currency and
//! cost currency, as bean-query's
//! `GROUP BY account, currency, cost_currency` does; the cost basis is
//! `Inventory::book_value`, checked, so an out-of-range total is an error
//! instead of a panic.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The issue's ledger, plus a second EUR lot and a sale from the first, so
/// the EUR row is the sum of what is left of two lots.
const MIXED_COST_CURRENCIES: &str = r#"2020-01-01 open Assets:A "FIFO"
2020-01-01 open Assets:Cash

2023-01-01 * "A"
  Assets:A 1 ABC {10 EUR}
  Assets:Cash -10 EUR

2023-01-02 * "B"
  Assets:A 1 ABC {20 USD}
  Assets:Cash -20 USD

2023-01-03 * "C"
  Assets:A 2 ABC {10 EUR}
  Assets:Cash -20 EUR

2023-01-04 * "D"
  Assets:A -1 ABC {}
  Assets:Cash 10 EUR
"#;

/// `ledger` written into its own temp dir (rledger writes a cache file next
/// to the ledger).
fn fixture(ledger: &str) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::TempDir::new().expect("temp dir");
    let path = dir.path().join("holdings.beancount");
    std::fs::write(&path, ledger).expect("write fixture");
    (dir, path)
}

fn run_holdings(path: &Path, format: &str) -> Output {
    Command::new(common::rledger_binary())
        .arg("report")
        .arg(path)
        .args(["holdings", "--format", format, "--no-pager"])
        .output()
        .expect("run rledger report holdings")
}

fn holdings(path: &Path, format: &str) -> String {
    let out = run_holdings(path, format);
    assert!(
        out.status.success(),
        "report holdings --format {format} failed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Lots of one commodity at costs in different currencies are separate rows.
/// Expected rows are bean-query 0.2.0's (beancount 3.2.3) for
/// `SELECT account, units(sum(position)), cost(sum(position))
///  WHERE account ~ '^Assets' GROUP BY account, currency, cost_currency`:
/// `Assets:A 2 ABC 20 EUR`, `Assets:A 1 ABC 20 USD`,
/// `Assets:Cash -20 EUR -20 EUR`, `Assets:Cash -20 USD -20 USD`.
#[test]
fn test_report_holdings_splits_rows_by_cost_currency() {
    let (_dir, path) = fixture(MIXED_COST_CURRENCIES);

    let csv = holdings(&path, "csv");
    assert_eq!(
        csv.lines().collect::<Vec<_>>(),
        [
            "account,units,currency,cost_basis,cost_currency",
            "Assets:A,2,ABC,20,EUR",
            "Assets:A,1,ABC,20,USD",
            "Assets:Cash,-20,EUR,-20,EUR",
            "Assets:Cash,-20,USD,-20,USD",
        ],
        "{csv}"
    );

    let json = holdings(&path, "json");
    for row in [
        r#"{"account": "Assets:A", "units": "2", "currency": "ABC", "cost_basis": "20", "cost_currency": "EUR"}"#,
        r#"{"account": "Assets:A", "units": "1", "currency": "ABC", "cost_basis": "20", "cost_currency": "USD"}"#,
    ] {
        assert!(json.contains(row), "missing {row} in {json}");
    }

    let text = holdings(&path, "text");
    let rows: Vec<Vec<&str>> = text
        .lines()
        .filter(|l| l.starts_with("Assets:A "))
        .map(|l| l.split_whitespace().collect())
        .collect();
    assert_eq!(
        rows,
        [
            ["Assets:A", "2", "ABC", "20", "EUR"],
            ["Assets:A", "1", "ABC", "20", "USD"],
        ],
        "{text}"
    );
}

/// Units held without a cost are a row of their own, not added into a
/// costed row of the same commodity (whose basis is in another currency).
#[test]
fn test_report_holdings_keeps_uncosted_units_apart() {
    let (_dir, path) = fixture(
        r#"2020-01-01 open Assets:A
2020-01-01 open Assets:Cash
2020-01-01 open Income:Gift

2023-01-01 * "Buy"
  Assets:A 2 ABC {10.00 USD}
  Assets:Cash -20.00 USD

2023-01-02 * "Gift"
  Assets:A 3 ABC
  Income:Gift -3 ABC
"#,
    );

    let csv = holdings(&path, "csv");
    let rows: Vec<&str> = csv.lines().filter(|l| l.starts_with("Assets:A,")).collect();
    assert_eq!(
        rows,
        ["Assets:A,3,ABC,3,ABC", "Assets:A,2,ABC,20.00,USD"],
        "{csv}"
    );
}

/// A cost basis beyond the decimal range is an error, never a panic or a
/// clamped figure shown as exact. Two lots of `5e28 USD` each pass
/// `rledger check` (each transaction balances against its own cash account)
/// but their sum, the row's cost basis, does not fit.
#[test]
fn test_report_holdings_out_of_range_cost_basis_is_an_error() {
    let (_dir, path) = fixture(
        r#"2020-01-01 open Assets:A
2020-01-01 open Assets:Cash1
2020-01-01 open Assets:Cash2

2023-01-01 * "Buy"
  Assets:A 1 ABC {50000000000000000000000000000 USD}
  Assets:Cash1 -50000000000000000000000000000 USD

2023-01-02 * "Buy"
  Assets:A 1 ABC {50000000000000000000000000000 USD}
  Assets:Cash2 -50000000000000000000000000000 USD
"#,
    );

    let check = Command::new(common::rledger_binary())
        .arg("check")
        .arg(&path)
        .output()
        .expect("run rledger check");
    assert!(
        check.status.success(),
        "the fixture must be a valid ledger: {}{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );

    let out = run_holdings(&path, "csv");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "stderr: {stderr}");
    assert!(
        stderr.contains("USD total is too large to represent"),
        "stderr: {stderr}"
    );
}
