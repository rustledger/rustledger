//! #3578: `report holdings` listed only Assets accounts, so a position at
//! cost in Liabilities (a short option) was left out. Fava's holdings report
//! selects `account_sortkey(account) ~ "^[01]"`, Assets and Liabilities, in
//! `ORDER BY account_sortkey(account), currency` order; the report now does
//! the same, by the configured root names.
//!
//! Expected rows are bean-query 0.2.0's (beancount 3.2.3) for Fava's query
//! on each fixture:
//!
//! ```text
//! SELECT account, units(sum(position)) AS units, cost(sum(position)) AS book_value
//! WHERE account_sortkey(account) ~ "^[01]"
//! GROUP BY account, cost_currency, account_sortkey(account), currency
//! ORDER BY account_sortkey(account), currency
//! ```

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// The issue's ledger, plus a balance in each of Equity, Income and Expenses
/// (which stay out) and an uncosted Liabilities balance.
const SHORT_OPTION: &str = r#"2024-01-01 open Assets:Cash
2024-01-01 open Liabilities:Broker
2024-01-01 open Liabilities:Card
2024-01-01 open Equity:Opening
2024-01-01 open Income:Salary
2024-01-01 open Expenses:Food

2024-01-01 * "Opening"
  Assets:Cash        1000.00 USD
  Equity:Opening    -1000.00 USD

2024-01-02 * "Sell to open"
  Liabilities:Broker   -2 HOOL_240621_P50 {150.00 USD}
  Assets:Cash          300.00 USD

2024-01-03 * "Pay"
  Assets:Cash         500.00 USD
  Income:Salary      -500.00 USD

2024-01-04 * "Lunch"
  Expenses:Food        25.00 USD
  Liabilities:Card    -25.00 USD
"#;

/// Renamed Assets and Liabilities roots. `Schulden` sorts before `Vermoegen`
/// by name, but Fava's `account_sortkey` order puts Assets first.
const RENAMED_ROOTS: &str = r#"option "name_assets" "Vermoegen"
option "name_liabilities" "Schulden"

2024-01-01 open Vermoegen:Cash
2024-01-01 open Schulden:Broker
2024-01-01 open Equity:Opening

2024-01-01 * "Opening"
  Vermoegen:Cash     1000.00 USD
  Equity:Opening    -1000.00 USD

2024-01-02 * "Sell to open"
  Schulden:Broker   -2 HOOL_240621_P50 {150.00 USD}
  Vermoegen:Cash     300.00 USD
"#;

/// `ledger` written into its own temp dir (rledger writes a cache file next
/// to the ledger).
fn fixture(ledger: &str) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::TempDir::new().expect("temp dir");
    let path = dir.path().join("holdings.beancount");
    std::fs::write(&path, ledger).expect("write fixture");
    (dir, path)
}

fn holdings(path: &Path, format: &str) -> String {
    let out = Command::new(common::rledger_binary())
        .arg("report")
        .arg(path)
        .args(["holdings", "--format", format, "--no-pager"])
        .output()
        .expect("run rledger report holdings");
    assert!(
        out.status.success(),
        "report holdings --format {format} failed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The text report's data rows, split into columns (the lines after the
/// dashed header rule).
fn text_rows(text: &str) -> Vec<Vec<String>> {
    text.lines()
        .skip_while(|l| !l.starts_with("---"))
        .skip(1)
        .map(|l| l.split_whitespace().map(str::to_owned).collect())
        .collect()
}

#[test]
fn test_report_holdings_lists_liabilities_with_their_sign() {
    let (_dir, path) = fixture(SHORT_OPTION);

    let csv = holdings(&path, "csv");
    assert_eq!(
        csv.lines().collect::<Vec<_>>(),
        [
            "account,units,currency,cost_basis,cost_currency",
            "Assets:Cash,1800.00,USD,1800.00,USD",
            "Liabilities:Broker,-2,HOOL_240621_P50,-300.00,USD",
            "Liabilities:Card,-25.00,USD,-25.00,USD",
        ],
        "{csv}"
    );

    let json = holdings(&path, "json");
    assert_eq!(
        json.lines().collect::<Vec<_>>(),
        [
            "[",
            r#"  {"account": "Assets:Cash", "units": "1800.00", "currency": "USD", "cost_basis": "1800.00", "cost_currency": "USD"},"#,
            r#"  {"account": "Liabilities:Broker", "units": "-2", "currency": "HOOL_240621_P50", "cost_basis": "-300.00", "cost_currency": "USD"},"#,
            r#"  {"account": "Liabilities:Card", "units": "-25.00", "currency": "USD", "cost_basis": "-25.00", "cost_currency": "USD"}"#,
            "]",
        ],
        "{json}"
    );

    let text = holdings(&path, "text");
    assert_eq!(
        text_rows(&text),
        [
            ["Assets:Cash", "1800.00", "USD", "1800.00", "USD"],
            [
                "Liabilities:Broker",
                "-2",
                "HOOL_240621_P50",
                "-300.00",
                "USD"
            ],
            ["Liabilities:Card", "-25.00", "USD", "-25.00", "USD"],
        ],
        "{text}"
    );
    for root in ["Equity", "Income", "Expenses"] {
        for (format, out) in [("csv", &csv), ("json", &json), ("text", &text)] {
            assert!(!out.contains(root), "{root} in the {format} report: {out}");
        }
    }
}

#[test]
fn test_report_holdings_follows_renamed_roots_in_sortkey_order() {
    let (_dir, path) = fixture(RENAMED_ROOTS);

    let csv = holdings(&path, "csv");
    assert_eq!(
        csv.lines().collect::<Vec<_>>(),
        [
            "account,units,currency,cost_basis,cost_currency",
            "Vermoegen:Cash,1300.00,USD,1300.00,USD",
            "Schulden:Broker,-2,HOOL_240621_P50,-300.00,USD",
        ],
        "{csv}"
    );

    let json = holdings(&path, "json");
    assert_eq!(
        json.lines().collect::<Vec<_>>(),
        [
            "[",
            r#"  {"account": "Vermoegen:Cash", "units": "1300.00", "currency": "USD", "cost_basis": "1300.00", "cost_currency": "USD"},"#,
            r#"  {"account": "Schulden:Broker", "units": "-2", "currency": "HOOL_240621_P50", "cost_basis": "-300.00", "cost_currency": "USD"}"#,
            "]",
        ],
        "{json}"
    );

    let text = holdings(&path, "text");
    assert_eq!(
        text_rows(&text),
        [
            ["Vermoegen:Cash", "1300.00", "USD", "1300.00", "USD"],
            ["Schulden:Broker", "-2", "HOOL_240621_P50", "-300.00", "USD"],
        ],
        "{text}"
    );
    assert!(!text.contains("Equity"), "{text}");
}
