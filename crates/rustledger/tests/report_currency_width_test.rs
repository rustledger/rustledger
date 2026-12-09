//! The `balsheet` and `income` text reports pad every currency to the widest
//! one in the report, so the account (or `Total …`) column lines up.
//!
//! They used to write `{currency:>4}` of a `Currency`, whose `Display`
//! ignores a format width, so nothing was padded and a `VTSAX` row pushed its
//! account two columns right of a `USD` row's. The width is one for the
//! whole report (every section), counted in `char`s; a row whose lot has a
//! cost keeps its account after the cost. JSON and CSV carry no padding.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// Three- and five-letter currencies (and a four-letter one held at cost)
/// across every section of both reports.
const LEDGER: &str = r#"2024-01-01 open Assets:Bank USD
2024-01-01 open Assets:Euro EUR
2024-01-01 open Assets:Crypto BTC
2024-01-01 open Assets:Fund VTSAX
2024-01-01 open Assets:Broker AAPL
2024-01-01 open Liabilities:Card USD
2024-01-01 open Equity:Opening-Balances
2024-01-01 open Income:Salary USD
2024-01-01 open Income:Staking BTC
2024-01-01 open Income:Dividends VTSAX
2024-01-01 open Expenses:Food EUR

2024-01-02 * "Opening"
  Assets:Euro       300.00 EUR
  Assets:Crypto     0.4 BTC
  Assets:Fund       10 VTSAX
  Equity:Opening-Balances

2024-01-03 * "Pay"
  Assets:Bank      1234.56 USD
  Income:Salary   -1234.56 USD

2024-01-04 * "Stake"
  Assets:Crypto     0.1 BTC
  Income:Staking   -0.1 BTC

2024-01-05 * "Dinner"
  Expenses:Food      50.00 EUR
  Assets:Euro       -50.00 EUR

2024-01-06 * "Card"
  Liabilities:Card  -20.00 USD
  Assets:Bank        20.00 USD

2024-01-07 * "Dividend"
  Assets:Fund        0.5 VTSAX
  Income:Dividends  -0.5 VTSAX

2024-01-08 * "Buy"
  Assets:Broker     2 AAPL {100.00 USD}
  Assets:Bank    -200.00 USD
"#;

/// The ledger written into its own temp dir (rledger writes a cache file
/// next to the ledger).
fn fixture() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::TempDir::new().expect("temp dir");
    let path = dir.path().join("widths.beancount");
    std::fs::write(&path, LEDGER).expect("write fixture");
    (dir, path)
}

fn report(path: &Path, report: &str, format: &str) -> String {
    let out = Command::new(common::rledger_binary())
        .arg("report")
        .arg(path)
        .args([report, "--format", format, "--no-pager"])
        .output()
        .expect("run rledger report");
    assert!(
        out.status.success(),
        "report {report} --format {format} failed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn test_report_balsheet_pads_currency_to_widest() {
    let (_dir, path) = fixture();
    let expected = "\
Balance Sheet
============================================================

Assets
------------------------------------------------------------
       1054.56 USD    Assets:Bank
             2 AAPL  { 100.00 USD, 2024-01-08}  Assets:Broker
           0.5 BTC    Assets:Crypto
        250.00 EUR    Assets:Euro
          10.5 VTSAX  Assets:Fund

             2 AAPL   Total Assets
           0.5 BTC    Total Assets
        250.00 EUR    Total Assets
       1054.56 USD    Total Assets
          10.5 VTSAX  Total Assets

Liabilities
------------------------------------------------------------
        -20.00 USD    Liabilities:Card

        -20.00 USD    Total Liabilities

Equity
------------------------------------------------------------
         50.00 EUR    Equity:Earnings:Current
          -0.5 VTSAX  Equity:Earnings:Current
      -1234.56 USD    Equity:Earnings:Current
          -0.1 BTC    Equity:Earnings:Current
       -300.00 EUR    Equity:Opening-Balances
          -0.4 BTC    Equity:Opening-Balances
         -10.0 VTSAX  Equity:Opening-Balances

          -0.5 BTC    Total Equity
       -250.00 EUR    Total Equity
      -1234.56 USD    Total Equity
         -10.5 VTSAX  Total Equity

Net Worth
------------------------------------------------------------
             2 AAPL
           0.5 BTC
        250.00 EUR
       1034.56 USD
          10.5 VTSAX
";
    assert_eq!(report(&path, "balsheet", "text"), expected);
}

#[test]
fn test_report_income_pads_currency_to_widest() {
    let (_dir, path) = fixture();
    // The Expenses section holds only EUR, yet pads it to VTSAX's width from
    // the Income section: one width for the whole report.
    let expected = "\
Income Statement
============================================================

Income
------------------------------------------------------------
          -0.5 VTSAX  Income:Dividends
      -1234.56 USD    Income:Salary
          -0.1 BTC    Income:Staking

          -0.1 BTC    Total Income
      -1234.56 USD    Total Income
          -0.5 VTSAX  Total Income

Expenses
------------------------------------------------------------
         50.00 EUR    Expenses:Food

         50.00 EUR    Total Expenses

Net Income
------------------------------------------------------------
           0.1 BTC
        -50.00 EUR
       1234.56 USD
           0.5 VTSAX
";
    assert_eq!(report(&path, "income", "text"), expected);
}

#[test]
fn test_report_balsheet_income_machine_formats_carry_no_padding() {
    let (_dir, path) = fixture();
    let csv = report(&path, "balsheet", "csv");
    assert!(
        csv.lines().any(|l| l == "Assets,Assets:Bank,1054.56,USD,"),
        "{csv}"
    );
    assert!(
        csv.lines().any(|l| l == "Assets,Assets:Fund,10.5,VTSAX,"),
        "{csv}"
    );
    let json = report(&path, "income", "json");
    assert!(
        json.contains(
            r#"{"section": "Income", "account": "Income:Salary", "amount": "-1234.56", "currency": "USD"}"#
        ),
        "{json}"
    );
}
