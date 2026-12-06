//! #3359: rledger's own reports show a held quantity with the decimal places
//! it has, where they used to round it to the commodity's most common written
//! precision.
//!
//! The fixture is the issue's: VTI is written twice in whole units (20, 10)
//! and once with one place (-4.5), so its most common precision is 0 and the
//! 25.5 VTI held (a 15.5-unit lot at 200.00 and a 10-unit lot at 210.00)
//! showed as `26`, the 15.5-unit lot as `16`. VACHR, accrued in whole hours
//! but once 4.5, does the same on the income side: -20.5 showed as `-21`.
//!
//! Units now keep their places, up to the most the ledger wrote for the
//! commodity (`DisplayContext::format_units_number`); costs, cost basis and
//! currency amounts keep the display precision. BQL output stays at
//! bean-query's display precision (`26 VTI`), pinned below so this fix can
//! never leak into it.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const FRACTIONAL_HOLDING: &str = r#"2024-01-01 open Assets:Broker VTI
2024-01-01 open Assets:Cash USD
2024-01-01 open Income:Gains USD
2024-01-01 open Assets:Vacation VACHR
2024-01-01 open Income:Vacation VACHR

2024-01-10 * "Buy"
  Assets:Broker   20 VTI {200.00 USD}
  Assets:Cash   -4000.00 USD

2024-01-31 * "Accrue"
  Assets:Vacation   8 VACHR
  Income:Vacation  -8 VACHR

2024-02-10 * "Buy"
  Assets:Broker   10 VTI {210.00 USD}
  Assets:Cash   -2100.00 USD

2024-02-29 * "Accrue"
  Assets:Vacation   8 VACHR
  Income:Vacation  -8 VACHR

2024-03-10 * "Sell part"
  Assets:Broker   -4.5 VTI {200.00 USD} @ 220.00 USD
  Assets:Cash    990.00 USD
  Income:Gains

2024-03-31 * "Accrue"
  Assets:Vacation   4.5 VACHR
  Income:Vacation  -4.5 VACHR
"#;

/// The fixture written into its own temp dir (rledger writes a cache file
/// next to the ledger).
fn fixture() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::TempDir::new().expect("temp dir");
    let path = dir.path().join("fractional.beancount");
    std::fs::write(&path, FRACTIONAL_HOLDING).expect("write fixture");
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

/// The lines of `text` containing `needle`, for a failure message.
fn lines_with<'a>(text: &'a str, needle: &str) -> Vec<&'a str> {
    text.lines().filter(|l| l.contains(needle)).collect()
}

#[test]
fn test_report_holdings_keeps_fractional_units() {
    let (_dir, path) = fixture();

    let text = report(&path, "holdings", "text");
    let row = lines_with(&text, "Assets:Broker");
    assert_eq!(row.len(), 1, "{text}");
    let cells: Vec<&str> = row[0].split_whitespace().collect();
    assert_eq!(cells, ["Assets:Broker", "25.5", "VTI", "5200.00", "USD"]);

    let csv = report(&path, "holdings", "csv");
    assert!(
        csv.lines()
            .any(|l| l == "Assets:Broker,25.5,VTI,5200.00,USD"),
        "{csv}"
    );
    // A currency holding is unchanged: still at the display precision.
    assert!(
        csv.lines()
            .any(|l| l == "Assets:Cash,-5110.00,USD,-5110.00,USD"),
        "{csv}"
    );

    let json = report(&path, "holdings", "json");
    assert!(
        json.contains(
            r#"{"account": "Assets:Broker", "units": "25.5", "currency": "VTI", "cost_basis": "5200.00", "cost_currency": "USD"}"#
        ),
        "{json}"
    );
}

#[test]
fn test_report_balances_keeps_fractional_lot_units() {
    let (_dir, path) = fixture();

    let text = report(&path, "balances", "text");
    let lot = lines_with(&text, "200.00 USD");
    assert_eq!(lot.len(), 1, "{text}");
    assert_eq!(
        lot[0].split_whitespace().take(2).collect::<Vec<_>>(),
        ["15.5", "VTI"]
    );
    let lot = lines_with(&text, "210.00 USD");
    assert_eq!(lot.len(), 1, "{text}");
    assert_eq!(
        lot[0].split_whitespace().take(2).collect::<Vec<_>>(),
        ["10", "VTI"]
    );
    assert!(text.contains(" -5110.00 USD\n"), "{text}");

    let csv = report(&path, "balances", "csv");
    assert!(
        csv.lines()
            .any(|l| l == "Assets:Broker,15.5,VTI,\"{ 200.00 USD, 2024-01-10}\""),
        "{csv}"
    );
    assert!(
        csv.lines().any(|l| l == "Income:Vacation,-20.5,VACHR,"),
        "{csv}"
    );

    let json = report(&path, "balances", "json");
    assert!(
        json.contains(r#""account": "Assets:Broker", "amount": "15.5", "currency": "VTI""#),
        "{json}"
    );
}

#[test]
fn test_report_balsheet_keeps_fractional_units() {
    let (_dir, path) = fixture();

    let text = report(&path, "balsheet", "text");
    let lot = lines_with(&text, "Assets:Broker");
    assert!(
        lot.iter()
            .any(|l| l.split_whitespace().take(2).eq(["15.5", "VTI"])),
        "{text}"
    );
    // The section total and the net worth: 25.5 VTI, and 20.5 VACHR.
    assert!(
        lines_with(&text, "Total Assets")
            .iter()
            .any(|l| l.split_whitespace().take(2).eq(["25.5", "VTI"])),
        "{text}"
    );
    assert!(
        lines_with(&text, "Total Assets")
            .iter()
            .any(|l| l.split_whitespace().take(2).eq(["20.5", "VACHR"])),
        "{text}"
    );

    let csv = report(&path, "balsheet", "csv");
    assert!(
        csv.lines().any(|l| l == "Net Worth,TOTAL,25.5,VTI,"),
        "{csv}"
    );
    assert!(
        csv.lines()
            .any(|l| l.starts_with("Assets,Assets:Broker,15.5,VTI,")),
        "{csv}"
    );

    let json = report(&path, "balsheet", "json");
    assert!(json.contains(r#""VTI": "25.5""#), "{json}");
    assert!(
        json.contains(r#""account": "Assets:Broker", "amount": "15.5", "currency": "VTI""#),
        "{json}"
    );
}

#[test]
fn test_report_income_keeps_fractional_units() {
    let (_dir, path) = fixture();

    let text = report(&path, "income", "text");
    assert!(
        lines_with(&text, "Income:Vacation")
            .iter()
            .any(|l| l.split_whitespace().take(2).eq(["-20.5", "VACHR"])),
        "{text}"
    );
    assert!(
        lines_with(&text, "Total Income")
            .iter()
            .any(|l| l.split_whitespace().take(2).eq(["-20.5", "VACHR"])),
        "{text}"
    );
    // Money keeps the display precision.
    assert!(
        lines_with(&text, "Income:Gains")
            .iter()
            .any(|l| l.split_whitespace().take(2).eq(["-90.00", "USD"])),
        "{text}"
    );

    let csv = report(&path, "income", "csv");
    assert!(
        csv.lines()
            .any(|l| l == "Income,Income:Vacation,-20.5,VACHR"),
        "{csv}"
    );
    assert!(
        csv.lines().any(|l| l == "Net Income,TOTAL,20.5,VACHR"),
        "{csv}"
    );

    let json = report(&path, "income", "json");
    assert!(json.contains(r#""VACHR": "20.5""#), "{json}");
}

#[test]
fn test_report_networth_keeps_fractional_units() {
    let (_dir, path) = fixture();

    let text = report(&path, "networth", "text");
    let last = text
        .lines()
        .rev()
        .find(|l| l.contains("VTI"))
        .expect("a VTI row");
    assert!(last.contains(" 25.5 VTI"), "{text}");
    assert!(last.contains(" 20.5 VACHR"), "{text}");
    assert!(last.contains(" -5110.00 USD"), "{text}");

    let csv = report(&path, "networth", "csv");
    assert!(csv.lines().any(|l| l.ends_with(",VTI,25.5")), "{csv}");

    let json = report(&path, "networth", "json");
    assert!(
        json.contains(r#""currency": "VTI", "amount": "25.5""#),
        "{json}"
    );
}

/// BQL is at bean-query parity, which renders the same sum as `26 VTI`: the
/// reports' units rendering must not leak into query output.
#[test]
fn test_query_units_stay_at_display_precision() {
    let (_dir, path) = fixture();
    let out = Command::new(common::rledger_binary())
        .arg("query")
        .arg(&path)
        .arg("SELECT sum(units(position)) AS units WHERE currency = 'VTI'")
        .output()
        .expect("run rledger query");
    assert!(
        out.status.success(),
        "query failed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    let out = String::from_utf8_lossy(&out.stdout);
    assert!(out.contains("26 VTI"), "{out}");
    assert!(!out.contains("25.5"), "{out}");
}
