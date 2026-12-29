//! Output-format regression tests for `rledger report stats`.

mod common;

use serde_json::{Value, json};
use std::io::Write;
use std::process::Command;

const EMPTY_LEDGER: &str = "2024-01-01 open Assets:Cash USD\n";
const ONE_TRANSACTION: &str = r#"2024-01-01 open Assets:Cash USD
2024-01-01 open Expenses:Food USD
2024-01-02 * "coffee"
  Assets:Cash  -1 USD
  Expenses:Food  1 USD
"#;

fn write_ledger(source: &str) -> tempfile::NamedTempFile {
    let mut file = tempfile::Builder::new()
        .prefix("report-stats-")
        .suffix(".beancount")
        .tempfile()
        .expect("create ledger");
    file.write_all(source.as_bytes()).expect("write ledger");
    file
}

fn run_rledger(file: &std::path::Path, format: &str) -> String {
    let output = Command::new(common::rledger_binary())
        .args([
            "report",
            file.to_str().expect("UTF-8 temp path"),
            "stats",
            "--format",
            format,
            "--no-cache",
            "--no-pager",
        ])
        .output()
        .expect("run rledger report stats");
    assert!(
        output.status.success(),
        "rledger report stats failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("UTF-8 report output")
}

#[test]
fn report_stats_json_includes_counts_and_transaction_dates() {
    let file = write_ledger(ONE_TRANSACTION);
    let output: Value = serde_json::from_str(&run_rledger(file.path(), "json"))
        .expect("stats JSON should be one valid object");

    assert_eq!(
        output,
        json!({
            "transactions": 1,
            "postings": 2,
            "accounts": 2,
            "commodities_declared": 0,
            "currencies_used": 1,
            "balance_assertions": 0,
            "prices": 0,
            "pads": 0,
            "events": 0,
            "notes": 0,
            "documents": 0,
            "queries": 0,
            "custom": 0,
            "total_directives": 3,
            "first_date": "2024-01-02",
            "last_date": "2024-01-02"
        })
    );
}

#[test]
fn report_stats_json_and_csv_share_one_key_order() {
    let file = write_ledger(ONE_TRANSACTION);
    let json = run_rledger(file.path(), "json");
    let csv = run_rledger(file.path(), "csv");

    let json_keys: Vec<&str> = json
        .trim()
        .trim_matches(|c| c == '{' || c == '}')
        .split(',')
        .map(|field| field.split(':').next().unwrap().trim_matches('"'))
        .collect();
    let csv_keys: Vec<&str> = csv
        .lines()
        .skip(1)
        .map(|row| row.split(',').next().unwrap())
        .collect();

    assert_eq!(json_keys, csv_keys);
    assert_eq!(
        csv_keys,
        [
            "transactions",
            "postings",
            "accounts",
            "commodities_declared",
            "currencies_used",
            "balance_assertions",
            "prices",
            "pads",
            "events",
            "notes",
            "documents",
            "queries",
            "custom",
            "total_directives",
            "first_date",
            "last_date",
        ]
    );
    assert!(csv.ends_with("first_date,2024-01-02\nlast_date,2024-01-02\n"));
}

#[test]
fn report_stats_csv_has_key_value_rows_and_empty_dates_without_transactions() {
    let file = write_ledger(EMPTY_LEDGER);
    let output = run_rledger(file.path(), "csv");

    assert_eq!(
        output,
        "key,value\n\
transactions,0\n\
postings,0\n\
accounts,1\n\
commodities_declared,0\n\
currencies_used,1\n\
balance_assertions,0\n\
prices,0\n\
pads,0\n\
events,0\n\
notes,0\n\
documents,0\n\
queries,0\n\
custom,0\n\
total_directives,1\n\
first_date,\n\
last_date,\n"
    );
}

#[test]
fn report_stats_json_uses_null_dates_for_one_line_ledger_without_transactions() {
    let file = write_ledger(EMPTY_LEDGER);
    let output: Value = serde_json::from_str(&run_rledger(file.path(), "json"))
        .expect("stats JSON should be one valid object");

    assert_eq!(output["first_date"], Value::Null);
    assert_eq!(output["last_date"], Value::Null);
    assert_eq!(output["transactions"], 0);
    assert_eq!(output["total_directives"], 1);
}

#[test]
fn report_stats_text_lists_declared_commodities_and_used_currencies() {
    let file = write_ledger(EMPTY_LEDGER);
    let output = run_rledger(file.path(), "text");

    assert_eq!(
        output,
        format!(
            concat!(
                "Ledger Statistics\n{}\n\nFile: {}\n\nDate Range:\n\nDirectives:\n",
                "  Transactions:              0\n",
                "  Postings:                  0\n",
                "  Accounts:                  1\n",
                "  Commodities declared:      0\n",
                "  Currencies used:           1\n",
                "  Balance Assertions:        0\n",
                "  Prices:                    0\n",
                "  Pads:                      0\n",
                "  Events:                    0\n",
                "  Notes:                     0\n",
                "  Documents:                 0\n",
                "  Queries:                   0\n",
                "  Custom:                    0\n",
                "\nTotal Directives:            1\n"
            ),
            "=".repeat(40),
            file.path().display(),
        )
    );
}

#[cfg(feature = "ag-rledger")]
#[test]
fn ag_rledger_report_stats_returns_the_json_object_as_data() {
    let file = write_ledger(EMPTY_LEDGER);
    let output = Command::new(env!("CARGO_BIN_EXE_ag-rledger"))
        .args([
            "report",
            file.path().to_str().expect("UTF-8 temp path"),
            "stats",
            "--format",
            "json",
            "--no-cache",
        ])
        .output()
        .expect("run ag-rledger report stats");
    assert!(
        output.status.success(),
        "ag-rledger report stats failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    let envelope: Value = serde_json::from_slice(&output.stdout).expect("JSON envelope");
    assert_eq!(envelope["ok"], true);
    assert_eq!(envelope["result"]["data"]["transactions"], 0);
    assert_eq!(envelope["result"]["data"]["first_date"], Value::Null);
    assert_eq!(envelope["result"]["data"]["last_date"], Value::Null);
}
