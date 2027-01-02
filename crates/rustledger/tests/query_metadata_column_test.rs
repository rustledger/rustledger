//! `rledger query` renders a column by its static type, as bean-query does,
//! not by the variant of its first value (#3622), pinned on the layout
//! fixture `tests/fixtures/query_text_layout/metadata.beancount`.
//!
//! - A metadata column (`meta()`, `entry_meta()`, `any_meta()`; bean-query's
//!   `object` type) shows each value as Python's `str()` does: `True` /
//!   `False` for a boolean, an amount's number as written. A `bool` column
//!   stays `TRUE` / `FALSE`. The CSV below is bean-query's (beanquery 0.2.0
//!   on beancount 3.2.3), with its `\r\n` read as `\n` (compatibility.md
//!   Q-45). The text table is pinned against bean-query by
//!   `query_text_layout_parity`.
//! - `convert` of an inventory is an inventory on every row, in JSON too:
//!   one position in the target currency is not an amount, and an empty
//!   inventory has no position rather than being `0 USD`.

mod common;

use std::path::PathBuf;
use std::process::Command;

fn ledger() -> PathBuf {
    common::test_fixtures_dir().join("query_text_layout/metadata.beancount")
}

fn query(format: &str, bql: &str) -> String {
    let out = Command::new(common::rledger_binary())
        .args(["query", "--no-cache", "--no-errors", "-f", format])
        .arg(ledger())
        .arg(bql)
        .output()
        .expect("run rledger query");
    assert!(
        out.status.success(),
        "rledger query failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("utf-8 output")
}

#[test]
fn test_query_csv_metadata_column_shows_python_str() {
    assert_eq!(
        query(
            "csv",
            "SELECT date, entry_meta('nn') AS n, meta('pm') AS p, entry_meta('lineno') AS l, \
             account ~ 'Cash' AS c WHERE account ~ '^Assets' ORDER BY date"
        ),
        "date,n,p,l,c\n\
         2020-01-02,2.50,,11,TRUE\n\
         2020-01-03,10,True,15,TRUE\n\
         2020-01-04,123.4,,20,FALSE\n\
         2020-01-05,True,,24,FALSE\n\
         2020-01-06,2021-03-04,2.5,28,FALSE\n\
         2020-01-07,5.5 USD,str,33,FALSE\n\
         2020-01-08,False,,38,FALSE\n\
         2020-01-09,Assets:Cash,,42,TRUE\n\
         2020-01-10,-7,False,47,TRUE\n\
         2020-01-11,1000,,52,FALSE\n"
    );
}

#[test]
fn test_query_json_convert_of_an_inventory_is_an_inventory_on_every_row() {
    let json: serde_json::Value = serde_json::from_str(&query(
        "json",
        "SELECT account, convert(sum(position), 'USD') AS c GROUP BY account ORDER BY account",
    ))
    .expect("JSON parses");
    let cells: Vec<(String, Vec<String>)> = json["rows"]
        .as_array()
        .expect("rows")
        .iter()
        .map(|row| {
            let positions = row[1]["positions"]
                .as_array()
                .unwrap_or_else(|| panic!("not an inventory: {row}"))
                .iter()
                .map(|p| {
                    format!(
                        "{} {}",
                        p["units"]["number"].as_str().expect("number"),
                        p["units"]["currency"].as_str().expect("currency")
                    )
                })
                .collect();
            (row[0].as_str().expect("account").to_string(), positions)
        })
        .collect();
    let expected: Vec<(String, Vec<String>)> = [
        ("Assets:Cash", vec!["11.50 USD"]),
        ("Assets:Empty", vec![]),
        ("Assets:Yen", vec!["36.1000 USD", "3 XYZ"]),
        ("Income:Salary", vec!["-53.6000 USD"]),
    ]
    .into_iter()
    .map(|(account, positions)| {
        (
            account.to_string(),
            positions.into_iter().map(str::to_string).collect(),
        )
    })
    .collect();
    assert_eq!(cells, expected);
}
