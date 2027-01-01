//! Two `rledger query` outputs, each pinned against bean-query's.
//!
//! - `open.currencies` is the Python list beancount's `Open` holds, in the
//!   order the directive declares it: `['USD', 'EUR', 'CAD']` in a text
//!   cell, a CSV cell and `str()`, a JSON array in that order (#3609). It
//!   printed as a sorted set, `CAD  EUR  USD` and `"CAD,EUR,USD"`.
//! - In CSV, a row whose one field is empty (an empty string, NULL, an empty
//!   set) is `""`, as Python's `csv` writes it, not an empty line that a CSV
//!   reader skips as no row (#3610). A row of two or more fields is
//!   unchanged.
//!
//! Expected output is bean-query's (beanquery 0.2.0 on beancount 3.2.3) on
//! the same ledger, byte for byte apart from the line ending (Python's `csv`
//! writes `\r\n`, rledger `\n`: compatibility.md Q-45). JSON is rledger's
//! own surface.

mod common;

use std::path::Path;
use std::process::Command;

const LEDGER: &str = "2024-01-01 open Assets:Cash USD,EUR,CAD
2024-01-01 open Income:Job
2024-01-02 * \"pay\"
  Assets:Cash  10 USD
  Income:Job
";

fn query(file: &Path, format: &str, bql: &str) -> String {
    let out = Command::new(common::rledger_binary())
        .args(["query", "--no-cache", "-f", format])
        .arg(file)
        .arg(bql)
        .output()
        .expect("run rledger query");
    assert!(
        out.status.success(),
        "rledger query failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn ledger() -> (tempfile::TempDir, std::path::PathBuf) {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("ledger.beancount");
    std::fs::write(&path, LEDGER).expect("write ledger");
    (dir, path)
}

const CURRENCIES: &str = "SELECT account, open.currencies, str(open.currencies) FROM #accounts";

#[test]
fn test_query_open_currencies_text_is_the_declared_list() {
    let (_dir, path) = ledger();
    assert_eq!(
        query(&path, "text", CURRENCIES),
        "  account       open.currencies      str(open.currencies)\n\
         -----------  ---------------------  ---------------------\n\
         Assets:Cash  ['USD', 'EUR', 'CAD']  ['USD', 'EUR', 'CAD']\n\
         Income:Job                                               \n"
    );
}

#[test]
fn test_query_open_currencies_csv_is_the_declared_list() {
    let (_dir, path) = ledger();
    assert_eq!(
        query(&path, "csv", CURRENCIES),
        "account,open.currencies,str(open.currencies)\n\
         Assets:Cash,\"['USD', 'EUR', 'CAD']\",\"['USD', 'EUR', 'CAD']\"\n\
         Income:Job,,\n"
    );
    // One column: the NULL of `Income:Job` is `""` (#3610).
    assert_eq!(
        query(&path, "csv", "SELECT open.currencies FROM #accounts"),
        "open.currencies\n\"['USD', 'EUR', 'CAD']\"\n\"\"\n"
    );
}

#[test]
fn test_query_open_currencies_json_is_an_array_in_declared_order() {
    let (_dir, path) = ledger();
    let json: serde_json::Value = serde_json::from_str(&query(
        &path,
        "json",
        "SELECT open.currencies, currencies FROM #accounts",
    ))
    .expect("json output");
    assert_eq!(
        json["rows"],
        serde_json::json!([[["USD", "EUR", "CAD"], ["USD", "EUR", "CAD"]], [null, []]])
    );
}

/// A one-field row that is empty is `""`, whatever made it empty; with two
/// fields the empty ones are bare, as there.
#[test]
fn test_query_csv_lone_empty_field_is_quoted() {
    let (_dir, path) = ledger();
    for (bql, header) in [
        ("SELECT payee", "payee"),
        ("SELECT ''", "''"),
        ("SELECT NULL", "NULL"),
        ("SELECT tags", "tags"),
    ] {
        assert_eq!(
            query(&path, "csv", bql),
            format!("{header}\n\"\"\n\"\"\n"),
            "{bql}"
        );
    }
    assert_eq!(
        query(&path, "csv", "SELECT payee, tags"),
        "payee,tags\n,\n,\n"
    );
    assert_eq!(
        query(&path, "csv", "SELECT payee, account"),
        "payee,account\n,Assets:Cash\n,Income:Job\n"
    );
}
