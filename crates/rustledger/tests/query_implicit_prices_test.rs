//! BQL prices come from `price` directives only, as in beancount (#3393).
//!
//! Beancount's price map is built from `Price` entries; a posting's `@`
//! price or cost becomes one only when `beancount.plugins.implicit_prices`
//! inserts it. rledger used to read transaction postings itself, so
//! `convert(position, 'USD')` on `100 EUR @ 1.10 USD` gave `110.00 USD`
//! where bean-query leaves `100 EUR`. The expected tables below are
//! bean-query 0.2.0's (beancount 3.2.3) output on the same ledgers.

mod common;

use std::process::Command;

const LEDGER: &str = r#"2024-01-01 open Assets:Cash
2024-01-01 open Assets:Euro
2024-01-01 open Assets:Stock

2024-01-02 * "buy euros"
  Assets:Euro  100 EUR @ 1.10 USD
  Assets:Cash

2024-01-03 * "buy stock"
  Assets:Stock  10 HOOL {100.00 USD}
  Assets:Cash
"#;

const PLUGIN: &str = "plugin \"beancount.plugins.implicit_prices\"\n\n";

const CONVERT: &str = "SELECT account, convert(position, 'USD') AS c, value(position) AS v, \
                       getprice('EUR', 'USD') AS p";

/// Run `rledger query` on `ledger` and return stdout, failing on a
/// non-zero exit.
fn query(ledger: &str, bql: &str) -> String {
    let dir = tempfile::TempDir::new().expect("temp dir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, ledger).expect("write ledger");
    let out = Command::new(common::rledger_binary())
        .arg("query")
        .arg("--no-cache")
        .arg(&file)
        .arg(bql)
        .env("HOME", dir.path())
        .env("XDG_CONFIG_HOME", dir.path())
        .output()
        .expect("run rledger query");
    assert!(
        out.status.success(),
        "rledger query failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("utf8 stdout")
}

/// The expected table, one line per entry. Lines are spelled out with
/// their trailing spaces, which bean-query pads every cell to.
fn table(lines: &[&str]) -> String {
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

#[test]
fn test_query_convert_without_implicit_prices_plugin_leaves_units() {
    assert_eq!(
        query(LEDGER, CONVERT),
        table(&[
            "  account           c              v        p",
            "------------  -------------  -------------  -",
            "Assets:Euro     100    EUR     100    EUR    ",
            "Assets:Cash    -110.00 USD    -110.00 USD    ",
            "Assets:Stock     10    HOOL     10    HOOL   ",
            "Assets:Cash   -1000.00 USD   -1000.00 USD    ",
        ])
    );
}

#[test]
fn test_query_convert_with_implicit_prices_plugin_converts() {
    assert_eq!(
        query(&format!("{PLUGIN}{LEDGER}"), CONVERT),
        table(&[
            "  account          c             v         p  ",
            "------------  ------------  ------------  ----",
            "Assets:Euro     110.00 USD    100    EUR  1.10",
            "Assets:Cash    -110.00 USD   -110.00 USD  1.10",
            "Assets:Stock   1000.00 USD   1000.00 USD  1.10",
            "Assets:Cash   -1000.00 USD  -1000.00 USD  1.10",
        ])
    );
}

#[test]
fn test_query_prices_table_lists_plugin_prices_only() {
    assert_eq!(query(LEDGER, "SELECT * FROM #prices"), "");
    assert_eq!(
        query(&format!("{PLUGIN}{LEDGER}"), "SELECT * FROM #prices"),
        table(&[
            "   date     curr     amount  ",
            "----------  ----  -----------",
            "2024-01-02  EUR      1.10 USD",
            "2024-01-03  HOOL   100.00 USD",
        ])
    );
}
