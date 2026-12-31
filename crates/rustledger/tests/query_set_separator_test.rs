//! A set or list cell in CSV and `joinstr()` join their elements with a bare
//! `,`, as bean-query does (#3598); the text writer joins a set cell with two
//! spaces and is unchanged.
//!
//! Expected output is bean-query's (beanquery 0.2.0 on beancount 3.2.3) on
//! the same ledger, byte for byte apart from the line ending (Python's `csv`
//! writes `\r\n`, rledger `\n`: compatibility.md Q-45). Before #3598 the
//! CSV cells and `joinstr()` read `a, b`.

mod common;

use std::path::Path;
use std::process::Command;

const LEDGER: &str = "2024-01-01 open Assets:Cash
2024-01-01 open Income:Job
2024-01-01 open Income:Bonus
2024-01-02 * \"pay\" #b #a ^l2 ^l1
  Assets:Cash   10 USD
  Income:Job   -4 USD
  Income:Bonus
2024-01-03 * \"plain\"
  Assets:Cash   1 USD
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

const POSTINGS: &str = "SELECT tags, links, other_accounts, joinstr(tags), joinstr(links), \
                        joinstr(other_accounts) WHERE account = 'Assets:Cash'";

const TRANSACTIONS: &str = "SELECT tags, links, accounts FROM #transactions";

#[test]
fn test_query_csv_set_cells_and_joinstr_join_with_a_bare_comma() {
    let (_dir, path) = ledger();
    assert_eq!(
        query(&path, "csv", POSTINGS),
        "tags,links,other_accounts,joinstr(tags),joinstr(links),joinstr(other_accounts)\n\
         \"a,b\",\"l1,l2\",\"Income:Bonus,Income:Job\",\"a,b\",\"l1,l2\",\"Income:Bonus,Income:Job\"\n\
         ,,Income:Job,,,Income:Job\n"
    );
    assert_eq!(
        query(&path, "csv", TRANSACTIONS),
        "tags,links,accounts\n\
         \"a,b\",\"l1,l2\",\"Assets:Cash,Income:Bonus,Income:Job\"\n\
         ,,\"Assets:Cash,Income:Job\"\n"
    );
}

/// The text writer joins a set cell with two spaces, as bean-query's does;
/// `joinstr()` is a string there, so it reads `a,b` in text too.
#[test]
fn test_query_text_set_cells_keep_two_spaces_and_joinstr_is_a_bare_comma() {
    let (_dir, path) = ledger();
    assert_eq!(
        query(&path, "text", POSTINGS),
        "tags  links        other_accounts       joi  joins  joinstr(other_accounts)\n\
         ----  ------  ------------------------  ---  -----  -----------------------\n\
         a  b  l1  l2  Income:Bonus  Income:Job  a,b  l1,l2  Income:Bonus,Income:Job\n\
         \x20             Income:Job                            Income:Job             \n"
    );
    assert_eq!(
        query(&path, "text", TRANSACTIONS),
        "tags  links                  accounts              \n\
         ----  ------  -------------------------------------\n\
         a  b  l1  l2  Assets:Cash  Income:Bonus  Income:Job\n\
         \x20             Assets:Cash  Income:Job              \n"
    );
}

/// JSON keeps a set as an array, so only the `joinstr()` string changes.
#[test]
fn test_query_json_sets_stay_arrays_and_joinstr_is_a_bare_comma() {
    let (_dir, path) = ledger();
    let json: serde_json::Value =
        serde_json::from_str(&query(&path, "json", POSTINGS)).expect("json");
    assert_eq!(
        json["rows"][0],
        serde_json::json!([
            ["a", "b"],
            ["l1", "l2"],
            ["Income:Bonus", "Income:Job"],
            "a,b",
            "l1,l2",
            "Income:Bonus,Income:Job"
        ])
    );
}
