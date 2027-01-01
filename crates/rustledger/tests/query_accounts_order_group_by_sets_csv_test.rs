//! Three `rledger query` behaviors, each checked against bean-query
//! (beanquery 0.2.0 on beancount 3.2.3) on the same ledger.
//!
//! - `#accounts` rows are in ledger order, as bean-query's are: each account
//!   where its first `open` or `close` comes in the sorted directives
//!   (beancount's `get_account_open_close` dict). They used to be sorted by
//!   account name. bean-query's output is matched byte for byte, apart from
//!   the line ending (below).
//! - `GROUP BY` a set or list column (`tags`, `links`, `other_accounts`,
//!   `open.currencies`) groups by its value, where bean-query refuses it with
//!   `GROUP-BY a non-hashable type is not supported`: rledger's extension,
//!   `docs/reference/compatibility.md` Q-44.
//! - CSV lines end with `\n`, where Python's `csv` writes `\r\n` for
//!   bean-query: compatibility.md Q-45.

mod common;

use std::path::Path;
use std::process::Command;

fn query(file: &Path, bql: &str) -> String {
    let out = Command::new(common::rledger_binary())
        .args(["query", "--no-cache", "-f", "csv"])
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
    String::from_utf8(out.stdout).expect("utf-8 output")
}

fn ledger(files: &[(&str, &str)]) -> (tempfile::TempDir, std::path::PathBuf) {
    let dir = tempfile::tempdir().expect("tempdir");
    for (name, text) in files {
        std::fs::write(dir.path().join(name), text).expect("write ledger");
    }
    let path = dir.path().join(files[0].0);
    (dir, path)
}

/// Opens out of name order and out of file order, across an include, and a
/// closed account. (Two same-date opens in different files can still differ
/// from bean-query's order: B-11.)
#[test]
fn test_query_accounts_rows_are_in_ledger_order() {
    let (_dir, path) = ledger(&[
        (
            "main.beancount",
            "include \"other.beancount\"
2024-01-05 open Assets:Zeta
2024-01-01 open Liabilities:Card
2024-01-03 open Assets:Alpha USD
2024-01-02 close Income:Old
2023-06-01 open Income:Old
",
        ),
        (
            "other.beancount",
            "2024-01-04 open Equity:Opening
2024-01-02 open Expenses:Food
",
        ),
    ]);
    // bean-query's output, with `\r\n` read as `\n`.
    assert_eq!(
        query(
            &path,
            "SELECT account, open.date, close.date FROM #accounts"
        ),
        "account,open.date,close.date\n\
         Income:Old,2023-06-01,2024-01-02\n\
         Liabilities:Card,2024-01-01,\n\
         Expenses:Food,2024-01-02,\n\
         Assets:Alpha,2024-01-03,\n\
         Equity:Opening,2024-01-04,\n\
         Assets:Zeta,2024-01-05,\n"
    );
}

/// The opens `auto_accounts` inserts take their place in the sorted
/// directives, so their accounts come in at their first use, as there. An
/// account used but never opened (and no plugin) has no row in either tool.
#[test]
fn test_query_accounts_auto_opened_rows_are_in_ledger_order() {
    let (_dir, path) = ledger(&[(
        "ledger.beancount",
        "plugin \"beancount.plugins.auto_accounts\"
2020-01-05 open Assets:Zeta
2020-02-01 * \"x\"
  Assets:Zeta  10 USD
  Equity:Auto
2019-01-01 * \"y\"
  Assets:Beta  10 USD
  Equity:Auto
2020-03-01 open Assets:Aardvark
",
    )]);
    assert_eq!(
        query(&path, "SELECT account, open.date FROM #accounts"),
        "account,open.date\n\
         Assets:Beta,2019-01-01\n\
         Equity:Auto,2019-01-01\n\
         Assets:Zeta,2020-01-05\n\
         Assets:Aardvark,2020-03-01\n"
    );
}

const SETS_LEDGER: &str = "2020-01-01 open Assets:A
2020-01-01 open Assets:B USD,EUR
2020-01-01 open Assets:C EUR,USD
2020-01-01 open Income:X
2020-02-01 * \"x\" #b #a ^l1
  Assets:A  10 USD
  Income:X
2020-02-02 * \"y\" #a #b
  Assets:A  10 USD
  Income:X
2020-02-03 * \"z\"
  Assets:A  10 USD
  Income:X
2020-02-04 * \"w\" #a
  Assets:A  10 USD
  Assets:B  -5 USD
  Income:X
";

/// bean-query refuses each of these queries with `GROUP-BY a non-hashable
/// type is not supported: "Column(name='tags')"` (and so on). rledger
/// groups by the value: equal sets are one group however the tags were
/// written (`#b #a` and `#a #b`), the empty set is a group, and the groups
/// come in the order each is first met. `open.currencies` is a list, so its
/// order counts: `['USD', 'EUR']` and `['EUR', 'USD']` are two groups, and
/// an `open` naming no currencies is the NULL group.
#[test]
fn test_query_group_by_a_set_or_list_column_groups_by_its_value() {
    let (_dir, path) = ledger(&[("ledger.beancount", SETS_LEDGER)]);
    assert_eq!(
        query(&path, "SELECT tags, count(*) GROUP BY tags"),
        "tags,count(*)\n\"a,b\",4\n,2\na,3\n"
    );
    assert_eq!(
        query(&path, "SELECT links, count(*) GROUP BY links"),
        "links,count(*)\nl1,2\n,7\n"
    );
    assert_eq!(
        query(
            &path,
            "SELECT other_accounts, count(*) GROUP BY other_accounts"
        ),
        "other_accounts,count(*)\n\
         Income:X,3\n\
         Assets:A,3\n\
         \"Assets:B,Income:X\",1\n\
         \"Assets:A,Income:X\",1\n\
         \"Assets:A,Assets:B\",1\n"
    );
    assert_eq!(
        query(
            &path,
            "SELECT open.currencies, count(*) FROM #accounts GROUP BY open.currencies"
        ),
        "open.currencies,count(*)\n,2\n\"['USD', 'EUR']\",1\n\"['EUR', 'USD']\",1\n"
    );
}

/// Every CSV line, the header's included, ends with `\n` and none with
/// `\r\n`, which is what bean-query writes
/// (`date,narration\r\n2020-02-01,x\r\n...`).
#[test]
fn test_query_csv_lines_end_with_a_bare_newline() {
    let (_dir, path) = ledger(&[("ledger.beancount", SETS_LEDGER)]);
    let out = query(&path, "SELECT date, narration FROM #transactions LIMIT 2");
    assert_eq!(out, "date,narration\n2020-02-01,x\n2020-02-02,y\n");
    assert!(!out.contains('\r'), "{out:?}");
}
