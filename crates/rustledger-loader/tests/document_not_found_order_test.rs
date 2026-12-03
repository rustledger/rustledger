//! A missing document (E8001) is listed before the regular plugins' errors
//! and before every other late finding, as beancount lists it.
//!
//! beancount checks document files in `beancount.ops.documents`, a plugin it
//! runs before the user's plugins, and checks balances and the rest after
//! them. So `bean-check` prints `File does not exist` before a user plugin's
//! errors and before a `Balance failed` dated earlier than the document.
//! v0.24.0 printed the same order (it checked documents in the early phase);
//! moving the check to late validation (#2683) listed a `balance` failure
//! dated before a missing document ahead of it.

#![cfg(all(feature = "validation", feature = "plugins"))]

use rustledger_loader::{LoadOptions, load};

/// `(code, line)` of every error, in the order the loader reports them.
fn codes_and_lines(source: &str) -> Vec<(String, Option<usize>)> {
    let dir = tempfile::tempdir().expect("tempdir");
    let ledger_path = dir.path().join("ledger.beancount");
    std::fs::write(&ledger_path, source).expect("write ledger");
    let ledger = load(&ledger_path, &LoadOptions::default()).expect("loads");
    ledger
        .errors
        .iter()
        .map(|e| (e.code.clone(), e.location.as_ref().map(|l| l.line)))
        .collect()
}

#[test]
fn test_document_not_found_listed_before_an_earlier_failed_balance() {
    // The `balance` is dated (and written) before the documents.
    let source = "\
2020-01-01 open Assets:Checking USD
2020-01-01 open Equity:Opening

2020-01-02 *
  Assets:Checking  10 USD
  Equity:Opening

2020-01-03 balance Assets:Checking  5 USD

2020-01-04 document Assets:Checking \"missing-jan.pdf\"
2020-01-05 document Assets:Checking \"missing-feb.pdf\"
";
    assert_eq!(
        codes_and_lines(source),
        vec![
            ("E8001".to_string(), Some(10)),
            ("E8001".to_string(), Some(11)),
            ("E2001".to_string(), Some(8)),
        ],
    );
}

#[test]
fn test_document_not_found_listed_before_a_regular_plugin_error() {
    // `leafonly` reports `Assets:Checking` (line 2), which has postings and
    // a sub-account, after the documents and before the balance.
    let source = "\
plugin \"beancount.plugins.leafonly\"
2020-01-01 open Assets:Checking USD
2020-01-01 open Assets:Checking:Sub USD
2020-01-01 open Equity:Opening

2020-01-02 *
  Assets:Checking  10 USD
  Equity:Opening

2020-01-03 balance Assets:Checking  5 USD

2020-01-04 document Assets:Checking \"missing-jan.pdf\"
";
    assert_eq!(
        codes_and_lines(source),
        vec![
            ("E8001".to_string(), Some(12)),
            ("PLUGIN".to_string(), Some(2)),
            ("E2001".to_string(), Some(10)),
        ],
    );
}
