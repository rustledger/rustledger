//! A transaction whose only posting is elided loads as beancount loads it.
//!
//! Beancount 3.2.3 accepts
//!
//! ```text
//! 2024-01-01 open Assets:A
//! 2024-01-02 * "x"
//!   Assets:A
//! ```
//!
//! with no error, and `beancount.loader.load_file` gives the transaction with
//! `postings=[]`: an elided posting is filled with one posting per currency
//! of the residual, and an empty residual gives none. rledger refused it with
//! "interpolation failed: cannot infer currency". End-to-end through `load`;
//! the rule itself is pinned in `rustledger-booking`'s `interpolate` tests.

use rustledger_core::Directive;
use rustledger_loader::{ErrorSeverity, LoadOptions, load};
use std::io::Write;

fn load_source(source: &str) -> rustledger_loader::Ledger {
    let mut f = tempfile::Builder::new()
        .prefix("lone-elided-posting-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    load(f.path(), &LoadOptions::default()).expect("the ledger loads")
}

#[test]
fn test_load_lone_elided_posting_is_dropped_without_error() {
    let ledger = load_source("2024-01-01 open Assets:A\n2024-01-02 * \"x\"\n  Assets:A\n");
    let errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.severity == ErrorSeverity::Error)
        .map(|e| format!("{} {}", e.code, e.message))
        .collect();
    assert!(errors.is_empty(), "bean-check reports nothing: {errors:?}");
    let txns: Vec<_> = ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(txn) => Some(txn),
            _ => None,
        })
        .collect();
    assert_eq!(txns.len(), 1, "the transaction is kept, as in beancount");
    assert!(
        txns[0].postings.is_empty(),
        "beancount drops the posting: {:?}",
        txns[0].postings
    );
}

/// Two elided postings and no currency stay an error, as in beancount
/// ("You may not have more than one auto-posting per currency").
#[test]
fn test_load_two_elided_postings_without_currency_still_error() {
    let ledger = load_source(
        "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n\
         2024-01-02 * \"x\"\n  Assets:A\n  Assets:B\n",
    );
    assert!(
        ledger
            .errors
            .iter()
            .any(|e| e.severity == ErrorSeverity::Error),
        "beancount refuses this: {:?}",
        ledger.errors
    );
}
