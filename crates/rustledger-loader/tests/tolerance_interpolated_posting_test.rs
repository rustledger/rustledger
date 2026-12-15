//! The balance check leaves an interpolated posting's precision out of the
//! transaction's tolerance, as beancount's does (#3414).
//!
//! Beancount's `infer_tolerances` skips a posting marked `__automatic__`, so an
//! auto-posting booking quantized to the `inferred_tolerance_default` grid does
//! not give its currency a tolerance of its own: the currency keeps the
//! default. rledger counted the auto-posting's three places, which under a
//! `tolerance_multiplier` below 0.5 gave EUR `0.001 x 0.4 = 0.0004` against a
//! rounding residual of `0.0005`, and failed a transaction bean-check accepts.
//! Every verdict and number below is beancount 3.2.3's (bean-check and
//! bean-query) on the same ledger.

use rust_decimal::Decimal;
use rustledger_core::Directive;
use rustledger_loader::{Ledger, LoadOptions, load};
use std::io::Write;
use std::str::FromStr;

fn load_source(source: &str) -> Ledger {
    let mut f = tempfile::Builder::new()
        .prefix("tolerance-interpolated-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    load(f.path(), &LoadOptions::default()).expect("the ledger loads")
}

/// The issue's ledger, under `options`.
fn hotel(options: &str) -> String {
    format!(
        "option \"inferred_tolerance_default\" \"*:0.001\"\n{options}\n\
         2024-01-01 open Assets:Cash\n\
         2024-01-01 open Expenses:Travel\n\
         2024-01-02 * \"Hotel\"\n  Assets:Cash  -11.11 USD @ 3.75 EUR\n  Expenses:Travel\n"
    )
}

/// The units booking gave `account`'s posting.
fn booked_units(ledger: &Ledger, account: &str) -> (Decimal, String) {
    ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .flat_map(|t| &t.postings)
        .find(|p| p.account.as_str() == account)
        .and_then(|p| p.amount())
        .map(|a| (a.number, a.currency.to_string()))
        .expect("the posting is booked")
}

#[test]
fn test_tolerance_multiplier_below_half_accepts_rounded_auto_posting() {
    for multiplier in ["0.4", "0.1", "0.5", "1.0"] {
        let ledger = load_source(&hotel(&format!(
            "option \"tolerance_multiplier\" \"{multiplier}\""
        )));
        assert!(
            ledger.errors.is_empty(),
            "multiplier {multiplier}: {:#?}",
            ledger.errors
        );
        // 11.11 x 3.75 = 41.6625, quantized to the default's three places
        // (half-even), as beancount books it.
        assert_eq!(
            booked_units(&ledger, "Expenses:Travel"),
            (Decimal::from_str("41.662").unwrap(), "EUR".to_string()),
            "multiplier {multiplier}"
        );
    }
}

#[test]
fn test_tolerance_multiplier_default_accepts_rounded_auto_posting() {
    let ledger = load_source(&hotel(""));
    assert!(ledger.errors.is_empty(), "{:#?}", ledger.errors);
    assert_eq!(
        booked_units(&ledger, "Expenses:Travel"),
        (Decimal::from_str("41.662").unwrap(), "EUR".to_string())
    );
}

#[test]
fn test_tolerance_multiplier_with_plugin_accepts_rounded_auto_posting() {
    // With a plugin declared booking marks the posting in its metadata for
    // the plugins, and the loader removes the mark afterwards: the balance
    // check must still leave the posting out.
    let ledger = load_source(&format!(
        "plugin \"beancount.plugins.auto_accounts\"\n{}",
        hotel("option \"tolerance_multiplier\" \"0.4\"")
    ));
    assert!(ledger.errors.is_empty(), "{:#?}", ledger.errors);
    assert_eq!(
        booked_units(&ledger, "Expenses:Travel"),
        (Decimal::from_str("41.662").unwrap(), "EUR".to_string())
    );
}

#[test]
fn test_tolerance_multiplier_still_scales_tolerance_inferred_from_digits() {
    // A written posting's precision is still multiplied, and the wildcard
    // default does not replace it: 0.01 x 0.3 = 0.003 fails a residual of
    // 0.004, 0.01 x 0.4 = 0.004 passes it. bean-check agrees on both.
    let ledger = |multiplier: &str| {
        load_source(&format!(
            "option \"inferred_tolerance_default\" \"*:0.001\"\n\
             option \"tolerance_multiplier\" \"{multiplier}\"\n\
             2024-01-01 open Assets:A\n\
             2024-01-01 open Assets:B\n\
             2024-01-02 * \"t\"\n  Assets:A  10.00 USD\n  Assets:B  -9.996 USD\n"
        ))
    };
    let failed = ledger("0.3");
    assert_eq!(failed.errors.len(), 1, "{:#?}", failed.errors);
    assert!(
        failed.errors[0]
            .message
            .contains("does not balance: residual 0.004 USD"),
        "{:#?}",
        failed.errors
    );
    let passed = ledger("0.4");
    assert!(passed.errors.is_empty(), "{:#?}", passed.errors);
}
