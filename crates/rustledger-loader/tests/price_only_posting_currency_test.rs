//! A posting with a price or cost but no units (`Assets:Cash  @ 1.25 USD`)
//! takes its units currency from its account's balance, as beancount's
//! `booking_full.categorize_by_currency` gives it (#3413).
//!
//! rledger read such a posting as an auto-posting, solved its number in the
//! PRICE currency and booked `Assets:Cash -500 USD @ 1.25 USD`, reporting
//! E5002 (USD not allowed in `Assets:Cash`) and E3001. Every verdict and
//! booked number below is beancount 3.2.3's (bean-check and bean-query) on
//! the same ledger.

use rustledger_core::Directive;
use rustledger_loader::{Ledger, LoadOptions, load};
use std::io::Write;

fn load_source(source: &str) -> Ledger {
    let mut f = tempfile::Builder::new()
        .prefix("price-only-posting-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    load(f.path(), &LoadOptions::default()).expect("the ledger loads")
}

const HISTORY: &str = "\
option \"inferred_tolerance_default\" \"*:0.001\"
2024-01-01 open Assets:Cash
2024-01-01 open Assets:Multi
2024-01-01 open Assets:Empty
2024-01-01 open Assets:Stock
2024-01-01 open Equity:Opening
2024-01-01 open Expenses:Fx
2024-01-02 * \"fund\"
  Assets:Cash   1000.00 EUR
  Assets:Multi  10.00 EUR
  Assets:Multi  10.00 GBP
  Assets:Stock  10 HOOL {50.00 USD}
  Equity:Opening
";

/// The postings of the transaction dated 2024-01-03, as
/// `account units [@ price] [{cost}]`.
fn booked(ledger: &Ledger) -> Vec<String> {
    let date = rustledger_core::naive_date(2024, 1, 3).unwrap();
    ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) if t.date == date => Some(t),
            _ => None,
        })
        .flat_map(|t| &t.postings)
        .map(|p| {
            let mut s = format!(
                "{} {}",
                p.account,
                p.amount()
                    .map_or_else(|| "?".to_string(), ToString::to_string)
            );
            if let Some(price) = p.price.as_deref()
                && let Some(amount) = price.amount.as_ref().and_then(|a| a.as_amount())
            {
                s.push_str(&format!(" @ {amount}"));
            }
            if let Some(cost) = p.cost.as_deref() {
                s.push_str(&format!(" {{{cost:?}}}").replace('\n', ""));
            }
            s
        })
        .collect()
}

fn messages(ledger: &Ledger) -> Vec<String> {
    ledger.errors.iter().map(|e| e.message.clone()).collect()
}

#[test]
fn test_price_only_posting_takes_units_currency_from_balance() {
    // The issue's ledger.
    let ledger = load_source(
        "option \"inferred_tolerance_default\" \"*:0.001\"\n\
         2024-01-01 open Assets:Cash        EUR\n\
         2024-01-01 open Assets:Stock       HOOL\n\
         2024-01-01 open Equity:Opening\n\
         2024-01-01 commodity HOOL\n\
         2024-01-02 * \"Fund the account\"\n  Assets:Cash  1000.00 EUR\n  Equity:Opening\n\
         2024-01-03 * \"Buy\"\n  Assets:Stock  10 HOOL {50.00 USD}\n  Assets:Cash  @ 1.25 USD\n",
    );
    assert!(ledger.errors.is_empty(), "{:#?}", messages(&ledger));
    let got = booked(&ledger);
    assert!(got[0].starts_with("Assets:Stock 10 HOOL"), "{got:?}");
    // -500 USD / 1.25, quantized to the `*` default's three places.
    assert_eq!(got[1], "Assets:Cash -400.000 EUR @ 1.25 USD");
}

#[test]
fn test_price_only_posting_account_with_two_currencies_returns_error() {
    let ledger = load_source(&format!(
        "{HISTORY}2024-01-03 * \"t\"\n  Assets:Multi  @ 1.25 USD\n  Expenses:Fx  -100.00 USD\n"
    ));
    // beancount: "Could not resolve units currency", and nothing else.
    let errors = messages(&ledger);
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert!(
        errors[0].contains("cannot infer currency for posting to account Assets:Multi"),
        "{errors:#?}"
    );
}

#[test]
fn test_price_only_posting_account_with_no_currency_returns_error() {
    let ledger = load_source(&format!(
        "{HISTORY}2024-01-03 * \"t\"\n  Assets:Empty  @ 1.25 USD\n  Expenses:Fx  -100.00 USD\n"
    ));
    let errors = messages(&ledger);
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert!(
        errors[0].contains("cannot infer currency for posting to account Assets:Empty"),
        "{errors:#?}"
    );
}

#[test]
fn test_price_only_posting_units_currency_from_held_lots() {
    // The account holds HOOL at cost: the units are HOOL, bought at the
    // price without a cost, as beancount books them.
    let ledger = load_source(&format!(
        "{HISTORY}2024-01-03 * \"t\"\n  Assets:Stock  @ 60.00 USD\n  Expenses:Fx  -120.00 USD\n"
    ));
    assert!(ledger.errors.is_empty(), "{:#?}", messages(&ledger));
    assert_eq!(
        booked(&ledger),
        [
            "Assets:Stock 2.000 HOOL @ 60.00 USD",
            "Expenses:Fx -120.00 USD"
        ]
    );
}

#[test]
fn test_price_number_only_posting_takes_both_currencies() {
    // `@ 1.25`: the price currency is the other postings' group (USD), the
    // units currency the account's (EUR).
    let ledger = load_source(&format!(
        "{HISTORY}2024-01-03 * \"t\"\n  Assets:Cash  @ 1.25\n  Expenses:Fx  -100.00 USD\n"
    ));
    assert!(ledger.errors.is_empty(), "{:#?}", messages(&ledger));
    assert_eq!(
        booked(&ledger),
        [
            "Assets:Cash 80.000 EUR @ 1.25 USD",
            "Expenses:Fx -100.00 USD"
        ]
    );
    // Written with its units currency, the same.
    let ledger = load_source(&format!(
        "{HISTORY}2024-01-03 * \"t\"\n  Assets:Cash  EUR @ 1.25\n  Expenses:Fx  -100.00 USD\n"
    ));
    assert!(ledger.errors.is_empty(), "{:#?}", messages(&ledger));
    assert_eq!(
        booked(&ledger),
        [
            "Assets:Cash 80.000 EUR @ 1.25 USD",
            "Expenses:Fx -100.00 USD"
        ]
    );
}

#[test]
fn test_cost_only_posting_takes_units_currency_from_balance() {
    let ledger = load_source(&format!(
        "{HISTORY}2024-01-03 * \"t\"\n  Assets:Stock  {{50.00 USD}}\n  Expenses:Fx  -100.00 USD\n"
    ));
    assert!(ledger.errors.is_empty(), "{:#?}", messages(&ledger));
    let got = booked(&ledger);
    assert!(got[0].starts_with("Assets:Stock 2.000 HOOL {"), "{got:?}");
}

#[test]
fn test_price_only_posting_beside_auto_posting_returns_error() {
    // Two unknowns in the USD group: beancount's "Too many missing numbers
    // for currency group 'USD'".
    let ledger = load_source(&format!(
        "{HISTORY}2024-01-03 * \"t\"\n  Assets:Cash  @ 1.25 USD\n  Expenses:Fx\n"
    ));
    assert_eq!(ledger.errors.len(), 1, "{:#?}", messages(&ledger));
}
