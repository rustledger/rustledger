//! Booking keeps a quantized number only while the residual it leaves is
//! within the tolerance the balance check computes on the booked transaction;
//! otherwise it books the exact number, so `E3001` never lands on a number the
//! author did not write (#2591).
//!
//! Deliberately not beancount (3.2.3): it quantizes the same numbers and then
//! rejects its own transaction (`docs/reference/compatibility.md`, B-20). Each
//! ledger's beancount verdict is noted where it is used.

use rustledger_core::Directive;
use rustledger_loader::{Ledger, LoadOptions, VirtualFileSystem, load_with_fs};
use std::path::Path;

fn load_source(source: &str) -> Ledger {
    let mut fs = VirtualFileSystem::new();
    fs.add_file("main.beancount", source);
    load_with_fs(
        Path::new("main.beancount"),
        &LoadOptions::default(),
        Box::new(fs),
    )
    .expect("the ledger loads")
}

/// The units booking gave `account`'s posting on 2024-01-02.
fn booked_units(ledger: &Ledger, account: &str) -> String {
    ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) if t.date.to_string() == "2024-01-02" => Some(t),
            _ => None,
        })
        .flat_map(|t| &t.postings)
        .find(|p| p.account.as_str() == account)
        .and_then(|p| p.amount())
        .map(|a| format!("{} {}", a.number, a.currency))
        .expect("the posting is booked")
}

/// A number whose currency booking reads off the account's balance gives
/// that currency its own tolerance in the balance check (`0.00005` for
/// `-12.3456`), while the grid is the `*` default's (cents for `*:0.005`):
/// `12.35` would leave `0.0044 USD`. Beancount books `12.35` and reports
/// "Transaction does not balance: (0.0044 USD)".
#[test]
fn test_interpolation_guard_books_exact_number_beside_a_currency_from_the_balance() {
    for default in ["*:0.005", "*:0.001", "*:0.05"] {
        let ledger = load_source(&format!(
            "option \"inferred_tolerance_default\" \"{default}\"\n\
             2024-01-01 open Assets:Cash\n\
             2024-01-01 open Equity:Open\n\
             2024-01-01 * \"seed\"\n  Assets:Cash  100.00 USD\n  Equity:Open\n\
             2024-01-02 * \"t\"\n  Assets:Cash  -12.3456\n  Equity:Open\n"
        ));
        assert!(ledger.errors.is_empty(), "{default}: {:#?}", ledger.errors);
        assert_eq!(
            booked_units(&ledger, "Equity:Open"),
            "12.3456 USD",
            "{default}"
        );
    }
}

/// The same transaction with the currency written is quantized as before: the
/// balance check's USD tolerance is the written number's, and the grid too.
#[test]
fn test_interpolation_guard_keeps_a_quantized_number_within_the_tolerance() {
    let ledger = load_source(
        "option \"inferred_tolerance_default\" \"*:0.005\"\n\
         2024-01-01 open Assets:Cash\n\
         2024-01-01 open Assets:Eur\n\
         2024-01-01 open Equity:Open\n\
         2024-01-02 * \"t\"\n  Assets:Eur  7 EUR @ 1.234567 USD\n  Equity:Open\n",
    );
    assert!(ledger.errors.is_empty(), "{:#?}", ledger.errors);
    // 8.641969 USD, on the `*` default's cents, as beancount books it.
    assert_eq!(booked_units(&ledger, "Equity:Open"), "-8.64 USD");
}

/// A number solved through a price is quantized in its own currency, but the
/// residual lands in the price's, scaled by it: `51 EUR` on the `*:1` grid
/// would leave `0.497 x 10061 = 5000.317 USD`. The guard judges that
/// residual, so the exact `50.503 EUR` is booked.
#[test]
fn test_interpolation_guard_judges_a_price_only_posting_in_the_price_currency() {
    let ledger = load_source(
        "option \"inferred_tolerance_default\" \"*:1\"\n\
         2024-01-01 open Assets:Cash\n\
         2024-01-01 open Assets:Eur\n\
         2024-01-01 open Equity:Open\n\
         2024-01-01 * \"seed\"\n  Assets:Eur  1000 EUR\n  Equity:Open\n\
         2024-01-02 * \"t\"\n  Assets:Eur  @ 10061 USD\n  Assets:Cash  -508110.683 USD\n",
    );
    assert!(ledger.errors.is_empty(), "{:#?}", ledger.errors);
    assert_eq!(booked_units(&ledger, "Assets:Eur"), "50.503 EUR");
}
