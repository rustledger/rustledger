//! A posting weight whose product `rust_decimal` has to round (#3460).
//!
//! `0.000000000000000001 BTC @ 0.00000000001 EUR` weighs `1E-29 EUR`, below
//! `rust_decimal`'s 28 decimal places, so its multiplication rounds it to
//! zero. The balance check's fast tier used to read the resulting exact-zero
//! residual as "balanced" and never ran the exact tier (#1240). bean-check
//! 3.2.3, whose context counts significant digits, keeps `1E-29` and reports
//! the transaction.

use rustledger_loader::{Ledger, LoadOptions, VirtualFileSystem, load_with_fs};
use std::path::Path;

fn load(source: &str) -> Ledger {
    let mut fs = VirtualFileSystem::new();
    fs.add_file("main.beancount", source.to_string());
    load_with_fs(
        Path::new("main.beancount"),
        &LoadOptions::default(),
        Box::new(fs),
    )
    .expect("the ledger loads")
}

fn errors(source: &str) -> Vec<String> {
    load(&format!("{OPENS}{source}"))
        .errors
        .iter()
        .map(|e| format!("{}: {}", e.code, e.message))
        .collect()
}

const OPENS: &str = "\
2020-01-01 open Assets:A
2020-01-01 open Assets:B
";

/// The issue's ledger. bean-check 3.2.3: `Transaction does not balance:
/// (0.00000000000000000000000000001 EUR)`.
#[test]
fn test_check_rounded_price_product_reports_residual() {
    assert_eq!(
        errors(
            "2023-01-01 * \"tiny\"
  Assets:A 0.000000000000000001 BTC @ 0.00000000001 EUR
  Assets:B 0 EUR
"
        ),
        vec!["E3001: Transaction does not balance: residual 1E-29 EUR".to_string()]
    );
}

/// The same weight through a per-unit cost. bean-check 3.2.3 reports the
/// same residual.
#[test]
fn test_check_rounded_cost_product_reports_residual() {
    assert_eq!(
        errors(
            "2023-01-01 * \"tiny cost\"
  Assets:A 0.000000000000000001 BTC {0.00000000001 EUR}
  Assets:B 0 EUR
"
        ),
        vec!["E3001: Transaction does not balance: residual 1E-29 EUR".to_string()]
    );
}

/// Rounded products whose exact weights cancel: the exact tier runs and
/// finds zero. bean-check 3.2.3 passes it.
#[test]
fn test_check_rounded_products_that_cancel_pass() {
    assert_eq!(
        errors(
            "2023-01-01 * \"cancels\"
  Assets:A  0.000000000000000001 BTC @ 0.00000000001 EUR
  Assets:A -0.000000000000000001 BTC @ 0.00000000001 EUR
  Assets:B 0 EUR
"
        ),
        Vec::<String>::new()
    );
}

/// An elided leg would be solved from that residual. Beancount fills it with
/// `-1E-29 EUR`, which a `Decimal` cannot hold; it is refused rather than
/// filled as zero (the #3229 rule), with or without its currency.
#[test]
fn test_check_elided_leg_of_rounded_residual_is_refused() {
    for leg in ["Assets:B", "Assets:B EUR"] {
        let errors = errors(&format!(
            "2023-01-01 * \"tiny\"
  Assets:A 0.000000000000000001 BTC @ 0.00000000001 EUR
  {leg}
"
        ));
        assert_eq!(errors.len(), 1, "{leg}: {errors:?}");
        assert!(
            errors[0].starts_with("BOOK: ") && errors[0].contains("below 1e-28"),
            "{leg}: {errors:?}"
        );
    }
}

/// A rounded product beside a non-zero residual is solved as before, from
/// the rounded residual: beancount's 28-digit context rounds it too (it fills
/// `-1.000000000000000000000000000 EUR`), and the exact check allows the
/// solved number its half ulp (#3421).
#[test]
fn test_check_elided_leg_beside_rounded_product_is_solved() {
    assert_eq!(
        errors(
            "2023-01-01 * \"absorbed\"
  Assets:A 0.000000000000000001 BTC @ 0.00000000001 EUR
  Assets:B 1 EUR
  Assets:B
"
        ),
        Vec::<String>::new()
    );
}
