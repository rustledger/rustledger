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

// #3623: the refusal above narrowed to what beancount computes. Each verdict
// below is bean-check 3.2.3's on the same transaction (with the four `open`s
// of `OPENS_3623`); "fills" is the posting beancount books for the elided leg.

const OPENS_3623: &str = "\
2020-01-01 open Assets:A
2020-01-01 open Assets:B
2020-01-01 open Assets:C
2020-01-01 open Expenses:Fee
";

fn load_3623(body: &str) -> Ledger {
    load(&format!("{OPENS_3623}2024-01-02 *\n{body}"))
}

fn errors_3623(body: &str) -> Vec<String> {
    load_3623(body)
        .errors
        .iter()
        .map(|e| format!("{}: {}", e.code, e.message))
        .collect()
}

/// Each posting of the ledger's one transaction, `account number currency`.
fn postings_3623(body: &str) -> Vec<String> {
    use rustledger_core::Directive;
    let ledger = load_3623(body);
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            Directive::Transaction(txn) => Some(
                txn.postings
                    .iter()
                    .filter_map(|p| {
                        p.amount()
                            .map(|a| format!("{} {} {}", p.account, a.number, a.currency))
                    })
                    .collect(),
            ),
            _ => None,
        })
        .expect("one transaction")
}

fn assert_refused_3623(body: &str) {
    let errors = errors_3623(body);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("BOOK: ") && errors[0].contains("below 1e-28"),
        "{errors:?}"
    );
}

/// The issue's ledger. The USD product is rounded at its 28th digit, as
/// Python's 28 significant digits round it, so beancount's USD residual is 0
/// and the elided leg takes only the EUR. bean-check 3.2.3: clean, fills
/// `Expenses:Fee -1 EUR`.
#[test]
fn test_check_28_digit_product_that_cancels_beside_an_elided_eur_leg_is_solved() {
    let postings = postings_3623(
        "  Assets:A   1.000000000000000000000000001 X @ 1.000000000000000000000000001 USD
  Assets:B  -1.000000000000000000000000002 USD
  Assets:C   1 EUR
  Expenses:Fee
",
    );
    assert_eq!(
        postings.last().map(String::as_str),
        Some("Expenses:Fee -1 EUR")
    );
    assert_eq!(postings.len(), 4, "{postings:?}");
}

/// The same product with the elided leg in USD, with its currency written
/// and without. bean-check 3.2.3: clean, the leg absorbs a zero and is
/// dropped.
#[test]
fn test_check_28_digit_product_that_cancels_beside_an_elided_usd_leg_is_solved() {
    for leg in ["Assets:C  USD", "Expenses:Fee"] {
        assert_eq!(
            errors_3623(&format!(
                "  Assets:A   1.000000000000000000000000001 X @ 1.000000000000000000000000001 USD
  Assets:B  -1.000000000000000000000000002 USD
  {leg}
"
            )),
            Vec::<String>::new(),
            "{leg}"
        );
    }
}

/// The same product through a per-unit cost. bean-check 3.2.3: clean, fills
/// `Expenses:Fee -1 EUR`.
#[test]
fn test_check_28_digit_cost_product_that_cancels_is_solved() {
    let postings = postings_3623(
        "  Assets:A   1.000000000000000000000000001 X {1.000000000000000000000000001 USD}
  Assets:B  -1.000000000000000000000000002 USD
  Assets:C   1 EUR
  Expenses:Fee
",
    );
    assert_eq!(
        postings.last().map(String::as_str),
        Some("Expenses:Fee -1 EUR")
    );
}

/// A `1E-29 USD` weight beside `1 EUR`: beancount's elided leg takes every
/// currency group, so it fills `-1E-29 USD` as well as `-1 EUR` (bean-check
/// 3.2.3). A decimal cannot hold the first: refused (B-21), though the leg
/// takes only the EUR here.
#[test]
fn test_check_underflowed_residual_in_another_currency_than_the_leg_is_refused() {
    assert_refused_3623(
        "  Assets:A   0.000000000000000001 BTC @ 0.00000000001 USD
  Assets:C   1 EUR
  Expenses:Fee
",
    );
    // `1.234E-29`: bean-check 3.2.3 fills `-1.234E-29 USD` and `-1 EUR`.
    assert_refused_3623(
        "  Assets:A   0.00000000000001 X @ 0.000000000000001234 USD
  Assets:C   1 EUR
  Expenses:Fee
",
    );
}

/// beancount rounds each SUM to 28 significant digits too, in posting order.
/// `1000 USD` then a `1E-29 USD` weight sums to `1000.000000000000000000000000`
/// and the `-1000 USD` leaves 0: bean-check 3.2.3 is clean and drops the
/// leg, so booking solves it and the balance check, which sums the same way,
/// passes it. With the `-1000 USD` first the `1E-29` survives, and it fills
/// `-1E-29 USD`: refused.
#[test]
fn test_check_underflowed_residual_follows_beancounts_summation_order() {
    assert_eq!(
        errors_3623(
            "  Assets:B   1000 USD
  Assets:A   0.000000000000000001 BTC @ 0.00000000001 USD
  Assets:B  -1000 USD
  Expenses:Fee
"
        ),
        Vec::<String>::new()
    );
    assert_refused_3623(
        "  Assets:B   1000 USD
  Assets:B  -1000 USD
  Assets:A   0.000000000000000001 BTC @ 0.00000000001 USD
  Expenses:Fee
",
    );
}

/// An elided leg is quantized to its currency's grid. With USD written to 27
/// places the grid is `1e-27`, and a `4E-29` residual quantizes to zero:
/// bean-check 3.2.3 is clean and fills `-0E-27 USD`.
///
/// With 28 places two such weights, `8E-29`, quantize to `-1E-28 USD`, which
/// is what bean-check 3.2.3 fills; rledger's residual is 0 (each product
/// rounds to zero), so it is refused. (One of them, `4E-29`, bean-check
/// quantizes to `-0E-28`, but rledger refuses that too: the 28-place grid's
/// tolerance, `5E-29`, is below what a `Decimal` holds, so interpolation has
/// no grid there to quantize with.)
#[test]
fn test_check_underflowed_residual_is_judged_on_the_quantized_fill() {
    let tiny = "  Assets:A   0.00000000000004 X @ 0.000000000000001 USD\n";
    let pair_27 = "  Assets:B   0.000000000000000000000000001 USD
  Assets:B  -0.000000000000000000000000001 USD
";
    assert_eq!(
        errors_3623(&format!("{pair_27}{tiny}  Expenses:Fee\n")),
        Vec::<String>::new()
    );
    let pair_28 = "  Assets:B   0.0000000000000000000000000001 USD
  Assets:B  -0.0000000000000000000000000001 USD
";
    assert_refused_3623(&format!("{pair_28}{tiny}{tiny}  Expenses:Fee\n"));
}

/// A `Decimal` residual of zero whose beancount residual is `1E-27`, not
/// below `1e-28`: beancount's parser rounds a negated 29-digit literal to 28
/// digits (`-11.00000000000000000000000002`), which makes its residual 0, so
/// bean-check 3.2.3 is clean (it fills only `-1 EUR`). No underflow here, so
/// no refusal.
#[test]
fn test_check_zero_residual_above_the_floor_is_not_an_underflow() {
    let postings = postings_3623(
        "  Assets:A   11.00000000000000000000000001 X @ 1.000000000000000000000000001 USD
  Assets:B  -11.000000000000000000000000021 USD
  Assets:C   1 EUR
  Expenses:Fee
",
    );
    assert_eq!(
        postings.last().map(String::as_str),
        Some("Expenses:Fee -1 EUR")
    );
}

/// The balance check sums the residual as beancount does, in posting order in
/// 28 significant digits. `1000 USD`, a `1E-29 USD` product, `-1000 USD`:
/// `1000 + 1E-29` is `1000.000000000000000000000000`, so the residual is 0,
/// and bean-check 3.2.3 is clean. The exact residual, `1E-29`, was reported.
/// With the product last nothing absorbs it: bean-check 3.2.3 reports
/// `Transaction does not balance: (0.00000000000000000000000000001 USD)`.
#[test]
fn test_check_residual_is_summed_in_beancounts_order_and_precision() {
    assert_eq!(
        errors_3623(
            "  Assets:B   1000 USD
  Assets:A   0.000000000000000001 BTC @ 0.00000000001 USD
  Assets:B  -1000 USD
"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        errors_3623(
            "  Assets:B   1000 USD
  Assets:B  -1000 USD
  Assets:A   0.000000000000000001 BTC @ 0.00000000001 USD
"
        ),
        vec!["E3001: Transaction does not balance: residual 1E-29 USD".to_string()]
    );
}

/// `@ 0.00000000001` with its currency left to infer weighs the same rounded
/// product as with it written, so an elided leg solved from the zero it
/// leaves is refused as B-21 refuses it. bean-check 3.2.3 infers `EUR` and
/// fills `Assets:B -1E-29 EUR`. Beside `1 EUR` the residual is not zero and
/// the leg is solved (bean-check 3.2.3 fills `-1.000000000000000000000000000
/// EUR`).
#[test]
fn test_check_elided_leg_beside_a_rounded_product_with_an_inferred_price_currency() {
    assert_refused_3623(
        "  Assets:A   0.000000000000000001 BTC @ 0.00000000001
  Assets:B   EUR
",
    );
    assert_eq!(
        errors_3623(
            "  Assets:A   0.000000000000000001 BTC @ 0.00000000001
  Assets:C   1 EUR
  Expenses:Fee
"
        ),
        Vec::<String>::new()
    );
}
