//! A number booking solves by a division that does not terminate is judged
//! by whether it is the correctly rounded exact solution, not by whether its
//! stored decimal balances exactly (#3421).
//!
//! `EUR @ 17374 USD` against `-3552760 USD` books
//! `204.4871647289052607344307586 EUR`, whose weight misses by
//! `8.36E-23 USD`; every amount is a whole number, so USD has no tolerance.
//! The exact check (#1240) allows each solved number half a unit in its last
//! place times its weight factor, and nothing to a number the author wrote.

use rust_decimal::Decimal;
use rustledger_core::{CostNumber, Directive, Posting, Transaction};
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

fn errors(ledger: &Ledger) -> Vec<String> {
    ledger
        .errors
        .iter()
        .map(|e| format!("{}: {}", e.code, e.message))
        .collect()
}

fn transaction<'l>(ledger: &'l Ledger, narration: &str) -> &'l Transaction {
    ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            Directive::Transaction(t) if t.narration.as_str() == narration => Some(t),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no transaction {narration:?}"))
}

fn posting<'t>(txn: &'t Transaction, account: &str) -> &'t Posting {
    txn.postings
        .iter()
        .map(|p| &p.value)
        .find(|p| p.account.as_str() == account)
        .unwrap_or_else(|| panic!("no {account} posting"))
}

fn units(txn: &Transaction, account: &str) -> String {
    let amount = posting(txn, account).amount().expect("units filled");
    format!("{} {}", amount.number, amount.currency)
}

const OPENS: &str = "\
2024-01-01 open Assets:Eur
2024-01-01 open Assets:Gbp
2024-01-01 open Assets:Stock
2024-01-01 open Assets:Lot
2024-01-01 open Assets:Cash
2024-01-01 open Equity:Open
";

/// The issue's ledger: units solved through a per-unit price.
#[test]
fn test_solved_units_through_a_price_balances() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   EUR @ 17374 USD
  Assets:Cash  -3552760 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    assert_eq!(
        units(transaction(&ledger, "t"), "Assets:Eur"),
        "204.4871647289052607344307586 EUR"
    );
}

/// The same with the signs reversed: a sale of solved units.
#[test]
fn test_solved_units_through_a_price_balances_negative() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   EUR @ 17374 USD
  Assets:Cash  3552760 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    assert_eq!(
        units(transaction(&ledger, "t"), "Assets:Eur"),
        "-204.4871647289052607344307586 EUR"
    );
}

/// A per-unit price solved from the units: its factor is the units.
#[test]
fn test_solved_per_unit_price_balances() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   17374 EUR @ USD
  Assets:Cash  -3552760 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
}

/// A total price solved from the residual weighs as itself, exactly.
#[test]
fn test_solved_total_price_balances() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   17374 EUR @@ USD
  Assets:Cash  -3552760 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
}

/// Units solved through a per-unit cost: the factor is the cost.
#[test]
fn test_solved_units_through_a_cost_balances() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Stock   HOOL {{17374 USD}}
  Assets:Cash  -3552760 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    assert_eq!(
        units(transaction(&ledger, "t"), "Assets:Stock"),
        "204.4871647289052607344307586 HOOL"
    );
}

/// A cost solved from `{}` keeps the exact total it weighs at.
#[test]
fn test_solved_empty_cost_balances() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Stock   7 HOOL {{}}
  Assets:Cash  -10 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    let cost = posting(transaction(&ledger, "t"), "Assets:Stock")
        .cost
        .as_deref()
        .and_then(|c| c.number)
        .expect("the cost is solved");
    assert!(
        matches!(cost, CostNumber::PerUnitFromTotal(b) if b.total == Decimal::from(10)),
        "{cost:?}"
    );
}

/// A sale with its units elided, booked as the written one (#2657): its
/// units are solved through the lot's cost, and the sale reduces the lot.
#[test]
fn test_solved_units_of_an_elided_sale_balance() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"seed\"
  Assets:Lot   10 LOT {{17374 USD}}
  Assets:Cash  -173740 USD

2024-01-03 * \"t\"
  Assets:Lot   LOT {{17374 USD}}
  Assets:Cash  1000 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    // beancount's quotient, `-0.05755726948313572004144123403` (28
    // significant digits, #3452), needs 29 places; a `Decimal` holds it at
    // 28, rounded once (`py_div`).
    assert_eq!(
        units(transaction(&ledger, "t"), "Assets:Lot"),
        "-0.0575572694831357200414412340 LOT"
    );
}

/// One auto-posting absorbing two currencies, each from a rounded quotient.
#[test]
fn test_an_auto_posting_split_across_two_currencies_balances() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   EUR @ 17374 USD
  Assets:Gbp   GBP @ 7 CHF
  Assets:Cash  -3552760 USD
  Assets:Cash  -10 CHF
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
}

/// Near both ends of `Decimal`: a huge quotient (few places left) and a tiny
/// one (every place used).
#[test]
fn test_solved_numbers_near_the_decimal_limits_balance() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"huge\"
  Assets:Eur   EUR @ 7 USD
  Assets:Cash  -10000000000000000000000000000 USD

2024-01-03 * \"tiny\"
  Assets:Eur   EUR @ 17374 USD
  Assets:Cash  -0.0000000000000000001 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    // beancount's 28 significant digits (#3452), and still balanced.
    assert_eq!(
        units(transaction(&ledger, "huge"), "Assets:Eur"),
        "1428571428571428571428571429 EUR"
    );
}

/// Still strict on what the author wrote, as beancount's arithmetic judges
/// it (#1240). The correctly rounded quotient, written, weighs
/// `3552759.99999999999999999991…`, which 28 significant digits round to
/// `3552760`: bean-check 3.2.3 accepts it, and so does the check now (it
/// reported the exact `-8.36E-23 USD`). One unit in its last place higher
/// misses by `2E-21 USD` in 28 digits: bean-check 3.2.3 reports
/// `(0.000000000000000000002 USD)`.
#[test]
fn test_an_over_precise_imbalance_among_written_amounts_is_still_reported() {
    let written = |units: &str| {
        load(&format!(
            "{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   {units} EUR @ 17374 USD
  Assets:Cash  -3552760 USD
"
        ))
    };
    assert_eq!(
        errors(&written("204.4871647289052607344307586")),
        Vec::<String>::new()
    );
    assert_eq!(
        errors(&written("204.4871647289052607344307587")),
        vec!["E3001: Transaction does not balance: residual 2E-21 USD".to_string()]
    );
}

/// A per-unit price solved against units of 16 digits keeps only the places
/// a `Decimal`'s 28-place scale leaves it, 14 significant digits here, so it
/// is the coarser number in proportion to its size. Booking records that the
/// price is the solved number, and the allowance is the price's own half ulp
/// times the units (`4.5E-13 USD`), not the smaller units' term (`2.7E-15
/// USD`) the unrecorded rule falls back to, which this residual
/// (`1.5E-14 USD`) exceeds (#3423). bean-check accepts it too.
const COARSE_PRICE: &str = "
2024-01-02 * \"t\"
  Assets:Eur   9024964022381449 EUR @ USD
  Assets:Cash  -49 USD
";

#[test]
fn test_a_solved_price_coarser_than_its_units_balances() {
    let ledger = load(&format!("{OPENS}{COARSE_PRICE}"));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    let price = posting(transaction(&ledger, "t"), "Assets:Eur")
        .price
        .as_deref()
        .and_then(|p| p.amount())
        .expect("the price is solved")
        .number;
    assert_eq!(price.to_string(), "0.0000000000000054293845248006");
}

/// A plugin that rewrites the transaction passes it back through its wire
/// format, which carries the `__automatic__` mark but not which number was
/// solved. The flag comes back unrecorded, and the allowance is the smaller
/// candidate (#3422's rule): enough for a solved number finer than the one
/// beside it, as every inexact quotient of ordinary size is.
#[test]
fn test_a_plugin_round_trip_keeps_the_smaller_allowance() {
    const RENAME: &str = "plugin \"beancount_reds_plugins.rename_accounts.rename_accounts\" \"{'Assets:Cash': 'Assets:Bank'}\"\n";
    let ledger = load(&format!(
        "{RENAME}{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   EUR @ 17374 USD
  Assets:Cash  -3552760 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    let txn = transaction(&ledger, "t");
    assert!(
        txn.postings
            .iter()
            .any(|p| p.account.as_str() == "Assets:Bank"),
        "the plugin rewrote the transaction"
    );
    assert_eq!(
        posting(txn, "Assets:Eur").solved,
        rustledger_core::SolvedNumbers::UNRECORDED
    );

    // Still strict where the solved number is the coarser: the documented
    // limit of a flag restored from the mark.
    let coarse = load(&format!("{RENAME}{OPENS}{COARSE_PRICE}"));
    assert_eq!(
        errors(&coarse),
        vec!["E3001: Transaction does not balance: residual 1.502161386407E-14 USD".to_string()]
    );
}

/// Solved units are rounded to their currency's tolerance grid when the
/// residual that leaves is within the tolerance (#2591), as beancount
/// rounds them: `HOOL:5` makes a grid of 10, so `136151 / 0.043 =
/// 3166302.32…` books `3166300 HOOL`, two and a third units from the
/// quotient, and the `0.1 USD` it leaves is within `USD:1`. Not an error, and
/// not a correctly rounded quotient in the sense of #3421: the nightly
/// property run found it (#3424).
#[test]
fn test_solved_units_rounded_to_the_tolerance_grid_balance() {
    let ledger = load(&format!(
        "option \"inferred_tolerance_default\" \"USD:1\"
option \"inferred_tolerance_default\" \"HOOL:5\"
{OPENS}
2024-01-02 * \"t\"
  Assets:Stock  HOOL {{0.043 USD}}
  Assets:Cash   -136151 USD
"
    ));
    assert_eq!(errors(&ledger), Vec::<String>::new());
    assert_eq!(
        units(transaction(&ledger, "t"), "Assets:Stock"),
        "3166300 HOOL"
    );
}
