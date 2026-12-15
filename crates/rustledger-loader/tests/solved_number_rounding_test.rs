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
    assert_eq!(
        units(transaction(&ledger, "t"), "Assets:Lot"),
        "-0.057557269483135720041441234 LOT"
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
    assert_eq!(
        units(transaction(&ledger, "huge"), "Assets:Eur"),
        "1428571428571428571428571428.6 EUR"
    );
}

/// Still strict on what the author wrote: weights among written amounts that
/// miss by `~1e-25`, beyond `Decimal`'s 28 digits, are reported as before
/// (#1240). Here the fast tier's product rounds, the exact one does not.
#[test]
fn test_an_over_precise_imbalance_among_written_amounts_is_still_reported() {
    let ledger = load(&format!(
        "{OPENS}
2024-01-02 * \"t\"
  Assets:Eur   204.4871647289052607344307586 EUR @ 17374 USD
  Assets:Cash  -3552760 USD
"
    ));
    assert_eq!(
        errors(&ledger),
        vec!["E3001: Transaction does not balance: residual -8.36E-23 USD".to_string()]
    );
}
