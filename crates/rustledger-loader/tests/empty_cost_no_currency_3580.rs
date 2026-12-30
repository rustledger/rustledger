//! A lot acquired under a cost spec naming no currency, in a transaction
//! where nothing names one, is refused (#3580).
//!
//! `10 HOOL {}` beside `5 HOOL {}` booked both lots without a cost and passed
//! `rledger check`: the postings' weight is their cost, in a currency nobody
//! wrote, so interpolation and the balance check skipped them and a
//! transaction balancing nothing was accepted. Without the braces the same
//! transaction is an E3001. Beancount 3.2.3 refuses every ledger below that
//! is refused here, on the same posting ("Failed to categorize posting").
//!
//! The deliberate deviation of compatibility.md, Known Differences 17, is
//! kept: a `{}` whose currency rledger can infer from the other postings
//! still books with it, where beancount refuses some of those too.
//!
//! End-to-end through `load`, so the booking pass and the validator after it
//! both take part.

use rustledger_core::Directive;
use rustledger_loader::{LoadOptions, load};
use std::io::Write;

/// Load `source`, returning the error messages and the booked postings of
/// every transaction dated `2024-01-02` as `account units {cost}`.
fn load_ledger(source: &str) -> (Vec<String>, Vec<String>) {
    let mut f = tempfile::Builder::new()
        .prefix("empty-cost-no-currency-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    let ledger = load(f.path(), &LoadOptions::default()).expect("the ledger loads");
    let errors = ledger.errors.iter().map(|e| e.message.clone()).collect();
    let mut booked = Vec::new();
    for d in &ledger.directives {
        if let Directive::Transaction(txn) = &d.value
            && txn.date.to_string() == "2024-01-02"
        {
            for p in &txn.postings {
                let units = p.amount().map_or_else(
                    || "?".to_owned(),
                    |u| format!("{} {}", u.number, u.currency),
                );
                let cost = p.cost.as_deref().map_or(String::new(), |c| {
                    format!(
                        " {{{} {}}}",
                        c.number
                            .and_then(|n| n.per_unit())
                            .map_or_else(|| "?".to_owned(), |n| n.to_string()),
                        c.currency.as_deref().unwrap_or("?")
                    )
                });
                booked.push(format!("{} {units}{cost}", p.account));
            }
        }
    }
    (errors, booked)
}

const OPENS: &str = "2024-01-01 open Assets:Stock
2024-01-01 open Assets:Broker
2024-01-01 open Assets:Cash
";

/// The transaction `source` adds after [`OPENS`] must be refused once, on
/// the `Assets:Stock` posting, for its cost currency.
fn assert_refused(postings: &str) {
    let (errors, _) = load_ledger(&format!("{OPENS}\n2024-01-02 * \"Transfer\"\n{postings}"));
    assert_eq!(
        errors.len(),
        1,
        "one refusal for the transaction, got {errors:?}"
    );
    assert!(
        errors[0].contains(
            "cannot infer the cost currency of the Assets:Stock posting: nothing in the \
             transaction names a currency"
        ),
        "{errors:?}"
    );
}

/// The issue's ledger: nothing goes out, and it passed `rledger check`.
#[test]
fn test_empty_cost_no_currency_is_refused() {
    assert_refused("  Assets:Stock     10 HOOL {}\n  Assets:Broker     5 HOOL {}\n");
}

/// A cost spec holding only a date or only a label names no currency either.
#[test]
fn test_date_or_label_only_cost_no_currency_is_refused() {
    assert_refused(
        "  Assets:Stock     10 HOOL {2024-01-01}\n  Assets:Broker     5 HOOL {2024-01-01}\n",
    );
    assert_refused("  Assets:Stock     10 HOOL {\"lot\"}\n  Assets:Broker     5 HOOL {\"lot\"}\n");
}

/// The three forms mixed in one transaction.
#[test]
fn test_mixed_empty_cost_forms_no_currency_are_refused() {
    assert_refused(
        "  Assets:Stock     10 HOOL {}\n  Assets:Broker     5 HOOL {\"lot\"}\n  \
         Assets:Broker     5 HOOL {2024-01-01, \"x\"}\n",
    );
}

/// Units that cancel do not make it balance: the weight is the cost, which
/// is in no currency. Beancount refuses this too.
#[test]
fn test_empty_cost_no_currency_cancelling_units_is_refused() {
    assert_refused("  Assets:Stock     10 HOOL {}\n  Assets:Broker   -10 HOOL {}\n");
}

/// A per-unit number without a currency is no better: `10 HOOL {100}` weighs
/// 1000 of nothing.
#[test]
fn test_cost_number_no_currency_is_refused() {
    assert_refused("  Assets:Stock     10 HOOL {100}\n  Assets:Broker     5 HOOL {100}\n");
}

/// Beside an auto-posting with nothing to take a currency from.
#[test]
fn test_empty_cost_beside_auto_posting_no_currency_is_refused() {
    assert_refused("  Assets:Stock     10 HOOL {}\n  Assets:Broker\n");
}

/// Kept: another posting names the currency, so the `{}` takes it and its
/// cost is solved from the residual, as in beancount.
#[test]
fn test_empty_cost_currency_from_cash_books() {
    let (errors, booked) = load_ledger(&format!(
        "{OPENS}
2024-01-02 * \"Buy\"
  Assets:Stock     10 HOOL {{}}
  Assets:Cash    -100 USD
"
    ));
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        booked,
        ["Assets:Stock 10 HOOL {10 USD}", "Assets:Cash -100 USD"]
    );
}

/// Kept (compatibility.md, Known Differences 17): a lot moved between
/// accounts. The sale's cost comes from its lot, and the purchase takes that
/// currency; beancount refuses the purchase ("Failed to categorize posting
/// 2"). Something in the booked transaction names USD, so it is not #3580.
#[test]
fn test_empty_cost_currency_from_sold_lot_books() {
    let (errors, booked) = load_ledger(&format!(
        "{OPENS}
2024-01-01 * \"Buy\"
  Assets:Stock     10 HOOL {{100 USD}}
  Assets:Cash

2024-01-02 * \"Transfer\"
  Assets:Stock    -10 HOOL {{}}
  Assets:Broker    10 HOOL {{}}
"
    ));
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        booked,
        [
            "Assets:Stock -10 HOOL {100 USD}",
            "Assets:Broker 10 HOOL {100 USD}"
        ]
    );
}
