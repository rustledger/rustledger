//! A posting with a price but no units (`Assets:Cash  @ 1.25 USD`) takes its
//! units currency from its account's balance, as beancount's
//! `booking_full.categorize_by_currency` gives it (#3413). Each case was
//! checked against beancount 3.2.3 (bean-check and bean-query).

use rustledger_booking::{BookingEngine, BookingError, InterpolationError, interpolate};
use rustledger_core::{Amount, Decimal, NaiveDate, Posting, PriceAnnotation, Transaction};
use std::str::FromStr;

fn dec(s: &str) -> Decimal {
    Decimal::from_str(s).expect("literal parses")
}

fn date(day: u32) -> NaiveDate {
    rustledger_core::naive_date(2024, 1, day).expect("valid date")
}

fn amount(account: &str, number: &str, currency: &str) -> Posting {
    Posting::new(account, Amount::new(dec(number), currency))
}

/// `account  @ 1.25 USD`: a price, no units.
fn priced(account: &str) -> Posting {
    Posting::auto(account).with_price(PriceAnnotation::unit(Amount::new(dec("1.25"), "USD")))
}

fn txn(day: u32, postings: Vec<Posting>) -> Transaction {
    postings.into_iter().fold(
        Transaction::new(date(day), "t"),
        Transaction::with_synthesized_posting,
    )
}

/// An engine whose `account` holds each of `held`.
fn engine_holding(account: &str, held: &[(&str, &str)]) -> BookingEngine {
    let mut engine = BookingEngine::new();
    for (i, (number, currency)) in held.iter().enumerate() {
        let mut opening = txn(
            1,
            vec![
                amount(account, number, currency),
                Posting::auto("Equity:Opening"),
            ],
        );
        engine
            .book_interpolate_apply(&mut opening)
            .unwrap_or_else(|e| panic!("opening {i} books: {e}"));
    }
    engine
}

/// The postings of `last` booked by `engine`, both entry points agreeing.
fn book(engine: &mut BookingEngine, last: Transaction) -> Result<Vec<String>, BookingError> {
    let viewed = engine.book_and_interpolate(&last);
    let mut last = last;
    let applied = engine.book_interpolate_apply(&mut last);
    assert_eq!(viewed.is_ok(), applied.is_ok(), "{viewed:?} vs {applied:?}");
    applied?;
    Ok(last
        .postings
        .iter()
        .map(|p| {
            let units = p.amount().expect("every posting booked");
            format!("{} {} {}", p.account, units.number, units.currency)
        })
        .collect())
}

#[test]
fn test_book_price_only_posting_takes_account_currency() {
    let mut engine = engine_holding("Assets:Cash", &[("1000.00", "EUR")]);
    let got = book(
        &mut engine,
        txn(
            3,
            vec![
                amount("Expenses:Fx", "100.00", "USD"),
                priced("Assets:Cash"),
            ],
        ),
    )
    .expect("beancount accepts this");
    // -100.00 USD / 1.25 USD, with no tolerance for EUR to round with.
    assert_eq!(got, ["Expenses:Fx 100.00 USD", "Assets:Cash -80 EUR"]);
}

#[test]
fn test_book_price_only_posting_two_currencies_returns_error() {
    let mut engine = engine_holding("Assets:Multi", &[("10.00", "EUR"), ("10.00", "GBP")]);
    let result = book(
        &mut engine,
        txn(
            3,
            vec![
                amount("Expenses:Fx", "100.00", "USD"),
                priced("Assets:Multi"),
            ],
        ),
    );
    assert!(
        matches!(
            result,
            Err(BookingError::Interpolation(InterpolationError::CannotInferCurrency { ref account }))
                if account.as_str() == "Assets:Multi"
        ),
        "beancount: Could not resolve units currency; got {result:?}"
    );
}

#[test]
fn test_book_price_only_posting_no_currency_returns_error() {
    let mut engine = BookingEngine::new();
    let result = book(
        &mut engine,
        txn(
            3,
            vec![
                amount("Expenses:Fx", "100.00", "USD"),
                priced("Assets:Empty"),
            ],
        ),
    );
    assert!(
        matches!(
            result,
            Err(BookingError::Interpolation(
                InterpolationError::CannotInferCurrency { .. }
            ))
        ),
        "beancount: Could not resolve units currency; got {result:?}"
    );
}

/// Without running balances the free function cannot name the units
/// currency, and refuses rather than solve the number in the price currency.
#[test]
fn test_interpolate_price_only_posting_without_balances_returns_error() {
    let result = interpolate(&txn(
        3,
        vec![
            amount("Expenses:Fx", "100.00", "USD"),
            priced("Assets:Cash"),
        ],
    ));
    assert!(
        matches!(result, Err(InterpolationError::CannotInferCurrency { .. })),
        "{result:?}"
    );
}
