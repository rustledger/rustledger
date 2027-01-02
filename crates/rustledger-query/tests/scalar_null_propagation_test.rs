//! Typed scalar functions propagate NULL instead of raising a type error
//! (SQL semantics, matching beanquery) — rustledger#1699.
//!
//! The user-facing shape: rustfava's Holdings queries run expressions like
//! `abs(sum(number(value(position))))` where the inner aggregate yields NULL
//! for cost-less groups; `only()` was fixed in v0.20.0, and this locks the
//! rest of the scalar surface.

use rust_decimal_macros::dec;
use rustledger_core::{Amount, Directive, NaiveDate, Open, Posting, Transaction};
use rustledger_query::{Executor, Value, parse};

fn date(year: i32, month: u32, day: u32) -> NaiveDate {
    rustledger_core::naive_date(year, month, day).unwrap()
}

fn ledger() -> Vec<Directive> {
    vec![
        Directive::Open(Open::new(date(2024, 1, 1), "Assets:Cash")),
        Directive::Open(Open::new(date(2024, 1, 1), "Expenses:Food")),
        Directive::Transaction(
            Transaction::new(date(2024, 1, 2), "no payee")
                .with_synthesized_posting(Posting::new("Assets:Cash", Amount::new(dec!(-5), "USD")))
                .with_synthesized_posting(Posting::new(
                    "Expenses:Food",
                    Amount::new(dec!(5), "USD"),
                )),
        ),
    ]
}

/// Run a one-column query and return the first cell.
fn first_cell(query_str: &str) -> Value {
    let dirs = ledger();
    let query = parse(query_str).expect("query should parse");
    let mut executor = Executor::new(&dirs);
    let result = executor.execute(&query).expect("query should execute");
    result
        .rows
        .first()
        .and_then(|row| row.first())
        .cloned()
        .expect("one cell")
}

/// Every typed scalar applied to a NULL argument yields NULL, not a type
/// error. `payee` is a transaction-level field that is NULL on the fixture's
/// transaction (posting rows inherit it), so `payee` exercises the real
/// column pipeline while the `NULL` literal pins the semantics directly.
#[test]
fn scalars_propagate_null() {
    // string functions over a NULL column (real pipeline path)
    for func in [
        "upper",
        "lower",
        "trim",
        "length",
        "parent",
        "leaf",
        "root",
        "account_sortkey",
    ] {
        let cell = first_cell(&format!("SELECT {func}(payee) LIMIT 1"));
        assert_eq!(cell, Value::Null, "{func}(NULL) must be NULL");
    }
    // date and numeric functions over the NULL literal
    for func in ["year", "month", "day", "quarter", "abs", "neg", "round"] {
        let cell = first_cell(&format!("SELECT {func}(NULL) LIMIT 1"));
        assert_eq!(cell, Value::Null, "{func}(NULL) must be NULL");
    }
}

/// Q-12: `empty` and `convert` give NULL for a NULL argument, as
/// bean-query's function wrapper returns None for a None argument. They
/// gave `TRUE` and `0 USD`, so a missing value read as an empty or zero one.
/// `price` is NULL on the fixture's postings (no `@`), so it exercises the
/// real column pipeline; the `NULL` literal pins the semantics directly.
#[test]
fn test_empty_and_convert_null_in_null_out() {
    for query in [
        "SELECT empty(NULL) LIMIT 1",
        "SELECT convert(NULL, 'USD') LIMIT 1",
        "SELECT convert(NULL, 'USD', 2024-01-02) LIMIT 1",
        "SELECT convert(price, 'USD') LIMIT 1",
        "SELECT convert(price, 'USD', date) LIMIT 1",
    ] {
        assert_eq!(first_cell(query), Value::Null, "{query}");
    }
    // An aggregate over no rows is NULL, so it is missing, not zero.
    for query in [
        "SELECT empty(sum(position)) WHERE account = 'Nope'",
        "SELECT convert(sum(position), 'USD') WHERE account = 'Nope'",
    ] {
        assert_eq!(first_cell(query), Value::Null, "{query}");
    }
    // A known empty inventory (the fixture's postings net to zero) is still
    // empty, and converts to an empty inventory, as in bean-query (#3622;
    // it was `0 USD` from #586): only a missing value is NULL.
    assert_eq!(
        first_cell("SELECT empty(sum(position))"),
        Value::Boolean(true)
    );
    match first_cell("SELECT convert(sum(position), 'USD')") {
        Value::Inventory(inv) => assert!(inv.is_empty(), "expected empty, got {inv:?}"),
        other => panic!("expected an empty inventory, got {other:?}"),
    }
    // A non-NULL argument is unaffected.
    assert_eq!(
        first_cell("SELECT empty(balance) LIMIT 1"),
        Value::Boolean(false)
    );
    assert_eq!(
        first_cell("SELECT convert(position, 'USD') LIMIT 1"),
        Value::Amount(Amount::new(dec!(-5), "USD"))
    );
}

/// The rustfava Holdings shape that motivated the fix: `abs()` over an
/// aggregate that can be NULL.
#[test]
fn abs_over_null_aggregate_is_null_not_error() {
    let cell = first_cell("SELECT abs(sum(number(value(position)))) GROUP BY currency LIMIT 1");
    assert!(
        matches!(cell, Value::Null | Value::Number(_)),
        "abs over aggregate must not type-error, got {cell:?}"
    );
}

/// Two-argument functions propagate NULL from the second argument too.
#[test]
fn two_arg_scalars_propagate_null_second_arg() {
    let cell = first_cell("SELECT filter_currency(balance, payee) LIMIT 1");
    assert_eq!(cell, Value::Null, "filter_currency(_, NULL) must be NULL");
    let cell = first_cell("SELECT possign(position, payee) LIMIT 1");
    assert_eq!(cell, Value::Null, "possign(_, NULL) must be NULL");
}

/// Arithmetic operators propagate NULL (the Holdings expression tail:
/// `safediv(NULL-yielding, x) * 100`).
#[test]
fn arithmetic_propagates_null() {
    // `cost_number`, a decimal, is NULL on the fixture's cost-less
    // postings. (This read `upper(payee) * 100`, a string times an int,
    // which bean-query refuses before any row is read, as rledger now does:
    // `operator "mul(str, int)" not supported`, #3583.)
    let cell = first_cell("SELECT cost_number * 100 LIMIT 1");
    assert_eq!(cell, Value::Null, "NULL * 100 must be NULL");
    let cell = first_cell("SELECT 100 + cost_number LIMIT 1");
    assert_eq!(cell, Value::Null, "100 + NULL must be NULL");
}
