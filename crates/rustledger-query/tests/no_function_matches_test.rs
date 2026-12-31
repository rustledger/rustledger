//! A call that matches no signature of a function is refused in bean-query
//! 0.2.0's words (`compiler.py`, `_function`): `no function matches
//! "length(bool, bool)" name and argument types`, the function's name
//! lower-cased and each argument's type as bean-query names it.
//!
//! rledger said `no function matches "DECT"` for an unknown name and
//! `invalid arguments for function LENGTH: expected 1 argument(s), got 2`
//! for a wrong argument count, and each function's own type error (`type
//! error: LENGTH expects a string or set`) for an argument of a wrong type.
//! Every expected message below is bean-query's output for the same query.

use rustledger_core::Directive;
use rustledger_query::{Executor, parse};

const LEDGER: &str = "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Income:Job USD
2024-01-02 * \"Employer\" \"Salary\" #t1
  Assets:Cash  10 USD
  Income:Job  -10 USD
";

fn ledger() -> Vec<Directive> {
    let parsed = rustledger_parser::parse(LEDGER);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    parsed.directives.iter().map(|d| (**d).clone()).collect()
}

/// The error `query` fails with (it must fail).
fn error_of(query: &str) -> String {
    let directives = ledger();
    let parsed = parse(query).unwrap_or_else(|e| panic!("{query}: {e}"));
    match Executor::new(&directives).execute(&parsed) {
        Ok(result) => panic!("{query} answered {:?}", result.rows),
        Err(error) => error.to_string(),
    }
}

fn assert_refused(cases: &[(&str, &str)]) {
    for (query, call) in cases {
        assert_eq!(
            error_of(query),
            format!("no function matches \"{call}\" name and argument types"),
            "{query}"
        );
    }
}

/// An unknown name, whatever its case, with its arguments' types; refused
/// before any row is read, so a query selecting none fails too.
#[test]
fn test_no_function_matches_unknown_name() {
    assert_refused(&[
        ("SELECT dect(1 = 1, 1 = 1)", "dect(bool, bool)"),
        ("SELECT DECT(1)", "dect(int)"),
        ("SELECT foo()", "foo()"),
        ("SELECT f(date, flag)", "f(date, str)"),
        ("SELECT f(-1)", "f(int)"),
        ("SELECT f(1 + 1.0)", "f(decimal)"),
        ("SELECT f(NULL)", "f(nonetype)"),
        ("SELECT f(meta)", "f(dict)"),
        ("SELECT f(tags)", "f(set)"),
        ("SELECT dect(1) WHERE FALSE", "dect(int)"),
        ("SELECT position GROUP BY dect(1)", "dect(int)"),
        ("SELECT x FROM (SELECT dect(1) AS x)", "dect(int)"),
        ("SELECT dect(*)", "dect(*)"),
    ]);
}

/// A known function given a number of arguments it does not take: refused
/// before any row is read, NULL and metadata arguments included.
#[test]
fn test_no_function_matches_wrong_arity() {
    assert_refused(&[
        ("SELECT length(1 = 1, 1 = 1)", "length(bool, bool)"),
        ("SELECT Length(1 = 1, 1 = 1)", "length(bool, bool)"),
        (
            "SELECT length(1 = 1, 1 = 1) WHERE FALSE",
            "length(bool, bool)",
        ),
        ("SELECT root(account, 1, 2)", "root(str, int, int)"),
        ("SELECT round(1, 2, 3)", "round(int, int, int)"),
        ("SELECT has_account()", "has_account()"),
        ("SELECT today(1)", "today(int)"),
        ("SELECT str(1, 2)", "str(int, int)"),
        ("SELECT meta('k', 'x')", "meta(str, str)"),
        (
            "SELECT getitem(meta, 'note', 1, 2)",
            "getitem(dict, str, int, int)",
        ),
    ]);
}

/// A known function given an argument of a type it does not take: refused
/// before any row is read (#3606).
#[test]
fn test_no_function_matches_wrong_type() {
    assert_refused(&[
        ("SELECT length(1)", "length(int)"),
        ("SELECT length(1.5)", "length(decimal)"),
        ("SELECT year('x')", "year(str)"),
        ("SELECT year(1)", "year(int)"),
        ("SELECT year(tags)", "year(set)"),
        ("SELECT year(meta)", "year(dict)"),
        ("SELECT length(position)", "length(position)"),
        ("SELECT length(units(position))", "length(amount)"),
        ("SELECT length(sum(position))", "length(inventory)"),
        ("SELECT abs('x')", "abs(str)"),
        ("SELECT units(1)", "units(int)"),
        ("SELECT upper(1)", "upper(int)"),
        ("SELECT date(1)", "date(int)"),
        ("SELECT parse_date(1)", "parse_date(int)"),
        ("SELECT meta(1)", "meta(int)"),
        ("SELECT has_account(1)", "has_account(int)"),
        ("SELECT value(position, 42)", "value(position, int)"),
    ]);
}

/// An aggregate of arguments of a number or types it does not take:
/// refused before any row is read.
#[test]
fn test_no_function_matches_aggregate() {
    assert_refused(&[
        ("SELECT sum(date)", "sum(date)"),
        ("SELECT sum(date) WHERE FALSE", "sum(date)"),
        ("SELECT sum('x')", "sum(str)"),
        ("SELECT SUM(1, 2)", "sum(int, int)"),
        ("SELECT sum()", "sum()"),
        ("SELECT count(1, 2)", "count(int, int)"),
        ("SELECT first(1, 2)", "first(int, int)"),
        ("SELECT min(1, 2)", "min(int, int)"),
        ("SELECT sum(*)", "sum(*)"),
    ]);
}

/// `JOURNAL ... AT f` compiles `f(position)`, and refuses an unknown or
/// unsuitable `f` as that call.
#[test]
fn test_no_function_matches_at_function() {
    assert_refused(&[
        ("JOURNAL AT dect", "dect(position)"),
        ("JOURNAL 'Assets' AT Currency", "currency(position)"),
        ("JOURNAL AT convert", "convert(position)"),
    ]);
}
