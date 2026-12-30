//! A function's result has a type before any row is read, so a comparison
//! on it is judged as bean-query judges it (#3581).
//!
//! #3576 and #3577 refused comparisons between types bean-query 0.2.0 has
//! no operator for, but knew the type of only columns, literals and a few
//! aggregates. Any other function result ran: `units(position) =
//! units(position)` matched no row (two amounts compared FALSE even for a
//! value and itself), and `has_account('Assets:A') = TRUE` answered. Every
//! function now has bean-query's result type (the `FUNCTIONS` registry), so
//! these are refused as there. Also from the issue: an entry's `meta` is
//! named `metadata` as there, and a query wrong in two places reports the
//! error bean-query compiles first.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on the same ledger.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:A
2024-01-01 open Assets:Broker
2024-01-01 open Income:X

2024-01-02 * "x"
  kk: 12
  Assets:A  5 USD
  Income:X

2024-01-03 * "buy"
  Assets:Broker  2 HOOL {10 USD}
  Assets:A  -20 USD
"#;

fn ledger() -> Vec<Directive> {
    let parsed = rustledger_parser::parse(LEDGER);
    assert!(
        parsed.errors.is_empty(),
        "fixture parses: {:?}",
        parsed.errors
    );
    parsed.directives.iter().map(|d| (**d).clone()).collect()
}

fn cell(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        Value::Integer(n) => n.to_string(),
        other => format!("{other:?}"),
    }
}

/// The rows of `query`, each row its cells joined by `,`, or the error.
fn run(query: &str) -> Result<Vec<String>, String> {
    let directives = ledger();
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(query).expect("query parses"))
        .map(|result| {
            result
                .rows
                .iter()
                .map(|row| row.iter().map(cell).collect::<Vec<_>>().join(","))
                .collect()
        })
        .map_err(|e| e.to_string())
}

fn refused(query: &str, message: &str) {
    assert_eq!(
        run(query),
        Err(format!("operator \"{message}\" not supported")),
        "{query}"
    );
}

/// The issue's table.
#[test]
fn test_function_comparison_issue_table_matches_bean_query() {
    refused(
        "SELECT account WHERE units(position) = units(position)",
        "equal(amount, amount)",
    );
    refused(
        "SELECT account WHERE has_account('Assets:A') = TRUE",
        "equal(bool, bool)",
    );
    refused(
        "SELECT account WHERE entry.meta = entry.meta",
        "equal(metadata, metadata)",
    );
    // The type error first, then where the aggregate is.
    refused(
        "SELECT account WHERE sum(number) = 'x'",
        "equal(decimal, str)",
    );
}

/// A function in a comparison with a value of another type, each refused
/// with bean-query's types.
#[test]
fn test_function_comparison_with_another_type_is_refused() {
    let cases = [
        ("units(position) = 'x'", "equal(amount, str)"),
        ("cost(position) = cost(position)", "equal(amount, amount)"),
        ("abs(number) = 'x'", "equal(decimal, str)"),
        ("length(account) = 'x'", "equal(int, str)"),
        ("year(date) = '2024'", "equal(int, str)"),
        ("quarter(date) = 1", "equal(str, int)"),
        ("today() = '2024-01-02'", "equal(date, str)"),
        ("root(account, 1) = 1", "equal(str, int)"),
        ("bool(number) = 1", "equal(bool, int)"),
        ("open_meta(account) = 'x'", "equal(dict, str)"),
        ("getprice('HOOL', 'USD') = 'x'", "equal(decimal, str)"),
        ("convert(position, 'USD') = 'x'", "equal(amount, str)"),
        ("first(units(position)) = 'x'", "equal(amount, str)"),
    ];
    for (filter, message) in cases {
        refused(&format!("SELECT account WHERE {filter}"), message);
    }
    assert_eq!(
        run("SELECT account WHERE units(position) BETWEEN 1 AND 2"),
        Err("operator \"amount BETWEEN int AND int\" not supported".to_string())
    );
    assert_eq!(
        run("SELECT account WHERE length(account) BETWEEN 'a' AND 'b'"),
        Err("operator \"int BETWEEN str AND str\" not supported".to_string())
    );
}

/// What bean-query compares still answers what it answers there.
#[test]
fn test_function_comparison_of_one_type_still_answers() {
    let accounts = |filter: &str| run(&format!("SELECT account WHERE {filter}"));
    assert_eq!(
        accounts("length(account) = 8"),
        Ok(vec![
            "Assets:A".into(),
            "Income:X".into(),
            "Assets:A".into()
        ])
    );
    assert_eq!(
        accounts("units(position).number = 5"),
        Ok(vec!["Assets:A".into()])
    );
    assert_eq!(
        accounts("has_account('Broker')"),
        Ok(vec!["Assets:Broker".into(), "Assets:A".into()])
    );
    // A metadata value is cast to the other side's type, as there.
    assert_eq!(
        accounts("entry_meta('kk') = 12"),
        Ok(vec!["Assets:A".into(), "Income:X".into()])
    );
    assert_eq!(
        accounts("getitem(entry.meta, 'kk') = 12"),
        Ok(vec!["Assets:A".into(), "Income:X".into()])
    );
    assert_eq!(
        accounts("quarter(date) = '2024-Q1' AND year(date) = 2024").map(|rows| rows.len()),
        Ok(4)
    );
    assert_eq!(
        accounts("number(units(position)) > 4"),
        Ok(vec!["Assets:A".into()])
    );
}

/// bean-query's names for the structured types' attributes: an entry's
/// `meta` is `metadata`, the `meta` column of `#entries` a `dict`;
/// `open.booking` is a `booking`, `open.currencies` a `list`.
#[test]
fn test_structured_attribute_types_are_named_as_bean_query() {
    refused(
        "SELECT date FROM #entries WHERE meta = meta",
        "equal(dict, dict)",
    );
    refused(
        "SELECT account FROM #accounts WHERE open.meta = open.meta",
        "equal(metadata, metadata)",
    );
    refused(
        "SELECT open.booking FROM #accounts WHERE open.booking = 'x'",
        "equal(booking, str)",
    );
    refused(
        "SELECT open.currencies FROM #accounts WHERE open.currencies = 'x'",
        "equal(list, str)",
    );
    // A function's structured result has its attributes checked too.
    assert_eq!(
        run("SELECT units(position).nope"),
        Err(
            "type error: structured type amount has no attribute 'nope'; its attributes are currency, number"
                .to_string()
        )
    );
}

/// A query wrong in two places fails with the error bean-query compiles
/// first: an operand before its operator, a clause's types before where its
/// aggregates are, each clause in its order.
#[test]
fn test_compile_errors_are_reported_in_bean_query_order() {
    refused(
        "SELECT account WHERE (date = 'x') = TRUE",
        "equal(date, str)",
    );
    refused(
        "SELECT account WHERE date = 'x' AND sum(*) > 0",
        "equal(date, str)",
    );
    refused(
        "SELECT account GROUP BY sum(number) = 'x'",
        "equal(decimal, str)",
    );
    refused(
        "SELECT date, sum(number) GROUP BY date HAVING sum(number) = 'x'",
        "equal(decimal, str)",
    );
    // The target before the WHERE clause.
    assert_eq!(
        run("SELECT sum(sum(number)) WHERE date = 'x'"),
        Err("aggregation error: aggregates of aggregates are not allowed".to_string())
    );
}
