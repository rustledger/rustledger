//! A PIVOT BY column header is the spread value as bean-query names it:
//! Python's `str()` of it (`f'{key}'` in beanquery's `EvalPivot`), #3520.
//!
//! Every expected header list is bean-query 0.2.0's (beancount 3.2.3) on the
//! same ledger and query, read from `bean-query -f csv`.

use rustledger_core::Directive;
use rustledger_query::{Executor, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Assets:Stock
2024-01-01 open Equity:Opening
2024-01-02 * "buy1"
  Assets:Stock  10 HOOL {10 USD, 2024-01-02, "lot1"}
  Assets:Cash  -100 USD
2024-02-03 * "buy2"
  Assets:Stock  5 HOOL {12.50 USD, 2024-02-03}
  Assets:Cash  -62.50 USD
2024-03-03 * "fund"
  Assets:Cash  100 USD
  Equity:Opening  -100 USD
"#;

fn columns(bql: &str) -> Vec<String> {
    let directives: Vec<Directive> = rustledger_parser::parse(LEDGER)
        .directives
        .iter()
        .map(|d| (**d).clone())
        .collect();
    let query = parse(bql).unwrap_or_else(|e| panic!("{bql}: {e:?}"));
    Executor::new(&directives)
        .execute(&query)
        .unwrap_or_else(|e| panic!("{bql}: {e}"))
        .columns
}

/// A position with a cost is headed `10 HOOL {10 USD, 2024-01-02, "lot1"}`,
/// no space after the brace. It was `{ 10 USD, …}`, the cell-grouping string.
#[test]
fn test_pivot_header_position_with_and_without_cost() {
    assert_eq!(
        columns("SELECT account, position, count(*) GROUP BY 1, 2 PIVOT BY 1, 2"),
        [
            "account/position",
            "-100 USD",
            "-62.50 USD",
            "100 USD",
            "10 HOOL {10 USD, 2024-01-02, \"lot1\"}",
            "5 HOOL {12.50 USD, 2024-02-03}",
        ]
    );
}

/// The `<value>/<column>` headers of several value columns carry the same
/// rendering.
#[test]
fn test_pivot_header_position_qualified_by_value_column() {
    assert_eq!(
        columns("SELECT account, position, count(*), sum(number) GROUP BY 1, 2 PIVOT BY 1, 2"),
        [
            "account/position",
            "-100 USD/count(*)",
            "-100 USD/sum(number)",
            "-62.50 USD/count(*)",
            "-62.50 USD/sum(number)",
            "100 USD/count(*)",
            "100 USD/sum(number)",
            "10 HOOL {10 USD, 2024-01-02, \"lot1\"}/count(*)",
            "10 HOOL {10 USD, 2024-01-02, \"lot1\"}/sum(number)",
            "5 HOOL {12.50 USD, 2024-02-03}/count(*)",
            "5 HOOL {12.50 USD, 2024-02-03}/sum(number)",
        ]
    );
}

/// Amounts, dates and numbers are headed as written.
#[test]
fn test_pivot_header_amount_date_number() {
    assert_eq!(
        columns("SELECT account, units(position), count(*) GROUP BY 1, 2 PIVOT BY 1, 2"),
        [
            "account/units(position)",
            "5 HOOL",
            "10 HOOL",
            "-100 USD",
            "-62.50 USD",
            "100 USD",
        ]
    );
    assert_eq!(
        columns("SELECT account, cost(position), count(*) GROUP BY 1, 2 PIVOT BY 1, 2"),
        [
            "account/cost(position)",
            "-100 USD",
            "-62.50 USD",
            "62.50 USD",
            "100 USD",
        ]
    );
    assert_eq!(
        columns("SELECT account, date, count(*) GROUP BY 1, 2 PIVOT BY 1, 2"),
        ["account/date", "2024-01-02", "2024-02-03", "2024-03-03"]
    );
    assert_eq!(
        columns("SELECT account, number, count(*) GROUP BY 1, 2 PIVOT BY 1, 2"),
        ["account/number", "-100", "-62.50", "5", "10", "100"]
    );
}

/// A boolean is `True` / `False` and NULL is `None`: Python's `str()`, which
/// bean-query's header uses, not its BQL `str()` (`TRUE` / `FALSE`, NULL).
#[test]
fn test_pivot_header_boolean_and_null() {
    assert_eq!(
        columns("SELECT account, number > 0 AS pos, count(*) GROUP BY 1, 2 PIVOT BY 1, 2"),
        ["account/pos", "False", "True"]
    );
    assert_eq!(
        columns(
            "SELECT account, cost_label AS l, count(*) WHERE cost_label IS NULL \
             GROUP BY 1, 2 PIVOT BY 1, 2"
        ),
        ["account/l", "None"]
    );
}

/// A number is headed as Python's `str(Decimal)` writes it: exponential once
/// the adjusted exponent is below -6, every coefficient digit kept (#3543).
/// `0.0000001` and `0.00000010` are one value, so one column, headed as the
/// first written.
#[test]
fn test_pivot_header_number_exponent_form() {
    let ledger = r#"
2024-01-01 open Assets:A
2024-01-01 open Income:B
2024-01-02 * "x"
  Assets:A   0.0000001 USD
  Income:B
2024-01-02 * "x"
  Assets:A   0.000001 USD
  Income:B
2024-01-02 * "x"
  Assets:A   0.00000010 USD
  Income:B
2024-01-02 * "x"
  Assets:A   100 USD
  Income:B
2024-01-02 * "x"
  Assets:A   -0.00000012 USD
  Income:B
2024-01-02 * "x"
  Assets:A   0.0000000 USD
  Income:B
2024-01-02 * "x"
  Assets:A   0.01 USD
  Income:B
"#;
    let directives: Vec<Directive> = rustledger_parser::parse(ledger)
        .directives
        .iter()
        .map(|d| (**d).clone())
        .collect();
    let run = |bql: &str| {
        let query = parse(bql).unwrap_or_else(|e| panic!("{bql}: {e:?}"));
        Executor::new(&directives)
            .execute(&query)
            .unwrap_or_else(|e| panic!("{bql}: {e}"))
    };
    assert_eq!(
        run(
            "SELECT account, number, count(*) WHERE account = 'Assets:A' \
             GROUP BY account, number PIVOT BY account, number"
        )
        .columns,
        [
            "account/number",
            "-1.2E-7",
            "0E-7",
            "1E-7",
            "0.000001",
            "0.01",
            "100"
        ]
    );
    // BQL `str()` of the same numbers, bean-query's `str(number)`.
    let strs: Vec<String> = run("SELECT str(number) WHERE account = 'Assets:A'")
        .rows
        .iter()
        .map(|r| match &r[0] {
            rustledger_query::Value::String(s) => s.clone(),
            other => panic!("not a string: {other:?}"),
        })
        .collect();
    assert_eq!(
        strs,
        [
            "1E-7", "0.000001", "1.0E-7", "100", "-1.2E-7", "0E-7", "0.01"
        ]
    );
}
