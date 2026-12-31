//! `interval(str)`, bean-query's one form of `interval()` (#3593).
//!
//! bean-query 0.2.0 reads the string with
//! `re.fullmatch(r'([-+]?[0-9]+)\s+(day|month|year)s?', x)` and answers NULL
//! where it does not match. rledger refused `interval('1 day')`, reading the
//! one argument as a bare unit.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on the same ledger, unless marked as a deliberate difference.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Income:Job

2024-01-02 * "pay"
  Assets:Cash   10 USD
  Income:Job   -10 USD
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
        Value::Date(d) => d.to_string(),
        Value::Null => "NULL".to_string(),
        other => format!("{other:?}"),
    }
}

/// The first row of `query`, its cells joined by `|`, or the error.
fn run(query: &str) -> Result<String, String> {
    let directives = ledger();
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(query).expect("query parses"))
        .map(|result| {
            result
                .rows
                .first()
                .map(|row| row.iter().map(cell).collect::<Vec<_>>().join("|"))
                .unwrap_or_default()
        })
        .map_err(|e| e.to_string())
}

fn first(query: &str) -> String {
    run(query).unwrap_or_else(|e| panic!("{query}: {e}"))
}

#[test]
fn test_interval_string_reads_beanquery_grammar() {
    // (argument, bean-query's `repr(interval(argument))`, NULL as `NULL`)
    let cases: &[(&str, &str)] = &[
        ("1 day", "relativedelta(days=+1)"),
        ("2 days", "relativedelta(days=+2)"),
        ("400 days", "relativedelta(days=+400)"),
        ("+12 months", "relativedelta(years=+1)"),
        ("25 months", "relativedelta(years=+2, months=+1)"),
        ("-1 year", "relativedelta(years=-1)"),
        ("01 day", "relativedelta(days=+1)"),
        ("-0 days", "relativedelta()"),
        ("1  days", "relativedelta(days=+1)"),
        ("1\tday", "relativedelta(days=+1)"),
        // `\s` is Python's `str.isspace()`: U+3000 is a space there.
        ("1\u{3000}day", "relativedelta(days=+1)"),
        // Not matched: NULL, not an error.
        (" 1 day", "NULL"),
        ("1 day ", "NULL"),
        ("1 day\n", "NULL"),
        ("1day", "NULL"),
        ("1 Day", "NULL"),
        ("1 dayss", "NULL"),
        ("1.5 days", "NULL"),
        ("xx", "NULL"),
        ("", "NULL"),
        // `int()` would read an Arabic-Indic digit; `[0-9]` does not.
        ("\u{0661} day", "NULL"),
        // bean-query's code has these branches, but its regex never
        // reaches them.
        ("3 weeks", "NULL"),
        ("1 week", "NULL"),
        ("1 decade", "NULL"),
        ("2 centuries", "NULL"),
        ("1 millennium", "NULL"),
        ("1 quarter", "NULL"),
    ];
    for (argument, expected) in cases {
        let query = format!("SELECT repr(interval('{argument}'))");
        assert_eq!(first(&query), *expected, "interval({argument:?})");
    }
}

#[test]
fn test_interval_string_in_date_arithmetic() {
    assert_eq!(
        first(
            "SELECT date + interval('2 months'), date - interval('1 month'), \
             interval('1 year') + date, date + interval('-3 days') WHERE account = 'Assets:Cash'"
        ),
        "2024-03-02|2023-12-02|2025-01-02|2023-12-30"
    );
    // A string that does not match is a NULL interval, so a NULL date.
    assert_eq!(first("SELECT date - interval('xx')"), "NULL");
    // Month ends clamp, as `relativedelta` does.
    assert_eq!(
        first("SELECT 2024-01-31 + interval('1 month'), 2024-02-29 + interval('1 year')"),
        "2024-02-29|2025-02-28"
    );
}

#[test]
fn test_interval_string_as_date_bin_stride() {
    assert_eq!(
        first(
            "SELECT date_bin(interval('7 days'), 2024-01-31, 2024-01-01), \
             date_bin(interval('1 day'), 2024-01-31, 2024-01-01), \
             date_bin(interval('7 days'), 2024-01-31, 2024-01-01) = \
             date_bin('7 days', 2024-01-31, 2024-01-01)"
        ),
        "2024-01-29|2024-01-31|Boolean(true)"
    );
}

#[test]
fn test_interval_string_count_out_of_range_is_an_error() {
    // Python's `int` holds it; rledger's interval count is an `i64`, and no
    // date is that far from another.
    let err = run("SELECT interval('99999999999999999999 days')").unwrap_err();
    assert!(err.contains("count out of range"), "{err}");
}

/// `str()` of an interval is its cell text, `1 day`, not the Debug form
/// `1 Day` it printed before #3593; `repr()` is bean-query's.
#[test]
fn test_interval_str_is_the_cell_text() {
    assert_eq!(
        first(
            "SELECT str(interval('1 day')), str(interval('-2 months')), \
             str(interval(3, 'quarter')), str(interval('week'))"
        ),
        "1 day|-2 months|3 quarters|1 week"
    );
}

/// rledger's own forms, which bean-query does not have (compatibility.md
/// Q-33): `interval(unit)`, which bean-query answers NULL, and
/// `interval(count, unit)`, which it refuses (`no function matches
/// "interval(int, str)"`).
#[test]
fn test_interval_unit_and_count_forms_are_rledger_extensions() {
    assert_eq!(
        first(
            "SELECT repr(interval('day')), repr(interval('month')), repr(interval('Q')), \
             repr(interval('weeks'))"
        ),
        "relativedelta(days=+1)|relativedelta(months=+1)|relativedelta(months=+3)|\
         relativedelta(days=+7)"
    );
    assert_eq!(
        first("SELECT repr(interval(3, 'day')), repr(interval(-2, 'week'))"),
        "relativedelta(days=+3)|relativedelta(days=-14)"
    );
    assert_eq!(
        first("SELECT 2024-01-02 + interval(2, 'month')"),
        "2024-03-02"
    );
    // Typed as an interval, so arithmetic on it is judged at compile time.
    assert_eq!(
        run("SELECT interval(1, 'day') * 2"),
        Err("operator \"mul(relativedelta, int)\" not supported".to_string())
    );
}
