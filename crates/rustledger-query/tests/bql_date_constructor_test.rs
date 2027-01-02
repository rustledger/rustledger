//! BQL's date constructors and date literal against bean-query's, found
//! while fixing #3626: year 0 and dates that do not exist.
//!
//! Expected values are bean-query's (beanquery 0.2.0 on beancount 3.2.3) on
//! the same ledger:
//!
//! - `date(y, m, d)` and `date(str)` catch `datetime`'s `ValueError` and
//!   return `NULL` (`query_env.py`'s `date_from_ymd` and `date_`).
//! - `parse_date` lets it through: an error.
//! - A `[0-9]{4}-[0-9]{2}-[0-9]{2}` token is a date literal (beanquery's
//!   grammar), so one that is no date is an error, not a subtraction.

use std::path::Path;

use rustledger_core::naive_date;
use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-01-02 * "Store" "Lunch"
  Assets:Cash  -1.00 USD
  Expenses:Food
"#;

/// The first row's one cell, over the posting to Assets:Cash; the parse or
/// run error as text otherwise.
fn run(target: &str) -> Result<Value, String> {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", LEDGER);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new("main.beancount"))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let query = format!("SELECT {target} WHERE account = 'Assets:Cash'");
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    let result = executor
        .execute(&parse(&query).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    Ok(result.rows[0][0].clone())
}

fn value(target: &str) -> Value {
    run(target).unwrap_or_else(|e| panic!("{target}: {e}"))
}

fn error(target: &str) -> String {
    match run(target) {
        Ok(v) => panic!("{target}: expected an error, got {v:?}"),
        Err(e) => e,
    }
}

fn date(y: i32, m: u32, d: u32) -> Value {
    Value::Date(naive_date(y, m, d).expect("valid"))
}

/// `date(y, m, d)` of a date Python's `datetime.date` refuses is `NULL`.
/// Year 0 and a negative year used to be dates (`0000-01-01`), February 30
/// an error.
#[test]
fn test_date_from_parts_not_a_python_date_is_null() {
    for target in [
        "date(0, 1, 1)",
        "date(-5, 1, 1)",
        "date(10000, 1, 1)",
        "date(2024, 2, 30)",
        "date(2024, 13, 1)",
        "date(2024, -1, 1)",
        "date(2024, 1, 0)",
    ] {
        assert_eq!(value(target), Value::Null, "{target}");
    }
    assert_eq!(value("date(1, 1, 1)"), date(1, 1, 1));
    assert_eq!(value("date(2024, 2, 29)"), date(2024, 2, 29));
    assert_eq!(value("date(9999, 12, 31)"), date(9999, 12, 31));
}

/// `date(str)` is `strptime(str, '%Y-%m-%d')`, `NULL` where that raises.
#[test]
fn test_date_from_string_is_strptime_or_null() {
    for target in [
        "date('0000-01-01')",
        "date('2024-02-30')",
        "date('10000-01-01')",
        "date('abc')",
        "date('24-01-05')",
        "date(' 2024-01-05')",
        "date('2024-01-05 ')",
        "date('02024-01-05')",
        "date('2024-01-05T00:00')",
        "date('2024-13-01')",
        "date('2024-01-32')",
    ] {
        assert_eq!(value(target), Value::Null, "{target}");
    }
    assert_eq!(value("date('2024-01-05')"), date(2024, 1, 5));
    // `%m` and `%d` take one digit, and `%d` a space before one.
    assert_eq!(value("date('2024-1-5')"), date(2024, 1, 5));
    assert_eq!(value("date('2024-01- 5')"), date(2024, 1, 5));
    assert_eq!(value("date('0001-01-01')"), date(1, 1, 1));
}

/// `parse_date` to year 0 is an error, as `strptime` and dateutil raise
/// `year must be in 1..9999, not 0`.
#[test]
fn test_parse_date_to_year_zero_is_an_error() {
    let with_format = error("parse_date('0000-01-01', '%Y-%m-%d')");
    assert!(
        with_format.contains("year must be in 1..9999, not 0"),
        "{with_format}"
    );
    error("parse_date('0000-01-01')");
    assert_eq!(value("parse_date('0001-01-01', '%Y-%m-%d')"), date(1, 1, 1));
    assert_eq!(value("parse_date('0001-01-01')"), date(1, 1, 1));
}

/// A `YYYY-MM-DD` literal that is no date is an error with Python's
/// reason. `2024-02-30` used to be the subtraction `2024 - 2 - 30`.
#[test]
fn test_date_literal_that_is_no_date_is_an_error() {
    for (target, reason) in [
        ("0000-01-01", "year must be in 1..9999, not 0"),
        ("2024-13-01", "month must be in 1..12, not 13"),
        (
            "2024-02-30",
            "day 30 must be in range 1..29 for month 2 in year 2024",
        ),
        (
            "2023-02-29",
            "day 29 must be in range 1..28 for month 2 in year 2023",
        ),
        ("2024-02-30 + 1", "day 30 must be in range 1..29"),
    ] {
        let e = error(target);
        assert!(e.contains(reason), "{target}: {e}");
    }
    assert_eq!(value("0001-01-01"), date(1, 1, 1));
    assert_eq!(value("9999-12-31"), date(9999, 12, 31));
    assert_eq!(value("2024-01-31-1"), date(2024, 1, 30));
}

/// Text of another shape is numbers and `-`, as in bean-query: spaced
/// subtraction, one-digit parts, a five-digit year.
#[test]
fn test_subtraction_that_is_not_date_shaped_is_arithmetic() {
    for (target, expected) in [
        ("2024 - 2 - 30", 1992),
        ("2024 -02-30", 1992),
        ("2024-02 -30", 1992),
        ("2024-2-3", 2019),
        ("2024-02-3", 2019),
        ("2024-1-01", 2022),
        ("20240-01-01", 20238),
        ("02024-01-01", 2022),
    ] {
        assert_eq!(value(target), Value::Integer(expected), "{target}");
    }
}

/// A date literal followed by more digits is a syntax error there too
/// (`2024-01-011`), and the FROM clause's dates are the same literal.
#[test]
fn test_date_literal_shape_in_from_clause_and_trailing_digits() {
    error("2024-01-011");
    let e = run("1 FROM OPEN ON 2024-02-30").map(|_| ()).unwrap_err();
    assert!(e.contains("day 30 must be in range 1..29"), "{e}");
    let e = run("1 FROM CLOSE ON 0000-01-01").map(|_| ()).unwrap_err();
    assert!(e.contains("year must be in 1..9999, not 0"), "{e}");
}
