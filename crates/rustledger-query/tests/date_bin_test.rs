//! `date_bin()` and `interval + interval` as bean-query 0.2.0 has them
//! (#3596).
//!
//! bean-query's `date_bin` (`query_env.py:710`) floors `(source - origin)`
//! by a stride of days, and for a stride of months or years steps from the
//! origin by clamped `relativedelta` addition until it passes the source.
//! rledger snapped month bins to the 1st and ignored a year bin's origin
//! month and day.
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

/// `date_bin(stride, source, origin)` for each `(stride, source, origin,
/// expected)`, with the stride as a string and as `interval()` of it.
fn assert_bins(cases: &[(&str, &str, &str, &str)]) {
    for (stride, source, origin, expected) in cases {
        for form in [format!("'{stride}'"), format!("interval('{stride}')")] {
            let query = format!("SELECT date_bin({form}, {source}, {origin})");
            assert_eq!(run(&query).as_deref(), Ok(*expected), "{query}");
        }
    }
}

#[test]
fn test_date_bin_month_and_year_strides_step_from_the_origin() {
    assert_bins(&[
        // Anchored to the origin's day, not the 1st.
        ("1 month", "2024-01-02", "2023-12-15", "2023-12-15"),
        // A year bin keeps the origin's month and day, and starts at or
        // before the source.
        ("1 year", "2025-02-01", "2023-03-15", "2024-03-15"),
        ("2 years", "2030-01-01", "2024-02-29", "2028-02-28"),
        ("1 month", "2024-03-01", "2024-01-31", "2024-02-29"),
        ("3 months", "2024-08-30", "2023-11-30", "2024-08-29"),
        // A source on the origin is in the bin it starts.
        ("1 month", "2024-01-01", "2024-01-01", "2024-01-01"),
    ]);
}

/// Each step is a clamped addition, so the bins drift to the shortest month
/// passed and stay there: from 2024-01-31 they are 02-29, 03-29, 04-29...,
/// not the last day of each month.
#[test]
fn test_date_bin_month_bins_drift_with_clamped_steps() {
    assert_bins(&[
        ("1 month", "2024-02-15", "2024-01-31", "2024-01-31"),
        ("1 month", "2024-03-30", "2024-01-31", "2024-03-29"),
        ("1 month", "2024-03-31", "2024-01-31", "2024-03-29"),
        ("1 month", "2024-05-30", "2024-01-31", "2024-05-29"),
        ("1 month", "2024-12-31", "2024-01-31", "2024-12-29"),
        ("1 year", "2025-03-01", "2024-02-29", "2025-02-28"),
        ("1 year", "2028-02-29", "2024-02-29", "2028-02-28"),
    ]);
}

/// A source before the origin steps backwards, to the first bin at or
/// before it, the steps drifting the same way.
#[test]
fn test_date_bin_month_strides_step_back_before_the_origin() {
    assert_bins(&[
        ("1 month", "2023-12-31", "2024-01-01", "2023-12-01"),
        ("1 month", "2023-12-01", "2024-01-01", "2023-12-01"),
        ("1 month", "2023-12-30", "2024-01-31", "2023-11-30"),
        ("1 month", "2023-11-30", "2024-01-31", "2023-11-30"),
        ("1 month", "2023-11-29", "2024-01-31", "2023-10-30"),
        ("1 month", "2023-10-31", "2024-01-31", "2023-10-30"),
        ("1 month", "2023-10-31", "2024-03-31", "2023-10-29"),
        ("1 month", "1999-02-28", "2024-03-31", "1999-02-28"),
        ("2 months", "2023-10-15", "2024-01-10", "2023-09-10"),
        ("1 year", "2022-03-14", "2023-03-15", "2021-03-15"),
        ("1 year", "2022-03-15", "2023-03-15", "2022-03-15"),
    ]);
}

/// Stricter than Python (compatibility.md Q-36): bean-query's forward loop
/// stops on `n >= source`, so a source exactly on a bin boundary lands in
/// the bin before it. It starts the bin here, as a day stride's does there.
#[test]
fn test_date_bin_source_on_a_boundary_starts_its_bin_unlike_bean_query() {
    assert_bins(&[
        // bean-query: 2024-01-01.
        ("1 month", "2024-02-01", "2024-01-01", "2024-02-01"),
        // bean-query: 2024-01-01.
        ("2 months", "2024-03-01", "2024-01-01", "2024-03-01"),
        // bean-query: 2024-03-15.
        ("1 year", "2025-03-15", "2023-03-15", "2025-03-15"),
        // On a drifted boundary; bean-query: 2024-02-29.
        ("1 month", "2024-03-29", "2024-01-31", "2024-03-29"),
        // bean-query: 2024-03-29.
        ("1 month", "2024-04-29", "2024-01-31", "2024-04-29"),
        // bean-query: 2024-02-29.
        ("1 year", "2025-02-28", "2024-02-29", "2025-02-28"),
    ]);
}

/// A day stride bins by the floor of `(source - origin) / stride`, before
/// the origin as after it.
#[test]
fn test_date_bin_day_strides_floor_from_the_origin() {
    assert_bins(&[
        ("3 days", "2023-12-29", "2024-01-01", "2023-12-29"),
        ("3 days", "2023-12-30", "2024-01-01", "2023-12-29"),
        ("3 days", "2024-01-05", "2024-01-01", "2024-01-04"),
        ("7 days", "2024-01-31", "2024-01-01", "2024-01-29"),
        ("7 days", "2023-12-25", "2024-01-01", "2023-12-25"),
        ("7 days", "2023-12-24", "2024-01-01", "2023-12-18"),
    ]);
    // rledger's integer count of days is the same stride.
    assert_eq!(
        run("SELECT date_bin(3, 2023-12-30, 2024-01-01), date_bin(7, 2023-12-24, 2024-01-01)")
            .as_deref(),
        Ok("2023-12-29|2023-12-18")
    );
}

/// rledger's own stride strings (compatibility.md Q-33) bin as the interval
/// they name: a week is 7 days, a quarter 3 months.
#[test]
fn test_date_bin_rledger_stride_forms_bin_as_their_interval() {
    assert_eq!(
        run("SELECT date_bin('1 week', 2024-01-20, 2024-01-01), \
             date_bin('month', 2024-06-15, 2024-01-10), \
             date_bin('1 Quarter', 2024-06-15, 2024-01-10), \
             date_bin(interval(1, 'quarter'), 2024-06-15, 2024-01-10)")
        .as_deref(),
        Ok("2024-01-15|2024-06-10|2024-04-10|2024-04-10")
    );
}

/// A negative stride is NULL, as in bean-query. A zero stride is an error:
/// bean-query raises `ZeroDivisionError`.
#[test]
fn test_date_bin_negative_stride_is_null_and_zero_an_error() {
    assert_eq!(
        run("SELECT date_bin('-1 month', 2024-01-02, 2024-01-01), \
             date_bin(interval('-1 day'), 2024-01-02, 2024-01-01), \
             date_bin(-7, 2024-01-02, 2024-01-01)")
        .as_deref(),
        Ok("NULL|NULL|NULL")
    );
    for stride in ["'0 days'", "interval('0 months')", "'-0 years'", "0"] {
        let err = run(&format!(
            "SELECT date_bin({stride}, 2024-01-02, 2024-01-01)"
        ))
        .expect_err(stride);
        assert!(err.contains("stride must not be zero"), "{stride}: {err}");
    }
}

#[test]
fn test_date_bin_far_dates_do_not_overflow() {
    // From one end of the calendar to the other; no panic, and the answer
    // is the stepping's.
    assert_eq!(
        run("SELECT date_bin('1 month', 9999-12-31, 0001-01-31), \
             date_bin('1 month', 0001-01-28, 9999-12-31), \
             date_bin('99999999999 months', 2024-06-01, 2024-01-01)")
        .as_deref(),
        Ok("9999-12-28|0001-01-28|2024-01-01")
    );
    let err = run("SELECT date_bin('99999999999 months', 2023-06-01, 2024-01-01)").unwrap_err();
    assert!(err.contains("out of range"), "{err}");
}

/// bean-query's `add(relativedelta, relativedelta)` and `sub`; each
/// expectation is its `str()`.
#[test]
fn test_interval_plus_interval_adds_as_relativedelta() {
    let cases = [
        (
            "interval('1 day') + interval('2 days')",
            "relativedelta(days=+3)",
        ),
        (
            "interval('2 days') - interval('3 days')",
            "relativedelta(days=-1)",
        ),
        (
            "interval('2 days') + interval('-2 days')",
            "relativedelta()",
        ),
        (
            "interval('1 year') + interval('1 year')",
            "relativedelta(years=+2)",
        ),
        (
            "interval('1 month') + interval('1 year')",
            "relativedelta(years=+1, months=+1)",
        ),
        (
            "interval('1 year') - interval('13 months')",
            "relativedelta(months=-1)",
        ),
        (
            "interval('0 days') + interval('1 month')",
            "relativedelta(months=+1)",
        ),
        (
            "interval('1 month') - interval('0 days')",
            "relativedelta(months=+1)",
        ),
    ];
    for (expr, expected) in cases {
        assert_eq!(
            run(&format!("SELECT repr({expr})")).as_deref(),
            Ok(expected),
            "{expr}"
        );
    }
    assert_eq!(
        run(
            "SELECT 2024-01-31 + (interval('1 year') + interval('1 month')), \
             date_bin(interval('1 day') + interval('1 day'), 2024-01-04, 2024-01-01), \
             str(interval('1 week') + interval('2 weeks'))"
        )
        .as_deref(),
        Ok("2025-02-28|2024-01-03|3 weeks")
    );
}

/// bean-query gives `relativedelta(months=+1, days=+1)`, which rledger's
/// interval, one count of one unit, cannot hold (compatibility.md Q-37).
#[test]
fn test_interval_of_months_plus_days_is_refused() {
    for expr in [
        "interval('1 month') + interval('1 day')",
        "interval('1 day') - interval('1 year')",
    ] {
        let err = run(&format!("SELECT {expr}")).expect_err(expr);
        assert!(
            err.contains("an interval holds a single unit"),
            "{expr}: {err}"
        );
    }
}
