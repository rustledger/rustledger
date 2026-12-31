//! A BQL interval is dateutil's `relativedelta`, years, months and days in
//! separate fields, as bean-query 0.2.0 has it (#3602): months and days add
//! into one interval, apply to a date months first, and group field by
//! field. rledger refused `interval('1 month') + interval('1 day')`, its
//! interval holding one count of one unit.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on the same ledger, unless marked as a deliberate difference.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

/// Each transaction's payee and narration are interval strings, so one
/// query builds a different interval per row:
/// `interval(payee) + interval(narration)`.
const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Income:Job

2024-01-02 * "0 days" "1 month"
  Assets:Cash   1 USD
  Income:Job

2024-01-02 * "0 days" "30 days"
  Assets:Cash   1 USD
  Income:Job

2024-01-02 * "0 days" "12 months"
  Assets:Cash   1 USD
  Income:Job

2024-01-02 * "0 days" "1 year"
  Assets:Cash   1 USD
  Income:Job

2024-01-02 * "-1 month" "1 year"
  Assets:Cash   1 USD
  Income:Job

2024-01-02 * "0 days" "11 months"
  Assets:Cash   1 USD
  Income:Job

2024-01-02 * "1 day" "1 month"
  Assets:Cash   1 USD
  Income:Job

2024-01-02 * "1 month" "1 day"
  Assets:Cash   1 USD
  Income:Job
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
        Value::Interval(i) => i.to_string(),
        Value::Integer(n) => n.to_string(),
        Value::Null => "NULL".to_string(),
        other => format!("{other:?}"),
    }
}

/// Every row of `query`, each its cells joined by `|`, or the error.
fn rows(query: &str) -> Result<Vec<String>, String> {
    let directives = ledger();
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(query).expect("query parses"))
        .map(|result| {
            result
                .rows
                .iter()
                .map(|row| row.iter().map(cell).collect::<Vec<_>>().join("|"))
                .collect()
        })
        .map_err(|e| e.to_string())
}

/// The first row of `query`.
fn first(query: &str) -> Result<String, String> {
    rows(&format!("{query} LIMIT 1")).map(|r| r.into_iter().next().unwrap_or_default())
}

/// `add(relativedelta, relativedelta)` and `sub`: field by field, months
/// past eleven folded into years with their sign. Each expectation is
/// bean-query's `repr()`.
#[test]
fn test_interval_of_months_and_days_is_one_relativedelta() {
    let cases = [
        (
            "interval('1 month') + interval('1 day')",
            "relativedelta(months=+1, days=+1)",
        ),
        (
            "interval('1 day') - interval('1 year')",
            "relativedelta(years=-1, days=+1)",
        ),
        (
            "interval('13 months')",
            "relativedelta(years=+1, months=+1)",
        ),
        (
            "interval('-13 months')",
            "relativedelta(years=-1, months=-1)",
        ),
        // Not folded: a year and minus a month stay two fields.
        (
            "interval('1 year') + interval('-1 month')",
            "relativedelta(years=+1, months=-1)",
        ),
        (
            "interval('1 year') + interval('-13 months')",
            "relativedelta(months=-1)",
        ),
        (
            "interval('1 month') - interval('1 month')",
            "relativedelta()",
        ),
    ];
    for (expr, expected) in cases {
        assert_eq!(
            first(&format!("SELECT repr({expr})")).as_deref(),
            Ok(expected),
            "{expr}"
        );
    }
}

/// `date + relativedelta`: the years and months first, the day clamped to
/// the month's end, then the days. `date - relativedelta` is the date plus
/// its negation, so the months go back first too.
#[test]
fn test_interval_of_months_and_days_applies_months_first() {
    let cases = [
        (
            "2024-01-31 + (interval('1 month') + interval('1 day'))",
            "2024-03-01",
        ),
        (
            "(interval('1 month') + interval('1 day')) + 2024-01-31",
            "2024-03-01",
        ),
        (
            "2024-01-31 + (interval('1 month') + interval('-1 day'))",
            "2024-02-28",
        ),
        (
            "2024-03-31 - (interval('1 month') + interval('1 day'))",
            "2024-02-28",
        ),
        (
            "2024-02-29 + (interval('1 year') + interval('1 day'))",
            "2025-03-01",
        ),
        (
            "2024-03-31 - (interval('1 year') + interval('-1 month'))",
            "2023-04-30",
        ),
    ];
    for (expr, expected) in cases {
        assert_eq!(
            first(&format!("SELECT {expr}")).as_deref(),
            Ok(expected),
            "{expr}"
        );
    }
    // rledger's `date_add` (bean-query has no `date_add(date,
    // relativedelta)`) applies it the same way.
    assert_eq!(
        first("SELECT date_add(2024-01-31, interval('1 month') + interval('1 day'))").as_deref(),
        Ok("2024-03-01")
    );
}

/// GROUP BY and DISTINCT compare intervals as `relativedelta.__eq__` and
/// `__hash__` do, field by field: `12 months` is `1 year`, and `1 month 1
/// day` is one value however it was added up, but `1 month` is not `30
/// days`, nor `1 year -1 month` `11 months`. bean-query gives the same
/// groups and counts; its cells print the `repr()` (Q-34).
#[test]
fn test_intervals_group_field_by_field() {
    let mut groups = rows(
        "SELECT interval(payee) + interval(narration) AS i, count(*) AS c \
         WHERE number > 0 GROUP BY i",
    )
    .expect("query runs");
    groups.sort();
    assert_eq!(
        groups,
        [
            "1 month 1 day|2",
            "1 month|1",
            "1 year -1 month|1",
            "1 year|2",
            "11 months|1",
            "30 days|1",
        ]
    );
    assert_eq!(
        rows("SELECT DISTINCT interval(payee) + interval(narration) WHERE number > 0")
            .map(|r| r.len()),
        Ok(6)
    );
}

/// bean-query cannot sort intervals (`'<' not supported between instances
/// of 'relativedelta'`); rledger orders them roughly by length, a month as
/// 30 days, a tie broken field by field, so only the same interval ties
/// (pinned in the executor's `test_compare_values_for_sort_ties_only_the_same_interval`).
#[test]
fn test_intervals_order_roughly_by_length() {
    assert_eq!(
        rows(
            "SELECT DISTINCT interval(narration) AS i WHERE number > 0 \
             AND narration IN ('1 month', '30 days', '1 year', '11 months') ORDER BY i"
        ),
        Ok(vec![
            "30 days".to_string(),
            "1 month".to_string(),
            "11 months".to_string(),
            "1 year".to_string(),
        ])
    );
}

/// `date_bin` with a stride of months and days steps from the origin a
/// `relativedelta` at a time, as bean-query's month branch does
/// (`stride.months or stride.years`).
#[test]
fn test_date_bin_stride_of_months_and_days_steps_as_bean_query() {
    let cases = [
        (
            "interval('1 month') + interval('1 day'), 2024-03-15, 2024-01-01",
            "2024-03-03",
        ),
        // Backwards: 2023-11-30, 2023-10-29, 2023-09-28.
        (
            "interval('1 month') + interval('1 day'), 2023-10-15, 2024-01-01",
            "2023-09-28",
        ),
        (
            "interval('-1 month') + interval('40 days'), 2024-03-14, 2024-01-01",
            "2024-03-04",
        ),
        (
            "interval('1 year') + interval('1 day'), 2026-03-15, 2024-01-01",
            "2026-01-03",
        ),
        (
            "interval('1 year') + interval('-1 month'), 2026-03-15, 2024-01-01",
            "2025-11-01",
        ),
        // `origin + stride <= origin`: NULL there and here.
        (
            "interval('1 month') + interval('-31 days'), 2024-03-15, 2024-01-01",
            "NULL",
        ),
        (
            "interval('1 month') + interval('-40 days'), 2024-03-15, 2024-01-01",
            "NULL",
        ),
    ];
    for (args, expected) in cases {
        assert_eq!(
            first(&format!("SELECT date_bin({args})")).as_deref(),
            Ok(expected),
            "{args}"
        );
    }
}

/// Stricter than Python (compatibility.md Q-36): a source on a step starts
/// that bin, where bean-query's forward loop puts it in the bin before; and
/// a stride whose step stops advancing is an error, where bean-query's loop
/// never ends (`1 month -29 days` takes 2024-01-30 to 2024-01-31, and
/// 2024-01-31 to itself).
#[test]
fn test_date_bin_stride_of_months_and_days_deliberate_differences() {
    // bean-query: 2024-01-01.
    assert_eq!(
        first("SELECT date_bin(interval('1 month') + interval('1 day'), 2024-02-02, 2024-01-01)")
            .as_deref(),
        Ok("2024-02-02")
    );
    // bean-query: 2024-03-04.
    assert_eq!(
        first(
            "SELECT date_bin(interval('-1 month') + interval('40 days'), 2024-03-15, 2024-01-01)"
        )
        .as_deref(),
        Ok("2024-03-15")
    );
    let err = first(
        "SELECT date_bin(interval('1 month') + interval('-29 days'), 2024-03-01, 2024-01-30)",
    )
    .unwrap_err();
    assert!(err.contains("does not move past 2024-01-31"), "{err}");
}

/// The same arithmetic bean-query refuses at compile time is refused here.
#[test]
fn test_interval_operators_bean_query_lacks_are_refused() {
    for (query, expected) in [
        (
            "SELECT interval('1 month') = interval('1 month')",
            "operator \"equal(relativedelta, relativedelta)\" not supported",
        ),
        (
            "SELECT interval('1 month') < interval('1 day')",
            "operator \"less(relativedelta, relativedelta)\" not supported",
        ),
        (
            "SELECT -interval('1 month')",
            "operator \"neg(relativedelta)\" not supported",
        ),
    ] {
        let err = first(query).unwrap_err();
        assert!(err.contains(expected), "{query}: {err}");
    }
}

/// The date `k` strides of `stride` from `origin`, each a `relativedelta`
/// addition, as `date_bin` steps them.
fn stepped(stride: rustledger_query::Interval, origin: &str, k: u32) -> String {
    let mut date: rustledger_core::NaiveDate = origin.parse().expect("a date");
    for _ in 0..k {
        date = stride.add_to_date(date).expect("in range");
    }
    date.to_string()
}

/// A stride of months and days is stepped at most 100,000 times from the
/// origin (compatibility.md Q-36): bean-query has no limit, but an untrusted
/// query (the LSP, WASM) must not be able to spend millions of steps on one
/// row. The bin exactly 100,000 strides out is answered; one stride further
/// is an error naming the limit, forwards and backwards. Pinned on the
/// exact step count so the cap cannot silently go or move.
#[test]
fn test_date_bin_stride_of_months_and_days_is_capped_at_100000_steps() {
    // `1 month -27 days` moves one to four days a step: 100,000 steps from
    // 1000-01-01 stay well inside the calendar.
    let stride_sql = "interval('1 month') + interval('-27 days')";
    let stride = rustledger_query::Interval::new(0, 1, -27).expect("a small interval");
    let origin = "1000-01-01";

    let at_cap = stepped(stride, origin, 100_000);
    assert_eq!(
        first(&format!(
            "SELECT date_bin({stride_sql}, {at_cap}, {origin})"
        ))
        .as_deref(),
        Ok(at_cap.as_str())
    );
    let past_cap = stepped(stride, origin, 100_001);
    let err = first(&format!(
        "SELECT date_bin({stride_sql}, {past_cap}, {origin})"
    ))
    .unwrap_err();
    assert!(
        err.contains("takes more than 100000 steps"),
        "{past_cap}: {err}"
    );

    // Backwards from the far end, the same count.
    let back = stride.checked_neg().expect("negatable");
    let far = "2000-01-01";
    let back_at_cap = stepped(back, far, 100_000);
    assert_eq!(
        first(&format!(
            "SELECT date_bin({stride_sql}, {back_at_cap}, {far})"
        ))
        .as_deref(),
        Ok(back_at_cap.as_str())
    );
    let back_past_cap = stepped(back, far, 100_001);
    let err = first(&format!(
        "SELECT date_bin({stride_sql}, {back_past_cap}, {far})"
    ))
    .unwrap_err();
    assert!(
        err.contains("takes more than 100000 steps"),
        "{back_past_cap}: {err}"
    );
}
