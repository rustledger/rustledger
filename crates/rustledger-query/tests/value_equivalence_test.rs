//! DISTINCT, GROUP BY, PIVOT and PARTITION BY count values the same way,
//! by Python's `==` (#3512).
//!
//! Two divergences from bean-query 0.2.0 / beancount 3.2.3, each pinned
//! through every one of those paths:
//!
//! * `1.0` and `1.00` are one number. DISTINCT used to hash the scale and
//!   keep both, while GROUP BY already merged them.
//! * Two lots that differ only by cost date are two positions (beancount's
//!   `Position` compares the whole `Cost`). DISTINCT, GROUP BY and PIVOT
//!   used to merge them.
//!
//! And two deliberate differences from bean-query, each pinned by its own
//! test below: DISTINCT merges amounts that differ only by scale, and
//! `TRUE` is never the same value as `1`.
//!
//! Expected rows are bean-query's on the same ledger and query.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Assets:Stock
2024-01-02 * "a"
  Assets:Cash  1.0 USD
  Assets:Cash  -1.0 USD
2024-01-03 * "b"
  Assets:Cash  1.00 USD
  Assets:Cash  -1.00 USD
2024-01-04 * "buy1"
  Assets:Stock  1 HOOL {10 USD, 2024-01-04}
  Assets:Cash  -10 USD
2024-01-05 * "buy2"
  Assets:Stock  1 HOOL {10 USD, 2024-01-05}
  Assets:Cash  -10 USD
"#;

fn run(bql: &str) -> (Vec<String>, Vec<Vec<Value>>) {
    run_on(LEDGER, bql)
}

fn run_on(ledger: &str, bql: &str) -> (Vec<String>, Vec<Vec<Value>>) {
    let directives: Vec<Directive> = rustledger_parser::parse(ledger)
        .directives
        .iter()
        .map(|d| (**d).clone())
        .collect();
    let query = parse(bql).unwrap_or_else(|e| panic!("{bql}: {e:?}"));
    let result = Executor::new(&directives)
        .execute(&query)
        .unwrap_or_else(|e| panic!("{bql}: {e}"));
    (result.columns, result.rows)
}

/// A number cell as written, scale included, so the representative a merge
/// kept is checked, not just the value.
fn number(v: &Value) -> String {
    match v {
        Value::Number(d) => d.to_string(),
        other => panic!("expected a number, got {other:?}"),
    }
}

fn integer(v: &Value) -> i64 {
    match v {
        Value::Integer(i) => *i,
        other => panic!("expected an integer, got {other:?}"),
    }
}

/// A position cell's cost date.
fn cost_date(v: &Value) -> String {
    match v {
        Value::Position(p) => p
            .cost
            .as_ref()
            .and_then(|c| c.date)
            .map(|d| d.to_string())
            .expect("a dated lot"),
        other => panic!("expected a position, got {other:?}"),
    }
}

const POSITIVE_USD: &str = "number > 0 AND currency = 'USD'";

#[test]
fn test_distinct_number_merges_scales_keeping_the_first_in_order() {
    // bean-query: `1.0`; ordered by date descending, `1.00`.
    let (_, rows) = run(&format!("SELECT DISTINCT number WHERE {POSITIVE_USD}"));
    assert_eq!(
        rows.iter().map(|r| number(&r[0])).collect::<Vec<_>>(),
        ["1.0"]
    );
    let (_, rows) = run(&format!(
        "SELECT DISTINCT number WHERE {POSITIVE_USD} ORDER BY date DESC"
    ));
    assert_eq!(
        rows.iter().map(|r| number(&r[0])).collect::<Vec<_>>(),
        ["1.00"]
    );
    let (_, rows) = run(&format!(
        "SELECT DISTINCT number FROM #postings WHERE {POSITIVE_USD}"
    ));
    assert_eq!(
        rows.iter().map(|r| number(&r[0])).collect::<Vec<_>>(),
        ["1.0"]
    );
}

#[test]
fn test_group_by_number_merges_scales_keeping_the_first_seen() {
    // bean-query: `1.0,2`, on every source.
    for bql in [
        format!("SELECT number, count(*) WHERE {POSITIVE_USD} GROUP BY number"),
        format!("SELECT number, count(*) FROM #postings WHERE {POSITIVE_USD} GROUP BY number"),
        format!(
            "SELECT number, count(*) FROM (SELECT number, currency) WHERE {POSITIVE_USD} GROUP BY number"
        ),
    ] {
        let (_, rows) = run(&bql);
        let got: Vec<(String, i64)> = rows
            .iter()
            .map(|r| (number(&r[0]), integer(&r[1])))
            .collect();
        assert_eq!(got, [("1.0".to_string(), 2)], "{bql}");
    }
}

#[test]
fn test_pivot_by_number_merges_scales() {
    // bean-query: one row `1.0,1,1` under `number/date,2024-01-02,2024-01-03`.
    let (columns, rows) = run(&format!(
        "SELECT number, date, count(*) WHERE {POSITIVE_USD} GROUP BY number, date PIVOT BY number, date"
    ));
    assert_eq!(columns, ["number/date", "2024-01-02", "2024-01-03"]);
    assert_eq!(rows.len(), 1, "{rows:?}");
    assert_eq!(number(&rows[0][0]), "1.0");
    assert_eq!(integer(&rows[0][1]), 1);
    assert_eq!(integer(&rows[0][2]), 1);
}

#[test]
fn test_distinct_position_keeps_lots_differing_by_cost_date() {
    // bean-query: two rows, `1 HOOL {10 USD}` twice.
    for bql in [
        "SELECT DISTINCT position WHERE account = 'Assets:Stock'",
        "SELECT DISTINCT position FROM #postings WHERE account = 'Assets:Stock'",
    ] {
        let (_, rows) = run(bql);
        let dates: Vec<String> = rows.iter().map(|r| cost_date(&r[0])).collect();
        assert_eq!(dates, ["2024-01-04", "2024-01-05"], "{bql}");
    }
}

#[test]
fn test_group_by_position_keeps_lots_differing_by_cost_date() {
    // bean-query: two groups of one.
    for bql in [
        "SELECT position, count(*) WHERE account = 'Assets:Stock' GROUP BY position",
        "SELECT position, count(*) FROM #postings WHERE account = 'Assets:Stock' GROUP BY position",
    ] {
        let (_, rows) = run(bql);
        let got: Vec<(String, i64)> = rows
            .iter()
            .map(|r| (cost_date(&r[0]), integer(&r[1])))
            .collect();
        assert_eq!(
            got,
            [("2024-01-04".to_string(), 1), ("2024-01-05".to_string(), 1)],
            "{bql}"
        );
    }
}

#[test]
fn test_pivot_by_position_keeps_lots_differing_by_cost_date() {
    // bean-query: `Assets:Stock,1,1`, one column per lot.
    let (columns, rows) = run(
        "SELECT account, position, count(*) WHERE account = 'Assets:Stock' \
         GROUP BY account, position PIVOT BY account, position",
    );
    assert_eq!(columns.len(), 3, "{columns:?}");
    assert_eq!(rows.len(), 1, "{rows:?}");
    assert_eq!(integer(&rows[0][1]), 1);
    assert_eq!(integer(&rows[0][2]), 1);
}

/// PARTITION BY (a rustledger extension) partitions by the same
/// equivalence.
#[test]
fn test_partition_by_uses_the_same_equivalence() {
    let ranks = |bql: &str| -> Vec<i64> {
        let (_, rows) = run(bql);
        rows.iter().map(|r| integer(&r[1])).collect()
    };
    // `1.0` and `1.00`: one partition.
    assert_eq!(
        ranks(&format!(
            "SELECT date, row_number() OVER (PARTITION BY number ORDER BY date) WHERE {POSITIVE_USD}"
        )),
        [1, 2]
    );
    // Two lots: two partitions.
    assert_eq!(
        ranks(
            "SELECT date, row_number() OVER (PARTITION BY position ORDER BY date) \
             WHERE account = 'Assets:Stock'"
        ),
        [1, 1]
    );
}

/// A deliberate difference from bean-query 0.2.0: its DISTINCT hashes an
/// amount column with `pickle.dumps`, which keeps the scale, so it answers
/// `1 USD` twice here while its `GROUP BY units(position)` answers one group
/// of two. rledger merges them in both, by `==` (see `Value::same_value`).
#[test]
fn test_distinct_amount_merges_scales_unlike_bean_query() {
    let (_, rows) = run(&format!(
        "SELECT DISTINCT units(position) WHERE {POSITIVE_USD}"
    ));
    assert_eq!(rows.len(), 1, "{rows:?}");
    let (_, rows) = run(&format!(
        "SELECT units(position), count(*) WHERE {POSITIVE_USD} GROUP BY 1"
    ));
    assert_eq!(rows.len(), 1, "{rows:?}");
    assert_eq!(integer(&rows[0][1]), 2);
}

/// A deliberate difference from bean-query 0.2.0: Python's `True == 1`, so
/// its `GROUP BY meta('kk')` puts a `kk: TRUE` and a `kk: 1` in one group
/// of two (`True,2`), while its DISTINCT keeps both (`True`, `1`). Here a
/// boolean is never the same value as a number, in either (see
/// `Value::same_value`; compatibility.md Q-28).
#[test]
fn test_true_and_one_stay_apart_unlike_bean_query_group_by() {
    const FLAGS: &str = r#"
2024-01-01 open Assets:Cash
2024-01-02 * "a"
  kk: TRUE
  Assets:Cash  1 USD
  Assets:Cash  -1 USD
2024-01-03 * "b"
  kk: 1
  Assets:Cash  1 USD
  Assets:Cash  -1 USD
"#;
    let (_, rows) = run_on(FLAGS, "SELECT DISTINCT meta('kk') FROM #transactions");
    assert_eq!(rows.len(), 2, "{rows:?}");
    let (_, rows) = run_on(
        FLAGS,
        "SELECT meta('kk'), count(*) FROM #transactions GROUP BY 1",
    );
    assert_eq!(rows.len(), 2, "{rows:?}");
    assert!(rows.iter().all(|r| integer(&r[1]) == 1), "{rows:?}");
}
