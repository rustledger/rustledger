//! Small differences from bean-query found in the 0.26.0 review (#3626):
//! `entry.meta`'s printed cell, the sign of a negated zero, an ORDER BY or
//! GROUP BY index too large for an integer, date arithmetic before year 1,
//! and `round()` with a boolean for its places.
//!
//! Expected values are bean-query's (beanquery 0.2.0 on beancount 3.2.3) on
//! the same ledger, except where a test says it pins a deliberate
//! difference.

use std::path::Path;

use rust_decimal_macros::dec;
use rustledger_core::naive_date;
use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-01-02 * "Store" "Lunch"
  tk: TRUE
  Assets:Cash  0.00 USD
  Expenses:Food
"#;

fn run(query: &str) -> Result<Vec<Vec<Value>>, String> {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", LEDGER);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new("main.beancount"))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor
        .execute(&parse(query).map_err(|e| e.to_string())?)
        .map(|result| result.rows)
        .map_err(|e| e.to_string())
}

fn rows(query: &str) -> Vec<Vec<Value>> {
    run(query).unwrap_or_else(|e| panic!("{query}: {e}"))
}

/// The first row's cells, for a query over the one posting to Assets:Cash.
fn cash(targets: &str) -> Vec<Value> {
    rows(&format!("SELECT {targets} WHERE account = 'Assets:Cash'"))
        .into_iter()
        .next()
        .expect("one row")
}

fn number(value: &Value) -> rust_decimal::Decimal {
    match value {
        Value::Number(n) => *n,
        other => panic!("not a number: {other:?}"),
    }
}

/// bean-query types `entry.meta` `Metadata`, whose cell leaves out
/// `filename`, `lineno` and `__*` keys (`{'tk': True}`), while a subscript,
/// `IN` and `str()` still read them, as on `#transactions.meta` (#3517).
#[test]
fn test_entry_meta_cell_hides_location_keys() {
    let row = cash(
        "entry.meta, entry.meta['lineno'], 'filename' IN entry.meta, \
         entry.meta['filename']",
    );
    let Value::TableMeta(_) = &row[0] else {
        panic!("entry.meta is not a per-type meta cell: {:?}", row[0]);
    };
    let printed: Vec<&String> = row[0]
        .rendered_object()
        .expect("an object")
        .map(|(key, _)| key)
        .collect();
    assert_eq!(printed, ["tk"]);
    assert_eq!(row[1], Value::Integer(4));
    assert_eq!(row[2], Value::Boolean(true));
    assert!(
        matches!(&row[3], Value::String(f) if f.ends_with("main.beancount")),
        "{:?}",
        row[3]
    );
    // The same cell as `#transactions.meta`.
    let table = rows("SELECT meta FROM #transactions");
    assert_eq!(
        table[0][0].rendered_object().map(Iterator::count),
        Some(1),
        "{table:?}"
    );
}

/// Negating a zero is a positive zero in Python (`-Decimal('0.00')` is
/// `0.00`): bean-query's `-number` and `neg(number)` of a `0.00` posting
/// are `0.00`. A zero product stays unsigned here, where Python gives
/// `number * -1` the sign of its factors (`-0.00`): compatibility.md Q-46.
#[test]
fn test_negated_zero_is_unsigned_as_in_python() {
    let row = cash(
        "-number, neg(number), -(-number), number * -1, -0.00, neg(units(position)), \
         neg(position)",
    );
    for (i, cell) in row[..5].iter().enumerate() {
        let n = number(cell);
        assert_eq!(n, dec!(0.00), "cell {i}");
        assert_eq!(n.to_string(), "0.00", "cell {i}");
        assert!(!n.is_sign_negative(), "cell {i}: {n:?}");
    }
    let Value::Amount(amount) = &row[5] else {
        panic!("{:?}", row[5]);
    };
    assert_eq!(amount.number.to_string(), "0.00");
    let Value::Position(position) = &row[6] else {
        panic!("{:?}", row[6]);
    };
    assert_eq!(position.units.number.to_string(), "0.00");
    // A nonzero number still flips.
    assert_eq!(number(&cash("-(number + 1)")[0]).to_string(), "-1.00");
}

/// An integer literal in ORDER BY / GROUP BY is a column index in
/// bean-query whatever its size: `invalid ORDER-BY column index
/// 99999999999999999999`. One past `i64` parsed as a decimal here, so the
/// ORDER BY ran unsorted and the GROUP BY was a coverage error.
#[test]
fn test_order_and_group_by_index_beyond_i64_is_an_index_error() {
    assert_eq!(
        run("SELECT number ORDER BY 99999999999999999999").unwrap_err(),
        "invalid ORDER-BY column index 99999999999999999999"
    );
    assert_eq!(
        run("SELECT count(*) GROUP BY 99999999999999999999").unwrap_err(),
        "invalid GROUP-BY column index 99999999999999999999"
    );
    assert_eq!(
        run("SELECT account, count(*) GROUP BY 1 ORDER BY 99999999999999999999").unwrap_err(),
        "invalid ORDER-BY column index 99999999999999999999"
    );
    // An index in range is unchanged.
    assert!(run("SELECT account ORDER BY 1").is_ok());
}

/// Python's dates start at year 1. `0001-01-01 - 1`, `date - 800000`, and
/// a bin before it are bean-query's `date value out of range`, and an
/// interval that reaches year 0 its `year must be in 1..9999`; here they
/// went on to `0000-12-31` and negative years. Past 9999 was already an
/// error, with the same message each site gives now for year 0.
#[test]
fn test_date_arithmetic_before_year_one_is_an_error() {
    for (query, error) in [
        ("SELECT 0001-01-01 - 1", "date overflow"),
        ("SELECT 0001-01-01 + -1", "date overflow"),
        ("SELECT date - 800000", "date overflow"),
        ("SELECT 0001-01-01 - interval('1 day')", "date overflow"),
        ("SELECT 0001-01-01 - interval('1 month')", "date overflow"),
        (
            "SELECT date_add(0001-01-01, -1)",
            "DATE_ADD: resulting date out of range (adding -1 days)",
        ),
        (
            "SELECT date_add(0001-01-01, interval('-1 year'))",
            "DATE_ADD: interval overflow",
        ),
        (
            "SELECT date_bin('3 days', 0001-01-01, 9999-12-31)",
            "DATE_BIN: resulting date out of range",
        ),
        (
            "SELECT date_bin('5 months', 0001-01-01, 0001-03-01)",
            "DATE_BIN: resulting date out of range",
        ),
        // The upper bound, as before.
        ("SELECT 9999-12-31 + 1", "date overflow"),
        (
            "SELECT date_add(9999-12-31, 1)",
            "DATE_ADD: resulting date out of range (adding 1 days)",
        ),
    ] {
        let err = run(query).expect_err(query);
        assert!(err.contains(error), "{query}: {err}");
    }
    // Year 1 itself is a date.
    assert_eq!(
        rows("SELECT 0001-01-02 - 1, date_bin('1 day', 0001-01-01, 0001-01-02)")[0],
        [
            Value::Date(naive_date(1, 1, 1).unwrap()),
            Value::Date(naive_date(1, 1, 1).unwrap())
        ]
    );
}

/// A bool is an int to Python's `round`: bean-query's `round(number, TRUE)`
/// is to one place (`0.0`), `round(number, FALSE)` to none (`0`), and
/// `round(TRUE)` is `1`.
#[test]
fn test_round_takes_a_boolean_for_its_places() {
    let row = cash("round(number, TRUE), round(number, FALSE)");
    assert_eq!(number(&row[0]).to_string(), "0.0");
    assert_eq!(number(&row[1]).to_string(), "0");
    // And as the number: `round(TRUE)` and `round(TRUE, 1)` are the int 1.
    assert_eq!(
        rows("SELECT round(TRUE), round(TRUE, 1), round(FALSE, TRUE)")[0],
        [Value::Integer(1), Value::Integer(1), Value::Integer(0)]
    );
}
