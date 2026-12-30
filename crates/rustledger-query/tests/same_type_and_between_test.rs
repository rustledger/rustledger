//! A comparison of two values of a type bean-query does not compare, and a
//! `BETWEEN` across types, are refused before any row is read, as bean-query
//! 0.2.0's compiler refuses them (follow-up to #3507).
//!
//! bean-query compares numbers (`int` and `decimal` in any mix), two dates
//! and two strings, nothing else: `(number > 0) = TRUE` is `operator
//! "equal(bool, bool)" not supported` there. Here equality on two amounts,
//! positions, inventories, sets or maps answered FALSE even for a value and
//! itself, and on two booleans it answered by value. `BETWEEN` takes three
//! numbers, three dates or three strings: `date BETWEEN '2024-01-01' AND
//! '2024-12-31'` is `operator "date BETWEEN str AND str" not supported`; it
//! failed per row here with `cannot compare values`.
//!
//! One deliberate difference (compatibility.md Q-31): bean-query refuses a
//! metadata value in `BETWEEN` (`object BETWEEN int AND int`), where its
//! comparisons cast one. rledger casts it there too, so `x BETWEEN a AND b`
//! answers what `x >= a AND x <= b` answers.
//!
//! Every other expectation here was taken from bean-query 0.2.0 (beancount
//! 3.2.3) on the same ledger.

use rustledger_core::Directive;
use rustledger_query::{Executor, parse};

/// One metadata key holding a number on one transaction and a string on the
/// other, and one key of a few other types.
const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-03-01 * "Lunch" #t1
  kk: 1234
  dd: 2024-03-01
  bb: TRUE
  aa: 5.50 USD
  Assets:Cash  -5 USD
    pk: "x"
  Expenses:Food  5 USD

2024-03-02 * "Dinner"
  kk: "abc"
  Assets:Cash  -7 USD
  Expenses:Food  7 USD
"#;

fn run(query: &str) -> Result<i64, String> {
    let parsed = rustledger_parser::parse(LEDGER);
    assert!(
        parsed.errors.is_empty(),
        "fixture parses: {:?}",
        parsed.errors
    );
    let directives: Vec<Directive> = parsed.directives.iter().map(|d| (**d).clone()).collect();
    let mut executor = Executor::new(&directives);
    let result = executor
        .execute(&parse(query).expect("query parses"))
        .map_err(|e| e.to_string())?;
    Ok(result.rows.first().map_or(0, |row| match &row[0] {
        rustledger_query::Value::Integer(n) => *n,
        other => panic!("{query}: not a count: {other:?}"),
    }))
}

fn count(filter: &str) -> Result<i64, String> {
    run(&format!("SELECT count(*) WHERE {filter}"))
}

fn refused(query: &str, message: &str) {
    assert_eq!(
        run(query),
        Err(format!("operator \"{message}\" not supported")),
        "{query}"
    );
}

#[test]
fn test_compare_same_type_without_an_operator_is_refused() {
    for (filter, message) in [
        ("TRUE = TRUE", "equal(bool, bool)"),
        ("(number > 0) != FALSE", "notequal(bool, bool)"),
        ("(number > 0) = (number > 5)", "equal(bool, bool)"),
        ("TRUE < FALSE", "less(bool, bool)"),
        ("NULL = NULL", "equal(NULL, NULL)"),
        ("NULL != NULL", "notequal(NULL, NULL)"),
        ("weight = price", "equal(amount, amount)"),
        ("position = position", "equal(position, position)"),
        ("position < position", "less(position, position)"),
        ("balance = balance", "equal(inventory, inventory)"),
        ("tags = links", "equal(set, set)"),
        ("tags = other_accounts", "equal(set, set)"),
        ("accounts = accounts", "equal(set[str], set[str])"),
        ("meta = meta", "equal(dict, dict)"),
        ("entry = entry", "equal(transaction, transaction)"),
    ] {
        refused(&format!("SELECT count(*) WHERE {filter}"), message);
    }
    refused(
        "SELECT account, count(*) GROUP BY account HAVING max(number > 0) = TRUE",
        "equal(bool, bool)",
    );
}

#[test]
fn test_compare_metadata_with_metadata_or_bool_is_refused() {
    for (filter, message) in [
        ("entry_meta('kk') = meta('pk')", "equal(object, object)"),
        (
            "entry_meta('kk') != entry_meta('kk')",
            "notequal(object, object)",
        ),
        (
            "entry_meta('kk') < entry_meta('kk')",
            "less(object, object)",
        ),
        // Cast to `bool`, then refused as two booleans.
        ("entry_meta('bb') = TRUE", "equal(bool, bool)"),
        ("TRUE = entry_meta('bb')", "equal(bool, bool)"),
        ("NULL = entry_meta('kk')", "equal(NULL, object)"),
        ("entry_meta('kk') = position", "equal(object, position)"),
    ] {
        refused(&format!("SELECT count(*) WHERE {filter}"), message);
    }
    // Converting one side first is the way to compare two of them.
    assert_eq!(count("str(entry_meta('kk')) = entry_meta('kk')"), Ok(4));
}

#[test]
fn test_compare_what_bean_query_compares_still_answers() {
    for (filter, expected) in [
        ("number = 5", 1),
        ("year = 2024.0", 4),
        ("date = 2024-03-01", 2),
        ("account = 'Assets:Cash'", 2),
        ("NOT (number > 0)", 2),
        ("number > 0 AND TRUE", 2),
        ("entry_meta('kk') = '1234'", 2),
        ("entry_meta('kk') = 1234", 2),
        // `IN` is not checked, there or here.
        ("TRUE IN (TRUE, FALSE)", 4),
        ("NULL IN (1, 2)", 0),
        ("'a' IN narration", 0),
    ] {
        assert_eq!(count(filter), Ok(expected), "{filter}");
    }
}

#[test]
fn test_between_across_types_is_refused() {
    for (filter, message) in [
        (
            "date BETWEEN '2024-01-01' AND '2024-12-31'",
            "date BETWEEN str AND str",
        ),
        (
            "date BETWEEN 2024-01-01 AND '2024-12-31'",
            "date BETWEEN date AND str",
        ),
        ("narration BETWEEN 'A' AND 5", "str BETWEEN str AND int"),
        ("year BETWEEN '2024' AND '2025'", "int BETWEEN str AND str"),
        ("number BETWEEN NULL AND 5", "decimal BETWEEN NULL AND int"),
        ("TRUE BETWEEN FALSE AND TRUE", "bool BETWEEN bool AND bool"),
        (
            "position BETWEEN position AND position",
            "position BETWEEN position AND position",
        ),
        ("position BETWEEN 1 AND 2", "position BETWEEN int AND int"),
        (
            "entry_meta('kk') BETWEEN entry_meta('kk') AND entry_meta('kk')",
            "object BETWEEN object AND object",
        ),
    ] {
        refused(&format!("SELECT count(*) WHERE {filter}"), message);
    }
    refused(
        "SELECT DISTINCT 1 BETWEEN NULL AND 2",
        "int BETWEEN NULL AND int",
    );
}

#[test]
fn test_between_of_one_type_still_answers() {
    for (filter, expected) in [
        ("number BETWEEN 1 AND 10", 2),
        ("number BETWEEN 1 AND 10.5", 2),
        ("year BETWEEN 2024.0 AND 2025", 4),
        ("date BETWEEN 2024-01-01 AND 2024-12-31", 4),
        ("narration BETWEEN 'A' AND 'M'", 4),
        ("cost_number BETWEEN 1 AND 2", 0),
    ] {
        assert_eq!(count(filter), Ok(expected), "{filter}");
    }
}

#[test]
fn test_between_casts_metadata_unlike_bean_query() {
    // bean-query refuses each of these (`object BETWEEN int AND int`, ...).
    // Here each answers what the two comparisons it stands for answer.
    for (filter, expected) in [
        ("entry_meta('kk') BETWEEN 1 AND 2000", 2),
        ("entry_meta('kk') >= 1 AND entry_meta('kk') <= 2000", 2),
        ("entry_meta('kk') BETWEEN 'a' AND 'z'", 2),
        ("entry_meta('dd') BETWEEN 2024-01-01 AND 2024-12-31", 2),
        ("number BETWEEN entry_meta('kk') AND 2000", 0),
        ("date BETWEEN 2024-01-01 AND entry_meta('dd')", 2),
    ] {
        assert_eq!(count(filter), Ok(expected), "{filter}");
    }
    // A metadata value still meets only a type it can be cast to.
    refused(
        "SELECT count(*) WHERE entry_meta('kk') BETWEEN position AND position",
        "object BETWEEN position AND position",
    );
}
