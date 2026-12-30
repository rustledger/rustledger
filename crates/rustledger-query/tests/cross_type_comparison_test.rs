//! A comparison between two types that cannot be compared is refused before
//! any row is read, as bean-query's compiler refuses it (#3507).
//!
//! `=` and `!=` between a date and a string answered FALSE and TRUE on every
//! row, so `WHERE date = '2024-03-01'` silently matched nothing. bean-query
//! 0.2.0 defines the six comparison operators on `int` and `decimal` in any
//! combination, `date` with `date` and `str` with `str`, and refuses any
//! other pair with `operator "equal(date, str)" not supported`.
//!
//! A metadata value has no type until a row is read. bean-query casts it to
//! the other operand's type instead (`str()`, `decimal()`, `date()`), so
//! `entry_meta('check') = '1234'` matches `check: 1234`, and a value that
//! does not convert is NULL rather than an error. `IN` is not checked there
//! at all, so it is not here either.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on the same ledger.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

/// The issue's ledger.
const ISSUE_LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-03-01 * "Lunch"
  check: 1234
  Assets:Cash  -5 USD
  Expenses:Food  5 USD
"#;

/// One metadata key holding a different type on each transaction, and one
/// key of each type bean-query can cast.
const META_LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-03-01 * "Lunch"
  kk: 1234
  dd: 2024-03-01
  ss: "1234"
  aa: 5.50 USD
  bb: TRUE
  ff: 1234.50
  Assets:Cash  -5 USD
    pk: "x"
  Expenses:Food  5 USD

2024-03-02 * "Dinner"
  kk: "abc"
  dd: "2024-03-01"
  ss: 1234
  Assets:Cash  -7 USD
  Expenses:Food  7 USD
"#;

fn ledger(text: &str) -> Vec<Directive> {
    let parsed = rustledger_parser::parse(text);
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
        Value::Number(n) => n.to_string(),
        Value::Date(d) => d.to_string(),
        Value::Null => "NULL".to_string(),
        Value::Boolean(b) => if *b { "TRUE" } else { "FALSE" }.to_string(),
        other => format!("{other:?}"),
    }
}

/// The rows of `query` on `text`, each row its cells joined by `,`, or the
/// error.
fn run_on(text: &str, query: &str) -> Result<Vec<String>, String> {
    let directives = ledger(text);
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

/// `SELECT count(*) WHERE <filter>` on `text`. bean-query answers no row at
/// all for a count with no match; rledger answers 0, so both read as 0 here.
fn count_on(text: &str, filter: &str) -> Result<i64, String> {
    let rows = run_on(text, &format!("SELECT count(*) WHERE {filter}"))?;
    Ok(rows.first().map_or(0, |n| n.parse().expect("a count")))
}

fn refused(text: &str, query: &str, message: &str) {
    assert_eq!(
        run_on(text, query),
        Err(format!("operator \"{message}\" not supported")),
        "{query}"
    );
}

#[test]
fn test_compare_issue_table_matches_bean_query() {
    let cases = [
        ("date = '2024-03-01'", "equal(date, str)"),
        ("date != '2024-03-01'", "notequal(date, str)"),
        ("number = '5'", "equal(decimal, str)"),
        ("year = '2024'", "equal(int, str)"),
        ("date < '2024-03-02'", "less(date, str)"),
    ];
    for (filter, message) in cases {
        refused(
            ISSUE_LEDGER,
            &format!("SELECT count(*) WHERE {filter}"),
            message,
        );
    }
    // The last row: the metadata value is cast to the string's type.
    assert_eq!(
        count_on(ISSUE_LEDGER, "entry_meta('check') = '1234'"),
        Ok(2)
    );
}

#[test]
fn test_compare_every_operator_names_itself() {
    for (op, name) in [
        ("=", "equal"),
        ("!=", "notequal"),
        ("<", "less"),
        ("<=", "lesseq"),
        (">", "greater"),
        (">=", "greatereq"),
    ] {
        refused(
            ISSUE_LEDGER,
            &format!("SELECT count(*) WHERE date {op} 'x'"),
            &format!("{name}(date, str)"),
        );
    }
}

#[test]
fn test_compare_refused_pairs_name_both_types_in_order() {
    let cases = [
        ("'2024' = year", "equal(str, int)"),
        ("1 = 'a'", "equal(int, str)"),
        ("2024-03-01 = '2024-03-01'", "equal(date, str)"),
        ("-number = '5'", "equal(decimal, str)"),
        ("lineno = 'x'", "equal(int, str)"),
        ("cost_date = 'x'", "equal(date, str)"),
        ("entry.date = '2024-03-01'", "equal(date, str)"),
        ("entry.narration = 5", "equal(str, int)"),
        ("(number > 0) = 1", "equal(bool, int)"),
        ("NOT (number > 0) = 'x'", "equal(bool, str)"),
        ("TRUE = 1", "equal(bool, int)"),
        ("price = 5", "equal(amount, int)"),
        ("balance = 5", "equal(inventory, int)"),
        ("position = '5 USD'", "equal(position, str)"),
        ("tags = 't1'", "equal(set, str)"),
        ("accounts = 'x'", "equal(set[str], str)"),
        ("meta = 'x'", "equal(dict, str)"),
        ("entry = 'x'", "equal(transaction, str)"),
        ("date = NULL", "equal(date, NULL)"),
        ("NULL = date", "equal(NULL, date)"),
        ("cost_number = NULL", "equal(decimal, NULL)"),
        ("NULL = 1", "equal(NULL, int)"),
    ];
    for (filter, message) in cases {
        refused(
            META_LEDGER,
            &format!("SELECT count(*) WHERE {filter}"),
            message,
        );
    }
}

#[test]
fn test_compare_refusal_does_not_wait_for_a_row() {
    // Not reached by any row, and refused all the same.
    for query in [
        "SELECT 1 WHERE FALSE AND date = '2024-03-01'",
        "SELECT count(*) WHERE date = '2024-03-01' OR TRUE",
        "SELECT count(*) WHERE NOT (date = '2024-03-01')",
        "SELECT count(*) WHERE meta('kk') = 'x' AND date = '2024'",
        "SELECT date = '2024-03-01'",
    ] {
        refused(META_LEDGER, query, "equal(date, str)");
    }
}

#[test]
fn test_compare_comparable_pairs_still_answer() {
    let cases = [
        ("date = 2024-03-01", 2),
        ("year = 2024.0", 4),
        ("month = 3.0", 4),
        ("2024 = 2024.0", 4),
        ("number = 5", 1),
        ("cost_number = 5", 0),
        ("currency = 'USD'", 4),
        ("account = 'Assets:Cash'", 2),
        ("date = date", 4),
        ("account = account", 4),
        ("payee = narration", 0),
        ("'x' = 'x'", 4),
        ("date = today()", 0),
        // `id` is a `str` hash in bean-query and an `int` here: not judged.
        ("id = 'x'", 0),
        // A double-quoted string naming a column is that column (#2596).
        ("\"date\" = 2024-03-01", 2),
    ];
    for (filter, expected) in cases {
        assert_eq!(count_on(META_LEDGER, filter), Ok(expected), "{filter}");
    }
    refused(
        META_LEDGER,
        "SELECT count(*) WHERE \"date\" = '2024-03-01'",
        "equal(date, str)",
    );
}

#[test]
fn test_compare_in_is_not_refused() {
    // bean-query does not check `IN`'s operand types: a member of another
    // type is simply not a member.
    let cases = [
        ("date IN ('2024-03-01', '2024-03-02')", 0),
        ("date NOT IN ('2024-03-01', '2024-03-02')", 4),
        ("year IN ('2024', '2025')", 0),
        ("year IN (2024, 2025)", 4),
        ("number IN (5, 7)", 2),
        ("number IN ('5', '7')", 0),
        ("date IN (2024-03-01, 2024-03-05)", 2),
        ("entry_meta('kk') IN ('1234', 'abc')", 2),
        ("entry_meta('kk') IN (1234, 1)", 2),
    ];
    for (filter, expected) in cases {
        assert_eq!(count_on(META_LEDGER, filter), Ok(expected), "{filter}");
    }
}

#[test]
fn test_compare_metadata_is_cast_to_the_other_operand() {
    let cases = [
        // `str()`: a number, a date, an amount, a boolean as bean-query
        // writes them.
        ("entry_meta('kk') = '1234'", 2),
        ("'1234' = entry_meta('kk')", 2),
        ("entry_meta('kk') = 'abc'", 2),
        ("entry_meta('ss') = '1234'", 4),
        ("entry_meta('dd') = '2024-03-01'", 4),
        ("entry_meta('aa') = '5.50 USD'", 2),
        ("entry_meta('ff') = '1234.50'", 2),
        ("entry_meta('ff') = '1234.5'", 0),
        ("entry_meta('bb') = 'TRUE'", 2),
        ("entry_meta('bb') = 'True'", 0),
        ("entry_meta('bb') = 'FALSE'", 0),
        ("entry_meta('kk') >= 'a'", 2),
        // `decimal()`: NULL for `abc`, so neither `=` nor `!=` holds there.
        ("entry_meta('kk') = 1234", 2),
        ("1234 = entry_meta('kk')", 2),
        ("entry_meta('kk') != 1234", 0),
        ("entry_meta('kk') < 2000", 2),
        ("entry_meta('ss') = 1234", 4),
        ("entry_meta('ff') = 1234.5", 2),
        ("entry_meta('bb') = 1", 2),
        ("entry_meta('aa') = 5.50", 0),
        ("entry_meta('kk') = year", 0),
        ("entry_meta('kk') = number", 0),
        // `date()`: a date, or a string written as one.
        ("entry_meta('dd') = 2024-03-01", 4),
        ("entry_meta('dd') > 2024-01-01", 4),
        ("entry_meta('dd') > '2024-01-01'", 4),
        ("entry_meta('dd') = date", 2),
        ("date = entry_meta('dd')", 2),
        ("entry_meta('kk') = 2024-03-01", 0),
        // Every spelling of a metadata lookup.
        ("any_meta('kk') = '1234'", 2),
        ("entry.meta['kk'] = '1234'", 2),
        ("getitem(entry.meta, 'kk') = '1234'", 2),
        ("meta('pk') = 'x'", 1),
        ("str(entry_meta('kk')) = '1234'", 2),
        // A key the entry does not have is NULL, whatever it meets.
        ("entry_meta('nokey') = 'x'", 0),
        ("entry_meta('nokey') != 'x'", 0),
        ("open_meta(account, 'kk') = 'x'", 0),
    ];
    for (filter, expected) in cases {
        assert_eq!(count_on(META_LEDGER, filter), Ok(expected), "{filter}");
    }
}

#[test]
fn test_compare_metadata_with_no_cast_is_refused() {
    refused(
        META_LEDGER,
        "SELECT count(*) WHERE entry_meta('kk') = position",
        "equal(object, position)",
    );
    refused(
        META_LEDGER,
        "SELECT count(*) WHERE entry_meta('kk') = NULL",
        "equal(object, NULL)",
    );
}

#[test]
fn test_compare_refused_in_every_clause_and_statement() {
    for (query, message) in [
        (
            "SELECT year, count(*) AS n GROUP BY year HAVING year = '2024'",
            "equal(int, str)",
        ),
        (
            "SELECT year, count(*) AS n GROUP BY year HAVING count(*) = '4'",
            "equal(int, str)",
        ),
        (
            "SELECT d FROM (SELECT date AS d) WHERE d = '2024-03-01'",
            "equal(date, str)",
        ),
        (
            "SELECT date FROM #transactions WHERE date = '2024-03-01'",
            "equal(date, str)",
        ),
        (
            "SELECT date FROM #prices WHERE date = '2024-03-01'",
            "equal(date, str)",
        ),
        ("PRINT FROM date = '2024-03-01'", "equal(date, str)"),
        (
            "JOURNAL 'Assets' FROM date = '2024-03-01'",
            "equal(date, str)",
        ),
        ("BALANCES WHERE date = '2024-03-01'", "equal(date, str)"),
    ] {
        refused(META_LEDGER, query, message);
    }
    assert_eq!(
        run_on(
            META_LEDGER,
            "SELECT d FROM (SELECT date AS d) WHERE d = 2024-03-01"
        ),
        Ok(vec!["2024-03-01".to_string(), "2024-03-01".to_string()])
    );
}

#[test]
fn test_compare_metadata_cast_on_the_grouped_path() {
    // The cast is the same on the per-group evaluation as on rows: as a
    // group, as a grouped target, and under HAVING over `first` of one.
    let rows = |query| run_on(META_LEDGER, query);
    assert_eq!(
        rows("SELECT entry_meta('kk') = '1234' AS m, count(*) AS n GROUP BY m ORDER BY n, m"),
        Ok(vec!["FALSE,2".to_string(), "TRUE,2".to_string()])
    );
    assert_eq!(
        rows(
            "SELECT narration, entry_meta('kk') = '1234' AS m GROUP BY narration, m \
             ORDER BY narration"
        ),
        Ok(vec!["Dinner,FALSE".to_string(), "Lunch,TRUE".to_string()])
    );
    assert_eq!(
        rows(
            "SELECT year, count(*) AS n GROUP BY year \
             HAVING first(entry_meta('kk')) = '1234'"
        ),
        Ok(vec!["2024,4".to_string()])
    );
}

#[test]
fn test_compare_and_aggregate_checks_report_in_bean_query_order() {
    // A query that trips this check and one of #3573's reports the one
    // bean-query compiles first: the FROM filter, each target (its types,
    // then whether it mixes aggregates with columns), WHERE, GROUP BY,
    // HAVING (its types, then whether it is an aggregate), ORDER BY.
    let mixed = "aggregation error: mixed aggregates and non-aggregates are not allowed";
    let having = "aggregation error: the HAVING clause must be an aggregate expression";
    let operator = |m: &str| format!("operator \"{m}\" not supported");
    for (query, message) in [
        (
            "SELECT number + sum(number) WHERE date = 'x'",
            mixed.to_string(),
        ),
        ("SELECT number + sum(number), date = 'x'", mixed.to_string()),
        (
            "SELECT date = 'x', number + sum(number)",
            operator("equal(date, str)"),
        ),
        (
            "SELECT number + sum(number) FROM year = '2024'",
            operator("equal(int, str)"),
        ),
        (
            "SELECT date = 'x' FROM year = '2024'",
            operator("equal(int, str)"),
        ),
        (
            "SELECT account, number + sum(number) GROUP BY account HAVING sum(number) = 'x'",
            mixed.to_string(),
        ),
        (
            "SELECT account, sum(number) GROUP BY account HAVING account = 'x'",
            having.to_string(),
        ),
        (
            "SELECT account, sum(number) GROUP BY account HAVING date = 'x'",
            operator("equal(date, str)"),
        ),
        (
            "SELECT account, sum(number) GROUP BY account HAVING sum(number) = 'x'",
            operator("equal(decimal, str)"),
        ),
        (
            "SELECT account, sum(position) GROUP BY account HAVING sum(position) = 5",
            operator("equal(inventory, int)"),
        ),
        (
            "SELECT account, max(date) GROUP BY account HAVING max(date) = 'x'",
            operator("equal(date, str)"),
        ),
        (
            "SELECT account, sum(number) WHERE year = 'x' GROUP BY account HAVING date = 'y'",
            operator("equal(int, str)"),
        ),
        (
            "SELECT account, count(*) GROUP BY account ORDER BY date = 'x'",
            operator("equal(date, str)"),
        ),
    ] {
        assert_eq!(run_on(META_LEDGER, query), Err(message), "{query}");
    }
}
