//! Arithmetic has a type before any row is read, so a comparison on it is
//! judged as bean-query judges it, and `repr()` is bean-query's (#3583).
//!
//! #3581 gave every function bean-query's result type; an arithmetic
//! expression still had none, so `number * 2 = 'x'` ran (FALSE on every
//! row) where `number = 'x'` was refused. `+ - * / %` and unary `-` now
//! have the types bean-query's operator registry gives them (`OPERATORS`),
//! an operation on types it has no operator for is refused with its
//! message, and a metadata operand is cast to the other's type as there.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on the same ledger, unless marked as a deliberate difference.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Income:Job
2024-01-01 open Assets:Stock

2024-01-02 * "pay" #t1 ^l1
  nn: 12
  ss: "abc"
  dd: 2024-01-05
  Assets:Cash   10 USD
  Income:Job   -10 USD

2024-01-03 * "buy"
  Assets:Stock  2 HOO {5 USD, 2024-01-03}
  Assets:Cash  -10 USD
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
        Value::Integer(n) => format!("int {n}"),
        Value::Number(n) => format!("decimal {n}"),
        Value::Null => "NULL".to_string(),
        other => format!("{other:?}"),
    }
}

/// The rows of `query`, each row its cells joined by `|`, or the error.
fn run(query: &str) -> Result<Vec<String>, String> {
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

fn refused(query: &str, message: &str) {
    assert_eq!(
        run(query),
        Err(format!("operator \"{message}\" not supported")),
        "{query}"
    );
}

/// The first row of `query`.
fn first(query: &str) -> String {
    run(query)
        .unwrap_or_else(|e| panic!("{query}: {e}"))
        .into_iter()
        .next()
        .unwrap_or_else(|| panic!("{query}: no row"))
}

/// The issue's tables: a comparison on arithmetic is refused as one on its
/// operands is, and before the mixed-aggregate error, as bean-query
/// type-checks while it compiles each target.
#[test]
fn test_arithmetic_comparison_issue_table_matches_bean_query() {
    refused("SELECT number = 'x'", "equal(decimal, str)");
    refused("SELECT number * 2 = 'x'", "equal(decimal, str)");
    refused("SELECT number + sum(number) = 'x'", "equal(decimal, str)");
}

/// Each operator's result type, read through the comparison it feeds.
#[test]
fn test_arithmetic_result_types_match_bean_query() {
    refused("SELECT number + 1.5 = 'x'", "equal(decimal, str)");
    refused("SELECT number / 2 = 'x'", "equal(decimal, str)");
    refused("SELECT 1 / 2 = 'x'", "equal(decimal, str)");
    refused("SELECT 2 % 3 = 'x'", "equal(int, str)");
    refused("SELECT -number = 'x'", "equal(decimal, str)");
    refused("SELECT 'a' + 'b' = 1", "equal(str, int)");
    refused("SELECT date - date = 'x'", "equal(int, str)");
    refused("SELECT date + 1 = 'x'", "equal(date, str)");
    refused("SELECT number + 1 > 'x'", "greater(decimal, str)");
    // Through a function too: `year()` of a date sum is an int.
    refused("SELECT year(date + 1) = 'x'", "equal(int, str)");
    // A metadata operand is cast to the other's type: decimal for an int.
    refused("SELECT entry_meta('nn') + 1 = 'x'", "equal(decimal, str)");
}

/// Arithmetic on types bean-query has no operator for is refused, with its
/// message and before any row is read.
#[test]
fn test_unsupported_arithmetic_is_refused_as_bean_query() {
    // A bool is no int to a binary operator (bean-query matches the
    // operand types exactly).
    refused("SELECT TRUE + 1", "add(bool, int)");
    refused("SELECT TRUE * 2", "mul(bool, int)");
    refused("SELECT number + NULL", "add(decimal, NULL)");
    refused("SELECT units(position) * 2", "mul(amount, int)");
    // A metadata value is cast to the other operand's type first.
    refused(
        "SELECT entry_meta('nn') + units(position)",
        "add(object, amount)",
    );
    refused(
        "SELECT entry_meta('nn') * entry_meta('nn')",
        "mul(object, object)",
    );
    refused("SELECT entry_meta('nn') + date", "add(date, date)");
    refused("SELECT entry_meta('nn') + TRUE", "add(bool, bool)");
    refused("SELECT entry_meta('ss') * 'a'", "mul(str, str)");
    // Unary minus.
    refused("SELECT -'x'", "neg(str)");
    refused("SELECT -NULL", "neg(NULL)");
    refused("SELECT -entry_meta('nn')", "neg(object)");
    // In WHERE, even when no row would be read.
    refused(
        "SELECT account WHERE account = 'None' AND number + NULL > 0",
        "add(decimal, NULL)",
    );
}

/// What runs, and its values, as bean-query computes them.
#[test]
fn test_arithmetic_values_match_bean_query() {
    // `+ - *` of two ints are ints; `/` is a decimal.
    assert_eq!(
        first("SELECT 2 * 3, 7 / 2, 7 % 2, 1 + 1, 5 - 7"),
        "int 6|decimal 3.5|int 1|int 2|int -2"
    );
    assert_eq!(first("SELECT -TRUE, -FALSE"), "int -1|int 0");
    assert_eq!(first("SELECT 'a' + 'b'"), "ab");
    // A metadata operand cast as bean-query casts it.
    assert_eq!(
        first(
            "SELECT entry_meta('nn') + 1, entry_meta('ss') + 1, entry_meta('nn') + 'a', \
             entry_meta('dd') - date, entry_meta('nn') - 0.5, entry_meta('nn') % 5, \
             entry_meta('nn') / 5 WHERE date = 2024-01-02"
        ),
        "decimal 13|NULL|12a|int 3|decimal 11.5|decimal 2|decimal 2.4"
    );
    // An extension kept (compatibility.md Q-5): a whole decimal counts days.
    assert_eq!(
        run("SELECT date + 30.0 = date + 30 LIMIT 1"),
        Ok(vec!["Boolean(true)".to_string()])
    );
    // Q-20 kept: `sum()` of booleans is an int, so it adds with one, where
    // bean-query types it `bool` and refuses `add(bool, int)`.
    assert_eq!(first("SELECT sum(number > 0) + 1"), "int 3");
}

/// bean-query's `repr()` for every value type it can give one for.
#[test]
fn test_repr_matches_bean_query() {
    assert_eq!(
        run("SELECT repr(number), repr(account), repr(date), repr(cost_date), repr(payee)"),
        Ok(vec![
            "Decimal('10')|'Assets:Cash'|datetime.date(2024, 1, 2)|NULL|NULL".to_string(),
            "Decimal('-10')|'Income:Job'|datetime.date(2024, 1, 2)|NULL|NULL".to_string(),
            "Decimal('2')|'Assets:Stock'|datetime.date(2024, 1, 3)|datetime.date(2024, 1, 3)|NULL"
                .to_string(),
            "Decimal('-10')|'Assets:Cash'|datetime.date(2024, 1, 3)|NULL|NULL".to_string(),
        ])
    );
    assert_eq!(
        first(
            "SELECT repr(1), repr(TRUE), repr(NULL), repr(1 = 1), repr(-1), repr(2 * 3), \
             repr(7 / 2), repr(1.50), repr(0.000001), repr(0.0000001)"
        ),
        "1|True|NULL|True|-1|6|Decimal('3.5')|Decimal('1.50')|Decimal('0.000001')|Decimal('1E-7')"
    );
    assert_eq!(
        first("SELECT repr('it''s'), repr('a\"b'), repr('a\\b'), repr(\"x\")"),
        // `''` is two quotes in a BQL string, in bean-query as here.
        r#""it''s"|'a"b'|'a\\b'|'x'"#
    );
    assert_eq!(
        run(
            "SELECT repr(units(position)), repr(position), repr(cost(position)) WHERE account = 'Assets:Stock'"
        ),
        Ok(vec!["2 HOO|2 HOO {5 USD, 2024-01-03}|10 USD".to_string()])
    );
    assert_eq!(
        first("SELECT repr(sum(position))"),
        "(-10 USD, 2 HOO {5 USD, 2024-01-03})"
    );
    assert_eq!(
        first("SELECT repr(tags), repr(links)"),
        "frozenset({'t1'})|frozenset({'l1'})"
    );
    assert_eq!(
        first(
            // bean-query writes these `interval('1 day')`, which rledger's
            // `interval` does not read (it takes a count and a unit).
            "SELECT repr(interval(1, 'day')), repr(interval(14, 'month')), \
             repr(interval(-14, 'month')), repr(interval(0, 'day')), repr(interval(2, 'year'))"
        ),
        "relativedelta(days=+1)|relativedelta(years=+1, months=+2)|\
         relativedelta(years=-1, months=-2)|relativedelta()|relativedelta(years=+2)"
    );
    assert_eq!(
        first(
            "SELECT repr(entry_meta('nn')), repr(entry_meta('ss')), repr(entry_meta('dd')) \
             WHERE date = 2024-01-02"
        ),
        // A whole-number metadata value is an integer to rledger's parser,
        // `12`, where beancount 3 parses `Decimal('12')` (Q-32).
        "12|'abc'|datetime.date(2024, 1, 5)"
    );
    // Typed `str`, as there.
    refused("SELECT repr(number) = 1", "equal(str, int)");
}

/// The deliberate differences of compatibility.md Q-32: a set's elements
/// sorted, where Python's hash order changes from run to run; a metadata
/// map and an entry as `str()` gives them (Q-11), where bean-query dumps
/// the Python object with the keys beancount adds for itself
/// (`{'filename': ..., 'lineno': 8}`, `Transaction(meta=..., ...)`).
#[test]
fn test_repr_of_sets_maps_and_entries_deviates_deliberately() {
    assert_eq!(
        first("SELECT repr(accounts) WHERE date = 2024-01-02"),
        "frozenset({'Assets:Cash', 'Income:Job'})"
    );
    for column in ["meta", "entry", "entry.meta"] {
        assert_eq!(
            run(&format!("SELECT repr({column})")),
            run(&format!("SELECT str({column})")),
            "{column}"
        );
    }
}

/// `other_accounts` is bean-query's sorted Python list (though its registry
/// types it `set`), and the value carries that, not the column name
/// (#3583, #3592): `repr()` and `str()` give the list, through parentheses,
/// an alias, a subquery of either table, DISTINCT and a GROUP BY key; ORDER
/// BY compares the lists as Python does; `IN`, `length`, `findfirst` and a
/// truth test read it as before. Every expected value is bean-query 0.2.0's
/// output on this ledger, whose postings are written Job before Bonus, so
/// the sorting shows.
#[test]
fn test_other_accounts_is_the_bean_query_list() {
    const OTHERS: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Income:Job
2024-01-01 open Income:Bonus

2024-01-02 * "pay"
  Assets:Cash   15 USD
  Income:Job   -10 USD
  Income:Bonus  -5 USD
"#;
    let parsed = rustledger_parser::parse(OTHERS);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let directives: Vec<Directive> = parsed.directives.iter().map(|d| (**d).clone()).collect();
    let rows = |query: &str| -> Vec<String> {
        let mut executor = Executor::new(&directives);
        executor
            .execute(&parse(query).expect("query parses"))
            .unwrap_or_else(|e| panic!("{query}: {e}"))
            .rows
            .iter()
            .map(|row| row.iter().map(cell).collect::<Vec<_>>().join("|"))
            .collect()
    };
    let expected = [
        "['Income:Bonus', 'Income:Job']",
        "['Assets:Cash', 'Income:Bonus']",
        "['Assets:Cash', 'Income:Job']",
    ];
    for query in [
        "SELECT repr(other_accounts)",
        "SELECT repr((other_accounts))",
        "SELECT repr(other_accounts) FROM (SELECT other_accounts)",
        "SELECT repr(oa) FROM (SELECT other_accounts AS oa)",
        "SELECT repr(oa) FROM (SELECT other_accounts AS oa FROM #postings)",
        "SELECT repr(oa) FROM (SELECT other_accounts AS oa) WHERE oa",
        "SELECT repr(other_accounts) FROM #postings",
        "SELECT DISTINCT repr(other_accounts)",
        "SELECT str(other_accounts)",
        "SELECT str(oa) FROM (SELECT other_accounts AS oa)",
        "SELECT DISTINCT str(oa) FROM (SELECT other_accounts AS oa)",
    ] {
        assert_eq!(rows(query), expected, "{query}");
    }
    assert_eq!(
        rows("SELECT account, repr(other_accounts), count(*) GROUP BY 1, 2"),
        [
            "Assets:Cash|['Income:Bonus', 'Income:Job']|int 1",
            "Income:Job|['Assets:Cash', 'Income:Bonus']|int 1",
            "Income:Bonus|['Assets:Cash', 'Income:Job']|int 1",
        ]
    );
    // Lists order element by element: `['Assets:Cash', 'Income:Bonus']`
    // (Job's) first, `['Income:Bonus', 'Income:Job']` (Cash's) last.
    for query in [
        "SELECT account ORDER BY other_accounts",
        "SELECT account FROM (SELECT account, other_accounts AS oa) ORDER BY oa",
    ] {
        assert_eq!(
            rows(query),
            ["Income:Job", "Income:Bonus", "Assets:Cash"],
            "{query}"
        );
    }
    assert_eq!(
        rows("SELECT account ORDER BY other_accounts DESC"),
        ["Assets:Cash", "Income:Bonus", "Income:Job"]
    );
    for query in [
        "SELECT account WHERE 'Income:Job' IN other_accounts",
        "SELECT account FROM (SELECT account, other_accounts AS oa) WHERE 'Income:Job' IN oa",
    ] {
        assert_eq!(rows(query), ["Assets:Cash", "Income:Bonus"], "{query}");
    }
    assert_eq!(
        rows("SELECT length(other_accounts), findfirst('Income:.*', other_accounts)"),
        [
            "int 2|Income:Bonus",
            "int 2|Income:Bonus",
            "int 2|Income:Job"
        ]
    );
    // A set column stays the frozenset it is there.
    assert_eq!(rows("SELECT repr(tags) LIMIT 1"), ["frozenset()"]);
}
