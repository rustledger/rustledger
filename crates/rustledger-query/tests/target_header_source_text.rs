//! An unaliased target is named after its expression as the query wrote it
//! (#3558).
//!
//! bean-query's `get_target_name` (`compiler.py`) returns the alias, else a
//! bare column's name, else `target.expression.text.strip()`: the query text
//! between the expression's first and last token. We rebuilt the name from
//! the parsed expression, which agreed only for canonically spaced input
//! (`number*2` headed `number * 2`).
//!
//! Every expected header here is bean-query 0.2.0's (beancount 3.2.3,
//! `-f csv`) on [`LEDGER`], measured, not derived. (The ledger writes
//! every amount out because these tests do not book it; bean-query ran on
//! it with the `Income:B` amounts left for booking to fill in.) What it shows:
//!
//! - spacing, tabs and line breaks inside a target are kept;
//! - a comment inside a target is kept, one before or after it is not;
//! - the case of a function name and its arguments is kept;
//! - parentheses around the whole target are dropped, inner ones kept;
//! - a bare column, parenthesized or not, is the column's name, lower case.
//!
//! ORDER BY and PIVOT BY find a target by its expression, whatever its
//! spelling, as bean-query does, so the new names do not break them.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

const LEDGER: &str = r#"
2024-01-01 open Assets:A
2024-01-01 open Assets:C
2024-01-01 open Income:B

2024-01-02 * "x"
  Assets:A  5 USD
  Income:B  -5 USD

2024-01-03 * "y"
  Assets:C  7 USD
  Income:B  -7 USD

2025-01-03 * "y"
  Assets:A  3 USD
  Income:B  -3 USD
"#;

fn run(bql: &str) -> (Vec<String>, Vec<Vec<Value>>) {
    let directives: Vec<Directive> = rustledger_parser::parse(LEDGER)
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

fn headers(bql: &str) -> Vec<String> {
    run(bql).0
}

fn integers(rows: &[Vec<Value>], column: usize) -> Vec<i64> {
    rows.iter()
        .map(|row| match &row[column] {
            Value::Number(n) => n.to_string().parse().expect("a whole number"),
            Value::Integer(i) => *i,
            other => panic!("not a number: {other:?}"),
        })
        .collect()
}

#[test]
fn test_target_header_keeps_spacing_as_written() {
    assert_eq!(
        headers("SELECT number*2, number  *  3, sum( number ) WHERE account = 'Assets:A'"),
        ["number*2", "number  *  3", "sum( number )"]
    );
}

#[test]
fn test_target_header_keeps_tabs_and_line_breaks() {
    assert_eq!(
        headers("SELECT number\n  *\t2, number WHERE account = 'Assets:A'"),
        ["number\n  *\t2", "number"]
    );
}

#[test]
fn test_target_header_keeps_case_and_folds_only_bare_columns() {
    assert_eq!(
        headers("SELECT SUM(number), Sum( Number ), NUMBER, Account WHERE account = 'Assets:A'"),
        ["SUM(number)", "Sum( Number )", "number", "account"]
    );
}

#[test]
fn test_target_header_keeps_inner_comments_and_drops_outer_ones() {
    assert_eq!(
        headers(
            "SELECT number /* c */ * 2, /* lead */ number*3 /* trail */, /*x*/ number \
             WHERE account = 'Assets:A'"
        ),
        ["number /* c */ * 2", "number*3", "number"]
    );
}

#[test]
fn test_target_header_drops_parentheses_around_the_whole_target() {
    assert_eq!(
        headers(
            "SELECT (number + 1) * 2, ((number)), ((number*2)), -(number), (NUMBER), \
             ( /*c*/ number+1 /*d*/ ), ( number + 1 ) WHERE account = 'Assets:A'"
        ),
        [
            "(number + 1) * 2",
            "number",
            "number*2",
            "-(number)",
            "number",
            "number+1",
            "number + 1",
        ]
    );
}

#[test]
fn test_target_header_of_literals_and_operators_is_their_text() {
    assert_eq!(
        headers(
            "SELECT 'it''s', \"dq\", 1.50, 2024-01-01, -number, NOT TRUE, number IS NULL, \
             number BETWEEN 1 AND 9, account ~ 'A', number IN (1,2) \
             WHERE account = 'Assets:A'"
        ),
        [
            "'it''s'",
            "\"dq\"",
            "1.50",
            "2024-01-01",
            "-number",
            "NOT TRUE",
            "number IS NULL",
            "number BETWEEN 1 AND 9",
            "account ~ 'A'",
            "number IN (1,2)",
        ]
    );
}

#[test]
fn test_target_header_alias_and_duplicates() {
    assert_eq!(
        headers("SELECT number*2 AS x, number*2, number*2 WHERE account = 'Assets:A'"),
        ["x", "number*2", "number*2"]
    );
}

#[test]
fn test_target_header_passes_through_a_subquery_wildcard() {
    assert_eq!(
        headers("SELECT * FROM (SELECT number*2, account FROM postings)"),
        ["number*2", "account"]
    );
}

#[test]
fn test_target_header_on_a_table_and_a_postfix_access() {
    assert_eq!(
        headers("SELECT number*2 FROM #postings WHERE account='Assets:A'"),
        ["number*2"]
    );
    assert_eq!(
        headers("SELECT entry.narration, entry . narration WHERE account='Assets:A'"),
        ["entry.narration", "entry . narration"]
    );
}

/// bean-query sorts by the target whatever the ORDER BY's spelling. The
/// ORDER BY used to find its column by rendering itself, which matched a
/// header only while headers were rendered too.
#[test]
fn test_order_by_finds_a_target_spelled_otherwise() {
    for bql in [
        "SELECT number*2 ORDER BY number * 2 DESC",
        "SELECT number * 2 ORDER BY number*2 DESC",
        "SELECT (number*2) ORDER BY number*2 DESC",
        "SELECT number*2 FROM postings ORDER BY number *2 DESC",
    ] {
        let (columns, rows) = run(bql);
        assert_eq!(columns.len(), 1, "{bql}: {columns:?}");
        assert_eq!(
            integers(&rows, 0),
            [14, 10, 6, -6, -10, -14],
            "{bql} did not sort by its target"
        );
    }
}

#[test]
fn test_order_by_an_aggregate_spelled_otherwise() {
    let (columns, rows) =
        run("SELECT account, sum( number ) GROUP BY account ORDER BY sum(number) DESC, account");
    assert_eq!(columns, ["account", "sum( number )"]);
    assert_eq!(integers(&rows, 1), [8, 7, -15]);
}

#[test]
fn test_pivot_by_names_a_target_by_its_text() {
    let (columns, rows) = run("SELECT account, Year( date ), sum(number) GROUP BY 1,2 \
         PIVOT BY account, \"Year( date )\"");
    assert_eq!(columns, ["account/Year( date )", "2024", "2025"]);
    assert_eq!(rows.len(), 3);
}

/// The GROUP BY spells the year differently from the target; PIVOT BY's
/// check that the spread column is grouped must still find it.
#[test]
fn test_pivot_by_group_by_spelled_otherwise() {
    for bql in [
        "SELECT account, year( date ), sum(number) GROUP BY account, year(date) PIVOT BY 1, 2",
        "SELECT account, year( date ), sum(number) GROUP BY account, year(date) \
         PIVOT BY account, year(date)",
    ] {
        let (columns, rows) = run(bql);
        assert_eq!(columns, ["account/year( date )", "2024", "2025"], "{bql}");
        assert_eq!(rows.len(), 3, "{bql}");
    }
}

/// The text is provenance, not part of the tree: two spellings of one
/// target are the same target.
#[test]
fn test_target_text_is_not_part_of_equality() {
    let a = parse("SELECT number*2").expect("parses");
    let b = parse("SELECT number  *  2").expect("parses");
    assert_eq!(a, b);
}
