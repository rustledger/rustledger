//! A grouped query must cover every non-aggregate target with GROUP BY, as
//! bean-query's compiler requires (#3570).
//!
//! rledger evaluated an uncovered column on each group's first row, so
//! `SELECT account, sum(position) GROUP BY year` labelled the year's total
//! with one of its accounts. bean-query refuses the query: after resolving
//! each GROUP BY item to a target (an index, a target name exactly, or the
//! same expression, else a new invisible target) and appending each ORDER BY
//! expression that is no target as an invisible one, the non-aggregate
//! targets must be exactly the groups.
//!
//! Every expectation here was taken from bean-query 0.2.0 (beancount 3.2.3)
//! on the same ledger.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

/// The issue's ledger, with the income legs written out, in date order as
/// bean-query reads it.
const LEDGER: &str = r#"
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Income:X

2024-01-02 * "x"
  Assets:A  5 USD
  Income:X -5 USD

2024-03-02 * "z"
  Assets:B  3 USD
  Income:X -3 USD

2025-01-02 * "y"
  Assets:B  7 USD
  Income:X -7 USD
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
        other => format!("{other:?}"),
    }
}

/// The header and rows of `query` on `text`, each row its cells joined by
/// `,`, or the error.
fn run_on(text: &str, query: &str) -> Result<Vec<String>, String> {
    let directives = ledger(text);
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(query).expect("query parses"))
        .map(|result| {
            std::iter::once(result.columns.join(","))
                .chain(
                    result
                        .rows
                        .iter()
                        .map(|row| row.iter().map(cell).collect::<Vec<_>>().join(",")),
                )
                .collect()
        })
        .map_err(|e| e.to_string())
}

fn run(query: &str) -> Result<Vec<String>, String> {
    run_on(LEDGER, query)
}

/// bean-query's error naming `missing`, each already in its quotes.
fn missing(names: &str) -> Result<Vec<String>, String> {
    Err(format!(
        "all non-aggregates must be covered by GROUP-BY clause in aggregate query: \
         the following targets are missing: {names}"
    ))
}

fn lines(rows: &[&str]) -> Result<Vec<String>, String> {
    Ok(rows.iter().map(ToString::to_string).collect())
}

#[test]
fn test_group_by_uncovered_column_returns_error() {
    // The issue: each year's total has no one account.
    assert_eq!(
        run("SELECT account, sum(position) WHERE account ~ 'Assets' GROUP BY year"),
        missing(r#""account""#)
    );
    assert_eq!(
        run("SELECT account, date, sum(position) GROUP BY account"),
        missing(r#""date""#)
    );
    // Every one missing, in SELECT order; an alias names its target.
    assert_eq!(
        run("SELECT account, year, date, sum(position) GROUP BY account"),
        missing(r#""year","date""#)
    );
    assert_eq!(
        run("SELECT account, year AS y, sum(position) GROUP BY account"),
        missing(r#""y""#)
    );
    // A function of a group is no group, nor is a constant.
    assert_eq!(
        run("SELECT account, length(account), sum(position) GROUP BY account"),
        missing(r#""length(account)""#)
    );
    assert_eq!(
        run("SELECT 'x', sum(position) GROUP BY account"),
        missing(r#""'x'""#)
    );
    // Without an aggregate too, and under DISTINCT.
    assert_eq!(
        run("SELECT account, date GROUP BY account"),
        missing(r#""date""#)
    );
    assert_eq!(
        run("SELECT DISTINCT account, date GROUP BY account"),
        missing(r#""date""#)
    );
}

#[test]
fn test_group_by_name_is_the_last_target_of_that_name() {
    // bean-query looks a name up in a dict of target names, which keeps the
    // last target of a name; a target holding the same expression under
    // another name is not covered by it.
    assert_eq!(
        run("SELECT account, account, sum(position) GROUP BY account"),
        missing(r#""account""#)
    );
    assert_eq!(
        run("SELECT account, account AS b, sum(position) GROUP BY account"),
        missing(r#""b""#)
    );
    assert_eq!(
        run("SELECT year(date) AS y, sum(position) GROUP BY year"),
        missing(r#""y""#)
    );
}

#[test]
fn test_group_by_order_by_unselected_column_returns_error() {
    // An ORDER BY expression that is no target is an invisible target, and
    // bean-query names an invisible target `None`.
    assert_eq!(
        run("SELECT account, sum(position) GROUP BY account ORDER BY date"),
        missing(r#""None""#)
    );
    assert_eq!(
        run("SELECT account, sum(position) GROUP BY account ORDER BY year"),
        missing(r#""None""#)
    );
    assert_eq!(
        run("SELECT account, sum(position) GROUP BY account ORDER BY account_sortkey(account)"),
        missing(r#""None""#)
    );
    // Without GROUP BY the groups are the non-aggregate targets, so an
    // ORDER BY is the one thing that can miss.
    assert_eq!(
        run("SELECT account, sum(position) ORDER BY date"),
        missing(r#""None""#)
    );
    assert_eq!(
        run("SELECT count(*) ORDER BY account"),
        missing(r#""None""#)
    );
}

#[test]
fn test_group_by_covered_order_by_sorts() {
    assert_eq!(
        run("SELECT account, sum(number) GROUP BY account ORDER BY account DESC"),
        lines(&[
            "account,sum(number)",
            "Income:X,-15",
            "Assets:B,10",
            "Assets:A,5"
        ])
    );
    // An aggregate, a target by alias, by position, or by the expression a
    // target computes.
    assert_eq!(
        run("SELECT account, sum(number) AS s GROUP BY account ORDER BY s"),
        lines(&["account,s", "Income:X,-15", "Assets:A,5", "Assets:B,10"])
    );
    assert_eq!(
        run("SELECT account, count(*) GROUP BY account ORDER BY count(*) DESC, account"),
        lines(&["account,count(*)", "Income:X,3", "Assets:B,2", "Assets:A,1"])
    );
    assert_eq!(
        run("SELECT account AS a, count(*) GROUP BY 1 ORDER BY account"),
        lines(&["a,count(*)", "Assets:A,1", "Assets:B,2", "Income:X,3"])
    );
    assert_eq!(
        run("SELECT account AS a, count(*) GROUP BY account ORDER BY a"),
        lines(&["a,count(*)", "Assets:A,1", "Assets:B,2", "Income:X,3"])
    );
    assert_eq!(
        run("SELECT year(date) AS y, count(*) GROUP BY y ORDER BY year(date)"),
        lines(&["y,count(*)", "2024,4", "2025,2"])
    );
    assert_eq!(
        run("SELECT year(date), count(*) GROUP BY 1 ORDER BY YEAR(date)"),
        lines(&["year(date),count(*)", "2024,4", "2025,2"])
    );
    // An ORDER BY that is a group the SELECT leaves out.
    assert_eq!(
        run(
            "SELECT account, sum(number) GROUP BY account, account_sortkey(account) \
             ORDER BY account_sortkey(account)"
        ),
        lines(&[
            "account,sum(number)",
            "Assets:A,5",
            "Assets:B,10",
            "Income:X,-15"
        ])
    );
}

#[test]
fn test_group_by_expression_covers_its_target() {
    // The same expression, parentheses and a function name's case aside.
    for group_by in ["year(date)", "YEAR(date)", "(year(date))", "1"] {
        let query = format!("SELECT year(date), count(*) GROUP BY {group_by}");
        assert_eq!(
            run(&query),
            lines(&["year(date),count(*)", "2024,4", "2025,2"]),
            "{query}"
        );
    }
    assert_eq!(
        run("SELECT year(date) + 1, count(*) GROUP BY (YEAR(date)) + 1"),
        lines(&["year(date) + 1,count(*)", "2025,4", "2026,2"])
    );
    // An alias, the expression behind it, its position, any case of a name.
    for query in [
        "SELECT account AS a, count(*) GROUP BY a",
        "SELECT account AS a, count(*) GROUP BY account",
        "SELECT account AS a, count(*) GROUP BY 1",
        "SELECT ACCOUNT AS a, count(*) GROUP BY Account",
    ] {
        assert_eq!(
            run(query),
            lines(&["a,count(*)", "Assets:A,1", "Income:X,3", "Assets:B,2"]),
            "{query}"
        );
    }
}

#[test]
fn test_group_by_implicit_covers_every_non_aggregate() {
    // No GROUP BY: grouped by every non-aggregate target (#575).
    assert_eq!(
        run("SELECT account, sum(number)"),
        lines(&[
            "account,sum(number)",
            "Assets:A,5",
            "Income:X,-15",
            "Assets:B,10"
        ])
    );
    assert_eq!(
        run("SELECT 'x', account, count(*)"),
        lines(&[
            "'x',account,count(*)",
            "x,Assets:A,1",
            "x,Income:X,3",
            "x,Assets:B,2"
        ])
    );
    assert_eq!(
        run("SELECT count(*), sum(number)"),
        lines(&["count(*),sum(number)", "6,0"])
    );
}

#[test]
fn test_group_by_invalid_index_returns_bean_query_error() {
    for index in ["0", "3"] {
        let query = format!("SELECT account AS a, sum(position) GROUP BY {index}");
        assert_eq!(
            run(&query),
            Err(format!("invalid GROUP-BY column index {index}")),
            "{query}"
        );
    }
}

#[test]
fn test_group_by_wildcard_names_each_column() {
    assert_eq!(
        run("SELECT * GROUP BY account"),
        missing(r#""date","flag","payee","narration","position""#)
    );
}

#[test]
fn test_group_by_coverage_over_tables_and_subqueries() {
    assert_eq!(
        run("SELECT account, date, count(*) FROM #postings GROUP BY account"),
        missing(r#""date""#)
    );
    assert_eq!(
        run("SELECT account, sum(number) FROM #postings GROUP BY 1 ORDER BY date"),
        missing(r#""None""#)
    );
    assert_eq!(
        run("SELECT account, count(*) FROM #postings ORDER BY date"),
        missing(r#""None""#)
    );
    assert_eq!(
        run("SELECT date, type, count(*) FROM #entries GROUP BY date"),
        missing(r#""type""#)
    );
    assert_eq!(
        run("SELECT account, count(*) FROM #accounts GROUP BY account ORDER BY open"),
        missing(r#""None""#)
    );
    assert_eq!(
        run("SELECT account, date, count(*) FROM (SELECT account, date) GROUP BY account"),
        missing(r#""date""#)
    );
    // A `*` over a subquery is its columns.
    assert_eq!(
        run("SELECT * FROM (SELECT account, count(*) AS n GROUP BY account) GROUP BY account"),
        missing(r#""n""#)
    );
    assert_eq!(
        run(
            "SELECT account, n FROM (SELECT account, count(*) AS n GROUP BY account) GROUP BY account, n"
        ),
        lines(&["account,n", "Assets:A,1", "Income:X,3", "Assets:B,2"])
    );
    assert_eq!(
        run("SELECT date, count(*) FROM #entries GROUP BY date"),
        lines(&[
            "date,count(*)",
            "2024-01-01,3",
            "2024-01-02,1",
            "2024-03-02,1",
            "2025-01-02,1"
        ])
    );
}

#[test]
fn test_group_by_coverage_with_having_and_pivot() {
    assert_eq!(
        run(
            "SELECT account, sum(number) GROUP BY account HAVING sum(number) > 0 \
             ORDER BY sum(number)"
        ),
        lines(&["account,sum(number)", "Assets:A,5", "Assets:B,10"])
    );
    // The coverage check comes before PIVOT BY's own.
    assert_eq!(
        run(
            "SELECT account, year, date, sum(number) GROUP BY account, year \
             PIVOT BY account, year"
        ),
        missing(r#""date""#)
    );
    assert_eq!(
        run("SELECT account, year, sum(number) GROUP BY account, year PIVOT BY account, year"),
        lines(&[
            "account/year,2024,2025",
            "Assets:A,5,Null",
            "Assets:B,3,7",
            "Income:X,-8,-7"
        ])
    );
}

#[test]
fn test_group_by_coverage_is_judged_before_any_row() {
    // bean-query compiles the query before reading a row: a ledger with no
    // posting refuses it just the same.
    let empty = "2024-01-01 open Assets:A\n";
    assert_eq!(
        run_on(empty, "SELECT account, sum(position) GROUP BY year"),
        missing(r#""account""#)
    );
    assert_eq!(
        run_on(
            empty,
            "SELECT account, count(*) FROM #postings GROUP BY 1 ORDER BY date"
        ),
        missing(r#""None""#)
    );
}

#[test]
fn test_group_by_unknown_column_is_unknown_not_missing() {
    // `GROUP BY Acct` is `acct`, which names neither the target `AS "Acct"`
    // nor a column: bean-query reports the column, not the target.
    assert_eq!(
        run(r#"SELECT account AS "Acct", sum(position) GROUP BY Acct"#),
        Err("column 'acct' not found".to_string())
    );
}
