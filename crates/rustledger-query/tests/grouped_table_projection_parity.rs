//! A grouped query over a table (`FROM #postings`, `FROM #entries`) shows the
//! value each group was partitioned by (#3478).
//!
//! `SELECT entry_meta('kind'), count(*) FROM #postings GROUP BY 1` split the
//! rows on the real metadata values and then showed NULL for every key. The
//! table path's aggregate evaluator handed each non-aggregate function its
//! arguments as bare values (`entry_meta("kind")`), with no row to read the
//! metadata from, where the default FROM evaluates such a call on the group's
//! first row. Both now evaluate it on the row.
//!
//! Expected rows are bean-query's (beanquery 0.2.0 on beancount 3.2.3, which
//! spells the tables `postings` and `entries`), except where a test says it
//! pins rledger-only behavior.

use rustledger_core::Directive;
use rustledger_query::{Executor, Value, parse};

/// The issue's ledger, plus posting metadata so `meta()` has a posting-level
/// key to group by.
const LEDGER: &str = r#"
2000-01-01 open Assets:Example EUR
2000-01-01 open Expenses:Example EUR

2000-01-02 * "Synthetic alpha"
  kind: "alpha"
  Assets:Example -1 EUR
  Expenses:Example 1 EUR
    pk: "p-alpha"

2000-01-03 * "Synthetic beta"
  kind: "beta"
  Assets:Example -1 EUR
  Expenses:Example 1 EUR
    pk: "p-beta"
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

fn rows(query: &str) -> Vec<Vec<Value>> {
    let directives = ledger();
    let mut executor = Executor::new(&directives);
    executor
        .execute(&parse(query).expect("parse"))
        .unwrap_or_else(|e| panic!("{query}: {e}"))
        .rows
}

/// `(key, count)` pairs, sorted so the assertion does not depend on group
/// order. A NULL key is `None`.
fn keyed_counts(query: &str) -> Vec<(Option<String>, i64)> {
    let mut out: Vec<(Option<String>, i64)> = rows(query)
        .into_iter()
        .map(|row| {
            let key = match &row[0] {
                Value::Null => None,
                Value::String(s) => Some(s.clone()),
                other => panic!("{query}: key {other:?} is not a string"),
            };
            let Value::Integer(n) = row[1] else {
                panic!("{query}: count {:?} is not an integer", row[1]);
            };
            (key, n)
        })
        .collect();
    out.sort();
    out
}

fn alpha_beta() -> Vec<(Option<String>, i64)> {
    vec![(Some("alpha".into()), 1), (Some("beta".into()), 1)]
}

#[test]
fn test_entry_meta_group_by_expression_on_postings_table() {
    // The issue's query, verbatim.
    assert_eq!(
        keyed_counts(
            "SELECT entry_meta('kind') AS k, count(*) AS n FROM #postings \
             WHERE account = 'Expenses:Example' GROUP BY entry_meta('kind')"
        ),
        alpha_beta()
    );
}

#[test]
fn test_entry_meta_group_by_alias_on_postings_table() {
    assert_eq!(
        keyed_counts(
            "SELECT entry_meta('kind') AS k, count(*) AS n FROM #postings \
             WHERE account = 'Expenses:Example' GROUP BY k"
        ),
        alpha_beta()
    );
}

#[test]
fn test_entry_meta_group_by_position_on_postings_table() {
    assert_eq!(
        keyed_counts(
            "SELECT entry_meta('kind') AS k, count(*) AS n FROM #postings \
             WHERE account = 'Expenses:Example' GROUP BY 1"
        ),
        alpha_beta()
    );
}

#[test]
fn test_any_meta_group_by_position_on_postings_table() {
    // No posting carries `kind`, so `any_meta` falls back to the entry's.
    assert_eq!(
        keyed_counts(
            "SELECT any_meta('kind') AS k, count(*) AS n FROM #postings \
             WHERE account = 'Expenses:Example' GROUP BY 1"
        ),
        alpha_beta()
    );
}

#[test]
fn test_meta_group_by_position_on_postings_table() {
    // `meta` on a posting row is the POSTING's metadata: the two
    // `Assets:Example` postings carry no `pk` and form the NULL group.
    assert_eq!(
        keyed_counts("SELECT meta('pk') AS k, count(*) AS n FROM #postings GROUP BY 1"),
        vec![
            (None, 2),
            (Some("p-alpha".into()), 1),
            (Some("p-beta".into()), 1),
        ]
    );
}

#[test]
fn test_meta_group_by_position_on_entries_table() {
    // The two `open` directives carry no `kind` and form the NULL group.
    assert_eq!(
        keyed_counts("SELECT meta('kind') AS k, count(*) AS n FROM #entries GROUP BY 1"),
        vec![
            (None, 2),
            (Some("alpha".into()), 1),
            (Some("beta".into()), 1),
        ]
    );
}

#[test]
fn test_entry_meta_group_by_expression_on_entries_table() {
    // rledger-only: bean-query's `entries` table has no `entry_meta`. On
    // `#entries` the entry's metadata IS the row's, so it agrees with `meta`.
    assert_eq!(
        keyed_counts(
            "SELECT entry_meta('kind') AS k, count(*) AS n FROM #entries \
             GROUP BY entry_meta('kind')"
        ),
        vec![
            (None, 2),
            (Some("alpha".into()), 1),
            (Some("beta".into()), 1),
        ]
    );
}

#[test]
fn test_entry_meta_wrapped_in_function_on_postings_table() {
    // rledger-only: bean-query types `entry_meta` as `object` and refuses
    // `upper(object)`. A function OF the key is evaluated on the row too.
    // It is its own group: a function of a GROUP BY item is not one (#3570).
    assert_eq!(
        keyed_counts(
            "SELECT upper(entry_meta('kind')) AS k, count(*) AS n FROM #postings \
             WHERE account = 'Expenses:Example' GROUP BY k"
        ),
        vec![(Some("ALPHA".into()), 1), (Some("BETA".into()), 1)]
    );
}

#[test]
fn test_entry_meta_group_by_expression_on_default_from() {
    // The implicit-postings form, which always worked: the reference the
    // table path now agrees with.
    assert_eq!(
        keyed_counts(
            "SELECT entry_meta('kind') AS k, count(*) AS n \
             WHERE account = 'Expenses:Example' GROUP BY entry_meta('kind')"
        ),
        alpha_beta()
    );
}

/// Drift guard: for every grouped shape here, `FROM #postings` gives the
/// default FROM's rows, row for row and in order.
///
/// The two paths evaluate grouped expressions in separate functions
/// (`evaluate_aggregate_expr` and `evaluate_aggregate_table_expr`), and the
/// table one was written without the default one's "a non-aggregate call is
/// evaluated on the row" arm. The shapes cover a column, a scalar function of
/// a column, each metadata function, and a function of a metadata function.
#[test]
fn test_grouped_projection_postings_table_matches_default_from() {
    let keys = [
        "account",
        "root(account, 1)",
        "year(date)",
        "entry_meta('kind')",
        "any_meta('kind')",
        "meta('pk')",
        "posting_meta('pk')",
        "upper(entry_meta('kind'))",
        "str(meta('pk'))",
    ];
    for key in keys {
        let default_from = rows(&format!(
            "SELECT {key} AS k, count(*) AS n, sum(number) AS s GROUP BY 1"
        ));
        let table = rows(&format!(
            "SELECT {key} AS k, count(*) AS n, sum(number) AS s FROM #postings GROUP BY 1"
        ));
        assert_eq!(table, default_from, "GROUP BY {key}");
        assert!(
            default_from.iter().any(|row| row[0] != Value::Null),
            "GROUP BY {key}: every key is NULL, so the guard compares nothing"
        );
    }
}
