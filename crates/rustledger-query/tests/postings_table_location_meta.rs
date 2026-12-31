//! `filename` and `lineno` metadata on `FROM #postings` (#3488).
//!
//! bean-query's parser puts `filename` and `lineno` in every entry's and
//! posting's metadata dict; rledger keeps the location in spans and
//! synthesizes the two keys at the BQL boundary (`augmented_meta`, #1511).
//! The default posting source and `#entries` did; `#postings` reads its
//! metadata functions off the hidden `_entry_meta` / `_posting_meta` columns,
//! which were built from the raw maps, so `entry_meta('lineno')`,
//! `entry_meta('filename')`, `meta('lineno')` and `any_meta('lineno')` were
//! NULL there.
//!
//! Expected values are bean-query's (beanquery 0.2.0 on beancount 3.2.3,
//! `FROM postings` / `FROM entries`) on the same two files: the entry's line
//! for `entry_meta`, the posting's own line for `meta`, and `any_meta`
//! reading the posting's first, so `any_meta('lineno')` is the posting's line.
//! A `lineno` the entry writes itself wins in `entry_meta`, as in bean-query.
//! The filename is the including or included file the directive is in.

use std::path::Path;

use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::{Executor, Value, parse};

const MAIN: &str = r#"2000-01-01 open Assets:Example EUR
2000-01-01 open Expenses:Example EUR
2000-01-02 * "a"
  kind: "alpha"
  Assets:Example -1 EUR
  Expenses:Example 1 EUR
    pk: "x"

include "sub/inc.beancount"
"#;

/// An included file whose transaction writes its own `lineno`.
const INCLUDED: &str = r#"2000-01-03 * "b"
  lineno: 999
  Assets:Example -2 EUR
  Expenses:Example 2 EUR
"#;

const MAIN_PATH: &str = "main.beancount";
const INCLUDED_PATH: &str = "sub/inc.beancount";

fn rows(query: &str) -> Vec<Vec<Value>> {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file(MAIN_PATH, MAIN);
    vfs.add_file(INCLUDED_PATH, INCLUDED);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new(MAIN_PATH))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor
        .execute(&parse(query).expect("parses"))
        .unwrap_or_else(|e| panic!("{query}: {e}"))
        .rows
}

/// A cell as text: a NULL is `NULL`, a filename its last path component, so
/// the assertions do not depend on how the loader spells the directory.
fn cell(value: &Value) -> String {
    match value {
        Value::Null => "NULL".to_string(),
        Value::Integer(i) => i.to_string(),
        // A written `lineno: 999` is a decimal, as beancount loads it (#3591);
        // bean-query prints it `999` either way.
        Value::Number(n) => n.to_string(),
        Value::String(s) => Path::new(s)
            .file_name()
            .map_or_else(|| s.clone(), |n| n.to_string_lossy().into_owned()),
        other => format!("{other:?}"),
    }
}

fn text(query: &str) -> Vec<Vec<String>> {
    rows(query)
        .iter()
        .map(|row| row.iter().map(cell).collect())
        .collect()
}

fn table(expected: &[&[&str]]) -> Vec<Vec<String>> {
    expected
        .iter()
        .map(|row| row.iter().map(ToString::to_string).collect())
        .collect()
}

const LOCATION_SELECT: &str = "SELECT entry_meta('lineno'), entry_meta('filename'), \
     meta('lineno'), meta('filename'), any_meta('lineno'), any_meta('filename'), \
     posting_meta('lineno')";

/// bean-query's rows for [`LOCATION_SELECT`] over every posting.
fn location_rows() -> Vec<Vec<String>> {
    table(&[
        &[
            "3",
            "main.beancount",
            "5",
            "main.beancount",
            "5",
            "main.beancount",
            "5",
        ],
        &[
            "3",
            "main.beancount",
            "6",
            "main.beancount",
            "6",
            "main.beancount",
            "6",
        ],
        &[
            "999",
            "inc.beancount",
            "3",
            "inc.beancount",
            "3",
            "inc.beancount",
            "3",
        ],
        &[
            "999",
            "inc.beancount",
            "4",
            "inc.beancount",
            "4",
            "inc.beancount",
            "4",
        ],
    ])
}

#[test]
fn test_entry_meta_location_keys_on_postings_table() {
    // The issue's query, verbatim.
    assert_eq!(
        text(
            "SELECT entry_meta('lineno'), entry_meta('filename'), any_meta('lineno') \
             FROM #postings WHERE account = 'Expenses:Example'"
        ),
        table(&[
            &["3", "main.beancount", "6"],
            &["999", "inc.beancount", "4"],
        ])
    );
}

#[test]
fn test_meta_location_keys_on_postings_table_include_file() {
    assert_eq!(
        text(&format!("{LOCATION_SELECT} FROM #postings")),
        location_rows()
    );
}

#[test]
fn test_meta_location_keys_on_default_from_include_file() {
    // The reference: the default posting source always resolved them.
    assert_eq!(text(LOCATION_SELECT), location_rows());
}

#[test]
fn test_meta_location_keys_on_entries_table() {
    assert_eq!(
        text("SELECT meta('lineno'), meta('filename') FROM #entries WHERE type = 'transaction'"),
        table(&[&["3", "main.beancount"], &["999", "inc.beancount"]])
    );
}

#[test]
fn test_entry_meta_filename_group_by_on_postings_table() {
    assert_eq!(
        text(
            "SELECT entry_meta('filename') AS f, count(*) AS n FROM #postings \
             GROUP BY entry_meta('filename') ORDER BY f"
        ),
        table(&[&["main.beancount", "2"], &["inc.beancount", "2"]])
    );
}

#[test]
fn test_meta_user_keys_still_resolve_on_postings_table() {
    // The synthetic keys are added, not substituted: written keys still read.
    assert_eq!(
        text("SELECT any_meta('kind'), meta('pk') FROM #postings"),
        table(&[
            &["alpha", "NULL"],
            &["alpha", "x"],
            &["NULL", "NULL"],
            &["NULL", "NULL"],
        ])
    );
}

#[test]
fn test_meta_location_key_not_a_literal_on_postings_table() {
    // `#postings` adds the location keys only for a query that can ask for
    // one. A key computed at run time can, so it still answers.
    assert_eq!(
        text(
            "SELECT entry_meta(lower('LINENO')), meta(lower('LINENO')) FROM #postings \
             WHERE account = 'Expenses:Example'"
        ),
        table(&[&["3", "6"], &["999", "4"]])
    );
}

/// Drift guard: `#postings` answers every metadata function on the location
/// keys as the default posting source does, row for row and in order, both
/// projected and grouped, and with the full filename (not just its last
/// component). The two read metadata through different code
/// (`eval_meta_function` on the posting, `eval_meta_on_table_row` on the
/// table's hidden columns); #3488 was the table side missing the keys.
#[test]
fn test_location_meta_postings_table_matches_default_from() {
    let functions = ["meta", "posting_meta", "entry_meta", "any_meta"];
    for function in functions {
        for key in ["lineno", "filename"] {
            let expr = format!("{function}('{key}')");
            let default_from = rows(&format!("SELECT {expr}, account"));
            let table = rows(&format!("SELECT {expr}, account FROM #postings"));
            assert_eq!(table, default_from, "{expr}");
            assert!(
                default_from.iter().all(|row| row[0] != Value::Null),
                "{expr}: a NULL on the default source, so the guard compares nothing"
            );

            let grouped = |from: &str| {
                rows(&format!(
                    "SELECT {expr} AS k, count(*) AS n {from} GROUP BY 1 ORDER BY 1"
                ))
            };
            assert_eq!(grouped("FROM #postings"), grouped(""), "GROUP BY {expr}");
        }
    }
}
