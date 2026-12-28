//! `filename` and `lineno` metadata on the per-type tables (#3490):
//! `#transactions`, `#balances`, `#notes`, `#events`, `#documents`,
//! `#commodities` and `#prices` (#3493).
//!
//! bean-query's `meta()` reads the entry's full metadata dict, which its
//! parser fills with `filename` and `lineno`, so `meta('lineno')` gives the
//! directive's location on every table. Their `meta` COLUMN leaves the two
//! keys out (#2162), and that stays. rledger keeps the location in spans and
//! synthesizes the keys at the BQL boundary (`augmented_meta`); these tables
//! built their rows from the raw maps only, so `meta('lineno')` and
//! `meta('filename')` were NULL here while `#entries` answered.
//!
//! Expected values are bean-query's (beanquery 0.2.0 on beancount 3.2.3,
//! `SELECT meta('lineno'), meta('filename'), meta FROM #<table>`) on the same
//! two files. A `lineno` the directive writes itself wins, as in bean-query.
//!
//! `entry_meta()` and `any_meta()` are compile errors on these tables in
//! bean-query (they read a posting row's `entry` column, which these tables
//! do not have). rledger answers them from the entry's metadata, as on
//! `#entries`, so they give the location too rather than NULL.

use std::path::Path;

use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::{Executor, Value, parse};

const MAIN: &str = r#"2000-01-01 open Assets:Example EUR
2000-01-01 commodity EUR
  kind: "fiat"
2000-01-02 * "a"
  kind: "alpha"
  Assets:Example -1 EUR
  Assets:Example 1 EUR
2000-01-03 balance Assets:Example 0 EUR
  kind: "check"
2000-01-04 note Assets:Example "hello"
2000-01-05 event "location" "Paris"
2000-01-06 document Assets:Example "doc.pdf"
include "sub/inc.beancount"
2000-01-10 price EUR 1.10 USD
  kind: "spot"
"#;

/// An included file, whose transaction writes its own `lineno`.
const INCLUDED: &str = r#"2000-01-07 * "b"
  lineno: 999
  Assets:Example -2 EUR
  Assets:Example 2 EUR
2000-01-08 balance Assets:Example 0 EUR
2000-01-09 note Assets:Example "there"
2000-01-11 price EUR 1.20 USD
"#;

const MAIN_PATH: &str = "main.beancount";
const INCLUDED_PATH: &str = "sub/inc.beancount";

/// Each per-type table with a `meta` column, and the `#entries` type of its
/// rows.
const TABLES: &[(&str, &str)] = &[
    ("#transactions", "transaction"),
    ("#balances", "balance"),
    ("#notes", "note"),
    ("#events", "event"),
    ("#documents", "document"),
    ("#commodities", "commodity"),
    ("#prices", "price"),
];

fn rows(query: &str) -> Vec<Vec<Value>> {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file(MAIN_PATH, MAIN);
    vfs.add_file(INCLUDED_PATH, INCLUDED);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new(MAIN_PATH))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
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

fn location(from: &str) -> Vec<Vec<String>> {
    text(&format!(
        "SELECT meta('lineno'), meta('filename') FROM {from}"
    ))
}

#[test]
fn test_meta_location_keys_on_transactions_table() {
    assert_eq!(
        location("#transactions"),
        table(&[&["4", "main.beancount"], &["999", "inc.beancount"]])
    );
}

#[test]
fn test_meta_location_keys_on_balances_table() {
    assert_eq!(
        location("#balances"),
        table(&[&["8", "main.beancount"], &["5", "inc.beancount"]])
    );
}

#[test]
fn test_meta_location_keys_on_notes_table() {
    assert_eq!(
        location("#notes"),
        table(&[&["10", "main.beancount"], &["6", "inc.beancount"]])
    );
}

#[test]
fn test_meta_location_keys_on_events_table() {
    assert_eq!(location("#events"), table(&[&["11", "main.beancount"]]));
}

#[test]
fn test_meta_location_keys_on_documents_table() {
    assert_eq!(location("#documents"), table(&[&["12", "main.beancount"]]));
}

#[test]
fn test_meta_location_keys_on_commodities_table() {
    assert_eq!(location("#commodities"), table(&[&["2", "main.beancount"]]));
}

#[test]
fn test_meta_location_keys_on_prices_table() {
    assert_eq!(
        location("#prices"),
        table(&[&["14", "main.beancount"], &["7", "inc.beancount"]])
    );
}

#[test]
fn test_meta_location_key_not_a_literal_on_transactions_table() {
    // The tables add the location only for a query that can ask for it. A
    // key computed at run time can, so it still answers.
    assert_eq!(
        text("SELECT meta(lower('LINENO')) FROM #transactions"),
        table(&[&["4"], &["999"]])
    );
}

#[test]
fn test_meta_location_keys_in_where_and_group_by_on_transactions_table() {
    assert_eq!(
        text("SELECT narration FROM #transactions WHERE meta('lineno') > 100"),
        table(&[&["b"]])
    );
    assert_eq!(
        text(
            "SELECT meta('filename') AS f, count(*) AS n FROM #balances \
             GROUP BY meta('filename') ORDER BY f"
        ),
        table(&[&["main.beancount", "1"], &["inc.beancount", "1"]])
    );
}

#[test]
fn test_meta_user_keys_still_resolve_on_per_type_tables() {
    // The synthetic keys are added, not substituted, in a query that reads
    // both kinds.
    assert_eq!(
        text("SELECT meta('kind'), meta('lineno') FROM #balances"),
        table(&[&["check", "8"], &["NULL", "5"]])
    );
    assert_eq!(
        text("SELECT meta('kind') FROM #commodities"),
        table(&[&["fiat"]])
    );
    assert_eq!(
        text("SELECT meta('kind'), meta('lineno') FROM #prices"),
        table(&[&["spot", "14"], &["NULL", "7"]])
    );
}

/// The `meta` column (the first selected) of `query`, row by row, as
/// `key=value` texts.
fn meta_column(query: &str) -> Vec<Vec<String>> {
    rows(query)
        .iter()
        .map(|row| match &row[0] {
            Value::Object(map) => map
                .iter()
                .map(|(k, v)| format!("{k}={}", cell(v)))
                .collect(),
            other => panic!("{query}: meta is not a map: {other:?}"),
        })
        .collect()
}

/// Drift guard: on every per-type table, each metadata function answers the
/// location keys exactly as `meta()` on `#entries` does for the same
/// directives, in the same order, and with the full filename. The two read
/// metadata through different columns (`#entries`' visible `meta`, the
/// per-type tables' hidden `_entry_meta`); #3490 was the per-type side
/// missing the keys. And the visible `meta` column still leaves them out
/// (#2162), including in the very query that adds `_entry_meta`.
#[test]
fn test_location_meta_per_type_tables_match_entries_table() {
    for (from, kind) in TABLES {
        for function in ["meta", "entry_meta", "any_meta"] {
            for key in ["lineno", "filename"] {
                let expr = format!("{function}('{key}')");
                let entries = rows(&format!(
                    "SELECT meta('{key}') FROM #entries WHERE type = '{kind}'"
                ));
                assert!(
                    !entries.is_empty() && entries.iter().all(|row| row[0] != Value::Null),
                    "{from} {expr}: #entries has nothing to compare"
                );
                assert_eq!(
                    rows(&format!("SELECT {expr} FROM {from}")),
                    entries,
                    "{from} {expr}"
                );
            }
        }

        // The `meta` column: the written keys only, with or without a query
        // that makes the table carry the location, and never a key named
        // `filename` or `lineno`, not even the included transaction's own
        // `lineno: 999` (#3492).
        let plain = meta_column(&format!("SELECT meta FROM {from}"));
        for entry in plain.iter().flatten() {
            assert!(
                !entry.starts_with("filename=") && !entry.starts_with("lineno="),
                "{from}: meta column has a location key: {entry}"
            );
        }
        assert_eq!(
            meta_column(&format!("SELECT meta, meta('lineno') FROM {from}")),
            plain,
            "{from}: meta column changed by a location query"
        );
    }
}

#[test]
fn test_hidden_entry_meta_not_in_wildcard_on_per_type_tables() {
    // The hidden column a location query adds stays out of `SELECT *`.
    for (from, _) in TABLES {
        let plain = rows(&format!("SELECT * FROM {from}"));
        let with_location = rows(&format!("SELECT * FROM {from} WHERE meta('lineno') > 0"));
        assert_eq!(with_location, plain, "{from}");
    }
}

/// A directive of every per-type table, each writing its own `lineno` and
/// `filename` keys next to a `kind` key (#3492).
const WRITTEN_LOCATION: &str = r#"2020-01-01 open Assets:Cash EUR
2020-01-01 commodity EUR
  lineno: 999
  filename: "x"
  kind: "k"
2020-01-02 price EUR 1.10 USD
  lineno: 999
  filename: "x"
  kind: "k"
2020-01-03 note Assets:Cash "n"
  lineno: 999
  filename: "x"
  kind: "k"
2020-01-04 * "t"
  lineno: 999
  filename: "x"
  kind: "k"
  Assets:Cash 1 EUR
  Assets:Cash -1 EUR
2020-01-05 balance Assets:Cash 0 EUR
  lineno: 999
  filename: "x"
  kind: "k"
2020-01-06 event "e" "d"
  lineno: 999
  filename: "x"
  kind: "k"
2020-01-07 document Assets:Cash "doc.pdf"
  lineno: 999
  filename: "x"
  kind: "k"
"#;

fn written_location_rows(query: &str) -> Vec<Vec<Value>> {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file(MAIN_PATH, WRITTEN_LOCATION);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new(MAIN_PATH))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    executor
        .execute(&parse(query).expect("parses"))
        .unwrap_or_else(|e| panic!("{query}: {e}"))
        .rows
}

/// A map cell as `key=value` texts.
fn object_entries(query: &str, value: &Value) -> Vec<String> {
    match value {
        Value::Object(map) => map
            .iter()
            .map(|(k, v)| format!("{k}={}", cell(v)))
            .collect(),
        other => panic!("{query}: not a map: {other:?}"),
    }
}

/// bean-query (beanquery 0.2.0 on beancount 3.2.3) on `WRITTEN_LOCATION`:
/// `SELECT meta, meta('lineno'), meta('filename') FROM #<table>` gives
/// `{'kind': 'k'},999,x` on every per-type table. Its parser lets the written
/// keys replace the location, and the per-type `meta` column drops the two
/// names whatever their source, while `meta()` answers the written values.
#[test]
fn test_meta_column_drops_written_location_keys_on_per_type_tables() {
    for (from, _) in TABLES {
        let query = format!("SELECT meta, meta('lineno'), meta('filename') FROM {from}");
        let rows = written_location_rows(&query);
        assert_eq!(rows.len(), 1, "{from}");
        let row = &rows[0];
        assert_eq!(object_entries(&query, &row[0]), ["kind=k"], "{from}");
        assert_eq!(cell(&row[1]), "999", "{from}");
        assert_eq!(cell(&row[2]), "x", "{from}");

        // The column alone, in a query that does not carry the location.
        let query = format!("SELECT meta FROM {from}");
        let rows = written_location_rows(&query);
        assert_eq!(object_entries(&query, &rows[0][0]), ["kind=k"], "{from}");
    }
}

/// `#entries.meta` keeps the written keys, a written one replacing the
/// location as in bean-query (`{'filename': 'x', 'lineno': Decimal('999'),
/// 'kind': 'k'}`); only the per-type tables' column drops them (#3492).
#[test]
fn test_entries_meta_keeps_written_location_keys() {
    for (_, kind) in TABLES {
        let query = format!("SELECT meta FROM #entries WHERE type = '{kind}'");
        let rows = written_location_rows(&query);
        assert_eq!(rows.len(), 1, "{kind}");
        let mut entries = object_entries(&query, &rows[0][0]);
        entries.sort();
        assert_eq!(entries, ["filename=x", "kind=k", "lineno=999"], "{kind}");
    }
}
