//! The location rledger gives a posting a plugin created (#3495).
//!
//! A deliberate difference from bean-query. For a posting a plugin created
//! (here `currency_accounts`' neutralizing legs), bean-query reads the
//! metadata the plugin left on the posting, none, so `lineno`, `filename`,
//! `location`, `meta('lineno')` and `any_meta('lineno')` are all NULL there.
//! rledger gives such a posting the transaction's location instead
//! (`resolved_source_location`, #1510; registered in `KNOWN_RUST_DIVERGENCES`
//! by #3489; Q-26 in `docs/reference/compatibility.md`).
//!
//! bean-query 0.2.0 on beancount 3.2.3 over [`LEDGER`], `WHERE date =
//! 2020-01-04`, on the default source and `FROM postings` alike:
//!
//! | account | `lineno` | `meta('lineno')` | `any_meta('lineno')` | `entry_meta('lineno')` |
//! |---|---|---|---|---|
//! | `Assets:Cash` | 12 | 12 | 12 | 11 |
//! | `Assets:Eur` | 13 | 13 | 13 | 11 |
//! | `Equity:CurrencyAccounts:USD` | NULL | NULL | NULL | 11 |
//! | `Equity:CurrencyAccounts:EUR` | NULL | NULL | NULL | 11 |
//!
//! `filename` and `location` are NULL on the same two rows. The written
//! postings match bean-query; only the plugin's rows differ, and the tests
//! below pin rledger's answer on them, the transaction's line 11.

use std::path::Path;

use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};
use rustledger_query::{Executor, Value, parse};

/// The transaction under test is on line 11, its postings on 12 and 13.
const LEDGER: &str = r#"plugin "beancount.plugins.currency_accounts" "Equity:CurrencyAccounts"

2020-01-01 open Assets:Cash USD
2020-01-01 open Assets:Eur EUR
2020-01-01 open Equity:Opening

2020-01-02 * "fund"
  Assets:Cash  100 USD
  Equity:Opening

2020-01-04 * "fx"
  Assets:Cash  -10 USD
  Assets:Eur     9 EUR @@ 10 USD
"#;

const PATH: &str = "main.beancount";

/// The columns and functions the issue names, plus `entry_meta('lineno')`
/// as a control (the transaction's line in both tools).
const COLUMNS: &str = "account, lineno, filename, location, meta('lineno'), \
     meta('filename'), any_meta('lineno'), any_meta('filename'), entry_meta('lineno')";

/// The rows of `query`, each cell as text (a NULL is `NULL`, a path its last
/// component, so nothing depends on how the loader spells the directory),
/// sorted so the comparison does not depend on posting order (which differs
/// from beancount for this plugin; see "The `currency_accounts` Plugin" in
/// the compatibility doc).
fn rows(query: &str) -> Vec<Vec<String>> {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file(PATH, LEDGER);
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new(PATH))
        .expect("loads");
    let ledger = process(raw, &LoadOptions::default()).expect("processes");
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    let mut executor = Executor::new_with_sources(&ledger.directives, &ledger.source_map);
    let mut rows: Vec<Vec<String>> = executor
        .execute(&parse(query).expect("parses"))
        .unwrap_or_else(|e| panic!("{query}: {e}"))
        .rows
        .iter()
        .map(|row| row.iter().map(cell).collect())
        .collect();
    rows.sort();
    rows
}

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

/// rledger's rows for [`COLUMNS`], sorted by account. bean-query gives NULL
/// for every location cell but `entry_meta('lineno')` on the two
/// `Equity:CurrencyAccounts` rows.
fn expected() -> Vec<Vec<String>> {
    let written = |account: &str, line: &str| {
        let location = format!("{PATH}:{line}:");
        [account, line, PATH, &location, line, PATH, line, PATH, "11"]
            .map(ToString::to_string)
            .to_vec()
    };
    vec![
        written("Assets:Cash", "12"),
        written("Assets:Eur", "13"),
        // The plugin's postings: the transaction's location (#1510, #3495).
        written("Equity:CurrencyAccounts:EUR", "11"),
        written("Equity:CurrencyAccounts:USD", "11"),
    ]
}

#[test]
fn test_plugin_posting_location_is_the_transactions_on_the_default_source() {
    assert_eq!(
        rows(&format!("SELECT {COLUMNS} WHERE date = 2020-01-04")),
        expected()
    );
}

#[test]
fn test_plugin_posting_location_is_the_transactions_on_postings_table() {
    assert_eq!(
        rows(&format!(
            "SELECT {COLUMNS} FROM #postings WHERE date = 2020-01-04"
        )),
        expected()
    );
}
