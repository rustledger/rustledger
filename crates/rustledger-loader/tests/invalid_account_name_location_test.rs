//! `Invalid account name` (E1005) is reported where the ledger names the
//! account, as bean-check 3.2.3 reports it: once per account token, on the
//! token's own line.
//!
//! With `plugin "beancount.plugins.auto_accounts"`, an invalid account used
//! only in a posting was reported once, on the `open` the plugin inserted
//! (`<auto_accounts>:1`), where beancount reports it on the posting's line
//! and nothing at the inserted `open`, which no one wrote. Without the
//! plugin, a posting to an account opened under an invalid name was not
//! reported at all, only the `open`.

#![cfg(all(feature = "validation", feature = "plugins"))]

use rustledger_loader::{Ledger, LoadOptions, VirtualFileSystem, load_with_fs};
use std::path::Path;

fn load_source(text: &str) -> Ledger {
    let mut vfs = VirtualFileSystem::new();
    vfs.add_file("main.beancount", text);
    load_with_fs(
        Path::new("main.beancount"),
        &LoadOptions::default(),
        Box::new(vfs),
    )
    .expect("loads")
}

/// `file:line` of every E1005, in report order.
fn invalid_name_locations(ledger: &Ledger) -> Vec<String> {
    let mut found: Vec<String> = ledger
        .errors
        .iter()
        .filter(|e| e.code == "E1005")
        .map(|e| {
            e.location.as_ref().map_or_else(
                || "<none>".to_string(),
                |l| format!("{}:{}", l.file.display(), l.line),
            )
        })
        .collect();
    found.sort();
    found
}

#[test]
fn test_auto_accounts_invalid_account_reported_on_posting_line() {
    // bean-check: `main.beancount:6: Invalid account name: Foo:Bar`, only.
    let ledger = load_source(
        "plugin \"beancount.plugins.auto_accounts\"\n\n\
         2024-01-01 open Assets:A\n\
         2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Foo:Bar  -1 USD\n",
    );
    assert_eq!(
        invalid_name_locations(&ledger),
        ["main.beancount:6"],
        "{:?}",
        ledger.errors
    );
}

#[test]
fn test_auto_accounts_invalid_account_reported_at_every_use() {
    // bean-check: lines 4, 7 and 8, nothing at an `<auto_accounts>` line.
    let ledger = load_source(
        "plugin \"beancount.plugins.auto_accounts\"\n\
         2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Foo:Bar  -1 USD\n\
         2024-01-03 * \"x\"\n  Assets:A  1 USD\n  Foo:Bar  -1 USD\n\
         2024-01-04 balance Zoo:X 0 USD\n",
    );
    assert_eq!(
        invalid_name_locations(&ledger),
        ["main.beancount:4", "main.beancount:7", "main.beancount:8"],
        "{:?}",
        ledger.errors
    );
}

#[test]
fn test_opened_invalid_account_reported_at_open_and_every_use() {
    // bean-check reports each token: the `open`, both postings (lines 5 and
    // 6), the balances, the note, the pad and the close.
    let ledger = load_source(
        "2024-01-01 open Foo:Bar\n\
         2024-01-01 open Assets:A\n\
         2024-01-02 * \"x\"\n  Assets:A  2 USD\n  Foo:Bar  -1 USD\n  Foo:Bar  -1 USD\n\
         2024-01-03 balance Foo:Bar -2 USD\n\
         2024-01-03 note Foo:Bar \"n\"\n\
         2024-01-03 pad Foo:Bar Assets:A\n\
         2024-01-05 balance Foo:Bar -2 USD\n\
         2024-02-01 close Foo:Bar\n",
    );
    let mut expected: Vec<String> = [1, 5, 6, 7, 8, 9, 10, 11]
        .iter()
        .map(|l| format!("main.beancount:{l}"))
        .collect();
    expected.sort();
    assert_eq!(
        invalid_name_locations(&ledger),
        expected,
        "{:?}",
        ledger.errors
    );
}

/// A valid ledger under `auto_accounts` gets no E1005 at all.
#[test]
fn test_auto_accounts_valid_accounts_no_invalid_name_error() {
    let ledger = load_source(
        "plugin \"beancount.plugins.auto_accounts\"\n\
         2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Expenses:B  -1 USD\n",
    );
    assert!(invalid_name_locations(&ledger).is_empty());
}
