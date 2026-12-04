//! `Ledger::booked_balances`: booking's own inventories, kept for the balance
//! reports (`LoadOptions::retain_balances`) so they need not replay the
//! booked stream through `rustledger_booking::account_balances`.
//!
//! The kept inventories are only worth anything if they ARE that replay. The
//! drift guard here loads every ledger of the corpus and compares the two,
//! scale included (`Decimal`'s `==` ignores scale, and the reports print it),
//! whenever the loader kept them. The other tests pin when it must not keep
//! them: not asked, a regular plugin changed the stream, booking refused a
//! transaction.

use rustledger_core::Directive;
use rustledger_loader::{Ledger, LoadOptions, load};
use std::io::Write;
use std::path::{Path, PathBuf};

/// The options the balance reports load with.
fn report_options() -> LoadOptions {
    LoadOptions {
        validate: false,
        retain_balances: true,
        ..LoadOptions::default()
    }
}

fn write(source: &str) -> tempfile::NamedTempFile {
    let mut f = tempfile::Builder::new()
        .prefix("booked-balances-")
        .suffix(".beancount")
        .tempfile()
        .expect("create tempfile");
    f.write_all(source.as_bytes()).expect("write fixture");
    f
}

fn load_source(source: &str, options: &LoadOptions) -> Ledger {
    let file = write(source);
    load(file.path(), options).expect("load")
}

/// `account_balances` of the ledger's final stream, as the reports replayed
/// it, rendered with `Debug` so the scale of every number counts.
fn replayed(ledger: &Ledger) -> Result<String, String> {
    let directives: Vec<Directive> = ledger.directives.iter().map(|s| s.value.clone()).collect();
    rustledger_booking::account_balances(&directives, ledger.booking_method)
        .map(|b| format!("{b:?}"))
        .map_err(|e| e.to_string())
}

/// Assert the kept inventories are the replay, and that they were kept.
fn assert_kept_and_equal(ledger: &Ledger) {
    let booked = ledger
        .booked_balances
        .as_ref()
        .expect("the loader kept booking's inventories");
    assert_eq!(Ok(format!("{booked:?}")), replayed(ledger));
}

#[test]
fn test_booked_balances_multi_currency_at_cost_and_sales() {
    let ledger = load_source(
        r#"
option "operating_currency" "USD"
2024-01-01 open Assets:Bank
2024-01-01 open Assets:Broker "FIFO"
2024-01-01 open Assets:Avg "AVERAGE"
2024-01-01 open Equity:Open
2024-01-01 open Expenses:Food
2024-01-01 open Income:Gains

2024-01-02 * "fund"
  Assets:Bank   1000.00 USD
  Assets:Bank     12.5 EUR
  Equity:Open

2024-01-03 * "buy"
  Assets:Broker   10 HOOL {12.345 USD}
  Assets:Bank

2024-01-04 * "buy"
  Assets:Broker   3.5 HOOL {20 USD}
  Assets:Bank

2024-01-05 * "sell"
  Assets:Broker   -11 HOOL {} @ 30.1 USD
  Assets:Bank    331.1 USD
  Income:Gains

2024-01-06 * "avg"
  Assets:Avg   2 X {200 USD}
  Assets:Bank

2024-01-07 * "avg"
  Assets:Avg   1 X {100 USD}
  Assets:Bank

2024-01-08 * "avg sale"
  Assets:Avg   -1 X {}
  Assets:Bank   150 USD
  Income:Gains

2024-01-09 * "food"
  Expenses:Food   1 USD
  Expenses:Food   1.005 USD
  Assets:Bank
"#,
        &report_options(),
    );
    assert!(ledger.errors.is_empty(), "{:?}", ledger.errors);
    assert_kept_and_equal(&ledger);
}

/// A global `booking_method` of NONE: the replay builds its engine with the
/// ledger's default (#2386), and so did booking.
#[test]
fn test_booked_balances_booking_method_none() {
    let ledger = load_source(
        r#"
option "booking_method" "NONE"
2024-01-01 open Assets:Broker
2024-01-01 open Assets:Bank
2024-01-02 * "buy"
  Assets:Broker   10 HOOL {12 USD}
  Assets:Bank
2024-01-03 * "sell"
  Assets:Broker   -4 HOOL {13 USD}
  Assets:Bank
"#,
        &report_options(),
    );
    assert_kept_and_equal(&ledger);
}

#[test]
fn test_booked_balances_not_kept_unless_asked() {
    let source = "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n\
                  2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Assets:B\n";
    let ledger = load_source(
        source,
        &LoadOptions {
            validate: false,
            ..LoadOptions::default()
        },
    );
    assert!(ledger.booked_balances.is_none());
}

/// A regular plugin that changes the stream (here, adding a transaction's
/// worth of postings the engine never applied) drops booking's record, and
/// the inventories with it.
#[test]
fn test_booked_balances_dropped_when_a_plugin_changes_the_stream() {
    let ledger = load_source(
        r#"
plugin "beancount.plugins.implicit_prices"
2024-01-01 open Assets:Bank
2024-01-01 open Assets:Broker
2024-01-02 * "buy"
  Assets:Broker   10 HOOL {12 USD}
  Assets:Bank
"#,
        &report_options(),
    );
    assert!(ledger.booked_balances.is_none());
}

/// A plugin that keeps the stream as it was leaves them.
#[test]
fn test_booked_balances_kept_when_a_plugin_changes_nothing() {
    let ledger = load_source(
        r#"
plugin "beancount.plugins.check_commodity"
2024-01-01 commodity USD
2024-01-01 open Assets:Bank
2024-01-01 open Equity:Open
2024-01-02 * "x"
  Assets:Bank   10 USD
  Equity:Open
"#,
        &report_options(),
    );
    assert_kept_and_equal(&ledger);
}

/// A refused transaction goes back into the ledger unbooked, so booking's
/// engine never applied part of the stream.
#[test]
fn test_booked_balances_dropped_when_booking_refuses_a_transaction() {
    let ledger = load_source(
        r#"
2024-01-01 open Assets:Broker "STRICT"
2024-01-01 open Assets:Bank
2024-01-02 * "buy"
  Assets:Broker   10 HOOL {12 USD}
  Assets:Bank
2024-01-03 * "sell a lot that is not held"
  Assets:Broker   -1 HOOL {13 USD}
  Assets:Bank
"#,
        &report_options(),
    );
    assert!(
        ledger
            .errors
            .iter()
            .any(rustledger_loader::LedgerError::is_booking_failure)
    );
    assert!(ledger.booked_balances.is_none());
}

const CORPUS_DIRS: &[&str] = &[
    "tests/compatibility/files",
    "tests/fixtures",
    "tests/regressions",
    "crates/rustledger-loader/tests",
    "crates/rustledger/tests",
];

fn corpus_files() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    let mut stack: Vec<PathBuf> = CORPUS_DIRS.iter().map(|d| root.join(d)).collect();
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "beancount") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

/// Every ledger of the corpus: whenever the loader keeps booking's
/// inventories, they are the replay of the stream it returns, scale
/// included. A guard a divergence must trip: it compares the whole map, not
/// a proxy, and fails if the corpus stops exercising the kept path.
#[test]
fn test_booked_balances_equal_the_replay_on_the_corpus() {
    let files = corpus_files();
    assert!(files.len() > 100, "corpus not found: {} files", files.len());
    let mut kept = 0;
    let mut mismatches = Vec::new();
    for file in &files {
        let Ok(ledger) = load(file, &report_options()) else {
            continue;
        };
        let Some(booked) = &ledger.booked_balances else {
            continue;
        };
        kept += 1;
        if Ok(format!("{booked:?}")) != replayed(&ledger) {
            mismatches.push(file.display().to_string());
        }
    }
    assert!(mismatches.is_empty(), "booked != replay on {mismatches:#?}");
    assert!(
        kept > 100,
        "only {kept} of {} ledgers kept booking's inventories",
        files.len()
    );
}
