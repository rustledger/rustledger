//! `option "plugin_processing_mode" "raw"` (#3239).
//!
//! In its default mode beancount adds plugins to every load: `pad` and
//! `documents` before the file's own, `balance` after them, and `--auto`'s.
//! In raw mode it runs only the plugins the file declares. The option was
//! stored and never read, so rledger reported a failing balance that
//! `bean-check` passes.
//!
//! Each case is a ledger run through bean-check 3.2.3 in both modes; the
//! comments give what it reported. The ledgers differ only in the first line.

use std::path::Path;

use rustledger_loader::{Ledger, LoadOptions, load};

const RAW: &str = "option \"plugin_processing_mode\" \"raw\"\n";
const DEFAULT: &str = "option \"plugin_processing_mode\" \"default\"\n";

/// `body` loaded under `mode`, from `main.beancount` in `dir`.
fn load_in(dir: &Path, mode: &str, body: &str, options: &LoadOptions) -> Ledger {
    let main = dir.join("main.beancount");
    std::fs::write(&main, format!("{mode}{body}")).expect("write the ledger");
    load(&main, options).expect("load")
}

/// The error codes `body` gives under `mode`, sorted.
fn codes(mode: &str, body: &str) -> Vec<String> {
    let dir = tempfile::tempdir().expect("tempdir");
    codes_of(&load_in(dir.path(), mode, body, &LoadOptions::default()))
}

fn codes_of(ledger: &Ledger) -> Vec<String> {
    let mut codes: Vec<String> = ledger.errors.iter().map(|e| e.code.clone()).collect();
    codes.sort();
    codes
}

/// The issue's ledger: bean-check passes it in raw mode, and reports
/// `Balance failed for 'Assets:A'` in the default mode.
#[test]
fn test_raw_mode_does_not_check_a_balance() {
    let body = "2024-01-01 open Assets:A\n2024-01-03 balance Assets:A 10 USD\n";
    assert_eq!(codes(RAW, body), Vec::<String>::new());
    assert_eq!(codes(DEFAULT, body), ["E2001"]);
}

/// A balance with an explicit tolerance is not compared either. Default
/// mode: `Balance failed for 'Assets:A': expected 1.10 USD != accumulated
/// 1.00 USD`.
#[test]
fn test_raw_mode_does_not_check_a_balance_with_a_tolerance() {
    let body = "\
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-02 * \"x\"
  Assets:A  1.00 USD
  Assets:B -1.00 USD
2024-01-03 balance Assets:A 1.10 ~ 0.01 USD
";
    assert_eq!(codes(RAW, body), Vec::<String>::new());
    assert_eq!(codes(DEFAULT, body), ["E2002"]);
}

/// A pad with no balance after it: `Unused Pad entry` in the default mode,
/// nothing in raw mode.
#[test]
fn test_raw_mode_does_not_report_an_unused_pad() {
    let body = "\
2024-01-01 open Assets:A
2024-01-01 open Equity:O
2024-01-02 pad Assets:A Equity:O
";
    assert_eq!(codes(RAW, body), Vec::<String>::new());
    assert_eq!(codes(DEFAULT, body), ["E2003"]);
}

/// A pad and the balances after it: nothing in raw mode, where neither the
/// `pad` nor the `balance` plugin runs. In the default mode the pad brings
/// `Assets:A` to 10 USD and only the second balance fails.
#[test]
fn test_raw_mode_pad_and_balances_report_nothing() {
    let body = "\
2024-01-01 open Assets:A
2024-01-01 open Equity:O
2024-01-02 pad Assets:A Equity:O
2024-01-03 balance Assets:A 10 USD
2024-01-04 balance Assets:A 20 USD
";
    assert_eq!(codes(RAW, body), Vec::<String>::new());
    // Default: the pad brings Assets:A to 10 USD, and the second balance
    // fails (`expected 20 USD != accumulated 10 USD`).
    assert_eq!(codes(DEFAULT, body), ["E2001"]);
}

/// Padding a currency held at cost: `Attempt to pad an entry with cost` in
/// the default mode, nothing in raw mode.
#[test]
fn test_raw_mode_does_not_report_a_pad_at_cost() {
    let body = "\
2024-01-01 open Assets:A
2024-01-01 open Assets:B
2024-01-01 open Equity:O
2024-01-02 * \"x\"
  Assets:A  1 HOOL {10 USD}
  Assets:B -10 USD
2024-01-03 pad Assets:A Equity:O
2024-01-04 balance Assets:A 2 HOOL
";
    assert_eq!(codes(RAW, body), Vec::<String>::new());
    assert!(
        codes(DEFAULT, body).contains(&"E2005".to_string()),
        "{:?}",
        codes(DEFAULT, body)
    );
}

/// A `document` whose file does not exist: `File does not exist` in the
/// default mode, nothing in raw mode.
#[test]
fn test_raw_mode_does_not_look_for_a_document() {
    let body = "\
2024-01-01 open Assets:A
2024-01-02 document Assets:A \"nonexistent.pdf\"
";
    assert_eq!(codes(RAW, body), Vec::<String>::new());
    assert_eq!(codes(DEFAULT, body), ["E8001"]);
}

/// `option "documents"`: the default mode discovers
/// `docs/Assets/A/2024-01-05.stmt.pdf` as a `document` directive; raw mode
/// does not.
#[test]
fn test_raw_mode_discovers_no_documents() {
    let body = "option \"documents\" \"docs\"\n2024-01-01 open Assets:A\n";
    let documents = |mode| {
        let dir = tempfile::tempdir().expect("tempdir");
        let account_dir = dir.path().join("docs/Assets/A");
        std::fs::create_dir_all(&account_dir).expect("docs dir");
        std::fs::write(account_dir.join("2024-01-05.stmt.pdf"), "").expect("doc");
        let ledger = load_in(dir.path(), mode, body, &LoadOptions::default());
        assert_eq!(codes_of(&ledger), Vec::<String>::new());
        ledger
            .directives
            .iter()
            .filter(|d| matches!(d.value, rustledger_core::Directive::Document(_)))
            .count()
    };
    assert_eq!(documents(RAW), 0);
    assert_eq!(documents(DEFAULT), 1);
}

/// `--auto` (`LoadOptions::auto_accounts`): bean-check `--auto` passes a
/// ledger that posts to unopened accounts in the default mode, and reports
/// `Invalid reference to unknown account` for each in raw mode, which adds
/// none of its plugins.
#[test]
fn test_raw_mode_runs_no_auto_plugins() {
    let body = "\
2024-01-02 * \"x\"
  Assets:A  1 USD
  Assets:B -1 USD
";
    let options = LoadOptions {
        auto_accounts: true,
        ..LoadOptions::default()
    };
    let dir = tempfile::tempdir().expect("tempdir");
    assert_eq!(
        codes_of(&load_in(dir.path(), RAW, body, &options)),
        ["E1001", "E1001"]
    );
    assert_eq!(
        codes_of(&load_in(dir.path(), DEFAULT, body, &options)),
        Vec::<String>::new()
    );
}

/// What beancount's validation checks still runs in raw mode, on the same
/// directives: the accounts a `balance`, `pad` and `document` name, and
/// duplicate balance assertions. bean-check 3.2.3 in raw mode reports
/// `Invalid reference to unknown account` for `Assets:Z`, `Assets:Y`,
/// `Equity:O` and `Assets:X`, and `Duplicate balance assertion with
/// different amounts`.
#[test]
fn test_raw_mode_still_runs_validation() {
    let body = "\
2024-01-01 open Assets:A
2024-01-03 balance Assets:Z 10 USD
2024-01-03 pad Assets:Y Equity:O
2024-01-03 document Assets:X \"nope.pdf\"
2024-01-04 balance Assets:A 10 USD
2024-01-04 balance Assets:A 20 USD
";
    assert_eq!(
        codes(RAW, body),
        ["E1001", "E1001", "E1001", "E1001", "E2006"]
    );
}

/// An `option "plugin_processing_mode"` in an included file is not applied,
/// as no option there is: bean-check 3.2.3 reports the failing balance of a
/// ledger whose raw mode is set only in an include.
#[test]
fn test_raw_mode_set_in_an_include_is_not_applied() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("sub.beancount"), RAW).expect("write sub");
    let body = "\
include \"sub.beancount\"
2024-01-01 open Assets:A
2024-01-03 balance Assets:A 10 USD
";
    let ledger = load_in(dir.path(), "", body, &LoadOptions::default());
    assert!(
        codes_of(&ledger).contains(&"E2001".to_string()),
        "{:?}",
        codes_of(&ledger)
    );
}
