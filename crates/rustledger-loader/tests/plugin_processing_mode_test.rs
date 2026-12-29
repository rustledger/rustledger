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

// ---------------------------------------------------------------------------
// Declared built-ins (`plugin "beancount.ops.pad"` and the like).
//
// Beancount 3.2.3 runs, in its default mode, `documents`, then the file's
// plugins, then `pad` and `balance`; in raw mode only the file's. A file can
// declare these three by module name: in raw mode that runs the one
// declared, and in the default mode it runs again, its errors reported
// twice. Each expectation below is what bean-check 3.2.3 reported for the
// same ledger and declarations, as rledger's codes.
// ---------------------------------------------------------------------------

/// A `plugin` line declaring each of `plugins`.
fn declare(plugins: &[&str]) -> String {
    plugins
        .iter()
        .map(|p| ["plugin \"", p, "\"\n"].concat())
        .collect()
}

/// `body` under `mode` with `plugins` declared, its error codes sorted.
fn codes_declaring(mode: &str, plugins: &[&str], body: &str) -> Vec<String> {
    codes(mode, &format!("{}{body}", declare(plugins)))
}

const PAD: &str = "beancount.ops.pad";
const BALANCE: &str = "beancount.ops.balance";
const DOCUMENTS: &str = "beancount.ops.documents";

/// Neither mode rejects a built-in's module name (it was E8004), and each
/// mode runs what beancount runs: one failing balance.
#[test]
fn test_declared_builtins_on_a_failing_balance() {
    let body = "2024-01-01 open Assets:A\n2024-01-03 balance Assets:A 10 USD\n";
    for (mode, plugins, expected) in [
        (RAW, vec![PAD], vec![]),
        (RAW, vec![BALANCE], vec!["E2001"]),
        (RAW, vec![DOCUMENTS], vec![]),
        (RAW, vec![PAD, BALANCE], vec!["E2001"]),
        (DEFAULT, vec![PAD], vec!["E2001"]),
        // The default `balance` and the declared one: reported twice.
        (DEFAULT, vec![BALANCE], vec!["E2001", "E2001"]),
        (DEFAULT, vec![DOCUMENTS], vec!["E2001"]),
    ] {
        assert_eq!(
            codes_declaring(mode, &plugins, body),
            expected,
            "{mode}{plugins:?}"
        );
    }
}

/// A pad with no balance after it: `Unused Pad entry` once per `pad` run.
#[test]
fn test_declared_builtins_on_an_unused_pad() {
    let body = "\
2024-01-01 open Assets:A
2024-01-01 open Equity:O
2024-01-02 pad Assets:A Equity:O
";
    let e2003 = |n| vec!["E2003".to_string(); n];
    assert_eq!(codes_declaring(RAW, &[PAD], body), e2003(1));
    assert_eq!(codes_declaring(RAW, &[BALANCE], body), e2003(0));
    assert_eq!(codes_declaring(RAW, &[DOCUMENTS], body), e2003(0));
    assert_eq!(codes_declaring(DEFAULT, &[PAD], body), e2003(2));
    assert_eq!(codes_declaring(DEFAULT, &[BALANCE], body), e2003(1));
    assert_eq!(codes_declaring(DEFAULT, &[DOCUMENTS], body), e2003(1));
}

/// A pad and two balances after it. A `pad` run after the first finds the
/// balance it served already met and reports the pad unused; a `balance`
/// run before the first `pad` run compares the unpadded account.
#[test]
fn test_declared_builtins_on_a_pad_and_its_balances() {
    let body = "\
2024-01-01 open Assets:A
2024-01-01 open Equity:O
2024-01-02 pad Assets:A Equity:O
2024-01-03 balance Assets:A 10 USD
2024-01-04 balance Assets:A 20 USD
";
    let dir = tempfile::tempdir().expect("tempdir");
    let run = |mode: &str, plugins: &[&str]| {
        load_in(
            dir.path(),
            mode,
            &format!("{}{body}", declare(plugins)),
            &LoadOptions::default(),
        )
    };
    // What each failing balance says it found, in order.
    let failures = |ledger: &Ledger| -> Vec<String> {
        ledger
            .errors
            .iter()
            .filter(|e| e.code == "E2001")
            .map(|e| {
                let got = e.message.split("got ").nth(1).unwrap_or_default();
                // What it found, without how far off that is (#3497).
                let got = got.split(" (").next().unwrap_or_default();
                let expected = e.message.split("expected ").nth(1).unwrap_or_default();
                format!("{} / {got}", expected.split(',').next().unwrap_or_default())
            })
            .collect()
    };

    // Raw, `pad` only: padded, nothing compared.
    let ledger = run(RAW, &[PAD]);
    assert_eq!(codes_of(&ledger), Vec::<String>::new());
    // Raw, `balance` only: both balances against the unpadded 0 USD.
    let ledger = run(RAW, &[BALANCE]);
    assert_eq!(failures(&ledger), ["10 USD / 0 USD", "20 USD / 0 USD"]);
    // Raw, `pad` then `balance`: as the default mode.
    let ledger = run(RAW, &[PAD, BALANCE]);
    assert_eq!(failures(&ledger), ["20 USD / 10 USD"]);
    // Raw, `balance` before `pad`: compared unpadded, then padded.
    let ledger = run(RAW, &[BALANCE, PAD]);
    assert_eq!(codes_of(&ledger), ["E2001", "E2001"]);
    assert_eq!(failures(&ledger), ["10 USD / 0 USD", "20 USD / 0 USD"]);
    // Default, `pad` again: the second run reports the pad unused.
    let ledger = run(DEFAULT, &[PAD]);
    assert_eq!(codes_of(&ledger), ["E2001", "E2003"]);
    // Default, `balance` again: the declared one runs before the default
    // `pad`, so it compares unpadded; the default one padded.
    let ledger = run(DEFAULT, &[BALANCE]);
    assert_eq!(
        failures(&ledger),
        ["10 USD / 0 USD", "20 USD / 0 USD", "20 USD / 10 USD"]
    );
    let ledger = run(DEFAULT, &[DOCUMENTS]);
    assert_eq!(codes_of(&ledger), ["E2001"]);
}

/// Padding a lot held at cost: `Attempt to pad an entry with cost` is the
/// `pad` plugin's, once however many times it runs.
#[test]
fn test_declared_builtins_on_a_pad_at_cost() {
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
    let strings =
        |codes: &[&str]| -> Vec<String> { codes.iter().map(ToString::to_string).collect() };
    assert_eq!(codes_declaring(RAW, &[PAD], body), strings(&["E2005"]));
    assert_eq!(codes_declaring(RAW, &[BALANCE], body), strings(&["E2001"]));
    assert_eq!(codes_declaring(RAW, &[DOCUMENTS], body), strings(&[]));
    assert_eq!(
        codes_declaring(DEFAULT, &[PAD], body),
        strings(&["E2003", "E2005"])
    );
    assert_eq!(
        codes_declaring(DEFAULT, &[BALANCE], body),
        strings(&["E2001", "E2005"])
    );
    assert_eq!(
        codes_declaring(DEFAULT, &[DOCUMENTS], body),
        strings(&["E2005"])
    );
}

/// A `document` whose file does not exist: `File does not exist` once per
/// `documents` run.
#[test]
fn test_declared_builtins_on_a_missing_document() {
    let body = "\
2024-01-01 open Assets:A
2024-01-02 document Assets:A \"nonexistent.pdf\"
";
    let e8001 = |n| vec!["E8001".to_string(); n];
    assert_eq!(codes_declaring(RAW, &[PAD], body), e8001(0));
    assert_eq!(codes_declaring(RAW, &[BALANCE], body), e8001(0));
    assert_eq!(codes_declaring(RAW, &[DOCUMENTS], body), e8001(1));
    assert_eq!(codes_declaring(DEFAULT, &[PAD], body), e8001(1));
    assert_eq!(codes_declaring(DEFAULT, &[BALANCE], body), e8001(1));
    assert_eq!(codes_declaring(DEFAULT, &[DOCUMENTS], body), e8001(2));
}

/// `option "documents"` discovery, run by the `documents` plugin: a raw
/// ledger declaring it discovers the file. Declared again in the default
/// mode, beancount 3.2.3 adds the file a second time; rledger's discovery
/// skips a file a `document` already names, so it adds it once (a
/// deliberate difference).
#[test]
fn test_declared_documents_discovers_documents() {
    let documents = |mode, plugins: &str| {
        let dir = tempfile::tempdir().expect("tempdir");
        let account_dir = dir.path().join("docs/Assets/A");
        std::fs::create_dir_all(&account_dir).expect("docs dir");
        std::fs::write(account_dir.join("2024-01-05.stmt.pdf"), "").expect("doc");
        let body = format!("{plugins}option \"documents\" \"docs\"\n2024-01-01 open Assets:A\n");
        let ledger = load_in(dir.path(), mode, &body, &LoadOptions::default());
        assert_eq!(codes_of(&ledger), Vec::<String>::new());
        ledger
            .directives
            .iter()
            .filter(|d| matches!(d.value, rustledger_core::Directive::Document(_)))
            .count()
    };
    let declared = "plugin \"beancount.ops.documents\"\n";
    assert_eq!(documents(RAW, declared), 1);
    assert_eq!(documents(RAW, "plugin \"beancount.ops.pad\"\n"), 0);
    assert_eq!(documents(DEFAULT, declared), 1);
}

/// A built-in given a config: beancount fails to apply it (its functions
/// take none), reports `Error applying plugin`, and does not run it.
#[test]
fn test_declared_builtin_with_a_config_is_not_run() {
    let body = "\
plugin \"beancount.ops.balance\" \"cfg\"
2024-01-01 open Assets:A
2024-01-03 balance Assets:A 10 USD
";
    assert_eq!(codes(RAW, body), ["PLUGIN"]);
    assert_eq!(codes(DEFAULT, body), ["E2001", "PLUGIN"]);
}

/// The balance views follow the mode (#3239): a raw ledger's pads insert
/// nothing, as `bean-query` 3.2.3 shows no padding for it, unless the file
/// declares `beancount.ops.pad`.
#[test]
fn test_balance_view_follows_the_mode() {
    let body = "\
2024-01-01 open Assets:A
2024-01-01 open Equity:O
2024-01-02 pad Assets:A Equity:O
2024-01-03 balance Assets:A 10 USD
";
    let synths = |mode: &str, plugins: &str| {
        let dir = tempfile::tempdir().expect("tempdir");
        let ledger = load_in(
            dir.path(),
            mode,
            &format!("{plugins}{body}"),
            &LoadOptions::default(),
        );
        ledger
            .balance_view()
            .iter()
            .filter(|d| {
                matches!(d, rustledger_core::Directive::Transaction(t)
                    if rustledger_booking::is_synthesized_pad(t))
            })
            .count()
    };
    assert_eq!(synths(RAW, ""), 0);
    assert_eq!(synths(RAW, "plugin \"beancount.ops.pad\"\n"), 1);
    assert_eq!(synths(RAW, "plugin \"beancount.ops.balance\"\n"), 0);
    assert_eq!(synths(DEFAULT, ""), 1);
}
