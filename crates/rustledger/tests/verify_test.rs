//! `rledger verify` (experimental, #3399) on the fake fixture in
//! `tests/fixtures/verify/`: one account per scenario, each report pinned
//! exactly, plus the read-only guarantee.
//!
//! The fixture is fake data built on the fake `SimpleFIN` dataset copied into
//! `tests/fixtures/verify/simplefin/`.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::SystemTime;

fn fixture_dir() -> PathBuf {
    common::test_fixtures_dir().join("verify")
}

fn verify_in(dir: &Path, args: &[&str]) -> Output {
    Command::new(common::rledger_binary())
        .arg("verify")
        .arg(dir.join("ledger.beancount"))
        .args(args)
        .output()
        .expect("run rledger verify")
}

fn verify(args: &[&str]) -> Output {
    verify_in(&fixture_dir(), args)
}

/// stdout of a run expected to exit `code`.
fn stdout(output: &Output, code: i32) -> String {
    assert_eq!(
        output.status.code(),
        Some(code),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout.clone()).expect("utf-8 stdout")
}

/// The JSON report for one account, which must exit `code`.
fn account_json(account: &str, extra: &[&str], code: i32) -> String {
    let mut args = vec!["--account", account, "-f", "json"];
    args.extend_from_slice(extra);
    stdout(&verify(&args), code)
}

#[test]
fn test_verify_clean_card_statement_settles() {
    // October is already settled (its entries carry its link); November
    // settles: every line matches, including a boundary purchase made on
    // October 31 and posted November 1, and a line one day off its entry.
    insta::assert_snapshot!(
        "verify_clean_json",
        account_json("Liabilities:Card:Cashback", &[], 0)
    );
}

#[test]
fn test_verify_clean_card_statement_text() {
    let out = stdout(&verify(&["--account", "Liabilities:Card:Cashback"]), 0);
    insta::assert_snapshot!("verify_clean_text", out);
}

#[test]
fn test_verify_missing_and_extra_entry() {
    insta::assert_snapshot!(
        "verify_mismatch_json",
        account_json("Liabilities:Card:Travel", &[], 1)
    );
}

#[test]
fn test_verify_missing_and_extra_entry_text() {
    let out = stdout(&verify(&["--account", "Liabilities:Card:Travel"]), 1);
    insta::assert_snapshot!("verify_mismatch_text", out);
}

#[test]
fn test_verify_ambiguous_same_day_pair() {
    insta::assert_snapshot!(
        "verify_ambiguous_json",
        account_json("Liabilities:Card:Rewards", &[], 1)
    );
}

#[test]
fn test_verify_mirror_transaction_is_extra() {
    // Fake SimpleFIN scenario 05: the feed copies a checking wire onto the
    // linked savings account under its own id; the savings statement does
    // not list it.
    insta::assert_snapshot!(
        "verify_mirror_json",
        account_json("Assets:Business:Savings", &[], 1)
    );
}

#[test]
fn test_verify_wrong_sign_fails_balance() {
    // Fake SimpleFIN scenario 06: an institution that reports charges as
    // positive, imported without inverting: no line matches and the
    // statement balance fails.
    insta::assert_snapshot!(
        "verify_wrong_sign_json",
        account_json("Liabilities:Card:Inverted", &[], 1)
    );
}

#[test]
fn test_verify_multi_currency_statement() {
    // Decision 21: one statement in USD and EUR, matched and balanced per
    // currency; a conversion's two legs are both statement lines.
    insta::assert_snapshot!(
        "verify_multi_currency_json",
        account_json("Assets:Bank:Multi", &[], 0)
    );
}

#[test]
fn test_verify_brokerage_statement_by_units() {
    // Decisions 13 and 21: USD cash and two securities, each checked by
    // units, never cost; a buy's cash and security legs are both lines.
    insta::assert_snapshot!(
        "verify_brokerage_json",
        account_json("Assets:Broker", &[], 0)
    );
}

#[test]
fn test_verify_posting_not_covered_fails() {
    // Decision 21: a EUR posting against a USD-only statement is reported
    // and fails, never ignored.
    insta::assert_snapshot!(
        "verify_not_covered_json",
        account_json("Liabilities:Card:Foreign", &[], 1)
    );
}

#[test]
fn test_verify_account_id_mismatch_is_an_error() {
    // Decision 22: the statement names another account id than the
    // account's `simplefin-id:`.
    insta::assert_snapshot!(
        "verify_account_id_mismatch_json",
        account_json("Assets:Bank:Wrongid", &[], 1)
    );
}

#[test]
fn test_verify_account_id_check_skipped_without_ids() {
    // Decision 22: a hand-written statement with no id, on an account with
    // none: the check is skipped and the report says so.
    insta::assert_snapshot!(
        "verify_account_id_skipped_json",
        account_json("Assets:Bank:Paper", &[], 0)
    );
}

#[test]
fn test_verify_custom_form_statements() {
    // Decision 51: statements declared by `custom "rledger-statement"`, no
    // `document`. October is settled, November verifies, and the chain runs
    // across both. October's PDF is present; November's is absent, which is
    // reported, not failed.
    insta::assert_snapshot!(
        "verify_custom_form_json",
        account_json("Liabilities:Card:Generated", &[], 0)
    );
}

#[test]
fn test_verify_warns_about_a_statement_beancount_may_discover_twice() {
    // Decision 57: a statement `document` whose file lies inside the
    // `option "documents"` folder. A warning, not a failure.
    let dir = common::test_fixtures_dir().join("verify-documents-option");
    let out = stdout(&verify_in(&dir, &["-f", "json"]), 0);
    insta::assert_snapshot!("verify_documents_option_json", out);
    let text = stdout(&verify_in(&dir, &[]), 0);
    assert!(
        text.contains("lies inside an `option \"documents\"` folder")
            && text.contains("move the file out of that folder"),
        "{text}"
    );
}

#[test]
fn test_verify_balance_only_statement() {
    insta::assert_snapshot!(
        "verify_balance_only_json",
        account_json("Assets:Bank:Savings", &[], 0)
    );
}

#[test]
fn test_verify_transfer_settles_on_each_account() {
    // The card payments and the transfer to savings are matched on the
    // checking statement; the same entries settle the card and savings
    // statements (see the clean and balance-only reports).
    insta::assert_snapshot!(
        "verify_transfer_json",
        account_json("Assets:Bank:Checking", &[], 0)
    );
}

#[test]
fn test_verify_chain_gap() {
    insta::assert_snapshot!(
        "verify_chain_gap_json",
        account_json("Assets:Bank:HolidayClub", &[], 1)
    );
}

#[test]
fn test_verify_opening_balance_mismatch() {
    insta::assert_snapshot!(
        "verify_opening_mismatch_json",
        account_json("Liabilities:Loan:Auto", &[], 1)
    );
}

#[test]
fn test_verify_feed_gap() {
    let feed = fixture_dir().join("simplefin");
    let feed = feed.to_str().expect("utf-8 path");
    insta::assert_snapshot!(
        "verify_feed_gap_json",
        account_json("Assets:Bank:ShareSavings", &["--feed", feed], 0)
    );
}

#[test]
fn test_verify_feed_window_is_each_accounts_own() {
    // The feed's earliest transaction anywhere is 2026-11-12, but this
    // account's own is 2026-12-01: its gap runs to 2026-11-30, not
    // 2026-11-11 (preview finding 2).
    let feed = fixture_dir().join("simplefin");
    let out = account_json(
        "Assets:Bank:ShareSavings",
        &["--feed", feed.to_str().expect("utf-8 path")],
        0,
    );
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    assert_eq!(report["feed_start"], "2026-11-12");
    let check = &report["accounts"][0]["feed"];
    assert_eq!(check["status"], "gap");
    assert_eq!(
        (&check["from"], &check["to"]),
        (&"2026-11-01".into(), &"2026-11-30".into())
    );
    assert_eq!(check["window"]["start"], "2026-12-01");
    assert_eq!(check["window"]["source"], "earliest-transaction");
}

#[test]
fn test_verify_feed_account_without_transactions_is_reported_not_failed() {
    // Decision 26: the brokerage account is mapped to a feed account with no
    // transactions. Its gap cannot be bounded, which is reported, but with
    // its statement verifying the run exits 0.
    let feed = fixture_dir().join("simplefin");
    let feed = feed.to_str().expect("utf-8 path");
    let out = account_json("Assets:Broker", &["--feed", feed], 0);
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    assert_eq!(report["accounts"][0]["feed"]["status"], "no-transactions");
    assert_eq!(report["ok"], true);
    let text = stdout(&verify(&["--account", "Assets:Broker", "--feed", feed]), 0);
    assert!(
        text.contains("feed: no transactions in feed; gap cannot be bounded"),
        "{text}"
    );
}

#[test]
fn test_verify_feed_inferred_gap_warns_not_fails() {
    // Decision 26: the account's window is inferred from its earliest feed
    // transaction, which only says when the account was first active in the
    // feed, so the gap it leaves is a warning: the account still verifies
    // and the run exits 0. (Only a gap from a recorded request window fails;
    // no feed shape records one yet, so that case is pinned in
    // `rustledger-ops`.)
    let feed = fixture_dir().join("simplefin");
    let feed = feed.to_str().expect("utf-8 path");
    let text = stdout(
        &verify(&["--account", "Assets:Bank:ShareSavings", "--feed", feed]),
        0,
    );
    assert!(
        text.contains("feed: warning: possible gap 2026-11-01..2026-11-30"),
        "{text}"
    );
    let out = account_json("Assets:Bank:ShareSavings", &["--feed", feed], 0);
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    let account = &report["accounts"][0];
    assert_eq!(account["feed"]["status"], "gap");
    assert_eq!(account["feed"]["window"]["source"], "earliest-transaction");
    assert_eq!(account["ok"], true);
    assert!(
        account["statements"]
            .as_array()
            .expect("statements")
            .iter()
            .all(|s| s["would_settle"] == true),
        "statements settle: {account}"
    );
    assert!(account["chain"].as_array().expect("chain").is_empty());
}

#[test]
fn test_verify_near_miss_is_hinted_not_matched() {
    // Preview finding 6: a line 5 days before its entry, past the 3-day
    // tolerance, stays missing and extra, with a hint pairing them.
    insta::assert_snapshot!(
        "verify_near_miss_json",
        account_json("Liabilities:Card:Late", &[], 1)
    );
    let text = stdout(&verify(&["--account", "Liabilities:Card:Late"]), 1);
    insta::assert_snapshot!("verify_near_miss_text", text);
}

#[test]
fn test_verify_feed_reaching_last_statement_is_ok() {
    let feed = fixture_dir().join("simplefin");
    let out = account_json(
        "Liabilities:Card:Cashback",
        &["--feed", feed.to_str().expect("utf-8 path")],
        0,
    );
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    assert_eq!(report["feed_start"], "2026-11-12");
    assert_eq!(report["accounts"][0]["feed"]["status"], "covered");
}

#[test]
fn test_verify_whole_ledger_text() {
    let feed = fixture_dir().join("simplefin");
    let out = stdout(&verify(&["--feed", feed.to_str().expect("utf-8 path")]), 1);
    insta::assert_snapshot!("verify_whole_ledger_text", out);
}

#[test]
fn test_verify_date_tolerance_flag() {
    // The Cloudnet line is dated one day before its entry, on the entry's
    // purchase date: it matches even with no tolerance, by the purchase
    // date (decision 27).
    let out = account_json("Liabilities:Card:Cashback", &["--date-tolerance", "0"], 0);
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    assert_eq!(report["date_tolerance_days"], 0);
    // The near-miss line is 5 days from both dates of its entry: missing
    // and extra at the default tolerance, matched at 5.
    let out = account_json("Liabilities:Card:Late", &[], 1);
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    let november = &report["accounts"][0]["statements"][0];
    assert_eq!(november["missing"][0]["description"], "CORNER GROCER");
    assert_eq!(november["extra"][0]["description"], "Corner Grocer");
    let out = account_json("Liabilities:Card:Late", &["--date-tolerance", "5"], 0);
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    assert_eq!(report["accounts"][0]["statements"][0]["would_settle"], true);
}

#[test]
fn test_verify_statement_flag_by_period() {
    // A copy of the travel statement outside the ledger's directory is
    // matched to its document by period and read in its place; only that
    // statement's account is verified.
    let dir = tempfile::tempdir().expect("tempdir");
    let src = std::fs::read_to_string(fixture_dir().join("statements/travel-2026-11.json"))
        .expect("read record");
    let path = dir.path().join("travel.json");
    std::fs::write(&path, src).expect("write record");
    let path = path.to_str().expect("utf-8");
    // Sixteen statements cover November: the period alone does not say which.
    let output = verify(&["--statement", path]);
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("16 statements cover 2026-11-01 to 2026-11-30; choose one with --account"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let out = stdout(
        &verify(&[
            "--statement",
            path,
            "--account",
            "Liabilities:Card:Travel",
            "-f",
            "json",
        ]),
        1,
    );
    let report: serde_json::Value = serde_json::from_str(&out).expect("json");
    assert_eq!(report["accounts"].as_array().map(Vec::len), Some(1));
    assert_eq!(report["accounts"][0]["account"], "Liabilities:Card:Travel");
    assert_eq!(
        report["accounts"][0]["statements"][0]["missing"][0]["description"],
        "SKYWAY AIRLINES"
    );
}

#[test]
fn test_verify_statement_flag_unsupported_type() {
    let dir = tempfile::tempdir().expect("tempdir");
    let pdf = dir.path().join("card-2026-11.pdf");
    std::fs::write(&pdf, b"%PDF-1.4 fake").expect("write pdf");
    let output = verify(&["--statement", pdf.to_str().expect("utf-8")]);
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("unsupported statement file type: PDF"),
        "{stderr}"
    );
}

#[test]
fn test_verify_unknown_account_is_an_error() {
    let output = verify(&["--account", "Assets:Nowhere"]);
    assert_eq!(output.status.code(), Some(2));
}

#[test]
fn test_verify_missing_ledger_exits_two() {
    let output = Command::new(common::rledger_binary())
        .args(["verify", "no-such-ledger.beancount"])
        .output()
        .expect("run rledger verify");
    assert_eq!(output.status.code(), Some(2));
}

/// Every file under `dir`: its bytes and modification time.
fn tree_state(dir: &Path) -> BTreeMap<PathBuf, (Vec<u8>, SystemTime)> {
    let mut out = BTreeMap::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for entry in std::fs::read_dir(&d).expect("read dir") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                stack.push(path);
            } else {
                let meta = std::fs::metadata(&path).expect("metadata");
                out.insert(
                    path.clone(),
                    (
                        std::fs::read(&path).expect("read"),
                        meta.modified().expect("mtime"),
                    ),
                );
            }
        }
    }
    out
}

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("mkdir");
    for entry in std::fs::read_dir(from).expect("read dir") {
        let path = entry.expect("dir entry").path();
        let target = to.join(path.file_name().expect("name"));
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            std::fs::copy(&path, &target).expect("copy");
        }
    }
}

#[test]
fn test_verify_writes_nothing() {
    let dir = tempfile::tempdir().expect("tempdir");
    let ledger_dir = dir.path().join("ledger");
    copy_tree(&fixture_dir(), &ledger_dir);
    // An empty home, config and cache: anything verify wrote there (a parse
    // cache, a config file) would show up.
    let home = dir.path().join("home");
    std::fs::create_dir_all(&home).expect("mkdir home");
    let before = tree_state(dir.path());

    let feed = ledger_dir.join("simplefin");
    let statement = ledger_dir.join("statements/cashback-2026-11.json");
    for args in [
        vec!["-f", "json"],
        vec!["-f", "text"],
        vec![
            "--statement",
            statement.to_str().expect("utf-8"),
            "--feed",
            feed.to_str().expect("utf-8"),
        ],
    ] {
        let output = Command::new(common::rledger_binary())
            .arg("verify")
            .arg(ledger_dir.join("ledger.beancount"))
            .args(&args)
            .env("HOME", &home)
            .env("XDG_CACHE_HOME", home.join(".cache"))
            .env("XDG_CONFIG_HOME", home.join(".config"))
            .output()
            .expect("run rledger verify");
        assert!(
            matches!(output.status.code(), Some(0 | 1)),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    assert_eq!(
        tree_state(dir.path()),
        before,
        "verify changed, created or removed a file"
    );
}

/// A one-statement ledger in `dir`: one entry of `posted` USD on an FX
/// account, a balance-only statement and its closing assertion of 100.00.
fn tolerance_ledger(dir: &Path, posted: &str) -> PathBuf {
    std::fs::create_dir_all(dir.join("statements")).expect("mkdir");
    std::fs::write(
        dir.join("statements/wise-2026-11.json"),
        r#"{
  "version": "rustledger-record/0.1-draft",
  "kind": "statement",
  "account": {"source": "manual", "account": "wise"},
  "period": {"start": "2026-11-01", "end": "2026-11-30"},
  "opening_balance": {"amount": "0.00", "currency": "USD"},
  "closing_balance": {"amount": "100.00", "currency": "USD"}
}
"#,
    )
    .expect("write record");
    let ledger = dir.join("ledger.beancount");
    std::fs::write(
        &ledger,
        format!(
            "2026-01-01 open Assets:Wise USD\n\
             2026-01-01 open Income:Transfers\n\n\
             2026-11-10 * \"FX transfer in\"\n  \
               Assets:Wise  {posted} USD\n  \
               Income:Transfers\n\n\
             2026-11-30 document Assets:Wise \"statements/wise-2026-11.json\" ^stmt-wise-2026-11\n  \
               rledger-statement-start: 2026-11-01\n\n\
             2026-12-01 balance Assets:Wise  100.00 USD\n  \
               rledger-statement: \"stmt-wise-2026-11\"\n"
        ),
    )
    .expect("write ledger");
    ledger
}

/// `check` and `verify` on the same closing balance: whether each accepts it.
fn check_and_verify_accept(posted: &str) -> (bool, bool) {
    let dir = tempfile::tempdir().expect("tempdir");
    let ledger = tolerance_ledger(dir.path(), posted);
    let check = Command::new(common::rledger_binary())
        .args(["check", "--no-cache"])
        .arg(&ledger)
        .output()
        .expect("run rledger check");
    let verify = verify_in(dir.path(), &["-f", "json"]);
    let report: serde_json::Value = serde_json::from_slice(&verify.stdout).expect("verify json");
    let holds = report["accounts"][0]["statements"][0]["balances"][0]["holds"]
        .as_bool()
        .expect("holds");
    assert_eq!(
        holds,
        verify.status.success(),
        "the run's exit follows the balance here: {report}"
    );
    (check.status.success(), holds)
}

#[test]
fn test_verify_balance_tolerance_agrees_with_check_on_extra_precision() {
    // A four-decimal FX amount 0.0049 away from the 2-decimal statement:
    // `check` accepts the assertion, so `verify` must too.
    assert_eq!(check_and_verify_accept("100.0049"), (true, true));
}

#[test]
fn test_verify_balance_tolerance_agrees_with_check_at_the_boundary() {
    // Beancount's tolerance for a 2-decimal `balance` is 0.01, inclusive:
    // 0.01 off is accepted by both, 0.02 off is rejected by both.
    assert_eq!(check_and_verify_accept("100.01"), (true, true));
    assert_eq!(check_and_verify_accept("100.02"), (false, false));
}
