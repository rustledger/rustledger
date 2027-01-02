//! CLI command integration tests.
//!
//! Tests for rledger check, rledger query, rledger format, rledger doctor, and rledger report.

mod common;

use std::path::PathBuf;
use std::process::Command;

use common::test_fixtures_dir;

// =============================================================================
// rledger check tests
// =============================================================================

#[test]
fn test_check_version() {
    let output = Command::new(common::rledger_binary())
        .args(["check", "--version"])
        .output()
        .expect("Failed to run rledger check --version");

    assert!(output.status.success(), "Version should succeed");
    let stdout = String::from_utf8_lossy(&output.stdout);
    // Version output should contain a version number
    assert!(
        stdout.chars().any(|c| c.is_ascii_digit()) || stdout.contains('.'),
        "Version output should contain version info: {stdout}"
    );
}

#[test]
fn test_check_help() {
    let output = Command::new(common::rledger_binary())
        .args(["check", "--help"])
        .output()
        .expect("Failed to run rledger check --help");

    assert!(output.status.success(), "Help should succeed");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("Usage") || stdout.contains("usage"),
        "Help should show usage"
    );
}

#[test]
fn test_check_valid_file() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("check")
        .arg(&path)
        .output()
        .expect("Failed to run rledger check");

    assert!(output.status.success(), "Valid file should pass check");
}

#[test]
fn test_check_nonexistent_file() {
    let output = Command::new(common::rledger_binary())
        .args(["check", "/nonexistent/file.beancount"])
        .output()
        .expect("Failed to run rledger check");

    assert!(
        !output.status.success(),
        "Nonexistent file should fail check"
    );
}

/// #3240: a ledger file that does not exist exits 2, the code for a command
/// that could not run on its input, with the same message in every command.
/// `query`, `report`, `doctor` and `price` exited 1 where `check` and
/// `format` exited 2.
#[test]
fn test_missing_input_file_exits_2_in_every_command() {
    let dir = tempfile::tempdir().expect("tempdir");
    let missing = dir.path().join("nofile.beancount");
    let missing = missing.to_str().expect("utf-8 path");
    let commands: &[&[&str]] = &[
        &["check", missing],
        &["format", missing],
        &["query", missing, "SELECT 1"],
        &["report", missing, "balances"],
        &["doctor", "stats", missing],
        &["doctor", "lex", missing],
        &["doctor", "roundtrip", missing],
        &["price", "--dry-run", "-f", missing],
    ];
    for args in commands {
        let output = Command::new(common::rledger_binary())
            .args(*args)
            .env("RLEDGER_CONFIG_DIR", dir.path())
            .current_dir(dir.path())
            .output()
            .expect("run rledger");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{args:?}: {stderr}");
        assert!(
            stderr.contains(&format!("file not found: {missing}")),
            "{args:?}: {stderr}"
        );
    }

    // No FILE and no configured default is a usage error, 2, in `query` as
    // in `check` and `report`; `query` exited 1.
    for command in ["check", "query", "report"] {
        let output = Command::new(common::rledger_binary())
            .arg(command)
            .env("RLEDGER_CONFIG_DIR", dir.path())
            .current_dir(dir.path())
            .output()
            .expect("run rledger");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{command}: {stderr}");
        assert!(stderr.contains("FILE is required"), "{command}: {stderr}");
    }
}

/// #3240: `--generate-completions`, which exists for the `bean-*` wrappers,
/// is hidden from every subcommand's `--help`; `price` listed it.
#[test]
fn test_generate_completions_hidden_from_every_help() {
    for command in [
        "check", "query", "format", "report", "doctor", "extract", "price",
    ] {
        let output = Command::new(common::rledger_binary())
            .args([command, "--help"])
            .output()
            .expect("run rledger --help");
        assert!(output.status.success(), "{command} --help");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            !stdout.contains("--generate-completions"),
            "{command} --help lists --generate-completions:\n{stdout}"
        );
    }
}

#[test]
fn test_check_json_output() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    // `check` has no `--json` flag; JSON is `--format json`.
    let output = Command::new(common::rledger_binary())
        .args(["check", "--format", "json", "--no-cache"])
        .arg(&path)
        .output()
        .expect("Failed to run rledger check --format json");

    assert!(
        output.status.success(),
        "check --format json on a valid ledger should succeed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("check --format json is not valid JSON ({e}): {stdout}"));
    assert_eq!(
        json["diagnostics"].as_array().map(Vec::len),
        Some(0),
        "a valid ledger has no diagnostics: {json}"
    );
    assert_eq!(json["error_count"], 0, "{json}");
}

/// Regression for issue #736 case 1: an account whose root type is not one
/// of the configured account names (defaults: Assets/Liabilities/Equity/
/// Income/Expenses) must be reported as a parse-phase diagnostic in JSON
/// output. This matches Python beancount, where the lexer itself rejects
/// such account names, and satisfies the pta-standards conformance harness
/// which classifies errors by the `phase` field.
#[test]
fn test_check_invalid_account_root_is_parse_phase() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(tmp.path(), "2024-01-01 open Savings:Emergency\n").expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--format", "json", "--no-cache"])
        .arg(tmp.path())
        .output()
        .expect("Failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value =
        serde_json::from_str(&stdout).expect("check --format json should produce valid JSON");

    let diagnostics = json["diagnostics"]
        .as_array()
        .expect("diagnostics array missing");
    let e1005 = diagnostics
        .iter()
        .find(|d| d["code"] == "E1005")
        .expect("expected E1005 diagnostic for Savings:Emergency");

    assert_eq!(
        e1005["phase"], "parse",
        "E1005 must be phase=parse for conformance compatibility, got: {e1005}"
    );
    assert_eq!(
        json["parse_error_count"], 1,
        "parse_error_count should include E1005; got json: {json}"
    );
    assert_eq!(
        json["validate_error_count"], 0,
        "validate_error_count should not include E1005; got json: {json}"
    );
}

/// #3497: a failed balance assertion says how far off it is, as beancount's
/// `Balance failed ... (5000.00 too little)` does, with `render_commas` on
/// or off (beancount's message renders no commas, and neither does ours).
#[test]
fn test_check_balance_failed_message_shows_difference() {
    let rledger = common::rledger_binary();
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    for commas in ["TRUE", "FALSE"] {
        let path = tmp_dir.path().join(format!("commas-{commas}.beancount"));
        std::fs::write(
            &path,
            format!(
                "option \"render_commas\" \"{commas}\"\n\
                 2020-01-01 open Assets:Bank\n\
                 2020-01-01 open Equity:Opening\n\
                 2020-01-02 * \"x\"\n  Assets:Bank  145000.00 USD\n  Equity:Opening\n\
                 2020-01-03 balance Assets:Bank 150000.00 USD\n\
                 2020-01-04 balance Assets:Bank 140000 USD\n\
                 2020-01-05 balance Assets:Bank 145000.10 ~ 0.05 USD\n"
            ),
        )
        .expect("write");

        let output = Command::new(&rledger)
            .args(["check", "--format", "json", "--no-cache"])
            .arg(&path)
            .output()
            .expect("Failed to run rledger check");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let json: serde_json::Value =
            serde_json::from_str(&stdout).expect("check --format json should produce valid JSON");
        let messages: Vec<(&str, &str)> = json["diagnostics"]
            .as_array()
            .expect("diagnostics array missing")
            .iter()
            .filter_map(|d| Some((d["code"].as_str()?, d["message"].as_str()?)))
            .collect();
        assert_eq!(
            messages,
            [
                (
                    "E2001",
                    "Balance failed for Assets:Bank: expected 150000.00 USD, \
                     got 145000.00 USD (5000.00 USD too little)"
                ),
                (
                    "E2001",
                    "Balance failed for Assets:Bank: expected 140000 USD, \
                     got 145000.00 USD (5000.00 USD too much)"
                ),
                (
                    "E2002",
                    "Balance exceeds explicit tolerance for Assets:Bank: \
                     expected 145000.10 USD ~ 0.05, got 145000.00 USD (0.10 USD too little)"
                ),
            ],
            "render_commas {commas}: {json}"
        );
    }
}

/// Regression for issue #737: a wildcard reduction `-5 AAPL {}` against an
/// inventory holding lots at different costs must produce exactly one
/// "Ambiguous" diagnostic from the booking engine — not zero (the original
/// silent-accept bug) and not two (the old validator/booking double-report).
///
/// Since #859, the validator no longer re-runs lot matching on pre-booked
/// directives, so the sole reporter is the booking engine (code "E4003", #2631).
#[test]
fn test_check_ambiguous_lot_match_reports_once() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(
        tmp.path(),
        "\
2024-01-01 open Assets:Stock AAPL \"STRICT\"
2024-01-01 open Assets:Cash USD
2024-01-01 open Income:Gains

2024-01-15 * \"Buy lot 1\"
  Assets:Stock 10 AAPL {150 USD}
  Assets:Cash -1500 USD

2024-01-20 * \"Buy lot 2\"
  Assets:Stock 10 AAPL {160 USD}
  Assets:Cash -1600 USD

2024-02-15 * \"Sell - ambiguous\"
  Assets:Stock -5 AAPL {}
  Assets:Cash 800 USD
  Income:Gains
",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--format", "json", "--no-cache"])
        .arg(tmp.path())
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value =
        serde_json::from_str(&stdout).expect("check --format json should produce valid JSON");

    let diagnostics = json["diagnostics"]
        .as_array()
        .expect("diagnostics array missing");
    // The booking engine is the sole reporter of lot-matching errors (#859).
    // The validator no longer re-runs lot matching on unbooked postings. The
    // failure carries its lot-matching code, E4003, as in the LSP (#2631).
    let book_errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d["code"] == "E4003")
        .collect();

    assert_eq!(
        book_errors.len(),
        1,
        "expected exactly one E4003 diagnostic, got {}: {json}",
        book_errors.len()
    );
    let msg = book_errors[0]["message"].as_str().unwrap_or("");
    assert!(
        msg.to_lowercase().contains("ambiguous"),
        "E4003 diagnostic should mention 'ambiguous', got: {msg}"
    );
    assert!(
        !diagnostics.iter().any(|d| d["code"] == "BOOK"),
        "a lot-matching failure is not `BOOK` (#2631): {json}"
    );
}

// =============================================================================
// rledger lint transfers tests
// =============================================================================

#[test]
fn test_lint_transfers_help() {
    let output = Command::new(common::rledger_binary())
        .args(["lint", "transfers", "--help"])
        .output()
        .expect("Failed to run rledger lint transfers --help");
    assert!(output.status.success(), "Help should succeed");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("min-confidence") || stdout.contains("min_confidence"),
        "help should mention --min-confidence flag: {stdout}"
    );
}

#[test]
fn test_lint_transfers_detects_pair_across_files() {
    let dir = tempfile::tempdir().expect("tempdir");
    let checking = dir.path().join("checking.bean");
    let savings = dir.path().join("savings.bean");
    std::fs::write(
        &checking,
        "2024-01-01 open Assets:Checking USD\n\
         \n\
         2024-01-15 * \"Transfer to savings\"\n  \
         Assets:Checking  -500.00 USD\n  \
         Assets:Savings    500.00 USD\n",
    )
    .unwrap();
    std::fs::write(
        &savings,
        "2024-01-01 open Assets:Savings USD\n\
         \n\
         2024-01-15 * \"Transfer from checking\"\n  \
         Assets:Savings    500.00 USD\n  \
         Assets:Checking  -500.00 USD\n",
    )
    .unwrap();

    let output = Command::new(common::rledger_binary())
        .args(["lint", "transfers", "--format", "json"])
        .arg(&checking)
        .arg(&savings)
        .output()
        .expect("Failed to run rledger lint transfers");
    assert!(
        output.status.success(),
        "lint should succeed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("xfer-20240115-"),
        "expected link_name in JSON output, got: {stdout}"
    );
    assert!(
        stdout.contains("\"applied\": false") || stdout.contains("\"applied\":false"),
        "without --apply, JSON should show applied=false: {stdout}"
    );
}

#[test]
fn test_lint_transfers_apply_is_idempotent() {
    let dir = tempfile::tempdir().expect("tempdir");
    let checking = dir.path().join("checking.bean");
    let savings = dir.path().join("savings.bean");
    std::fs::write(
        &checking,
        "2024-01-01 open Assets:Checking USD\n\
         2024-01-15 * \"Transfer to savings\"\n  \
         Assets:Checking  -500.00 USD\n  \
         Assets:Savings    500.00 USD\n",
    )
    .unwrap();
    std::fs::write(
        &savings,
        "2024-01-01 open Assets:Savings USD\n\
         2024-01-15 * \"Transfer from checking\"\n  \
         Assets:Savings    500.00 USD\n  \
         Assets:Checking  -500.00 USD\n",
    )
    .unwrap();

    let bin = common::rledger_binary();
    // First apply.
    let first = Command::new(&bin)
        .args(["lint", "transfers", "--apply"])
        .arg(&checking)
        .arg(&savings)
        .output()
        .expect("first --apply");
    assert!(
        first.status.success(),
        "first --apply must exit 0. stderr: {}",
        String::from_utf8_lossy(&first.stderr)
    );
    let after_first = std::fs::read_to_string(&checking).unwrap();
    assert!(
        after_first.contains("^xfer-20240115-"),
        "first --apply should add link: {after_first}"
    );

    // Second apply must be a no-op.
    let second = Command::new(&bin)
        .args(["lint", "transfers", "--apply"])
        .arg(&checking)
        .arg(&savings)
        .output()
        .expect("second --apply");
    assert!(
        second.status.success(),
        "second --apply must exit 0. stderr: {}",
        String::from_utf8_lossy(&second.stderr)
    );
    let after_second = std::fs::read_to_string(&checking).unwrap();
    assert_eq!(
        after_first, after_second,
        "second --apply must not modify the file (idempotency); got:\n{after_second}"
    );
}

/// A ledger whose plugin and booking failed (#2899): `closed-nonempty`
/// printed "No accounts closed with a non-zero balance." and exited 0. It
/// now refuses with an error and exits 2, as `linked-transit` does.
#[test]
fn test_lint_closed_nonempty_refuses_failed_processing_with_exit_2() {
    let dir = tempfile::tempdir().expect("tempdir");
    let ledger = dir.path().join("main.beancount");
    std::fs::write(
        &ledger,
        "plugin \"no.such.plugin\"\n\
         2024-01-01 open Assets:Cash\n\
         2024-01-01 open Expenses:Food\n\
         2024-01-02 * \"lunch\"\n  \
         Assets:Cash\n  \
         Expenses:Food\n\
         2024-12-31 close Assets:Cash\n",
    )
    .unwrap();
    let output = Command::new(common::rledger_binary())
        .args(["lint", "closed-nonempty"])
        .arg(&ledger)
        .output()
        .expect("run rledger lint closed-nonempty");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "stderr: {stderr}");
    assert!(
        stdout.is_empty(),
        "no report over a failed ledger: {stdout}"
    );
    assert!(
        stderr.starts_with(&format!(
            "error: {}: cannot inspect a ledger whose processing failed: ",
            ledger.display()
        )),
        "{stderr}"
    );
}

/// `lint cross-group` exits 2 with an `error:` line, and prints no report,
/// when it cannot answer: a configuration it refuses, and plugin-inserted
/// transactions that cross groups at a location they share.
#[test]
fn test_lint_cross_group_refusals_exit_2() {
    let dir = tempfile::tempdir().expect("tempdir");
    let ledger = dir.path().join("main.beancount");
    std::fs::write(
        &ledger,
        "plugin \"forecast\"\n\
         2024-01-01 open Assets:UnitA:Cash USD\n\
         2024-01-01 open Assets:UnitB:Cash USD\n\
         2024-01-02 # \"Move [MONTHLY REPEAT 2 TIMES]\"\n  \
         Assets:UnitA:Cash -2 USD\n  \
         Assets:UnitB:Cash 2 USD\n",
    )
    .unwrap();
    for (groups, want) in [
        (
            ["A=Assets:UnitA", "B=Assets:UnitA:Cash"],
            "error: overlapping prefixes Assets:UnitA:Cash (B) and Assets:UnitA (A)\n".to_string(),
        ),
        (
            ["A=Assets:UnitA", "B=Assets:UnitB"],
            format!(
                "error: {}:4: cannot audit transactions touching groups A, B: several \
                 transactions share one source location (a plugin inserted one)\n",
                ledger.display()
            ),
        ),
    ] {
        let output = Command::new(common::rledger_binary())
            .args([
                "lint",
                "cross-group",
                "--group",
                groups[0],
                "--group",
                groups[1],
            ])
            .arg(&ledger)
            .output()
            .expect("run rledger lint cross-group");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{groups:?}: {stderr}");
        assert!(stdout.is_empty(), "{groups:?}: {stdout}");
        assert_eq!(stderr, want, "{groups:?}");
    }
}

/// `transfers --apply` refuses a file with load errors and writes nothing,
/// not even to an input that loaded clean; it exits 2, as every lint does
/// when it cannot answer (#2899).
#[test]
fn test_lint_transfers_apply_refuses_load_errors_and_writes_nothing() {
    let dir = tempfile::tempdir().expect("tempdir");
    let checking = dir.path().join("checking.bean");
    let savings = dir.path().join("savings.bean");
    let checking_text = "2024-01-01 open Assets:Checking USD\n\
         2024-01-15 * \"Transfer to savings\"\n  \
         Assets:Checking  -500.00 USD\n  \
         Assets:Savings    500.00 USD\n";
    let savings_text = "2024-01-01 open Assets:Savings USD\n\
         2024-01-15 * \"Transfer from checking\"\n  \
         Assets:Savings    500.00 USD\n  \
         Assets:Checking  -500.00 USD\n\
         this line is not beancount\n";
    std::fs::write(&checking, checking_text).unwrap();
    std::fs::write(&savings, savings_text).unwrap();
    let bin = common::rledger_binary();

    let output = Command::new(&bin)
        .args(["lint", "transfers", "--apply"])
        .arg(&checking)
        .arg(&savings)
        .output()
        .expect("run rledger lint transfers --apply");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "stderr: {stderr}");
    assert!(
        stderr.contains("cannot inspect source with load errors"),
        "{stderr}"
    );
    assert_eq!(std::fs::read_to_string(&checking).unwrap(), checking_text);
    assert_eq!(std::fs::read_to_string(&savings).unwrap(), savings_text);

    // Read-only, it answers with a warning on stderr.
    let output = Command::new(&bin)
        .args(["lint", "transfers", "-f", "json"])
        .arg(&checking)
        .arg(&savings)
        .output()
        .expect("run rledger lint transfers");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "stderr: {stderr}");
    assert!(
        stderr.starts_with(&format!(
            "warning: {}: has load errors, so findings may be incomplete: ",
            savings.display()
        )),
        "{stderr}"
    );
}

// =============================================================================
// rledger check --lint transfers tests (Phase 2)
// =============================================================================

#[test]
fn test_check_with_lint_unknown_name_rejected_at_parse_time() {
    // ValueEnum should reject typos at clap parse time, not silently no-op.
    let output = Command::new(common::rledger_binary())
        .args(["check", "--lint", "tranfsers", "/tmp/whatever.bean"])
        .output()
        .expect("Failed to run rledger check --lint tranfsers");
    assert!(
        !output.status.success(),
        "unknown lint name must fail at argument parsing"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("tranfsers") || stderr.contains("invalid value"),
        "expected clap to flag the typo, got stderr: {stderr}"
    );
}

#[test]
fn test_check_with_lint_transfers_emits_warning_but_succeeds() {
    let dir = tempfile::tempdir().expect("tempdir");
    let combined = dir.path().join("combined.bean");
    std::fs::write(
        &combined,
        "option \"operating_currency\" \"USD\"\n\
         2024-01-01 open Assets:Checking USD\n\
         2024-01-01 open Assets:Savings USD\n\
         \n\
         2024-01-15 * \"Transfer to savings\"\n  \
         Assets:Checking  -500.00 USD\n  \
         Assets:Savings    500.00 USD\n\
         \n\
         2024-01-15 * \"Transfer from checking\"\n  \
         Assets:Savings    500.00 USD\n  \
         Assets:Checking  -500.00 USD\n",
    )
    .unwrap();

    let output = Command::new(common::rledger_binary())
        .args(["check", "--lint", "transfers", "-f", "json"])
        .arg(&combined)
        .output()
        .expect("Failed to run rledger check --lint transfers");
    assert!(
        output.status.success(),
        "check --lint should still exit 0 — lint is non-fatal. stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("LINT-XFER"),
        "expected LINT-XFER diagnostic, got: {stdout}"
    );
}

/// Two transactions whose first postings are `a` on `Assets:A` and `b` on
/// `Assets:B`, each balanced against its own expense account, so the ledger
/// itself is valid even for amounts near the decimal range (#3457 shapes).
fn transfer_candidate_ledger(a: &str, b: &str, currency: &str) -> String {
    format!(
        "2024-01-01 open Assets:A\n\
         2024-01-01 open Assets:B\n\
         2024-01-01 open Expenses:X\n\
         2024-01-01 open Expenses:Y\n\
         \n\
         2024-01-15 * \"Transfer\"\n  \
         Assets:A  {a} {currency}\n  \
         Expenses:X\n\
         \n\
         2024-01-15 * \"Transfer\"\n  \
         Assets:B  {b} {currency}\n  \
         Expenses:Y\n"
    )
}

/// Run `lint transfers` and `check --lint transfers` on a ledger and assert
/// both exit 0 and report no transfer pair.
fn assert_no_transfer_pair(ledger: &str) {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("ledger.bean");
    std::fs::write(&path, ledger).unwrap();

    let output = Command::new(common::rledger_binary())
        .args(["lint", "transfers", "--format", "json"])
        .arg(&path)
        .output()
        .expect("run rledger lint transfers");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(
        output.status.code(),
        Some(0),
        "lint transfers must exit 0. stdout: {stdout} stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !stdout.contains("xfer-"),
        "lint transfers paired the legs:\n{ledger}\n{stdout}"
    );

    let output = Command::new(common::rledger_binary())
        .args(["check", "--lint", "transfers", "-f", "json"])
        .arg(&path)
        .output()
        .expect("run rledger check --lint transfers");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(
        output.status.code(),
        Some(0),
        "check --lint transfers must exit 0. stdout: {stdout} stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !stdout.contains("LINT-XFER"),
        "check --lint transfers paired the legs:\n{ledger}\n{stdout}"
    );
}

/// Two inflows (or two outflows) are not a transfer (#3457).
#[test]
fn test_lint_transfers_same_sign_legs_not_paired() {
    assert_no_transfer_pair(&transfer_candidate_ledger("0.002", "0.003", "BTC"));
    assert_no_transfer_pair(&transfer_candidate_ledger("-0.002", "-0.003", "BTC"));
}

/// Zero legs are not a transfer (#3457).
#[test]
fn test_lint_transfers_zero_legs_not_paired() {
    assert_no_transfer_pair(&transfer_candidate_ledger("0", "0", "EUR"));
}

/// Legs whose sum overflows mean no pair, not a panic (#3457: exit 101).
#[test]
fn test_lint_transfers_overflowing_legs_do_not_panic() {
    let big = "50000000000000000000000000000";
    assert_no_transfer_pair(&transfer_candidate_ledger(big, big, "USD"));
}

/// The fix keeps real pairs: an outflow and the matching inflow still pair
/// in both commands.
#[test]
fn test_lint_transfers_opposite_legs_still_paired() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("ledger.bean");
    std::fs::write(&path, transfer_candidate_ledger("-0.002", "0.002", "BTC")).unwrap();

    let output = Command::new(common::rledger_binary())
        .args(["lint", "transfers"])
        .arg(&path)
        .output()
        .expect("run rledger lint transfers");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{stdout}");
    assert!(
        stdout.contains("0.002 BTC") && stdout.contains("Assets:A → Assets:B"),
        "expected the A → B pair, got: {stdout}"
    );

    let output = Command::new(common::rledger_binary())
        .args(["check", "--lint", "transfers", "-f", "json"])
        .arg(&path)
        .output()
        .expect("run rledger check --lint transfers");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{stdout}");
    assert!(
        stdout.contains("0.002 BTC Assets:A → Assets:B"),
        "expected LINT-XFER for the A → B pair, got: {stdout}"
    );
}

#[test]
fn test_query_version() {
    let output = Command::new(common::rledger_binary())
        .args(["query", "--version"])
        .output()
        .expect("Failed to run rledger query --version");

    assert!(output.status.success(), "Version should succeed");
}

#[test]
fn test_query_help() {
    let output = Command::new(common::rledger_binary())
        .args(["query", "--help"])
        .output()
        .expect("Failed to run rledger query --help");

    assert!(output.status.success(), "Help should succeed");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("Usage") || stdout.contains("usage"),
        "Help should show usage"
    );
}

#[test]
fn test_query_select_accounts() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("query")
        .arg(&path)
        .arg("SELECT DISTINCT account ORDER BY account")
        .output()
        .expect("Failed to run rledger query");

    assert!(output.status.success(), "Query should succeed");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("Assets") || stdout.contains("Expenses"),
        "Query should return accounts"
    );
}

#[test]
fn test_query_flag_after_query_is_rejected_with_hint() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    // A flag after the (trailing_var_arg) query is captured as a query token;
    // we should fail with an actionable hint, not a cryptic BQL error.
    let output = Command::new(common::rledger_binary())
        .arg("query")
        .arg(&path)
        .arg("SELECT account")
        .arg("--numberify")
        .output()
        .expect("Failed to run rledger query");
    assert!(!output.status.success(), "misplaced flag should error");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("looks like a command-line flag"),
        "expected a misplaced-flag hint, got: {stderr}"
    );

    // A negative number in the query must NOT be mistaken for a flag.
    let ok = Command::new(common::rledger_binary())
        .arg("query")
        .arg(&path)
        .arg("SELECT account WHERE number > -5")
        .output()
        .expect("Failed to run rledger query");
    assert!(
        ok.status.success(),
        "negative number should not be flagged: {}",
        String::from_utf8_lossy(&ok.stderr)
    );

    // Unary negation of a column (`-number`) is valid BQL, not a flag — it must
    // never trip the misplaced-flag hint even when written unquoted.
    let neg = Command::new(common::rledger_binary())
        .arg("query")
        .arg(&path)
        .arg("SELECT")
        .arg("-number")
        .output()
        .expect("Failed to run rledger query");
    assert!(
        !String::from_utf8_lossy(&neg.stderr).contains("looks like a command-line flag"),
        "unary negation '-number' must not be flagged as a CLI flag"
    );
}

#[test]
fn test_query_sum_positions() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("query")
        .arg(&path)
        .arg("SELECT account, SUM(position) GROUP BY account ORDER BY account")
        .output()
        .expect("Failed to run rledger query");

    assert!(output.status.success(), "Query should succeed");
}

#[test]
fn test_query_invalid_syntax() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("query")
        .arg(&path)
        .arg("SELEKT * FROM entries") // Intentional typo
        .output()
        .expect("Failed to run rledger query");

    assert!(!output.status.success(), "Invalid query syntax should fail");
}

#[test]
fn test_query_json_output() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    // `query` has no `--json` flag; JSON is `--format json` (`-f json`).
    let output = Command::new(common::rledger_binary())
        .arg("query")
        .args(["--format", "json"])
        .arg(&path)
        .arg("SELECT account LIMIT 3")
        .output()
        .expect("Failed to run rledger query --format json");

    assert!(
        output.status.success(),
        "query --format json should succeed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("query --format json is not valid JSON ({e}): {stdout}"));
    assert_eq!(json["columns"], serde_json::json!(["account"]), "{json}");
    assert_eq!(json["row_count"], 3, "{json}");
    assert_eq!(
        json["rows"].as_array().map(Vec::len),
        Some(3),
        "LIMIT 3 gives three rows: {json}"
    );
}

// =============================================================================
// rledger format tests
// =============================================================================

#[test]
fn test_format_version() {
    let output = Command::new(common::rledger_binary())
        .args(["format", "--version"])
        .output()
        .expect("Failed to run rledger format --version");

    assert!(output.status.success(), "Version should succeed");
}

#[test]
fn test_format_help() {
    let output = Command::new(common::rledger_binary())
        .args(["format", "--help"])
        .output()
        .expect("Failed to run rledger format --help");

    assert!(output.status.success(), "Help should succeed");
}

#[test]
fn test_format_file() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("format")
        .arg(&path)
        .output()
        .expect("Failed to run rledger format");

    assert!(output.status.success(), "Format should succeed");
    let stdout = String::from_utf8_lossy(&output.stdout);
    // Formatted output should contain some beancount content
    assert!(
        stdout.contains("open") || stdout.contains("2020"),
        "Formatted output should contain beancount content"
    );
}

#[test]
fn test_format_check_mode() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    // --check mode should not modify file, just check if formatting needed
    let output = Command::new(common::rledger_binary())
        .arg("format")
        .arg("--check")
        .arg(&path)
        .output()
        .expect("Failed to run rledger format --check");

    // Either it passes (properly formatted) or fails (needs formatting)
    // Both are valid outcomes for this test
    let _success = output.status.success();
}

// =============================================================================
// rledger doctor tests
// =============================================================================

#[test]
fn test_doctor_version() {
    let output = Command::new(common::rledger_binary())
        .args(["doctor", "--version"])
        .output()
        .expect("Failed to run rledger doctor --version");

    assert!(output.status.success(), "Version should succeed");
}

#[test]
fn test_doctor_help() {
    let output = Command::new(common::rledger_binary())
        .args(["doctor", "--help"])
        .output()
        .expect("Failed to run rledger doctor --help");

    assert!(output.status.success(), "Help should succeed");
}

#[test]
fn test_doctor_missing_open() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("doctor")
        .arg("missing-open")
        .arg(&path)
        .output()
        .expect("Failed to run rledger doctor missing-open");

    // Should succeed even if no missing opens found
    assert!(
        output.status.success(),
        "Doctor missing-open should succeed"
    );
}

#[test]
fn test_doctor_context() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("doctor")
        .arg("context")
        .arg(&path)
        .arg("5") // Line number
        .output()
        .expect("Failed to run rledger doctor context");

    // Context command should work (or report no context at line)
    let _success = output.status.success();
}

// =============================================================================
// rledger report tests
// =============================================================================

#[test]
fn test_report_version() {
    let output = Command::new(common::rledger_binary())
        .args(["report", "--version"])
        .output()
        .expect("Failed to run rledger report --version");

    assert!(output.status.success(), "Version should succeed");
}

#[test]
fn test_report_help() {
    let output = Command::new(common::rledger_binary())
        .args(["report", "--help"])
        .output()
        .expect("Failed to run rledger report --help");

    assert!(output.status.success(), "Help should succeed");
}

#[test]
fn test_report_balances() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("report")
        .arg(&path)
        .arg("balances")
        .output()
        .expect("Failed to run rledger report balances");

    assert!(
        output.status.success(),
        "report balances should succeed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    // Each account line is followed by its balance line.
    let lines: Vec<&str> = stdout.lines().map(str::trim).collect();
    let checking = lines
        .windows(2)
        .find(|w| w[0] == "Assets:Bank:Checking")
        .map(|w| w[1]);
    assert_eq!(
        checking,
        Some("6604.50 USD"),
        "Assets:Bank:Checking balance in:\n{stdout}"
    );
}

#[test]
fn test_report_journal() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("report")
        .arg(&path)
        .arg("journal")
        .output()
        .expect("Failed to run rledger report journal");

    assert!(
        output.status.success(),
        "report journal should succeed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout
            .lines()
            .any(|l| l.trim() == "2020-01-15 * Acme Corp | Salary deposit"),
        "journal lists the salary transaction:\n{stdout}"
    );
}

// =============================================================================
// Error message format tests
// =============================================================================

#[test]
fn test_error_message_includes_line_number() {
    // Create a temp file with a validation error
    let content = r#"
2024-01-01 open Assets:Bank USD

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD  ; Account not opened
  Assets:Bank   -5.00 USD
"#;

    let temp_dir = tempfile::tempdir().expect("create a temp dir");
    let temp_file = temp_dir.path().join("error-line-test.beancount");
    std::fs::write(&temp_file, content).expect("Failed to write temp file");

    let output = Command::new(common::rledger_binary())
        .arg("check")
        .arg(&temp_file)
        .output()
        .expect("Failed to run rledger check");

    assert!(!output.status.success(), "Should have validation error");

    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let combined = format!("{stdout}{stderr}");

    // Error message should include line number
    assert!(
        combined.contains(':') && combined.chars().any(|c| c.is_ascii_digit()),
        "Error should include line number reference"
    );
}

#[test]
fn test_error_message_includes_file_path() {
    let content = r"
2024-01-01 open Assets:Bank USD
2024-01-01 open Assets:Bank USD  ; Duplicate!
";

    let temp_dir = tempfile::tempdir().expect("create a temp dir");
    let temp_file = temp_dir.path().join("error-path-test.beancount");
    std::fs::write(&temp_file, content).expect("Failed to write temp file");

    let output = Command::new(common::rledger_binary())
        .arg("check")
        .arg(&temp_file)
        .output()
        .expect("Failed to run rledger check");

    assert!(!output.status.success(), "Should have validation error");

    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let combined = format!("{stdout}{stderr}");

    // Error message should include file path
    assert!(
        combined.contains("error-path-test.beancount") || combined.contains(".beancount"),
        "Error should reference file path"
    );
}

// =============================================================================
// Plugin tests
// =============================================================================

#[test]
fn test_check_with_native_plugin() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("check")
        .arg("--native-plugin")
        .arg("auto_accounts")
        .arg(&path)
        .output()
        .expect("Failed to run rledger check with plugin");

    assert!(
        output.status.success(),
        "Check with auto_accounts plugin should succeed"
    );
}

#[test]
fn test_check_with_unknown_plugin() {
    let path = test_fixtures_dir().join("valid-ledger.beancount");
    if !path.exists() {
        eprintln!("Skipping: valid-ledger.beancount not found");
        return;
    }

    let output = Command::new(common::rledger_binary())
        .arg("check")
        .arg("--native-plugin")
        .arg("nonexistent_plugin_xyz_12345")
        .arg(&path)
        .output()
        .expect("Failed to run rledger check with unknown plugin");

    // Unknown plugin should either fail or produce a warning/error in output
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");

    // Either fails or shows error/warning about unknown plugin
    let has_plugin_error = !output.status.success()
        || combined.to_lowercase().contains("unknown")
        || combined.to_lowercase().contains("not found")
        || combined.to_lowercase().contains("error");

    assert!(
        has_plugin_error,
        "Unknown plugin should produce an error: {combined}"
    );
}

// ============================================================================
// JSON Output Validity Tests (Issue #780)
// ============================================================================

/// Helper: run `rledger check --format json --no-cache` on inline content,
/// return parsed JSON.
fn check_json(rledger: &std::path::Path, content: &str) -> serde_json::Value {
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(tmp.path(), content).expect("write");

    let output = Command::new(rledger)
        .args(["check", "--format", "json", "--no-cache"])
        .arg(tmp.path())
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);

    // Core assertion: stdout must start with '{' (no plain-text prefix).
    let trimmed = stdout.trim();
    let preview: String = trimmed.chars().take(200).collect();
    assert!(
        trimmed.starts_with('{'),
        "JSON output must start with '{{', got: {preview}"
    );

    let json: serde_json::Value = serde_json::from_str(trimmed).unwrap_or_else(|e| {
        let long_preview: String = trimmed.chars().take(500).collect();
        panic!("stdout is not valid JSON: {e}\nfirst 500 chars: {long_preview}")
    });

    // Structural assertions: required top-level fields.
    assert!(json["diagnostics"].is_array(), "missing diagnostics array");
    assert!(json["error_count"].is_number(), "missing error_count");
    assert!(json["warning_count"].is_number(), "missing warning_count");
    assert!(
        json["parse_error_count"].is_number(),
        "missing parse_error_count"
    );
    assert!(
        json["validate_error_count"].is_number(),
        "missing validate_error_count"
    );

    json
}

/// Regression for #774: plugin errors must appear inside the JSON diagnostics
/// array, not as plain text before the JSON document.
#[test]
fn test_json_output_plugin_errors_in_diagnostics() {
    let rledger = common::rledger_binary();
    let content = r#"
option "operating_currency" "USD"

plugin "a_completely_nonexistent_plugin"
plugin "another_fake_plugin" "some_config"

2024-01-01 open Assets:Cash USD
2024-01-01 open Expenses:Food

2024-01-15 * "Lunch"
  Expenses:Food   10 USD
  Assets:Cash    -10 USD
"#;

    let json = check_json(&rledger, content);

    let diagnostics = json["diagnostics"].as_array().unwrap();

    // Plugin errors should be in the diagnostics array.
    let plugin_diags: Vec<_> = diagnostics
        .iter()
        .filter(|d| {
            let code = d["code"].as_str().unwrap_or("");
            code == "E8001" || code == "E8005"
        })
        .collect();

    assert!(
        plugin_diags.len() >= 2,
        "expected at least 2 plugin error diagnostics, got {}: {json}",
        plugin_diags.len()
    );

    // error_count must include the plugin errors.
    let error_count = json["error_count"].as_u64().unwrap_or(0);
    assert!(
        error_count >= 2,
        "error_count should include plugin errors, got {error_count}"
    );
}

/// Clean file with no errors: JSON output should have empty diagnostics
/// and all counts at zero.
#[test]
fn test_json_output_clean_file() {
    let rledger = common::rledger_binary();
    let content = r#"
2024-01-01 open Assets:Cash USD
2024-01-01 open Expenses:Food

2024-01-15 * "Lunch"
  Expenses:Food   10 USD
  Assets:Cash    -10 USD
"#;

    let json = check_json(&rledger, content);

    let diagnostics = json["diagnostics"].as_array().unwrap();
    assert!(
        diagnostics.is_empty(),
        "clean file should have no diagnostics, got: {diagnostics:?}"
    );
    assert_eq!(json["error_count"], 0);
    assert_eq!(json["warning_count"], 0);
    assert_eq!(json["parse_error_count"], 0);
    assert_eq!(json["validate_error_count"], 0);
}

/// File with parse errors only: `parse_error_count` should be positive and
/// all error diagnostics should have phase "parse".
#[test]
fn test_json_output_parse_errors_only() {
    let rledger = common::rledger_binary();
    // Malformed beancount syntax
    let content = "2024-01-01 open Assets:Cash\n\nthis is not valid beancount syntax {{{ }}\n";

    let json = check_json(&rledger, content);

    let error_count = json["error_count"].as_u64().unwrap_or(0);
    assert!(error_count > 0, "should have parse errors");

    let parse_count = json["parse_error_count"].as_u64().unwrap_or(0);
    assert!(parse_count > 0, "parse_error_count should be > 0");

    // All error diagnostics should be parse-phase (no validation on
    // a file that can't parse).
    let diagnostics = json["diagnostics"].as_array().unwrap();
    let non_parse_errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d["severity"] == "error" && d["phase"] != "parse")
        .collect();
    assert!(
        non_parse_errors.is_empty(),
        "all errors should be parse-phase, found non-parse: {non_parse_errors:?}"
    );
}

/// File with validation errors: diagnostics should include phase "validate".
#[test]
fn test_json_output_validation_errors() {
    let rledger = common::rledger_binary();
    // Transaction references account that was never opened
    let content = r#"
2024-01-15 * "No open"
  Expenses:Food   10 USD
  Assets:Cash    -10 USD
"#;

    let json = check_json(&rledger, content);

    let diagnostics = json["diagnostics"].as_array().unwrap();
    assert!(
        diagnostics.iter().any(|d| d["phase"] == "validate"),
        "should have validation-phase diagnostics for unopened accounts"
    );

    let validate_count = json["validate_error_count"].as_u64().unwrap_or(0);
    assert!(validate_count > 0, "validate_error_count should be > 0");
}

// ============================================================================
// Plugin Execution Tests (Issue #784 regression guard)
//
// These tests verify that all plugin types (native, Python, WASM) are
// actually executed through the CLI. The #784 refactor accidentally
// removed Python/WASM execution with no test to catch it.
// ============================================================================

#[cfg(feature = "python-plugin-wasm")]
fn wasm_plugins_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/wasm-plugins")
}

fn python_plugins_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("tests/fixtures/python-plugins")
}

// --- Group 1: Native plugin parity (check vs query) ---

/// Native plugins declared in a beancount file must execute through
/// the check path (which delegates to `process::process`).
#[test]
fn test_native_plugin_runs_in_check_path() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    // auto_accounts should create opens for implicitly-used accounts,
    // making this file pass validation without explicit opens.
    std::fs::write(
        tmp.path(),
        "\
option \"operating_currency\" \"USD\"
plugin \"auto_accounts\"

2020-01-15 * \"Lunch\"
  Expenses:Food   10 USD
  Assets:Cash    -10 USD
",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--format", "json", "--no-cache"])
        .arg(tmp.path())
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value = serde_json::from_str(&stdout).expect("should produce valid JSON");
    assert_eq!(
        json["error_count"], 0,
        "auto_accounts should make file pass: {json}"
    );
}

/// Native plugins must also execute through the query path (process.rs).
#[test]
fn test_native_plugin_runs_in_query_path() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(
        tmp.path(),
        "\
option \"operating_currency\" \"USD\"
plugin \"auto_accounts\"

2020-01-15 * \"Lunch\"
  Expenses:Food   10 USD
  Assets:Cash    -10 USD
",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["query", "-q"])
        .arg(tmp.path())
        .arg("SELECT DISTINCT account ORDER BY account")
        .output()
        .expect("failed to run rledger query");

    let stdout = String::from_utf8_lossy(&output.stdout);
    // auto_accounts should have created opens — accounts should appear
    assert!(
        stdout.contains("Assets:Cash") && stdout.contains("Expenses:Food"),
        "query should see accounts from auto_accounts plugin: {stdout}"
    );
}

// --- Group 2: Python plugin execution ---

/// Python file-based plugin dispatch must exist in check.rs.
/// If the dispatch code is removed, this test fails because rledger
/// would report 0 errors on a file that a Python plugin should flag.
///
/// Accepts either: plugin actually ran (error output), OR E8003
/// (Python runtime unavailable). Both prove the dispatch code exists.
/// Silent success (exit 0, no errors) means dispatch was removed.
#[cfg(feature = "python-plugin-wasm")]
#[test]
fn test_python_file_plugin_dispatch_exists() {
    let rledger = common::rledger_binary();
    let src_dir = python_plugins_dir();
    if !src_dir.join("error_plugin.py").exists() {
        eprintln!("Skipping: Python plugin fixtures not found");
        return;
    }

    // Copy plugin to temp dir and create a beancount file referencing it
    let tmp_dir = tempfile::TempDir::new().expect("tempdir");
    std::fs::copy(
        src_dir.join("error_plugin.py"),
        tmp_dir.path().join("error_plugin.py"),
    )
    .expect("copy plugin");

    let beancount_path = tmp_dir.path().join("test.beancount");
    std::fs::write(
        &beancount_path,
        "\
option \"operating_currency\" \"USD\"
plugin \"./error_plugin.py\"

2020-01-01 open Assets:Cash USD
2020-01-01 open Expenses:Food USD

; No payee — error_plugin.py should flag this
2020-01-15 * \"Groceries\"
  Expenses:Food   10 USD
  Assets:Cash    -10 USD
",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(&beancount_path)
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");

    // The plugin dispatch code must be reached. Either:
    // - The plugin ran and produced output, OR
    // - E8003: Python runtime unavailable (acceptable in CI), OR
    // - E8002: Plugin execution failed
    // Silent exit-0 with no plugin mention means dispatch was removed.
    let dispatch_reached = combined.contains("E8002")
        || combined.contains("E8003")
        || combined.contains("error_plugin")
        || combined.contains("payee")
        || combined.contains("Python plugin");

    assert!(
        dispatch_reached,
        "Python plugin dispatch code must be reached. Got exit={}, stdout={stdout}, stderr={stderr}",
        output.status.code().unwrap_or(-1)
    );
}

/// Module-based Python plugin names must produce E8001 or E8004.
#[test]
fn test_python_module_plugin_error_code() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(
        tmp.path(),
        "\
2020-01-01 open Assets:Cash USD
plugin \"some.unknown.python.module\"
",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--format", "json", "--no-cache"])
        .arg(tmp.path())
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value = serde_json::from_str(&stdout).expect("should produce valid JSON");
    let diagnostics = json["diagnostics"].as_array().expect("diagnostics");

    assert!(
        diagnostics.iter().any(|d| {
            let code = d["code"].as_str().unwrap_or("");
            // E8001: plugin not found, E8002: Python execution/runtime failed,
            // E8004: cannot resolve module (with suggestion), E8005: feature disabled
            code == "E8001" || code == "E8002" || code == "E8004" || code == "E8005"
        }),
        "unknown Python module should produce E8001/E8002/E8004/E8005: {json}"
    );
}

// --- Group 3: WASM plugin execution ---

/// The --plugin CLI flag must reach the WASM runtime.
/// A minimal stub plugin causes a deserialization error — the test
/// verifies the error appears (proving dispatch was reached).
#[cfg(feature = "python-plugin-wasm")]
#[test]
fn test_wasm_plugin_cli_flag_dispatch() {
    let rledger = common::rledger_binary();
    let wasm_path = wasm_plugins_dir().join("passthrough.wasm");
    if !wasm_path.exists() {
        eprintln!("Skipping: passthrough.wasm fixture not found");
        return;
    }

    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(tmp.path(), "2020-01-01 open Assets:Cash USD\n").expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache", "--plugin"])
        .arg(&wasm_path)
        .arg(tmp.path())
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");

    // The WASM runtime must be reached. The stub plugin returns invalid
    // data, so we expect an error — NOT silent success.
    assert!(
        combined.contains("WASM") || combined.contains("plugin") || combined.contains("error"),
        "WASM dispatch must be reached via --plugin flag: stdout={stdout}, stderr={stderr}"
    );
}

/// WASM plugins declared in beancount files must reach the WASM runtime.
#[cfg(feature = "python-plugin-wasm")]
#[test]
fn test_wasm_plugin_from_beancount_file() {
    let rledger = common::rledger_binary();
    let wasm_src = wasm_plugins_dir().join("passthrough.wasm");
    if !wasm_src.exists() {
        eprintln!("Skipping: passthrough.wasm fixture not found");
        return;
    }

    let tmp_dir = tempfile::TempDir::new().expect("tempdir");
    std::fs::copy(&wasm_src, tmp_dir.path().join("passthrough.wasm")).expect("copy wasm");

    let beancount_path = tmp_dir.path().join("test.beancount");
    std::fs::write(
        &beancount_path,
        "\
plugin \"./passthrough.wasm\"

2020-01-01 open Assets:Cash USD
",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(&beancount_path)
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");

    // WASM dispatch must be reached — stub produces an error, not silence
    assert!(
        combined.contains("WASM") || combined.contains("plugin") || combined.contains("error"),
        "WASM dispatch must be reached via plugin directive: stdout={stdout}, stderr={stderr}"
    );
}

/// Missing WASM plugin file must produce an error.
#[cfg(feature = "python-plugin-wasm")]
#[test]
fn test_wasm_plugin_missing_file_error() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(tmp.path(), "2020-01-01 open Assets:Cash USD\n").expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache", "--plugin", "/nonexistent/path.wasm"])
        .arg(tmp.path())
        .output()
        .expect("failed to run rledger check");

    assert!(!output.status.success(), "missing WASM plugin should fail");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");
    assert!(
        combined.contains("failed to load") || combined.contains("error"),
        "should report load failure: {combined}"
    );
}

// --- Group 4: Plugin categorization ---

/// Native plugins (beancount.plugins.*) must be resolved to Rust
/// implementations without falling through to Python/WASM.
#[test]
fn test_native_plugin_preferred_over_python_fallback() {
    let rledger = common::rledger_binary();
    let fixture = python_plugins_dir().join("native_preferred.beancount");
    if !fixture.exists() {
        eprintln!("Skipping: native_preferred.beancount not found");
        return;
    }

    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(&fixture)
        .output()
        .expect("failed to run rledger check");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");

    // Should NOT produce E8001/E8003/E8005 — all plugins are native
    assert!(
        !combined.contains("E8001") && !combined.contains("E8003") && !combined.contains("E8005"),
        "native plugins should not produce plugin-not-found errors: {combined}"
    );
}

/// Regression for OUTSTANDING #18: `extract` on a file that yields no
/// transactions (garbage / wrong type / empty) must fail loudly instead of
/// printing "Extracted 0 transactions" and exiting 0 — otherwise a scripted
/// `extract … >> ledger.beancount` silently appends nothing.
#[test]
fn test_extract_empty_result_exits_nonzero() {
    let bin = common::rledger_binary();

    let file = tempfile::Builder::new()
        .suffix(".txt")
        .tempfile()
        .expect("tempfile");
    std::fs::write(file.path(), "garbage not a csv\nsecond line\n").expect("write");

    let output = Command::new(&bin)
        .arg("extract")
        .arg(file.path())
        .args(["-a", "Assets:Bank"])
        .output()
        .expect("run extract");

    assert!(
        !output.status.success(),
        "extract on a non-importable file should exit non-zero, got {:?}",
        output.status
    );
    // The default columns (`Date`, `Amount`) aren't in this file's header,
    // so it fails before reading a row, naming the setting and the ways out.
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(r#"date_column "Date" is not a column of this file"#)
            && stderr.contains("try: --auto"),
        "should explain why nothing was extracted; stderr: {stderr}"
    );
}

/// Regression for OUTSTANDING #11: piping streaming output (`query`/`format`)
/// to a reader that closes the pipe early — e.g. `| head` — must exit cleanly
/// instead of printing `Broken pipe` and exiting non-zero. The `report` arm
/// already handled this; `query` and `format` now match it.
#[test]
fn test_query_and_format_handle_broken_pipe() {
    use std::io::Read as _;
    use std::process::Stdio;

    let bin = common::rledger_binary();

    // Build a ledger whose output comfortably exceeds the OS pipe buffer
    // (~64 KiB) so the writer is still producing output when we close the read
    // end; otherwise it would finish before the pipe breaks and never exercise
    // the EPIPE path. Same-date entries keep the ledger valid without date math.
    let mut ledger = String::from(
        "option \"operating_currency\" \"USD\"\n\
         2020-01-01 open Assets:Cash\n\
         2020-01-01 open Expenses:Food\n",
    );
    for i in 0..6000 {
        ledger.push_str(&format!(
            "2020-01-01 * \"payee {i}\" \"a deliberately long narration number {i} to inflate output\"\n  \
             Expenses:Food  {}.50 USD\n  Assets:Cash\n",
            i % 100
        ));
    }
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(tmp.path(), &ledger).expect("write ledger");
    let path = tmp.path().to_str().expect("path");

    // Run the command, read one chunk, then drop the read end to break the pipe.
    let run_and_close = |args: &[&str]| -> (std::process::ExitStatus, String) {
        let mut child = Command::new(&bin)
            .args(args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn rledger");
        let mut out = child.stdout.take().expect("stdout");
        let mut buf = [0u8; 256];
        let _ = out.read(&mut buf);
        drop(out); // close read end → writer hits EPIPE on its next write
        let mut errbuf = String::new();
        let _ = child
            .stderr
            .take()
            .expect("stderr")
            .read_to_string(&mut errbuf);
        let status = child.wait().expect("wait");
        (status, errbuf)
    };

    // `completions` streams a large script regardless of any ledger; `check`
    // only emits many lines when there are many errors, so give it one.
    let mut errs = String::from("2020-01-01 open Assets:Cash\n");
    for i in 0..2000 {
        errs.push_str(&format!("2020-01-01 balance Assets:Cash {i}.00 USD\n"));
    }
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let errtmp_dir = tempfile::tempdir().expect("tempdir");
    let errtmp = tempfile::NamedTempFile::new_in(errtmp_dir.path()).expect("tempfile");
    std::fs::write(errtmp.path(), &errs).expect("write errors ledger");
    let errpath = errtmp.path().to_str().expect("path");

    for args in [
        vec!["query", path, "SELECT date, account, position, narration"],
        vec!["format", path],
        vec!["check", errpath],
        vec!["completions", "bash"],
    ] {
        let (status, stderr) = run_and_close(&args);
        assert!(
            status.success(),
            "`rledger {}` piped to an early-closing reader should exit 0, got {status:?}; stderr: {stderr}",
            args.join(" ")
        );
        assert!(
            !stderr.contains("Broken pipe") && !stderr.contains("panic"),
            "`rledger {}` should not print a broken-pipe error or panic; stderr: {stderr}",
            args.join(" ")
        );
    }
}

/// Regression: `rledger price --undeclared` must not emit a self-referential
/// `price USD … USD` directive. The `--undeclared` ticker-shape heuristic picks
/// up the operating/quote currency (USD, held as cash / seen as a cost
/// currency) as a base candidate; resolving its quote yields itself. A
/// commodity is never priced in itself — bean-price never fetches a currency
/// against itself. Exercises the `--source-cmd` fetch path (offline).
///
/// Unix-only: the stub source uses `echo`, which is a shell builtin without a
/// standalone executable on Windows.
#[cfg(unix)]
#[test]
fn test_price_no_self_quote_directive() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(
        tmp.path(),
        "option \"operating_currency\" \"USD\"\n\
         2024-01-01 open Assets:Stock\n2024-01-01 open Assets:Cash\n\
         2024-01-02 * \"buy\"\n  Assets:Stock  10 AAPL {100.00 USD}\n  Assets:Cash  -1000.00 USD\n",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["price", "-f"])
        .arg(tmp.path())
        .args([
            "--undeclared",
            "-b",
            "--no-cache",
            "--source-cmd",
            "echo 150.00 USD",
        ])
        .output()
        .expect("Failed to run rledger price");

    assert!(
        output.status.success(),
        "rledger price --source-cmd failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    // Parse the emitted `<date> price <SYMBOL> <num> <CURRENCY>` directives and
    // assert on the (symbol, currency) tokens — precise, not substring matching
    // (which would treat `price USDX …` as a hit).
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut saw_aapl = false;
    for line in stdout.lines() {
        let toks: Vec<&str> = line.split_whitespace().collect();
        if toks.len() >= 5 && toks[1] == "price" {
            let (symbol, currency) = (toks[2], toks[toks.len() - 1]);
            assert_ne!(
                symbol, currency,
                "self-referential price directive emitted: {line}"
            );
            if symbol == "AAPL" {
                saw_aapl = true;
            }
        }
    }
    assert!(
        saw_aapl,
        "expected a `price AAPL … USD` directive; got: {stdout}"
    );
}

/// `rledger check` treats a repeated non-repeatable option (E7003) as a
/// WARNING, not an error — matching `bean-check` (last value wins, exit 0), the
/// loader, and `validate`. Issue #1546: erroring rejected the legitimate
/// multi-entity `include` layout and disagreed with our own loader/`validate`.
/// See the E7003 handling in `cmd::check`.
#[test]
fn test_check_duplicate_option_warns() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(
        tmp.path(),
        "option \"title\" \"First\"\noption \"title\" \"Second\"\n2024-01-01 open Assets:Cash\n",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(tmp.path())
        .output()
        .expect("Failed to run rledger check");

    assert!(
        output.status.success(),
        "duplicate non-repeatable option must NOT fail check (last value wins, like beancount); stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        combined.contains("E7003") && combined.contains("warning"),
        "output should surface E7003 as a warning; got: {combined}"
    );
}

/// Issue #1546 end-to-end: a master ledger that `include`s self-contained
/// sub-ledgers, each setting its own `option "title"`, must pass `check`
/// (matching beancount) — the cross-include duplicate is a warning, not an error.
#[test]
fn test_check_multi_entity_include_duplicate_option_ok() {
    let rledger = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        dir.path().join("a.beancount"),
        "option \"title\" \"Entity A\"\n2020-01-01 open Assets:A\n",
    )
    .expect("write a");
    std::fs::write(
        dir.path().join("b.beancount"),
        "option \"title\" \"Entity B\"\n2020-01-01 open Assets:B\n",
    )
    .expect("write b");
    let master = dir.path().join("master.beancount");
    std::fs::write(
        &master,
        "option \"title\" \"Combined\"\ninclude \"a.beancount\"\ninclude \"b.beancount\"\n",
    )
    .expect("write master");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(&master)
        .output()
        .expect("Failed to run rledger check");

    assert!(
        output.status.success(),
        "multi-entity include tree with per-entity `option \"title\"` must pass check; stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    // Since #2151 the included titles no longer govern, which is what this
    // ledger wanted all along: it names itself "Combined" and used to resolve
    // to "Entity B", whichever file happened to be included last.
    //
    // This assertion is also the guard that caught a regression while #2151
    // was being written. Giving the ignore-notice its own code (E7009) made it
    // an error, because `cmd::check` treated everything except E7003 as one,
    // and this exact ledger started exiting non-zero again -- the very thing
    // #1546 was filed about. Every unit test still passed.
    let options = Command::new(&rledger)
        .args(["doctor", "print-options"])
        .arg(&master)
        .output()
        .expect("Failed to run rledger doctor print-options");
    let printed = String::from_utf8_lossy(&options.stdout);
    assert!(
        printed.contains("Combined"),
        "the master ledger names the combined result; got: {printed}"
    );
}

/// Issue #2925: an invalid option in an included file is its converter's
/// error at the included file's line, exit 1, as bean-check reports it; a
/// valid one is the E7009 warning at its line. Drift guard: `check`'s JSON
/// and text put every option diagnostic exactly where the loader locates it
/// (`OptionWarning::site`), the same sites the LSP and WASM drift guards
/// (`option_diagnostics_are_located_like_check`,
/// `ledger_option_errors_are_located_like_check`) compare against.
#[test]
fn test_check_option_diagnostics_are_located_like_the_loader() {
    let rledger = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let main = dir.path().join("main.beancount");
    let sub = dir.path().join("sub.beancount");
    std::fs::write(
        &main,
        "option \"title\" \"a\"\ninclude \"sub.beancount\"\noption \"title\" \"b\"\n\
         2024-01-01 open Assets:A\n",
    )
    .expect("write main");
    std::fs::write(
        &sub,
        "option \"name_equity\" \"capital\"\noption \"booking_method\" \"FIFO\"\n\
         option \"inferred_tolerance_default\" \"USD:-0.01\"\n",
    )
    .expect("write sub");

    let ledger =
        rustledger_loader::load(&main, &rustledger_loader::LoadOptions::default()).expect("load");
    let loader: Vec<(String, String, u64)> = ledger
        .options
        .warnings
        .iter()
        .map(|w| {
            let site = w.site.as_ref().expect("a loaded option has a site");
            (w.code.to_string(), site.file.clone(), site.line as u64)
        })
        .collect();
    let (m, s) = (main.display().to_string(), sub.display().to_string());
    assert_eq!(
        loader,
        [
            ("E7003".to_string(), m.clone(), 3),
            ("E7008".to_string(), s.clone(), 1),
            ("E7009".to_string(), s.clone(), 2),
            ("E7002".to_string(), s.clone(), 3),
        ]
    );

    let output = Command::new(&rledger)
        .args(["check", "--format", "json", "--no-cache"])
        .arg(&main)
        .output()
        .expect("Failed to run rledger check");
    assert_eq!(output.status.code(), Some(1), "two included errors: exit 1");
    let json: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("check --format json is JSON");
    let json_located: Vec<(String, String, u64)> = json["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .filter(|d| d["code"].as_str().is_some_and(|c| c.starts_with("E70")))
        .map(|d| {
            (
                d["code"].as_str().unwrap().to_string(),
                d["file"].as_str().unwrap().to_string(),
                d["line"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(json_located, loader, "check --format json");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(&main)
        .output()
        .expect("Failed to run rledger check");
    assert_eq!(output.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&output.stdout);
    for line in [
        format!("{m}:3: warning[E7003]: "),
        format!("{s}:1: error[E7008]: "),
        format!("{s}:2: warning[E7009]: "),
        format!("{s}:3: error[E7002]: "),
    ] {
        assert!(
            stdout.lines().any(|l| l.starts_with(&line)),
            "missing {line:?} in:\n{stdout}"
        );
    }

    // Only valid values in the include: E7009 warnings, exit 0.
    std::fs::write(&sub, "option \"booking_method\" \"FIFO\"\n").expect("rewrite sub");
    std::fs::write(
        &main,
        "include \"sub.beancount\"\n2024-01-01 open Assets:A\n",
    )
    .expect("rewrite main");
    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(&main)
        .output()
        .expect("Failed to run rledger check");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{stdout}");
    assert!(
        stdout
            .lines()
            .any(|l| l.starts_with(&format!("{s}:1: warning[E7009]: "))),
        "{stdout}"
    );
}

/// `rledger query` prints the option diagnostics with their file and line,
/// through the same mapping as `check` (#2925).
#[test]
fn test_query_option_diagnostics_are_located() {
    let rledger = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let main = dir.path().join("main.beancount");
    let sub = dir.path().join("sub.beancount");
    std::fs::write(
        &main,
        "include \"sub.beancount\"\n2024-01-01 open Assets:A\n",
    )
    .expect("write main");
    std::fs::write(&sub, "\noption \"name_equity\" \"capital\"\n").expect("write sub");
    let output = Command::new(&rledger)
        .args(["query", "--no-cache"])
        .arg(&main)
        .arg("SELECT account")
        .output()
        .expect("Failed to run rledger query");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let want = format!("{}:2: E7008: ", sub.display());
    assert!(
        stderr.lines().any(|l| l.starts_with(&want)),
        "missing {want:?} in:\n{stderr}"
    );
}

/// `rledger query` escapes an option diagnostic's message, which quotes the
/// ledger's option value, before a terminal reads it, as the diagnostics
/// sink's `Diagnostic::to_line` does (#2538, #2925).
#[test]
fn test_query_option_diagnostic_message_is_escaped() {
    let rledger = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let main = dir.path().join("main.beancount");
    std::fs::write(
        &main,
        "option \"name_equity\" \"cap\u{1b}[31mital\"\n2024-01-01 open Assets:A\n",
    )
    .expect("write main");
    let output = Command::new(&rledger)
        .args(["query", "--no-cache"])
        .arg(&main)
        .arg("SELECT account")
        .output()
        .expect("Failed to run rledger query");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let line = stderr
        .lines()
        .find(|l| l.contains("E7008: "))
        .unwrap_or_else(|| panic!("no E7008 line in:\n{stderr}"));
    assert!(
        line.contains("cap\\u{1b}[31mital"),
        "the value is not escaped in {line:?}"
    );
    assert!(
        !stderr.contains('\u{1b}'),
        "a raw escape reached stderr:\n{stderr}"
    );
}

/// Conversely, a single non-repeatable option must NOT be flagged (no false
/// positive on the deliberate E7003 strictness).
#[test]
fn test_check_single_option_ok() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(
        tmp.path(),
        "option \"title\" \"Only Once\"\n2024-01-01 open Assets:Cash\n",
    )
    .expect("write");

    let output = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .arg(tmp.path())
        .output()
        .expect("Failed to run rledger check");

    assert!(
        output.status.success(),
        "a single non-repeatable option must pass check"
    );
}

/// Regression: `rledger format` must read files tolerantly (lossy UTF-8), the
/// same way the loader (`rledger check`) does. A ledger with stray invalid
/// UTF-8 bytes — which `check` and beancount both accept — previously failed
/// to `format` with a hard "stream did not contain valid UTF-8" read error.
#[test]
fn test_format_accepts_invalid_utf8() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    // Valid ledger plus a comment containing invalid UTF-8 (lone 0xC2 bytes).
    let mut bytes = b"2024-01-01 open Assets:Cash\n;".to_vec();
    bytes.push(0xC2);
    bytes.push(0xC2);
    bytes.extend_from_slice(b"\n");
    std::fs::write(tmp.path(), &bytes).expect("write");

    let output = Command::new(&rledger)
        .arg("format")
        .arg(tmp.path())
        .output()
        .expect("Failed to run rledger format");

    assert!(
        output.status.success(),
        "format should succeed on invalid-UTF-8 input: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("Assets:Cash"),
        "formatted output should contain the directive: {stdout}"
    );
}

/// Companion to `test_format_accepts_invalid_utf8`: `format --check` must report
/// a file with invalid UTF-8 as needing formatting (exit 1), because
/// `--in-place` would rewrite the invalid bytes to U+FFFD.
#[test]
fn test_format_check_flags_invalid_utf8() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    let mut bytes = b"2024-01-01 open Assets:Cash\n;".to_vec();
    bytes.push(0xC2);
    bytes.push(0xC2);
    bytes.extend_from_slice(b"\n");
    std::fs::write(tmp.path(), &bytes).expect("write");

    let output = Command::new(&rledger)
        .args(["format", "--check"])
        .arg(tmp.path())
        .output()
        .expect("Failed to run rledger format --check");

    // exit 1 == "needs formatting"; must NOT be reported as already-formatted.
    assert_eq!(
        output.status.code(),
        Some(1),
        "format --check should flag invalid-UTF-8 input as needing formatting: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// `--limit N` selects the most recent N and leaves them in the SAME order
/// the unlimited report uses.
///
/// The limit was reached with `.rev().take(n)`, which left the rows reversed
/// too: the unlimited journal read oldest-first and adding a limit silently
/// flipped it newest-first (#2122). Because `sort_by_key` is stable, the same
/// reversal also undid the file order of same-date transactions — the order
/// booking itself uses (#2093), so it was not only cosmetic.
///
/// Asserts the property rather than a fixed transcript: the limited rows must
/// be the tail of the unlimited rows, unchanged. A test pinning literal
/// output would pass just as happily on a reversed list with the expectation
/// written backwards.
#[test]
fn test_journal_limit_preserves_report_order() {
    let rledger = common::rledger_binary();
    // In its own directory, so the cache `rledger` writes next to the
    // ledger goes when the directory does.
    let tmp_dir = tempfile::tempdir().expect("tempdir");
    let tmp = tempfile::NamedTempFile::new_in(tmp_dir.path()).expect("tempfile");
    std::fs::write(
        tmp.path(),
        "2020-01-01 open Assets:Cash   USD\n\
         2020-01-01 open Expenses:Food USD\n\
         2020-01-02 * \"first\"\n  Expenses:Food   1.00 USD\n  Assets:Cash\n\
         2020-01-03 * \"second\"\n  Expenses:Food   2.00 USD\n  Assets:Cash\n\
         2020-01-05 * \"same-day A\"\n  Expenses:Food   3.00 USD\n  Assets:Cash\n\
         2020-01-05 * \"same-day B\"\n  Expenses:Food   4.00 USD\n  Assets:Cash\n",
    )
    .expect("write");

    let narrations = |args: &[&str]| -> Vec<String> {
        let output = Command::new(&rledger)
            .arg("report")
            .arg(tmp.path())
            .arg("journal")
            .args(args)
            .output()
            .expect("Failed to run rledger report journal");
        assert!(
            output.status.success(),
            "journal failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        ["first", "second", "same-day A", "same-day B"]
            .iter()
            .filter_map(|n| stdout.find(n).map(|at| (at, (*n).to_string())))
            .collect::<std::collections::BTreeMap<_, _>>()
            .into_values()
            .collect()
    };

    let all = narrations(&[]);
    assert_eq!(
        all,
        vec!["first", "second", "same-day A", "same-day B"],
        "unlimited journal should read oldest-first, same-date in file order",
    );

    for n in 1..=all.len() {
        let limited = narrations(&["--limit", &n.to_string()]);
        assert_eq!(
            limited,
            all[all.len() - n..],
            "--limit {n} must be the tail of the unlimited report, in the same order",
        );
    }
}

/// A missing `include` is reported at the `include` directive, and the message
/// still names the missing target now that `file` is the including file (#2322).
#[test]
fn test_check_json_missing_include_points_at_include_directive() {
    let dir = tempfile::tempdir().expect("tempdir");
    let main = dir.path().join("main.beancount");
    std::fs::write(
        &main,
        "2024-01-01 open Assets:Cash\ninclude \"missing.beancount\"\n",
    )
    .expect("write");

    let output = Command::new(common::rledger_binary())
        .args(["check", "--format", "json", "--no-cache"])
        .arg(&main)
        .output()
        .expect("failed to run rledger check");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value =
        serde_json::from_str(stdout.trim()).expect("check --format json should produce valid JSON");

    let diag = json["diagnostics"]
        .as_array()
        .expect("diagnostics array")
        .iter()
        .find(|d| d["code"] == "E0001")
        .unwrap_or_else(|| panic!("expected an E0001 diagnostic; got json: {json}"));
    assert!(
        diag["file"]
            .as_str()
            .is_some_and(|f| f.ends_with("main.beancount")),
        "file should be the including file: {diag}"
    );
    assert_eq!(
        diag["line"], 2,
        "line should be the include directive: {diag}"
    );
    assert!(
        diag["message"]
            .as_str()
            .is_some_and(|m| m.contains("missing.beancount")),
        "message must name the missing target: {diag}"
    );
}

/// #2515: a load failure names the OS error once. `LoadError::Io` put the
/// `io::Error` in its message AND exposed it as its source, so the top-level
/// `{e:#}` chain printed `No such file or directory (os error 2)` twice under
/// any command that adds context to a load error (and three times where a
/// `ProcessError::Load`, which did the same with the whole `LoadError`, sat in
/// between, as `rledger extract --existing` showed).
///
/// The ledger is a directory: a file that does not exist is refused before
/// the load, as `file not found` (#3240), and no OS error is printed for it.
#[test]
fn test_load_failure_names_the_os_error_once() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let missing = dir.path().join("missing.beancount");
    std::fs::create_dir(&missing).expect("create the directory");
    let os_error = std::fs::read(&missing)
        .expect_err("a directory cannot be read as a file")
        .to_string();

    for sub in ["stats", "missing-open", "display-context"] {
        let output = Command::new(&bin)
            .args(["doctor", sub])
            .arg(&missing)
            .output()
            .expect("run doctor");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{sub}: {stderr}");
        assert!(stderr.contains("missing.beancount"), "{sub}: {stderr}");
        assert_eq!(
            stderr.matches(os_error.as_str()).count(),
            1,
            "doctor {sub}: the OS error must appear exactly once: {stderr}"
        );
    }
}

/// #2319: a newest-first statement is written oldest-first, keeping the
/// within-day sequence reversed with it; `--existing` reports skipped rows in
/// that output order; and the `--balance` assertion is still the last thing
/// written.
#[test]
fn test_extract_writes_a_newest_first_statement_oldest_first() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let csv = dir.path().join("statement.csv");
    std::fs::write(
        &csv,
        "Date,Description,Amount\n\
         2024-01-03,Late B,-4.00\n\
         2024-01-03,Late A,-3.00\n\
         2024-01-02,Mid,-2.00\n\
         2024-01-01,Early B,-1.50\n\
         2024-01-01,Early A,-1.00\n",
    )
    .expect("write csv");
    let existing = dir.path().join("ledger.beancount");
    std::fs::write(
        &existing,
        "2024-01-01 open Assets:Bank USD\n2024-01-01 open Expenses:X\n\
         2024-01-03 * \"Late B\"\n  Assets:Bank  -4.00 USD\n  Expenses:X\n\
         2024-01-01 * \"Early A\"\n  Assets:Bank  -1.00 USD\n  Expenses:X\n",
    )
    .expect("write ledger");

    let output = Command::new(&bin)
        .arg("extract")
        .arg(&csv)
        .args(["-a", "Assets:Bank", "--currency", "USD"])
        .arg("--existing")
        .arg(&existing)
        .args(["--balance", "100.00", "--balance-date", "2023-12-31"])
        .output()
        .expect("run extract");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "stderr: {stderr}");

    let heads: Vec<&str> = stdout.lines().filter(|l| l.starts_with("20")).collect();
    assert_eq!(
        heads,
        [
            "2024-01-01 * \"Early B\"",
            "2024-01-02 * \"Mid\"",
            "2024-01-03 * \"Late A\"",
            // Dated before every row, but `--balance` is appended last.
            "2023-12-31 balance Assets:Bank 100.00 USD",
        ],
        "stdout: {stdout}"
    );

    let skipped: Vec<&str> = stderr
        .lines()
        .filter(|l| l.trim_start().starts_with("skipped"))
        .collect();
    assert_eq!(skipped.len(), 2, "stderr: {stderr}");
    assert!(skipped[0].contains("\"Early A\""), "stderr: {stderr}");
    assert!(skipped[1].contains("\"Late B\""), "stderr: {stderr}");
}

/// #2319: two statements imported one after the other each keep their own
/// block, in the order they were imported, even when the second is older:
/// ordering is per input file, never across files.
#[test]
fn test_extract_orders_each_file_on_its_own() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let feb = dir.path().join("feb.csv");
    std::fs::write(
        &feb,
        "Date,Description,Amount\n2024-02-02,Feb B,-2.00\n2024-02-01,Feb A,-1.00\n",
    )
    .expect("write feb");
    let jan = dir.path().join("jan.csv");
    std::fs::write(
        &jan,
        "Date,Description,Amount\n2024-01-01,Jan A,-1.00\n2024-01-02,Jan B,-2.00\n",
    )
    .expect("write jan");

    let mut appended = String::new();
    for file in [&feb, &jan] {
        let output = Command::new(&bin)
            .arg("extract")
            .arg(file)
            .args(["-a", "Assets:Bank", "--currency", "USD"])
            .output()
            .expect("run extract");
        assert!(
            output.status.success(),
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        appended.push_str(&String::from_utf8_lossy(&output.stdout));
    }
    let heads: Vec<&str> = appended.lines().filter(|l| l.starts_with("20")).collect();
    assert_eq!(
        heads,
        [
            "2024-02-01 * \"Feb A\"",
            "2024-02-02 * \"Feb B\"",
            "2024-01-01 * \"Jan A\"",
            "2024-01-02 * \"Jan B\"",
        ],
        "{appended}"
    );
}

/// A build without the plugin runtimes (a release binary) says so, and names
/// the build that has them, for every way of asking for one: a `.py` and a
/// `.wasm` `plugin` directive, `check --plugin` (rejected by clap as an
/// unknown argument before #2541) and `extract --wasm-importer` /
/// `--wasm-importer-dir` (accepted and ignored before, so the run reported
/// only that nothing was extracted).
#[cfg(not(feature = "python-plugin-wasm"))]
#[test]
fn release_build_names_the_build_with_plugin_runtimes() {
    let rledger = common::rledger_binary();
    let tmp = tempfile::TempDir::new().expect("tempdir");
    let dir = tmp.path();
    // Never loaded: the build has no runtime to load it with.
    std::fs::write(dir.join("passthrough.wasm"), b"\0asm").expect("write wasm");
    std::fs::write(dir.join("p.py"), "__plugins__ = []\n").expect("write");
    std::fs::create_dir(dir.join("importers")).expect("mkdir");
    std::fs::write(dir.join("s.csv"), "date,amount\n").expect("write");
    let open = "2024-01-01 open Assets:Cash\n";
    std::fs::write(dir.join("plain.beancount"), open).expect("write");
    for (name, header) in [
        ("py", "plugin \"p.py\""),
        ("wasm", "plugin \"passthrough.wasm\""),
    ] {
        std::fs::write(
            dir.join(format!("{name}.beancount")),
            format!("{header}\n{open}"),
        )
        .expect("write");
    }
    let cases: [&[&str]; 5] = [
        &["check", "--no-cache", "py.beancount"],
        &["check", "--no-cache", "wasm.beancount"],
        &[
            "check",
            "--no-cache",
            "--plugin",
            "passthrough.wasm",
            "plain.beancount",
        ],
        &[
            "extract",
            "--wasm-importer",
            "passthrough.wasm",
            "-a",
            "Assets:Cash",
            "s.csv",
        ],
        &[
            "extract",
            "--wasm-importer-dir",
            "importers",
            "-a",
            "Assets:Cash",
            "s.csv",
        ],
    ];
    for args in cases {
        let output = Command::new(&rledger)
            .args(args)
            .current_dir(dir)
            .env("RLEDGER_CONFIG_DIR", dir)
            .output()
            .expect("run rledger");
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!output.status.success(), "{args:?} succeeded:\n{text}");
        assert!(
            text.contains("release binaries ship without")
                && text.contains("cargo install rustledger"),
            "{args:?} does not name the build with plugin runtimes:\n{text}"
        );
    }
}

/// A slim build accepts `wasm_importer_dir` in `importers.toml` silently
/// (one file may serve full builds too), but says the WASM importers there
/// were not tried wherever that matters: an error that no importer matched
/// or that nothing was extracted, a warning when a CSV entry read the file
/// instead (a full build offers it to the WASM importers first), and
/// `--list-importers` (#2541). Before, all of these were silent.
#[cfg(not(feature = "python-plugin-wasm"))]
#[test]
fn release_build_names_the_wasm_importers_it_did_not_try() {
    let rledger = common::rledger_binary();
    let tmp = tempfile::TempDir::new().expect("tempdir");
    let dir = tmp.path();
    std::fs::create_dir(dir.join("imp")).expect("mkdir");
    std::fs::write(dir.join("imp/bank.wasm"), b"\0asm").expect("write wasm");
    let run = |args: &[&str]| {
        let output = Command::new(&rledger)
            .args(args)
            .current_dir(dir)
            .env("RLEDGER_CONFIG_DIR", dir)
            .output()
            .expect("run rledger");
        (
            output.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ),
        )
    };
    let note = "no WASM runtime, so the WASM importer in imp (bank.wasm) was not tried; \
                `cargo install rustledger` includes it";
    std::fs::write(dir.join("statement.dat"), "not a statement\n").expect("write");
    std::fs::write(
        dir.join("bank.csv"),
        "Date,Description,Amount\n2024-01-05,Coffee,-3.50\n",
    )
    .expect("write");

    // No entry matches, several defined: the error says what was not tried.
    std::fs::write(
        dir.join("two.toml"),
        "wasm_importer_dir = \"imp\"\n\n\
         [[importers]]\nname = \"a\"\naccount = \"Assets:A\"\nfilename_pattern = \"a*.csv\"\n\n\
         [[importers]]\nname = \"b\"\naccount = \"Assets:B\"\nfilename_pattern = \"b*.txt\"\n",
    )
    .expect("write");
    let (ok, text) = run(&["extract", "--config", "two.toml", "statement.dat"]);
    assert!(!ok, "{text}");
    assert!(
        text.contains("No importer matches file 'statement.dat'"),
        "{text}"
    );
    assert!(text.contains(note), "{text}");

    // One CSV entry matches the file: it is imported, with a warning
    // naming the WASM importer a full build would have offered it to.
    std::fs::write(
        dir.join("csv.toml"),
        "wasm_importer_dir = \"imp\"\n\n\
         [[importers]]\nname = \"bank\"\naccount = \"Assets:Bank\"\nfilename_pattern = \"*.csv\"\n\
         date_column = \"Date\"\namount_column = \"Amount\"\ndate_format = \"%Y-%m-%d\"\ncurrency = \"USD\"\n",
    )
    .expect("write");
    let (ok, text) = run(&["extract", "--config", "csv.toml", "bank.csv"]);
    assert!(ok, "{text}");
    assert!(text.contains("Coffee"), "{text}");
    assert!(
        text.contains(
            "warning: bank.csv was read by importers.toml entry 'bank', but this rledger"
        ),
        "{text}"
    );
    assert!(text.contains(note), "{text}");
    // Named with --importer, the entry is read by its own parser in any
    // build: nothing to say.
    let (ok, text) = run(&[
        "extract",
        "--config",
        "csv.toml",
        "--importer",
        "bank",
        "bank.csv",
    ]);
    assert!(ok, "{text}");
    assert!(!text.contains("WASM runtime"), "{text}");

    // Nothing extracted, with the importers.toml found implicitly.
    std::fs::write(dir.join("importers.toml"), "wasm_importer_dir = \"imp\"\n").expect("write");
    // Header-only: the columns resolve, so the empty arm is reached.
    std::fs::write(dir.join("empty.csv"), "Date,Description,Amount\n").expect("write");
    let (ok, text) = run(&["extract", "-a", "Assets:Bank", "empty.csv"]);
    assert!(!ok, "{text}");
    assert!(text.contains("no transactions were extracted"), "{text}");
    assert!(text.contains(note), "{text}");

    let (ok, text) = run(&["extract", "--list-importers"]);
    assert!(ok, "{text}");
    assert!(
        text.contains(&format!("(not loaded: this rledger has {note})")),
        "{text}"
    );
}

/// #2650: E8001's documents-folder hint reaches `rledger check`'s text output
/// (as a `help:` line) and its JSON `hint` field.
#[test]
fn test_check_shows_document_folder_hint() {
    let rledger = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::create_dir_all(dir.path().join("documents")).unwrap();
    std::fs::write(dir.path().join("documents/stmt.pdf"), "x").unwrap();
    let ledger = dir.path().join("main.beancount");
    std::fs::write(
        &ledger,
        "option \"documents\" \"documents\"\n\
         2020-01-01 open Assets:Bank\n\
         2024-01-01 document Assets:Bank \"stmt.pdf\"\n",
    )
    .unwrap();
    let want = "so write \"documents/stmt.pdf\"";

    let text = Command::new(&rledger)
        .args(["check", "--no-cache"])
        .env("NO_COLOR", "1")
        .arg(&ledger)
        .output()
        .expect("run rledger check");
    let stdout = String::from_utf8_lossy(&text.stdout);
    assert!(stdout.contains("E8001"), "{stdout}");
    assert!(
        stdout.contains("help:") && stdout.contains(want),
        "{stdout}"
    );

    let json = Command::new(&rledger)
        .args(["check", "--no-cache", "--format", "json"])
        .arg(&ledger)
        .output()
        .expect("run rledger check --format json");
    let value: serde_json::Value = serde_json::from_slice(&json.stdout).expect("check emits JSON");
    let hint = value["diagnostics"]
        .as_array()
        .and_then(|d| d.iter().find(|d| d["code"] == "E8001"))
        .and_then(|d| d["hint"].as_str())
        .unwrap_or_default()
        .to_string();
    assert!(hint.contains(want), "{value}");
}

/// #3626: with `time_zone` set, the note about a time left out does not
/// tell the user to set `time_zone`; the time (02:30 on the day Berlin
/// moves to summer time) is in a DST gap. A non-ASCII `--delimiter` is
/// refused by name instead of being truncated to a byte.
#[test]
fn test_extract_time_zone_note_and_non_ascii_delimiter() {
    let rledger = common::rledger_binary();
    let tmp = tempfile::TempDir::new().expect("tempdir");
    let dir = tmp.path();
    let run = |args: &[&str]| {
        let output = Command::new(&rledger)
            .args(args)
            .current_dir(dir)
            .env("RLEDGER_CONFIG_DIR", dir)
            .output()
            .expect("run rledger");
        (
            output.status.success(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    std::fs::write(
        dir.join("bank.csv"),
        "Date,Description,Amount\n2024-03-31 02:30,Coffee,-3.50\n",
    )
    .expect("write");
    let toml = |zone: &str| {
        format!(
            "[[importers]]\nname = \"bank\"\naccount = \"Assets:Bank\"\nfilename_pattern = \"*.csv\"\n\
             date_column = \"Date\"\namount_column = \"Amount\"\nnarration_column = \"Description\"\n\
             date_format = \"%Y-%m-%d %H:%M\"\ncurrency = \"USD\"\n{zone}"
        )
    };

    std::fs::write(
        dir.join("zoned.toml"),
        toml("time_zone = \"Europe/Berlin\"\n"),
    )
    .expect("write");
    let (ok, stderr) = run(&["extract", "--config", "zoned.toml", "bank.csv"]);
    assert!(ok, "{stderr}");
    assert!(
        stderr.contains(
            "note: kept only the date of 1 row (1) whose time could not be written (TIME_OMITTED); \
             each diagnostic says why. A local time that is not one instant in `Europe/Berlin` \
             (a DST gap or fold) needs an offset in the file"
        ),
        "{stderr}"
    );
    assert!(!stderr.contains("Set `time_zone`"), "{stderr}");

    // Without one, the advice to set it stays.
    std::fs::write(dir.join("plain.toml"), toml("")).expect("write");
    let (ok, stderr) = run(&["extract", "--config", "plain.toml", "bank.csv"]);
    assert!(ok, "{stderr}");
    assert!(
        stderr.contains("Set `time_zone` on the importer"),
        "{stderr}"
    );

    let (ok, stderr) = run(&[
        "extract",
        "--delimiter",
        "§",
        "--date-column",
        "0",
        "--amount-column",
        "2",
        "-a",
        "Assets:Bank",
        "--currency",
        "USD",
        "bank.csv",
    ]);
    assert!(!ok, "{stderr}");
    assert!(
        stderr.contains("invalid delimiter '§': the CSV reader splits on one ASCII character"),
        "{stderr}"
    );
}

/// A `delimiter = ";;"` in `importers.toml` is refused by name instead of
/// being cut to `;`. `--delimiter ";;"` is refused by the argument parser,
/// which reads the flag as one character.
#[test]
fn test_extract_multi_character_delimiter_is_refused() {
    let rledger = common::rledger_binary();
    let tmp = tempfile::TempDir::new().expect("tempdir");
    let dir = tmp.path();
    let run = |args: &[&str]| {
        let output = Command::new(&rledger)
            .args(args)
            .current_dir(dir)
            .env("RLEDGER_CONFIG_DIR", dir)
            .output()
            .expect("run rledger");
        (
            output.status.success(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    std::fs::write(
        dir.join("bank.csv"),
        "Date;;Description;;Amount\n2024-01-15;;Coffee;;-3.50\n",
    )
    .expect("write");
    std::fs::write(
        dir.join("importers.toml"),
        "[[importers]]\nname = \"bank\"\naccount = \"Assets:Bank\"\nfilename_pattern = \"*.csv\"\n\
         delimiter = \";;\"\ndate_column = \"Date\"\namount_column = \"Amount\"\n\
         narration_column = \"Description\"\ncurrency = \"USD\"\n",
    )
    .expect("write");
    let (ok, stderr) = run(&["extract", "--config", "importers.toml", "bank.csv"]);
    assert!(!ok, "{stderr}");
    assert!(
        stderr.contains(
            "invalid delimiter \";;\": the CSV reader splits on one ASCII character, \
             and \";;\" is 2 characters"
        ),
        "{stderr}"
    );

    let (ok, stderr) = run(&[
        "extract",
        "--delimiter",
        ";;",
        "-a",
        "Assets:Bank",
        "--currency",
        "USD",
        "bank.csv",
    ]);
    assert!(!ok, "{stderr}");
    assert!(stderr.contains("--delimiter"), "{stderr}");
    assert!(stderr.contains("too many characters"), "{stderr}");
}
