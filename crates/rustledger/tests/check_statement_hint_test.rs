//! `rledger check` and statements (decision 50): `check` runs no evidence
//! check, and a ledger that declares statements gets one line on stderr
//! pointing at `rledger verify`. Stdout and the exit code are byte for byte
//! what they are without the statements.

mod common;

use std::path::Path;
use std::process::{Command, Output};

const NOTE: &str = "note: 2 statement(s) present \u{2014} run 'rledger verify' to check them against their sources\n";

/// A ledger with a validation error at its end (so stdout is not empty).
/// When `statements`, its first seven lines are a statement `document` and a
/// `custom "rledger-statement"`; otherwise seven comment lines. Every other
/// line, the error and the source it quotes are the same either way.
fn ledger(statements: bool) -> String {
    let head = if statements {
        "2026-11-30 document Liabilities:Card \"card-2026-11.json\" ^stmt-card-2026-11\n  \
           rledger-statement-start: 2026-11-01\n\n\
         2026-10-31 custom \"rledger-statement\" \"stmt-card-2026-10\" Liabilities:Card\n  \
           rledger-statement-start: 2026-10-01\n  \
           rledger-statement-record: \"card-2026-10.json\"\n\n"
            .to_string()
    } else {
        "; -\n".repeat(7)
    };
    format!(
        "{head}2026-01-01 open Liabilities:Card USD\n\
         2026-01-01 open Expenses:Food\n\n\
         2026-11-05 * \"Corner Grocer\"\n  \
           Liabilities:Card  -20.00 USD\n  \
           Expenses:Food\n\n\
         2026-12-01 balance Liabilities:Card  -25.00 USD\n"
    )
}

/// `rledger check <args>` on `text`, written to the same path every time so
/// the output names the same file.
fn check(dir: &Path, text: &str, args: &[&str]) -> Output {
    let path = dir.join("ledger.beancount");
    std::fs::write(&path, text).expect("write ledger");
    Command::new(common::rledger_binary())
        .args(["check", "--no-cache"])
        .args(args)
        .arg(&path)
        .output()
        .expect("run rledger check")
}

#[test]
fn test_check_statement_hint_leaves_stdout_and_exit_code_alone() {
    let dir = tempfile::tempdir().expect("tempdir");
    // The document's file exists, so `check` reports nothing about it.
    std::fs::write(dir.path().join("card-2026-11.json"), "{}").expect("write");
    for format in [&[][..], &["--format", "json"][..]] {
        let without = check(dir.path(), &ledger(false), format);
        let with = check(dir.path(), &ledger(true), format);
        assert_eq!(with.stdout, without.stdout, "stdout, {format:?}");
        assert_eq!(
            with.status.code(),
            without.status.code(),
            "exit, {format:?}"
        );
        assert_eq!(with.status.code(), Some(1), "the balance error still fails");
        assert_eq!(String::from_utf8_lossy(&without.stderr), "", "{format:?}");
        assert_eq!(String::from_utf8_lossy(&with.stderr), NOTE, "{format:?}");
    }
}

#[test]
fn test_check_statement_hint_respects_quiet() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("card-2026-11.json"), "{}").expect("write");
    let out = check(dir.path(), &ledger(true), &["--quiet"]);
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
}
