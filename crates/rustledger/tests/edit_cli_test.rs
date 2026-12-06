//! `rledger edit` through the binary: each operation rewrites only its
//! entry's text, `--dry-run` writes nothing, and a refused edit leaves the
//! file alone. The edit engine itself is tested in `rustledger-edit`.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const LEDGER: &str = concat!(
    "; books\r\n",
    "2024-01-01 open Assets:Bank\t\tUSD\r\n",
    "\r\n",
    "2024-01-02 * \"Cafe\" \"Lunch\"\r\n",
    "  id: \"t-1\"\r\n",
    "  Assets:Bank   -12.50 USD ; card\r\n",
    "  Expenses:Food\r\n",
);

fn ledger() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::Builder::new()
        .prefix("rl-edit-cli-")
        .tempdir()
        .expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, LEDGER).expect("write ledger");
    (dir, file)
}

fn rledger(file: &Path, args: &[&str]) -> Output {
    let mut command = Command::new(common::rledger_binary());
    command.arg("edit").arg(args[0]).arg(file).args(&args[1..]);
    command.output().expect("run rledger edit")
}

fn read(file: &Path) -> String {
    std::fs::read_to_string(file).expect("read ledger")
}

#[test]
fn test_edit_set_meta_rewrites_the_value_in_place() {
    let (_dir, file) = ledger();
    let out = rledger(&file, &["set-meta", "--line", "6", "id", "--string", "t-2"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(read(&file), LEDGER.replace("\"t-1\"", "\"t-2\""));
}

#[test]
fn test_edit_set_meta_parses_a_ledger_value() {
    let (_dir, file) = ledger();
    let out = rledger(&file, &["set-meta", "--line", "2", "limit", "100.00 USD"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        read(&file),
        LEDGER.replace("USD\r\n\r\n", "USD\r\n  limit: 100.00 USD\r\n\r\n")
    );
}

#[test]
fn test_edit_set_amount_uses_the_posting_on_the_line() {
    let (_dir, file) = ledger();
    let out = rledger(&file, &["set-amount", "--line", "6", "-13.99 USD"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(read(&file), LEDGER.replace("-12.50 USD", "-13.99 USD"));

    let out = rledger(
        &file,
        &["set-amount", "--line", "4", "--posting", "2", "13.99 USD"],
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        read(&file),
        LEDGER
            .replace("-12.50 USD", "-13.99 USD")
            .replace("Expenses:Food\r\n", "Expenses:Food  13.99 USD\r\n")
    );
}

#[test]
fn test_edit_remove_meta_and_delete() {
    let (_dir, file) = ledger();
    let out = rledger(&file, &["remove-meta", "--line", "4", "id"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(read(&file), LEDGER.replace("  id: \"t-1\"\r\n", ""));

    let out = rledger(&file, &["delete", "--line", "2"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        read(&file),
        LEDGER
            .replace("  id: \"t-1\"\r\n", "")
            .replace("2024-01-01 open Assets:Bank\t\tUSD\r\n", "")
    );
}

#[test]
fn test_edit_dry_run_prints_and_writes_nothing() {
    let (_dir, file) = ledger();
    let out = rledger(&file, &["delete", "--line", "2", "--dry-run"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        LEDGER.replace("2024-01-01 open Assets:Bank\t\tUSD\r\n", "")
    );
    assert_eq!(read(&file), LEDGER);
}

#[test]
fn test_edit_refused_leaves_the_file_alone() {
    let (_dir, file) = ledger();
    for args in [
        &["delete", "--line", "1"][..],
        &["remove-meta", "--line", "4", "nope"],
        &["set-meta", "--line", "4", "Bad", "1"],
        &["set-meta", "--line", "4", "note", "not a value"],
        &["set-amount", "--line", "4", "12"],
    ] {
        let out = rledger(&file, args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).starts_with("error: "),
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(read(&file), LEDGER, "{args:?}");
    }
}
