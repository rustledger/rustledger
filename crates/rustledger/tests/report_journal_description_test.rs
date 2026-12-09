//! `rledger report journal`'s header line describes a transaction as BQL's
//! `description` column does: payee and narration joined by `" | "` over the
//! non-empty parts only (beancount's
//! `' | '.join(filter(None, [payee, narration]))`). A payee with an empty
//! narration printed `Market | ` before; it is `Market`.

mod common;

use std::process::Command;

const LEDGER: &str = r#"
2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food

2024-01-02 * "Market" ""
  Expenses:Food  1 USD
  Assets:Cash

2024-01-03 * "Only narration"
  Expenses:Food  2 USD
  Assets:Cash

2024-01-04 * ""
  Expenses:Food  3 USD
  Assets:Cash

2024-01-05 * "Payee" "Narration"
  Expenses:Food  4 USD
  Assets:Cash

2024-01-06 * "" "Narr with empty payee"
  Expenses:Food  5 USD
  Assets:Cash

2024-01-07 * "" ""
  Expenses:Food  6 USD
  Assets:Cash
"#;

#[test]
fn test_report_journal_header_joins_non_empty_parts() {
    let dir = tempfile::TempDir::new().expect("create temp dir");
    let path = dir.path().join("ledger.beancount");
    std::fs::write(&path, LEDGER).expect("write ledger");

    let out = Command::new(common::rledger_binary())
        .args(["report", "journal"])
        .arg(&path)
        .arg("--no-pager")
        .output()
        .expect("run rledger");
    assert!(
        out.status.success(),
        "rledger report journal failed: {}",
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let headers: Vec<&str> = stdout
        .lines()
        .filter(|line| line.starts_with("2024-"))
        .collect();
    assert_eq!(
        headers,
        [
            "2024-01-02 * Market",
            "2024-01-03 * Only narration",
            "2024-01-04 * ",
            "2024-01-05 * Payee | Narration",
            "2024-01-06 * Narr with empty payee",
            "2024-01-07 * ",
        ],
    );
}
