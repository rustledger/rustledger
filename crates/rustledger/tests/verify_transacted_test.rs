//! `rledger verify` with a statement line's purchase date (decision 27): a
//! receipt entered on Dec 1 and its statement line, posted Dec 5 with
//! `"transacted": "2026-12-01"`, match under the shared rule; without the
//! purchase date they are four days apart, missing plus extra.

mod common;

use std::process::Command;

const LEDGER: &str = "2026-01-01 open Assets:Checking USD\n\
2026-01-01 open Expenses:Food\n\
2026-01-01 open Equity:Opening\n\
2026-11-30 * \"Opening\"\n  Assets:Checking  100.00 USD\n  Equity:Opening\n\
2026-12-01 * \"Corner Grocer\" \"receipt\"\n  Assets:Checking  -25.00 USD\n  Expenses:Food\n\
2026-12-31 document Assets:Checking \"stmt.json\" ^stmt-chk-2026-12\n  rledger-statement-start: 2026-12-01\n\
2027-01-01 balance Assets:Checking  75.00 USD\n  rledger-statement: \"stmt-chk-2026-12\"\n";

fn statement(transacted: bool) -> String {
    format!(
        r#"{{"version":"rustledger-record/0.1-draft","kind":"statement",
 "period":{{"start":"2026-12-01","end":"2026-12-31"}},
 "opening_balance":{{"amount":"100.00","currency":"USD"}},
 "closing_balance":{{"amount":"75.00","currency":"USD"}},
 "lines":[{{"date":"2026-12-05",{}"amount":"-25.00","currency":"USD","description":"CORNER GROCER"}}]}}"#,
        if transacted {
            r#""transacted":"2026-12-01","#
        } else {
            ""
        }
    )
}

fn verify(transacted: bool) -> (i32, String) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("ledger.beancount"), LEDGER).unwrap();
    std::fs::write(dir.path().join("stmt.json"), statement(transacted)).unwrap();
    let out = Command::new(common::rledger_binary())
        .arg("verify")
        .arg(dir.path().join("ledger.beancount"))
        .current_dir(dir.path())
        .env("RLEDGER_CONFIG_DIR", dir.path())
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8(out.stdout).unwrap(),
    )
}

#[test]
fn test_verify_matches_a_receipt_by_the_lines_purchase_date() {
    let (code, out) = verify(true);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("1 line  would settle"), "{out}");
    assert!(out.contains("    matched: 1\n"), "{out}");
}

#[test]
fn test_verify_without_the_purchase_date_is_missing_plus_extra() {
    let (code, out) = verify(false);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("missing:   2026-12-05"), "{out}");
    assert!(out.contains("extra:     2026-12-01"), "{out}");
}
