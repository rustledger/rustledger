//! Decision 28: the near-date duplicate check applies to every importer.
//! A CSV or OFX row with the same account and amount as an existing entry
//! dated within `--date-tolerance` days (default 3) is not imported but
//! flagged with a `--force-import` handle; `--force-import` brings it in,
//! and `--date-tolerance 0` restores the old same-date matching.

mod common;

use std::path::Path;
use std::process::Command;

/// A hand entry on Jan 17; the bank posted the same purchase on Jan 15.
const LEDGER: &str = "2024-01-01 open Assets:Bank:Checking USD\n\
2024-01-01 open Expenses:Unknown\n\
2024-01-01 open Income:Unknown\n\
2024-01-17 * \"Bookstore purchase\"\n  Assets:Bank:Checking  -60.00 USD\n  Expenses:Unknown\n";

const CSV: &str = "Date,Description,Amount\n\
2024-01-10,COFFEE,-4.50\n\
2024-01-15,BOOKSTORE 3,-60.00\n";

const OFX: &str = "OFXHEADER:100\n<OFX><BANKMSGSRSV1><STMTTRNRS><STMTRS><CURDEF>USD\n\
<BANKTRANLIST>\
<STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20240110<TRNAMT>-4.50<FITID>T100<NAME>COFFEE</STMTTRN>\
<STMTTRN><TRNTYPE>DEBIT<DTPOSTED>20240115<TRNAMT>-60.00<FITID>T200<NAME>BOOKSTORE 3</STMTTRN>\
</BANKTRANLIST></STMTRS></STMTTRNRS></BANKMSGSRSV1></OFX>\n";

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

fn extract(dir: &Path, file: &str, extra: &[&str]) -> Run {
    let mut args = vec![
        "extract",
        file,
        "--account",
        "Assets:Bank:Checking",
        "--currency",
        "USD",
        "--existing",
        "ledger.beancount",
    ];
    args.extend_from_slice(extra);
    let out = Command::new(common::rledger_binary())
        .args(&args)
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .output()
        .unwrap();
    Run {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8(out.stdout).unwrap(),
        stderr: String::from_utf8(out.stderr).unwrap(),
    }
}

fn setup(name: &str, content: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("ledger.beancount"), LEDGER).unwrap();
    std::fs::write(dir.path().join(name), content).unwrap();
    dir
}

#[test]
fn test_csv_near_dated_duplicate_is_flagged_then_forced() {
    let dir = setup("bank.csv", CSV);
    let run = extract(dir.path(), "bank.csv", &[]);
    assert_eq!(run.code, 0, "{}", run.stderr);
    assert!(run.stdout.contains("COFFEE"), "{}", run.stdout);
    assert!(!run.stdout.contains("BOOKSTORE"), "{}", run.stdout);
    // No bank id in the file: the row number is the handle.
    assert!(
        run.stderr.contains(
            "2024-01-15 \"BOOKSTORE 3\" -60.00 USD -- check: possible duplicate of 2024-01-17 \
             \"Bookstore purchase\" ledger.beancount:4 (dates 2 day(s) apart) — not imported; \
             use --force-import row:2 to import it"
        ),
        "{}",
        run.stderr
    );

    let forced = extract(dir.path(), "bank.csv", &["--force-import", "row:2"]);
    assert_eq!(forced.code, 0, "{}", forced.stderr);
    assert!(forced.stdout.contains("BOOKSTORE 3"), "{}", forced.stdout);
    assert!(
        forced.stderr.contains("note: importing row:2"),
        "{}",
        forced.stderr
    );

    // The old same-date rule: imported.
    let lax = extract(dir.path(), "bank.csv", &["--date-tolerance", "0"]);
    assert!(lax.stdout.contains("BOOKSTORE 3"), "{}", lax.stdout);
}

#[test]
fn test_ofx_near_dated_duplicate_is_flagged_then_forced() {
    let dir = setup("bank.ofx", OFX);
    let run = extract(dir.path(), "bank.ofx", &[]);
    assert_eq!(run.code, 0, "{}", run.stderr);
    assert!(run.stdout.contains("^ofx-T100"), "{}", run.stdout);
    assert!(!run.stdout.contains("T200"), "{}", run.stdout);
    // The bank's id is the handle.
    assert!(
        run.stderr.contains(
            "(dates 2 day(s) apart) — not imported; use --force-import ofx-T200 to import it"
        ),
        "{}",
        run.stderr
    );

    let forced = extract(dir.path(), "bank.ofx", &["--force-import", "ofx-T200"]);
    assert!(forced.stdout.contains("^ofx-T200"), "{}", forced.stdout);
    let lax = extract(dir.path(), "bank.ofx", &["--date-tolerance", "0"]);
    assert!(lax.stdout.contains("^ofx-T200"), "{}", lax.stdout);
}
