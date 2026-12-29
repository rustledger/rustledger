//! A directive's written `filename:` / `lineno:` metadata does not move it:
//! its errors are reported at its real position.
//!
//! A deliberate difference from beancount 3.2.3, which takes an entry's
//! location from that metadata, so `bean-check` reports these errors at
//! `ledger.beancount:999` and `elsewhere.beancount:42`. The real position
//! is what editors and the LSP need, and a written location key is almost
//! always accidental or left by a converter (compatibility.md L-11, #23;
//! #3521). The written keys stay ordinary metadata.

#![cfg(feature = "validation")]

use rustledger_loader::{LoadOptions, load};

/// `(code, file name, line)` of every error.
fn located_errors(source: &str) -> Vec<(String, String, usize)> {
    let dir = tempfile::tempdir().expect("tempdir");
    let ledger_path = dir.path().join("ledger.beancount");
    std::fs::write(&ledger_path, source).expect("write ledger");
    let ledger = load(&ledger_path, &LoadOptions::default()).expect("loads");
    ledger
        .errors
        .iter()
        .map(|e| {
            let location = e.location.as_ref().expect("the error has a location");
            let file = location
                .file
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            (e.code.clone(), file, location.line)
        })
        .collect()
}

#[test]
fn test_written_lineno_does_not_move_a_transactions_error() {
    let source = "\
2024-01-01 open Assets:Cash USD
2024-01-01 open Expenses:Food USD

2024-01-02 * \"lunch\"
  lineno: 999
  Assets:Cash   -10 USD
  Expenses:Food   9 USD
";
    assert_eq!(
        located_errors(source),
        [("E3001".to_string(), "ledger.beancount".to_string(), 4)],
    );
}

#[test]
fn test_written_filename_and_lineno_do_not_move_a_documents_error() {
    let source = "\
2024-01-01 open Assets:Cash USD

2024-01-02 document Assets:Cash \"missing.pdf\"
  filename: \"elsewhere.beancount\"
  lineno: 42
";
    assert_eq!(
        located_errors(source),
        [("E8001".to_string(), "ledger.beancount".to_string(), 3)],
    );
}
