//! A ledger nesting an amount's arithmetic 50,000 deep is checked, not
//! crashed on (#3188).
//!
//! The parser read such an amount with one recursive call per `(`, and
//! `rledger check` aborted with a stack overflow (exit 134) on the main
//! thread's 8 MB stack. These load the ledger the way `rledger check` does
//! (load, then book, plugins and validation) on a thread with a 2 MB stack,
//! and read each error's code and line.
//!
//! beancount 3.2.3 (`bean-check`) gives up on both files with `MemoryError:
//! Parser ran out of memory`: its parser's stack holds 10,000 states. rledger
//! reports that on the amount's line and loads the rest.

use std::io::Write as _;

/// `(code, line)` of every error `rledger check` would report on `src`, and
/// the narrations of the loaded transactions, computed on a 2 MB stack.
fn check(src: String) -> (Vec<(String, usize)>, Vec<String>) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let dir = tempfile::Builder::new()
                .prefix("rledger_3188_")
                .tempdir()
                .expect("temp dir");
            let path = dir.path().join("main.beancount");
            let mut f = std::fs::File::create(&path).expect("create");
            f.write_all(src.as_bytes()).expect("write");
            drop(f);
            let mut raw = rustledger_loader::Loader::new().load(&path).expect("load");
            let parse_errors: Vec<_> = raw
                .take_parse_errors()
                .iter()
                .flat_map(|failure| {
                    rustledger_loader::parse_errors_to_ledger_errors(failure, &raw.source_map)
                })
                .collect();
            let ledger =
                rustledger_loader::process(raw, &rustledger_loader::LoadOptions::default())
                    .expect("process");
            let errors = parse_errors
                .iter()
                .chain(&ledger.errors)
                .map(|e| (e.code.clone(), e.location.as_ref().map_or(0, |l| l.line)))
                .collect();
            let narrations = ledger
                .directives
                .iter()
                .filter_map(|d| match &d.value {
                    rustledger_core::Directive::Transaction(t) => Some(t.narration.to_string()),
                    _ => None,
                })
                .collect();
            (errors, narrations)
        })
        .expect("spawn")
        .join()
        .expect("the thread did not panic")
}

fn ledger(amount: &str) -> String {
    format!(
        "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n\n\
         2024-01-02 * \"deep\"\n  Assets:A  {amount} USD\n  Assets:B\n\n\
         2024-01-03 * \"after\"\n  Assets:A  1 USD\n  Assets:B\n"
    )
}

/// The issue's reproducer: 50,000 `(` that never close.
#[test]
fn test_check_unclosed_deep_nesting_is_one_parse_error() {
    let (errors, narrations) = check(ledger(&format!("{}1", "(".repeat(50_000))));
    assert_eq!(errors, [("P0012".to_string(), 5)]);
    assert!(narrations.contains(&"after".to_string()), "{narrations:?}");
}

/// Balanced, 50,000 deep: well formed, and past beancount's parser.
#[test]
fn test_check_balanced_deep_nesting_is_one_parse_error() {
    let depth = 50_000;
    let (errors, narrations) = check(ledger(&format!(
        "{}1{}",
        "(".repeat(depth),
        ")".repeat(depth)
    )));
    assert_eq!(errors, [("P0012".to_string(), 5)]);
    assert!(narrations.contains(&"after".to_string()), "{narrations:?}");
}

/// 2,000 deep, which beancount accepts: clean.
#[test]
fn test_check_moderate_nesting_is_clean() {
    let depth = 2_000;
    let (errors, narrations) = check(ledger(&format!(
        "{}1{}",
        "(".repeat(depth),
        ")".repeat(depth)
    )));
    assert_eq!(errors, []);
    assert_eq!(narrations, ["deep", "after"]);
}
