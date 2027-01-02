//! Typing a query before any row is read takes time linear in its size
//! (a regression from #3588).
//!
//! #3588 typed arithmetic, so a call that is an arithmetic operand
//! (`dect(1 = 1, ...) - 1`) had its result type looked up from its
//! arguments' types. That lookup walked every combination of the arguments'
//! bases, and a `bool` has two (it is also an `int`), so a call of k
//! comparisons that no signature takes cost `2^k`: the fuzzer's
//! `fuzz_query_execute` inputs under `fuzz/regressions/` (an unknown
//! function of some forty comparisons) never finished, where before #3588
//! they failed at once with `no function matches` (now naming the
//! arguments' types, as bean-query does). Each node's type was
//! also recomputed from its operands at every ancestor, so a chain of N
//! operations cost N^2.
//!
//! The checks compare sizes rather than timing one against a fixed bound:
//! four times the size must cost under nine times the time (linear is about
//! four, quadratic sixteen, exponential unbounded), on any one of
//! `ATTEMPTS` measurements, so a scheduling stall cannot fail it.

use std::path::Path;
use std::time::{Duration, Instant};

use rustledger_core::Directive;
use rustledger_query::{Executor, parse};

/// The ledger `fuzz_query_execute` runs its inputs against, in short.
const LEDGER: &str = "\
2024-01-01 open Assets:Bank:Checking USD
2024-01-01 open Expenses:Food
2024-01-15 * \"Coffee Shop\" \"Coffee\"
  category: \"food\"
  Expenses:Food         5.00 USD
  Assets:Bank:Checking  -5.00 USD
";

/// Measurements of a comparison before it fails.
const ATTEMPTS: usize = 5;

/// Runs of a query per measurement, so one is long enough to time.
const RUNS: u32 = 20;

fn ledger() -> Vec<Directive> {
    let parsed = rustledger_parser::parse(LEDGER);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    parsed.directives.iter().map(|d| (**d).clone()).collect()
}

/// The error `query` fails with (it must fail).
fn error_of(directives: &[Directive], query: &str) -> String {
    let parsed = parse(query).expect("query parses");
    match Executor::new(directives).execute(&parsed) {
        Ok(_) => panic!("{query} answered"),
        Err(error) => error.to_string(),
    }
}

/// The time `RUNS` executions of `query` take, each failing with an error
/// containing `expected`.
fn time(directives: &[Directive], query: &str, expected: &str) -> Duration {
    let parsed = parse(query).expect("query parses");
    let start = Instant::now();
    for _ in 0..RUNS {
        let error = Executor::new(directives)
            .execute(&parsed)
            .err()
            .map(|e| e.to_string())
            .unwrap_or_default();
        assert!(error.contains(expected), "{query}: {error}");
    }
    start.elapsed()
}

/// Four times the size of `query(n)` costs under nine times the time, on
/// one of `ATTEMPTS` measurements.
fn assert_linear(n: usize, query: impl Fn(usize) -> String, expected: &str, shape: &str) {
    let directives = ledger();
    let (small, large) = (query(n), query(4 * n));
    let mut attempts = Vec::new();
    for _ in 0..ATTEMPTS {
        let ts = time(&directives, &small, expected);
        let tl = time(&directives, &large, expected);
        if tl < ts * 9 + Duration::from_millis(5) {
            return;
        }
        attempts.push(format!("{n} in {ts:?}, {} in {tl:?}", 4 * n));
    }
    panic!(
        "typing {shape} 4x the size took over 9x as long on all {ATTEMPTS} attempts:\n{}",
        attempts.join("\n")
    );
}

/// The fuzzer's inputs that hung execute to their error: the function is
/// unknown, which bean-query words `no function matches "dect(int, bool,
/// ...)" name and argument types`.
///
/// As written, each input holds text shaped `YYYY-MM-DD` that is no date
/// (`1615-30-00`), which is a parse error, as bean-query's grammar reads
/// that shape as a date and `datetime.date` refuses it. With every `-`
/// spaced, the same text is the subtraction it was read as before, so the
/// typing the inputs hung in still runs.
#[test]
fn test_typing_fuzz_regressions_finish() {
    let directives = ledger();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("fuzz/regressions/fuzz_query_execute");
    let mut replayed = 0;
    for entry in std::fs::read_dir(&dir).expect("regressions directory") {
        let path = entry.expect("entry").path();
        if path.extension().is_some_and(|e| e == "md") {
            continue;
        }
        let input = std::fs::read_to_string(&path).expect("utf-8 input");
        let refused = parse(&input).expect_err("a date-shaped token that is no date");
        assert!(
            refused.to_string().contains("invalid date"),
            "{}: {refused}",
            path.display()
        );
        let error = error_of(&directives, &input.replace('-', " - "));
        assert!(
            error.contains(r#"no function matches "dect("#),
            "{}: {error}",
            path.display()
        );
        replayed += 1;
    }
    assert_eq!(replayed, 4, "regression inputs replayed");
}

/// A call of many comparisons that no signature takes, as an arithmetic
/// operand: 12 against 48 comparisons, `2^48` combinations of their bases
/// before the fix.
#[test]
fn test_typing_call_of_many_comparisons_is_linear() {
    let call = |n: usize| {
        let args = vec!["1 = 1"; n].join(", ");
        format!("SELECT dect({args}) - 1")
    };
    assert_linear(
        12,
        call,
        "no function matches",
        "an unknown call of comparisons",
    );
    // A known function no signature of which takes that many arguments,
    // refused before any row is read, as bean-query refuses it.
    let known = |n: usize| {
        let args = vec!["1 = 1"; n].join(", ");
        format!("SELECT length({args}) - 1 = 'x'")
    };
    assert_linear(
        12,
        known,
        r#"no function matches "length(bool, bool, "#,
        "a known call of comparisons",
    );
}

/// A chain of arithmetic compared with a string, refused for its type: 150
/// against 600 operations (the parser takes 720 levels). Each operation's
/// type is found once, not again at every ancestor.
#[test]
fn test_typing_arithmetic_chain_is_linear() {
    let chain = |n: usize| format!("SELECT 1{} = 'x'", " + 1".repeat(n));
    assert_linear(
        150,
        chain,
        r#"operator "equal(int, str)" not supported"#,
        "an arithmetic chain",
    );
}
