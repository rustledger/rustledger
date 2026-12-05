//! Deeply nested arithmetic must not overflow the stack (#3188).
//!
//! The expression readers recursed once per `(` (and per sign): the
//! evaluator three frames per `(`, the header-line grammar check two. A
//! posting amount opening 50,000 `(` aborted `rledger check` on the main
//! thread's 8 MB stack, and about 3,900 aborted a 2 MB thread, which is what
//! the LSP and test threads get. Both readers keep their open groups in a
//! heap-allocated stack now.
//!
//! beancount 3.2.3 (black box, `bean-check`) accepts the same nesting up to
//! its parser's stack of 10,000 states, and past it raises `MemoryError:
//! Parser ran out of memory` for the whole file: at 9,986 nested `(` in a
//! posting amount it accepts the file, at 9,987 it does not. rledger reads
//! any depth, and where beancount's parser would run out it reports so on the
//! expression's line, from its emulation of that parser (the error oracle).
//!
//! Every test parses on a thread with a 2 MB stack, set explicitly, so that
//! a `RUST_MIN_STACK` in the environment cannot hide a regression.

use rustledger_parser::{ParseResult, parse};

const STACK: usize = 2 * 1024 * 1024;
const DEEP: usize = 50_000;

/// `f` on a thread with a [`STACK`]-sized stack. With the recursion back,
/// the process aborts here.
fn on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("the thread did not panic")
}

/// `(line, message)` of each parse error, 1-based lines.
fn errors(src: &str, result: &ParseResult) -> Vec<(usize, String)> {
    result
        .errors
        .iter()
        .map(|e| {
            (
                src[..e.span.start()].matches('\n').count() + 1,
                e.to_string(),
            )
        })
        .collect()
}

const EXHAUSTED: &str = "nests too deeply for beancount's parser";

/// Expressions `depth` deep, in the shapes that nest.
fn shapes(depth: usize) -> [(&'static str, String); 4] {
    [
        (
            "parens",
            format!("{}1{}", "(".repeat(depth), ")".repeat(depth)),
        ),
        ("signs", format!("{}1", "-".repeat(depth))),
        (
            "sign-paren",
            format!("{}1{}", "-(".repeat(depth), ")".repeat(depth)),
        ),
        (
            "sum-paren",
            format!("{}1{}", "(1+".repeat(depth), ")".repeat(depth)),
        ),
    ]
}

/// A ledger with `expr` in one place an expression may stand, and that
/// place's line.
fn positions(expr: &str) -> Vec<(&'static str, String, usize)> {
    const OPEN: &str = "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n";
    let txn = |posting: &str| format!("{OPEN}2024-01-02 * \"x\"\n{posting}  Assets:B\n");
    vec![
        ("amount", txn(&format!("  Assets:A  {expr} USD\n")), 4),
        (
            "price",
            txn(&format!("  Assets:A  1 HOOL @ {expr} USD\n")),
            4,
        ),
        (
            "total price",
            txn(&format!("  Assets:A  1 HOOL @@ {expr} USD\n")),
            4,
        ),
        (
            "cost",
            txn(&format!("  Assets:A  1 HOOL {{{expr} USD}}\n")),
            4,
        ),
        (
            "total cost",
            txn(&format!("  Assets:A  1 HOOL {{{{{expr} USD}}}}\n")),
            4,
        ),
        (
            "compound cost",
            txn(&format!("  Assets:A  1 HOOL {{1 # {expr} USD}}\n")),
            4,
        ),
        (
            "transaction metadata",
            format!("{OPEN}2024-01-02 * \"x\"\n  key: {expr}\n  Assets:A  1 USD\n  Assets:B\n"),
            4,
        ),
        (
            "posting metadata amount",
            txn(&format!("  Assets:A  1 USD\n    key: {expr} USD\n")),
            5,
        ),
        (
            "balance",
            format!("{OPEN}2024-01-02 balance Assets:A {expr} USD\n"),
            3,
        ),
        (
            "balance tolerance",
            format!("{OPEN}2024-01-02 balance Assets:A 1 ~ {expr} USD\n"),
            3,
        ),
        (
            "price directive",
            format!("{OPEN}2024-01-02 price HOOL {expr} USD\n"),
            3,
        ),
        (
            "custom",
            format!("{OPEN}2024-01-02 custom \"x\" {expr}\n"),
            3,
        ),
        (
            "pushmeta",
            format!("pushmeta key: {expr}\npopmeta key:\n"),
            1,
        ),
    ]
}

/// The issue's shapes, in every place an expression stands, 50,000 deep: no
/// overflow, and the one error beancount's parser would give, on the
/// expression's line. The formatter, which parses too, keeps the text.
#[test]
fn test_parse_deep_nesting_in_every_position_on_a_small_stack() {
    on_small_stack(|| {
        for (shape, expr) in shapes(DEEP) {
            for (place, src, line) in positions(&expr) {
                let result = parse(&src);
                let found = errors(&src, &result);
                assert!(
                    found.len() == 1 && found[0].0 == line && found[0].1.contains(EXHAUSTED),
                    "{shape} in {place}: {found:?}"
                );
                let red = rustledger_parser::cst::parse_red_only(&src);
                assert_eq!(errors(&src, &red), found, "{shape} in {place}, red");
                let formatted = rustledger_parser::format::format_source(&src);
                assert!(formatted.contains(&expr), "{shape} in {place}, formatted");
            }
        }
    });
}

/// The same places 2,000 deep, a depth beancount accepts: clean, and the
/// value is the one the expression has.
#[test]
fn test_parse_nesting_beancount_accepts_is_clean_on_a_small_stack() {
    on_small_stack(|| {
        for (shape, expr) in shapes(2_000) {
            for (place, src, _) in positions(&expr) {
                let result = parse(&src);
                assert_eq!(errors(&src, &result), [], "{shape} in {place}");
            }
        }
        // `-` 2,000 times is `1`; `(1+` 2,000 times is `2001`.
        let src = format!(
            "2024-01-01 * \"x\"\n  Assets:A  {}1 USD\n  Assets:B  {}1{} USD\n  Assets:C\n",
            "-".repeat(2_000),
            "(1+".repeat(2_000),
            ")".repeat(2_000)
        );
        let result = parse(&src);
        let rustledger_core::Directive::Transaction(txn) = &*result.directives[0] else {
            panic!("a transaction");
        };
        let numbers: Vec<String> = txn
            .postings
            .iter()
            .filter_map(|p| p.amount().map(|a| a.number.to_string()))
            .collect();
        assert_eq!(numbers, ["1", "2001"]);
    });
}

/// Where beancount's parser runs out, measured with `bean-check` 3.2.3: a
/// posting amount nested 9,986 deep is accepted, 9,987 is not. rledger's
/// verdict changes at the same depth, on the amount's line.
#[test]
fn test_parse_nesting_at_beancount_stack_limit() {
    on_small_stack(|| {
        for (depth, want) in [(9_986, false), (9_987, true)] {
            let src = format!(
                "2024-01-01 open Assets:A\n\n2024-01-02 * \"x\"\n  Assets:A  {}1{} USD\n  Assets:A\n",
                "(".repeat(depth),
                ")".repeat(depth)
            );
            let found = errors(&src, &parse(&src));
            let exhausted: Vec<usize> = found
                .iter()
                .filter(|(_, m)| m.contains(EXHAUSTED))
                .map(|(l, _)| *l)
                .collect();
            assert_eq!(found.len(), exhausted.len(), "{depth}: {found:?}");
            assert_eq!(exhausted, if want { vec![4] } else { vec![] }, "{depth}");
        }
    });
}

/// The issue's reproducer: 50,000 `(` that never close, then `1 USD`. It is
/// one error on its line, rledger's own (the amount is malformed), which
/// stands for the one beancount's parser gives there (it runs out of stack),
/// and the transaction after it still loads.
#[test]
fn test_parse_issue_3188_reproducer_on_a_small_stack() {
    on_small_stack(|| {
        let src = format!(
            "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n\n\
             2024-01-02 * \"deep\"\n  Assets:A  {}1 USD\n  Assets:B\n\n\
             2024-01-03 * \"after\"\n  Assets:A  1 USD\n  Assets:B\n",
            "(".repeat(DEEP)
        );
        let result = parse(&src);
        let found = errors(&src, &result);
        assert!(
            found.len() == 1
                && found[0].0 == 5
                && found[0].1.contains("invalid arithmetic expression"),
            "{found:?}"
        );
        let narrations: Vec<&str> = result
            .directives
            .iter()
            .filter_map(|d| match &**d {
                rustledger_core::Directive::Transaction(t) => Some(t.narration.as_str()),
                _ => None,
            })
            .collect();
        assert!(narrations.contains(&"after"), "{narrations:?}");
    });
}

/// The fuzz input that found it (`fuzz_parse`, about 3,900 nested `(` in a
/// cost spec): parsed on a small stack, the same through the green and red
/// paths, and formatted.
#[test]
fn test_parse_fuzz_input_3188_on_a_small_stack() {
    let data = include_bytes!("../fuzz/regressions/fuzz_parse/deep-paren-nesting-3188");
    let src = std::str::from_utf8(data).expect("UTF-8").to_string();
    on_small_stack(move || {
        let green = parse(&src);
        let red = rustledger_parser::cst::parse_red_only(&src);
        assert_eq!(
            format!("{:?}", green.directives),
            format!("{:?}", red.directives)
        );
        assert_eq!(errors(&src, &green), errors(&src, &red));
        let formatted = rustledger_parser::format::format_source(&src);
        assert_eq!(formatted.matches('(').count(), src.matches('(').count());
    });
}
