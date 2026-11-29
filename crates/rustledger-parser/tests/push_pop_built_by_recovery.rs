//! Which `pushtag`, `poptag`, `pushmeta` and `popmeta` directives change the
//! tag and metadata stacks is beancount's grammar's call, read from the
//! error oracle's record of the statements it builds: a push or pop its
//! error recovery builds in the middle of a line takes effect, though the
//! line has a syntax error.
//!
//! rledger used to apply a rule of its own instead ("a push or pop whose
//! line has an error changes no state", #2995), which left out exactly
//! these: `  poptag #trip` in a transaction's body did not pop, so the tag
//! leaked into every later transaction and was reported unclosed at the end
//! of the file. Every expectation below was checked against beancount 3.2.3
//! (`beancount.parser.parser.parse_file` and `bean-check`).

use rustledger_core::Directive;
use rustledger_parser::cst::parse_red_only;
use rustledger_parser::{ParseErrorKind, ParseResult, parse};

/// `(line, kind)` of each error, line 0 for an unclosed push (beancount's
/// end of file), sorted.
fn errors(result: &ParseResult, src: &str) -> Vec<(usize, &'static str)> {
    let mut out: Vec<(usize, &'static str)> = result
        .errors
        .iter()
        .map(|e| {
            let line = if matches!(
                e.kind,
                ParseErrorKind::UnclosedPushtag(_) | ParseErrorKind::UnclosedPushmeta(_)
            ) {
                0
            } else {
                1 + src[..e.span.start].matches('\n').count()
            };
            let kind = match e.kind {
                ParseErrorKind::UnclosedPushtag(_) => "unclosed tag",
                ParseErrorKind::UnclosedPushmeta(_) => "unclosed key",
                ParseErrorKind::InvalidPoptag(_) => "absent tag",
                ParseErrorKind::InvalidPopmeta(_) => "absent key",
                _ => "syntax",
            };
            (line, kind)
        })
        .collect();
    out.sort_unstable();
    out
}

/// Each transaction's narration, tags and `where` metadata, in order.
fn transactions(result: &ParseResult) -> Vec<(String, Vec<String>, Option<String>)> {
    result
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Transaction(t) => Some((
                t.narration.to_string(),
                t.tags.iter().map(ToString::to_string).collect(),
                t.meta.get("where").map(ToString::to_string),
            )),
            _ => None,
        })
        .collect()
}

/// Parses `src` with both converters, which agree, and returns the green one.
fn both(src: &str) -> ParseResult {
    let green = parse(src);
    let red = parse_red_only(src);
    assert_eq!(errors(&green, src), errors(&red, src), "{src:?}");
    assert_eq!(transactions(&green), transactions(&red), "{src:?}");
    green
}

#[test]
fn test_parse_poptag_in_transaction_body_pops() {
    let src = "pushtag #trip\n\
               2024-01-01 open Assets:A\n\
               2024-01-01 open Assets:B\n\
               2024-01-02 * \"first\"\n  kk: 1\n  poptag #trip\n\
               2024-01-03 * \"second\"\n  Assets:A  1 USD\n  Assets:B\n";
    let result = both(src);
    // bean-check: `6: syntax error, unexpected POPTAG`, and nothing else:
    // the pop takes effect, so no tag is left unbalanced.
    assert_eq!(errors(&result, src), [(6, "syntax")]);
    let second = transactions(&result)
        .into_iter()
        .find(|(n, _, _)| n == "second")
        .expect("the second transaction loads");
    assert!(second.1.is_empty(), "the popped tag leaked: {second:?}");
}

#[test]
fn test_parse_popmeta_after_invalid_token_pops() {
    // beancount's lexer rejects the `P`; its recovery then builds the
    // `popmeta`, which pops the key. bean-check: `3: syntax error, unexpected
    // CAPITAL`, and nothing else.
    let src = "pushmeta where: \"x\"\n\
               2020-01-01 open Assets:A\n\
               P popmeta where:\n\
               2020-01-02 * \"after\"\n  Assets:A  1 USD\n  Assets:A  -1 USD\n";
    let result = both(src);
    assert_eq!(errors(&result, src), [(3, "syntax")]);
    assert_eq!(
        transactions(&result),
        [("after".to_string(), Vec::new(), None)]
    );
    let src = "pushmeta where:\"\"\nP popmeta where:\n";
    assert_eq!(errors(&both(src), src), [(2, "syntax")]);
}

#[test]
fn test_parse_pushtag_glued_to_option_pushes() {
    // beancount fails the option at `pushtag`, and its recovery builds the
    // `pushtag`: bean-check reports `1: syntax error, unexpected PUSHTAG` and
    // `0: Unbalanced pushed tag: 'x'`, and tags what follows.
    let src = "option \"operating_currency\" \"USD\"pushtag #x\n\
               2024-01-01 * \"t\"\n  Assets:A  1 USD\n  Assets:A  -1 USD\n";
    let result = both(src);
    assert_eq!(errors(&result, src), [(0, "unclosed tag"), (1, "syntax")]);
    assert_eq!(
        transactions(&result),
        [("t".to_string(), vec!["x".to_string()], None)]
    );
}

#[test]
fn test_parse_push_on_a_failed_line_still_pushes_nothing() {
    // The rule #2995 pinned still holds where beancount builds nothing: a
    // push on a line its grammar fails. bean-check: `1` (the `$`), `2`
    // (`Attempting to pop absent tag`).
    let src = "pushtag #t $x\npoptag #t\n";
    assert_eq!(errors(&both(src), src), [(1, "syntax"), (2, "absent tag")]);
}

#[test]
fn test_parse_absent_pop_beancount_builds_is_its_lines_one_error() {
    // beancount reads the `\r` as a blank and builds the pop, of a tag never
    // pushed: its one error on line 2 is `Attempting to pop absent tag`.
    // rledger reports that error, and the stray `\r` (compatibility.md, P3)
    // does not stand for a second one there.
    let src = "  \npoptag \r #a\n";
    assert_eq!(errors(&both(src), src), [(2, "absent tag")]);
    let src = "poptag\r#a\n";
    assert_eq!(errors(&both(src), src), [(1, "absent tag")]);
    // A `popmeta` beancount's recovery builds after tokens it discards on the
    // same line: bean-check reports only the absent key on line 2. rledger's
    // own error for the discarded `T balance Expenses:B` does not stand for a
    // second one.
    let src = "5 document Assets:a\nT balance Expenses:B popmeta kk:\n";
    let line_2: Vec<_> = errors(&both(src), src)
        .into_iter()
        .filter(|(line, _)| *line == 2)
        .collect();
    assert_eq!(line_2, [(2, "absent key")]);
}
