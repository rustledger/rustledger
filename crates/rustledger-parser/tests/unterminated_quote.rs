//! An unterminated `"` must not hide everything after it (#2784).
//!
//! The lexer has one `String` regex. When a `"` has no closing quote before
//! the end of the file, logos reports everything it scanned as ONE error
//! token, so a single typo (`2024-01-01 * "Lunch`) took every later directive
//! with it behind one error that ran to the end of the file. Beancount
//! reports the stray quote and carries on. The error now ends where
//! beancount's invalid token does, at the next space, tab or line end after
//! the quote, and lexing resumes there. A terminated string may still span
//! lines.

use rustledger_core::Directive;
use rustledger_parser::cst::parse_red_only;
use rustledger_parser::logos_lexer::{Token, tokenize_lossless};
use rustledger_parser::{ParseResult, parse, parse_structured};

/// `(kind, start, end)` for each error.
fn errors(result: &ParseResult) -> Vec<(String, usize, usize)> {
    result
        .errors
        .iter()
        .map(|e| (e.kind.to_string(), e.span.start(), e.span.end()))
        .collect()
}

/// The parsed directives as `date kind account` lines.
fn summary(result: &ParseResult) -> Vec<String> {
    result
        .directives
        .iter()
        .map(|d| match &d.value {
            Directive::Open(o) => format!("{} open {}", o.date, o.account),
            Directive::Note(n) => format!("{} note {} {:?}", n.date, n.account, n.comment),
            Directive::Transaction(t) => format!("{} txn {} postings", t.date, t.postings.len()),
            other => panic!("unexpected directive {other:?}"),
        })
        .collect()
}

/// Lossless, and the green-wired `parse` agrees with the pure-red path.
fn assert_invariants(src: &str) {
    let mut at = 0;
    for (token, span) in tokenize_lossless(src) {
        assert_eq!(span.start, at, "{src:?}: gap or overlap before {token:?}");
        at = span.end;
    }
    assert_eq!(at, src.len(), "{src:?}");
    assert_eq!(parse_structured(src).text().to_string(), src, "{src:?}");
    let (green, red) = (parse(src), parse_red_only(src));
    assert_eq!(
        format!("{:?}", green.directives),
        format!("{:?}", red.directives),
        "{src:?}"
    );
    assert_eq!(
        format!("{:?}", green.errors),
        format!("{:?}", red.errors),
        "{src:?}"
    );
}

const UNEXPECTED: &str = "parse error: unexpected input";

/// The errors `spans` stand for: the line error first, then each invalid token
/// after the first on the line, named, as beancount reports each one. A line
/// error that holds one invalid token alone is named by it (its line ending
/// is no part of it).
fn expected_errors(src: &str, spans: &[(usize, usize)]) -> Vec<(String, usize, usize)> {
    spans
        .iter()
        .enumerate()
        .map(|(k, &(s, e))| {
            let message = if k == 0 && spans.len() > 1 {
                UNEXPECTED.to_string()
            } else {
                let name: String = src[s..e]
                    .trim_end_matches(['\r', '\n'])
                    .chars()
                    .flat_map(char::escape_debug)
                    .collect();
                format!("{UNEXPECTED}: invalid token '{name}'")
            };
            (message, s, e)
        })
        .collect()
}

#[test]
fn test_parse_unterminated_quote_keeps_the_following_directives() {
    let cases: [(&str, &[(usize, usize)], &[&str]); 4] = [
        (
            "\"\n2024-01-02 open Assets:B\n2024-01-03 open Assets:C\n",
            &[(0, 2)],
            &["2024-01-02 open Assets:B", "2024-01-03 open Assets:C"],
        ),
        (
            "2024-01-01 open Assets:A\n\"x\r\n2024-01-02 open Assets:B\r\n",
            &[(25, 29)],
            &["2024-01-01 open Assets:A", "2024-01-02 open Assets:B"],
        ),
        // An escaped quote cannot close the string either.
        (
            "2024-01-01 open Assets:A\n\"a\\\"b\n2024-01-02 open Assets:B\n",
            &[(25, 31)],
            &["2024-01-01 open Assets:A", "2024-01-02 open Assets:B"],
        ),
        // The last line: nothing follows, nothing changes.
        (
            "2024-01-01 open Assets:A\n\"tail",
            &[(25, 30)],
            &["2024-01-01 open Assets:A"],
        ),
    ];
    for (src, spans, expected) in cases {
        let result = parse(src);
        assert_eq!(errors(&result), expected_errors(src, spans), "{src:?}");
        assert_eq!(summary(&result), expected, "{src:?}");
        assert_invariants(src);
    }
}

/// The reported shape: a narration typo. Everything after it is kept, as in
/// beancount. The parse keeps the transaction itself too, for the editor,
/// with the invalid token `"Lunch` (beancount's `Invalid token: '"Lunch'`, its
/// only error there) reported once. The loader leaves it out of the ledger it
/// loads, as beancount drops it (`directives_beancount_drops`, #3081), so
/// `rledger check` reports what bean-check reports: its postings move no
/// balance (a `balance` after it fails in both).
#[test]
fn test_parse_unterminated_narration_keeps_the_rest_of_the_ledger() {
    let src = "2024-01-01 * \"Lunch\n  Assets:A  1 USD\n  Assets:B\n2024-01-02 open Assets:B\n";
    let result = parse(src);
    assert_eq!(
        errors(&result),
        [(format!("{UNEXPECTED}: invalid token '\\\"Lunch'"), 13, 19)]
    );
    assert_eq!(
        summary(&result),
        ["2024-01-01 txn 2 postings", "2024-01-02 open Assets:B"]
    );
    assert_invariants(src);
}

/// The other way a string scan fails: a `\` right before a line break
/// (`\\.` does not match a newline) inside an otherwise closed multi-line
/// string. The scan stops there, not at the end of the file, and lexing
/// resumes after the quote's invalid run: every quote in the scanned region
/// was escaped, so it is glued to its `\` and lies inside an invalid run too.
/// Each line of the region is its own invalid token (`"ab`, `cd\`, `ef"`),
/// and the directives after it parse, as in beancount. Pinned here because
/// the lexer's comment reasons about this case.
#[test]
fn test_parse_backslash_before_newline_in_a_string_keeps_its_pairing() {
    let src = "2024-01-01 note Assets:A \"ab\ncd\\\nef\"\n\
               2024-01-02 open Assets:B\n\
               2024-01-03 note Assets:A \"z\"\n\
               2024-01-04 open Assets:C\n";
    let result = parse(src);
    assert_eq!(
        errors(&result),
        [
            (format!("{UNEXPECTED}: invalid token '\\\"ab'"), 25, 28),
            (format!("{UNEXPECTED}: invalid token 'cd\\\\'"), 29, 33),
            (format!("{UNEXPECTED}: invalid token 'ef\\\"'"), 33, 37),
        ]
    );
    assert_eq!(
        summary(&result),
        [
            "2024-01-02 open Assets:B",
            "2024-01-03 note Assets:A \"z\"",
            "2024-01-04 open Assets:C"
        ]
    );
    assert_invariants(src);
}

/// The error token is the quote's run of non-blank characters, ending before
/// the line's `\r\n`; lexing resumes with the `Newline`.
#[test]
fn test_tokenize_lossless_unterminated_quote_ends_at_its_line() {
    let tokens = tokenize_lossless("\"ab\r\nx");
    let shapes: Vec<(&Token<'_>, usize, usize)> =
        tokens.iter().map(|(t, s)| (t, s.start, s.end)).collect();
    assert!(
        matches!(
            shapes.as_slice(),
            [(Token::Error("\"ab"), 0, 3), (Token::Newline, 3, 5), ..]
        ),
        "{shapes:?}"
    );
}

/// A terminated string still spans lines, and a later string still closes a
/// quote that only LOOKED unterminated on its own line.
#[test]
fn test_parse_terminated_multiline_strings_are_unchanged() {
    for (src, expected) in [
        (
            "2024-01-01 note Assets:A \"two\nlines\"\n2024-01-02 open Assets:B\n",
            &[
                "2024-01-01 note Assets:A \"two\\nlines\"",
                "2024-01-02 open Assets:B",
            ][..],
        ),
        (
            "2024-01-01 note Assets:A \"a\r\nb\"\r\n",
            &["2024-01-01 note Assets:A \"a\\r\\nb\""][..],
        ),
    ] {
        let result = parse(src);
        assert!(result.errors.is_empty(), "{src:?}: {:?}", result.errors);
        assert_eq!(summary(&result), expected, "{src:?}");
        assert_invariants(src);
    }
}

/// A column-0 tag followed by a stray quote (#2781). `#TODO` lexes as a
/// tag, as in beancount, and the line is an error; the quote no longer
/// swallows the directives after it. Each case matches beancount 3.2.3: the
/// errors are on the tag's line, one for the line (beancount's `unexpected
/// TAG`) and one for each invalid token on it (`buy`, the quote, `monitor`),
/// and the same directives survive. When a later
/// quote closes the string, the string legitimately spans lines and the
/// lines inside it are lost in beancount too.
#[test]
fn test_parse_tag_line_with_a_stray_quote_keeps_the_following_directives() {
    let cases: [(&str, &[(usize, usize)], &[&str]); 6] = [
        // The reported shape.
        (
            "#TODO buy 27\" monitor\n2024-01-02 open Assets:B\n2024-01-03 open Assets:C\n",
            &[(0, 22), (6, 9), (12, 13), (14, 21)],
            &["2024-01-02 open Assets:B", "2024-01-03 open Assets:C"],
        ),
        (
            "#TODO buy 27\" monitor\r\n2024-01-02 open Assets:B\r\n2024-01-03 open Assets:C\r\n",
            &[(0, 23), (6, 9), (12, 13), (14, 21)],
            &["2024-01-02 open Assets:B", "2024-01-03 open Assets:C"],
        ),
        (
            "#TODO \"x\n2024-01-02 open Assets:B\n",
            &[(0, 9), (6, 8)],
            &["2024-01-02 open Assets:B"],
        ),
        // A directive-looking line after the tag.
        (
            "#TODO 2024-01-01 open Assets:A \"x\n2024-01-02 open Assets:B\n2024-01-03 open Assets:C\n",
            &[(0, 34), (31, 33)],
            &["2024-01-02 open Assets:B", "2024-01-03 open Assets:C"],
        ),
        // The last line: nothing follows.
        (
            "2024-01-01 open Assets:A\n#TODO \"x",
            &[(25, 33), (31, 33)],
            &["2024-01-01 open Assets:A"],
        ),
        // A later quote closes the string, so it spans lines 1 to 4.
        (
            "#TODO buy 27\" monitor\n2024-01-02 open Assets:B\n2024-01-03 open Assets:C\n\
             2024-01-04 note Assets:B \"hello\"\n2024-01-05 open Assets:D\n",
            &[(0, 105), (6, 9), (98, 104)],
            &["2024-01-05 open Assets:D"],
        ),
    ];
    for (src, spans, expected) in cases {
        let result = parse(src);
        assert_eq!(errors(&result), expected_errors(src, spans), "{src:?}");
        assert_eq!(summary(&result), expected, "{src:?}");
        assert_invariants(src);
    }
}
