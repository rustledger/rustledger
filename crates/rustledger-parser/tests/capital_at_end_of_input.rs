//! A lone capital letter that is the last byte of the input, with no final
//! newline, is an invalid token to beancount 3.2.3, whose lexer reads its
//! `CAPITAL` token only before a space, a tab or a `\n`. rledger reports it
//! in an otherwise clean file too (compatibility.md P13, #3233); it used to
//! report it only in a file with other parse errors, where its emulation of
//! beancount's parser runs anyway.
//!
//! Every expected line below is bean-check 3.2.3's on the same input.

use rustledger_parser::parse;

/// The lines rledger reports errors on.
fn error_lines(src: &str) -> Vec<usize> {
    let result = parse(src);
    let starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    result
        .errors
        .iter()
        .map(|e| starts.partition_point(|&s| s <= e.span.start()))
        .collect()
}

#[test]
fn test_parse_capital_at_end_of_a_clean_input_is_an_invalid_token() {
    // `Invalid token: 'G'` on the capital's line, each.
    for (src, line) in [
        ("2229-4/3G", 1),
        ("G", 1),
        ("2024-01-01 open Assets:A\n  G", 2),
        ("2024-01-01 open Assets:A G", 1),
        ("2024-01-01 open Assets:A\r\nG", 2),
        ("2024-01-01 open Assets:A\nG\r", 2),
    ] {
        assert_eq!(error_lines(src), [line], "{src:?}");
    }
}

#[test]
fn test_parse_capital_before_a_final_newline_or_in_a_word_is_clean() {
    // No error from beancount on any of these.
    for src in [
        "2229-4/3G\n",
        "2024-01-01 open Assets:A USD",
        "2024-01-01 open Assets:A\n; aG",
        "2024-01-01 open Assets:A\n:G",
    ] {
        assert_eq!(error_lines(src), [] as [usize; 0], "{src:?}");
    }
}
