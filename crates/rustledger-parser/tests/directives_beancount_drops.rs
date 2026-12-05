//! `directives_beancount_drops`: the directives beancount's grammar
//! discards, of every kind, asked only where a parse error is.

use rustledger_parser::{directives_beancount_drops, parse};

fn dropped(src: &str) -> Vec<usize> {
    directives_beancount_drops(src, &parse(src))
}

#[test]
fn test_directives_beancount_drops_an_invalid_token_in_a_posting() {
    let src = "2024-01-01 open Assets:A\n2024-01-02 * \"x\"\n  Assets:A  1 $ USD\n  Assets:B  -1 USD\n2024-01-03 * \"y\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
    // The directives are the open, then the two transactions.
    assert_eq!(dropped(src), [1]);
}

#[test]
fn test_directives_beancount_drops_nothing_without_errors() {
    let src = "2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
    assert!(parse(src).errors.is_empty());
    assert_eq!(dropped(src), [] as [usize; 0]);
}

#[test]
fn test_directives_beancount_drops_keeps_one_its_builder_rejects() {
    // A repeated key is a builder error on a transaction beancount builds,
    // and so is an invalid booking method on an `open`.
    let src = "2024-01-02 * \"x\"\n  kk: 1\n  kk: 2\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
    assert!(!parse(src).errors.is_empty());
    assert_eq!(dropped(src), [] as [usize; 0]);
    let src = "2024-01-01 open Assets:A \"FIFOX\"\n";
    assert!(!parse(src).errors.is_empty());
    assert_eq!(dropped(src), [] as [usize; 0]);
}

/// Every directive kind a syntax error fails is discarded, as in beancount:
/// bean-check 3.2.3 reports each line's syntax error and nothing of the
/// directive. The directive after each, clean, stays.
#[test]
fn test_directives_beancount_drops_every_directive_kind() {
    let cases = [
        // parser-lima `examples_data_error-duplicates`: a second currency
        // list after the first.
        "2024-01-01 open Expenses:Technology NZD NZD GBP\n",
        "2024-01-01 open Assets:A USD $\n",
        "2024-01-01 close Assets:A $\n",
        "2024-01-01 balance Assets:A 1 USD $\n",
        "2024-01-01 balance Assets:A 1 USD ~ 0.1\n",
        "2024-01-01 pad Assets:A Equity:B $\n",
        "2024-01-01 price HOOL 1 USD $\n",
        "2024-01-01 note Assets:A \"n\" $\n",
        "2024-01-01 document Assets:A \"d.pdf\" $\n",
        "2024-01-01 event \"e\" \"v\" $\n",
        "2024-01-01 commodity HOOL $\n",
        "2024-01-01 custom \"c\" \"v\" $\n",
        "2024-01-01 query \"q\" \"SELECT 1\" $\n",
    ];
    for broken in cases {
        let src = format!("{broken}2024-01-02 open Assets:Z\n");
        let result = parse(&src);
        assert!(!result.errors.is_empty(), "{src:?}");
        assert_eq!(result.directives.len(), 2, "{src:?}: kept for the editor");
        assert_eq!(dropped(&src), [0], "{src:?}");
    }
}

#[test]
fn test_directives_beancount_drops_keeps_one_a_later_line_fails() {
    // beancount drops an entry whose next column-0 line starts with an
    // invalid token. This predicate asks only about a directive's own
    // lines, so it does not name it; the entry's postings move no balance
    // in `rledger check` all the same (as in bean-check), and its builder
    // checks are not reported (the reconciler, #3233).
    let src =
        "2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\nthis line is not beancount\n";
    assert!(!parse(src).errors.is_empty());
    assert_eq!(dropped(src), [] as [usize; 0]);
}

#[test]
fn test_directives_beancount_drops_one_a_second_leading_bom_starts() {
    // `<BOM><BOM>2024-...` on line 1: beancount reads the second BOM and the
    // date as one invalid token, and builds nothing there. rledger's tree
    // keeps that BOM as a token of its own before the transaction, so the
    // transaction is asked from the start of its line.
    let src = "\u{feff}\u{feff}2024-01-02 * \"x\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
    assert!(!parse(src).errors.is_empty());
    assert_eq!(dropped(src), [0]);
    // A byte-0 BOM alone is stripped: the transaction is kept.
    let src =
        "\u{feff}2024-01-02 * \"x\"\n  kk: 1\n  kk: 2\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
    assert!(!parse(src).errors.is_empty());
    assert_eq!(dropped(src), [] as [usize; 0]);
}
