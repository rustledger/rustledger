//! Which items the tree-less parse (ADR-0012, `cst::flat`) converts without
//! a tree, and why it sends each other item down the tree path, shape by
//! shape.
//!
//! The parity tests prove that what the tree-less parse converts equals the
//! tree path, and that it converts *something*; the fallback hides it
//! quietly sending a whole class of items to the tree (or giving the wrong
//! reason in `treeless_fallback_stats`, which `examples/treeless_stats.rs`
//! reports). This pins, item by item, the count converted and the fallback
//! reason, from `rustledger_parser::{treeless_parse_stats,
//! treeless_fallback_stats}`.
//!
//! The counters are process-wide, so this file holds ONE test: nothing else
//! in its binary parses while it counts.

use rustledger_parser::{
    StreamedBuild, direct_parse_stats, parse_streamed_with, treeless_fallback_stats,
    treeless_parse_stats,
};

/// An `open` (the item right after one is pinned to the tree path) and a
/// `note`, both kinds with no green converter (reason 0).
const BEFORE: &str = "2024-01-01 open Assets:A\n2024-01-01 note Assets:A \"x\"\n";

/// The fallback reasons, by index into `treeless_fallback_stats`.
const NO_CONVERTER: usize = 0;
const NOT_PLACED: usize = 1;
const RECORDER_FLAGGED: usize = 3;
const NOT_AT_COLUMN_0: usize = 4;
const GREEN_DECLINED: usize = 5;
const CONVERTED: usize = 6;

/// `(items converted without a tree, items offered, the fallback stats'
/// per-reason increments)` for `source`, at both chunkings the parity tests
/// use (which must agree). Also asserts the directives and errors are the
/// tree path's.
fn counted(source: &str) -> (usize, usize, Vec<usize>) {
    let mut runs = Vec::new();
    for (chunk, max_tokens) in [(0, 0), (2_048, 16_384)] {
        let (converted_before, offered_before) = treeless_parse_stats();
        let reasons_before = treeless_fallback_stats();
        let direct_before = direct_parse_stats();
        let treeless = parse_streamed_with(source, chunk, max_tokens, StreamedBuild::Treeless);
        assert_eq!(
            direct_parse_stats(),
            direct_before,
            "the tree-less build offered items to the direct parse"
        );
        let (converted, offered) = treeless_parse_stats();
        let reasons: Vec<usize> = treeless_fallback_stats()
            .iter()
            .zip(&reasons_before)
            .map(|((_, after), (_, before))| after - before)
            .collect();
        let stats = (direct_parse_stats(), treeless_parse_stats());
        let tree = parse_streamed_with(source, chunk, max_tokens, StreamedBuild::Tree);
        assert_eq!(
            (direct_parse_stats(), treeless_parse_stats()),
            stats,
            "the tree build offered items to the direct or tree-less parse"
        );
        assert_eq!(
            format!("{:?}", treeless.directives),
            format!("{:?}", tree.directives),
            "tree-less and tree paths differ on {source:?}"
        );
        assert_eq!(
            format!("{:?}", treeless.errors),
            format!("{:?}", tree.errors),
            "tree-less and tree paths report differently on {source:?}"
        );
        runs.push((
            converted - converted_before,
            offered - offered_before,
            reasons,
        ));
    }
    assert_eq!(
        runs[0], runs[1],
        "the chunking changed what was taken: {source:?}"
    );
    runs.swap_remove(0)
}

#[test]
fn test_treeless_parse_converts_each_shape_or_names_why_not() {
    let txn = "2024-01-02 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n";
    // `(what, item after BEFORE, the reason the item itself counts under)`.
    let cases: &[(&str, &str, usize)] = &[
        ("a plain transaction", txn, CONVERTED),
        ("a price", "2024-01-02 price HOOL 5 USD\n", CONVERTED),
        (
            "a balance",
            "2024-01-02 balance Assets:A 5 USD\n",
            CONVERTED,
        ),
        // Shapes the direct parse declines and the green converter takes.
        (
            "a one-letter currency",
            "2024-01-02 * \"n\"\n  Assets:A  1 X\n  Assets:B\n",
            CONVERTED,
        ),
        (
            "a multi-line narration",
            "2024-01-02 * \"two\nlines\"\n  Assets:A  1 USD\n  Assets:B\n",
            CONVERTED,
        ),
        (
            "a total cost",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {{5 USD}}\n  Assets:B\n",
            CONVERTED,
        ),
        (
            "a units number with no currency",
            "2024-01-02 * \"n\"\n  Assets:A  1\n  Assets:B\n",
            CONVERTED,
        ),
        (
            "a posting flag",
            "2024-01-02 * \"n\"\n  ! Assets:A  1 USD\n  Assets:B\n",
            CONVERTED,
        ),
        // The recorder flags a line or a date.
        (
            "a repeated key",
            "2024-01-02 * \"n\"\n  key: 1\n  key: 2\n  Assets:A  1 USD\n  Assets:B\n",
            RECORDER_FLAGGED,
        ),
        (
            "a posting's `filename` key",
            "2024-01-02 * \"n\"\n  Assets:A  1 USD\n    filename: \"x\"\n  Assets:B\n",
            RECORDER_FLAGGED,
        ),
        (
            "a link as a metadata value",
            "2024-01-02 * \"n\"\n  key: ^l\n  Assets:A  1 USD\n  Assets:B\n",
            RECORDER_FLAGGED,
        ),
        (
            "three header strings",
            "2024-01-02 * \"a\" \"b\" \"c\"\n  Assets:A  1 USD\n  Assets:B\n",
            RECORDER_FLAGGED,
        ),
        (
            "a cost and a price in different currencies",
            "2024-01-02 * \"n\"\n  Assets:A  -1 HOOL {5 USD} @ 6 EUR\n  Assets:B\n",
            RECORDER_FLAGGED,
        ),
        (
            "a negative price",
            "2024-01-02 * \"n\"\n  Assets:A  1 EUR @ -1 USD\n  Assets:B\n",
            RECORDER_FLAGGED,
        ),
        (
            "an invalid date",
            "2024-02-30 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
            RECORDER_FLAGGED,
        ),
        // The item does not start its line.
        ("an indented item", &format!("  {txn}"), NOT_AT_COLUMN_0),
        // The green converter declines the shape.
        (
            "a comment before the item",
            &format!("; c\n{txn}"),
            GREEN_DECLINED,
        ),
        (
            "a price after a blank line",
            "\n2024-01-02 price HOOL 5 USD\n",
            GREEN_DECLINED,
        ),
        (
            "a price with metadata",
            "2024-01-02 price HOOL 5 USD\n  key: \"v\"\n",
            GREEN_DECLINED,
        ),
        (
            "an arithmetic amount",
            "2024-01-02 * \"n\"\n  Assets:A  (1 + 2) USD\n  Assets:B\n",
            GREEN_DECLINED,
        ),
        (
            "a balance with a tolerance",
            "2024-01-02 balance Assets:A 5 ~ 0.01 USD\n",
            GREEN_DECLINED,
        ),
        (
            "a negative balance",
            "2024-01-02 balance Assets:A -5 USD\n",
            GREEN_DECLINED,
        ),
        (
            "a comment line in the body",
            "2024-01-02 * \"n\"\n  ; inner\n  Assets:A  1 USD\n  Assets:B\n",
            GREEN_DECLINED,
        ),
        (
            "a comment after the header",
            "2024-01-02 * \"n\" ; c\n  Assets:A  1 USD\n  Assets:B\n",
            GREEN_DECLINED,
        ),
        // A kind with no green converter.
        ("an `open`", "2024-01-02 open Assets:C\n", NO_CONVERTER),
    ];
    let mut wrong = Vec::new();
    for (what, item, reason) in cases {
        let (converted, offered, reasons) = counted(&format!("{BEFORE}{item}"));
        // BEFORE's `open` and `note`, then the item.
        let mut expected = vec![0; reasons.len()];
        expected[NO_CONVERTER] = 2;
        expected[*reason] += 1;
        let expected_converted = usize::from(*reason == CONVERTED);
        if (converted, offered, &reasons) != (expected_converted, 3, &expected) {
            wrong.push(format!(
                "{what}: converted {converted}, offered {offered}, reasons {reasons:?}; \
                 expected {expected_converted}, 3, {expected:?}"
            ));
        }
    }
    // A flagged item does not taint the clean one after it.
    let flagged = "2024-01-02 * \"n\"\n  key: 1\n  key: 2\n  Assets:A  1 USD\n  Assets:B\n";
    let (converted, offered, reasons) = counted(&format!("{BEFORE}{flagged}{txn}"));
    let mut expected = vec![0; reasons.len()];
    expected[NO_CONVERTER] = 2;
    expected[RECORDER_FLAGGED] = 1;
    expected[CONVERTED] = 1;
    if (converted, offered, &reasons) != (1, 4, &expected) {
        wrong.push(format!(
            "a clean item after a flagged one: converted {converted}, offered {offered}, \
             reasons {reasons:?}; expected 1, 4, {expected:?}"
        ));
    }
    // Not placed: right after an `open` (a chunk never ends after one), and
    // after an item whose last line starts inside a multi-line string.
    for (what, source) in [
        (
            "right after an `open`",
            format!("2024-01-01 open Assets:A\n{txn}"),
        ),
        (
            "right after a multi-line string",
            format!("{BEFORE}2024-01-01 note Assets:A \"two\nlines\"\n{txn}"),
        ),
    ] {
        let (converted, _, reasons) = counted(&source);
        if converted != 0 || reasons[NOT_PLACED] != 1 {
            wrong.push(format!(
                "{what}: converted {converted}, reasons {reasons:?}; expected none converted, \
                 one not placed"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
