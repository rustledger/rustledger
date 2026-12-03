//! Which items the direct parse (ADR-0013, `cst::direct`) converts straight
//! from their tokens, shape by shape.
//!
//! The parity tests (`streamed_parse_parity`, the fuzz modes, the debug
//! replay) prove that whatever the direct parse converts equals the tree-less
//! and tree paths, and that it converts *something*. Neither notices the
//! direct parse quietly declining a shape its module docs promise to take, or
//! taking one they promise to decline whose result happens to agree: the
//! fallback hides both. This pins the accept set item by item, from
//! `rustledger_parser::direct_parse_stats`.
//!
//! The counters are process-wide, so this file holds ONE test: nothing else
//! in its binary parses while it counts.

use rustledger_parser::{
    StreamedBuild, direct_parse_stats, parse_streamed_with, treeless_parse_stats,
};

/// What every item below follows: an `open` (an item right after one is
/// pinned to the tree path, so the chunk never ends after it) and then a
/// `note`, which the tree path takes and which pins nothing.
const BEFORE: &str = "2024-01-01 open Assets:A\n2024-01-01 note Assets:A \"x\"\n";

/// The items of `item` the direct parse converted from their tokens, after
/// [`BEFORE`] (the first item of a file is never offered).
fn parsed_directly(item: &str) -> usize {
    parsed_directly_in(&format!("{BEFORE}{item}"))
}

/// The items of `source` the direct parse converted from their tokens, at
/// both chunkings the parity tests use. Also asserts the directives and the
/// errors are the tree path's.
fn parsed_directly_in(source: &str) -> usize {
    let item = source;
    let mut counts = Vec::new();
    for (chunk, max_tokens) in [(0, 0), (2_048, 16_384)] {
        let (before, _) = direct_parse_stats();
        let direct = parse_streamed_with(source, chunk, max_tokens, StreamedBuild::Direct);
        let (after, _) = direct_parse_stats();
        let stats = (direct_parse_stats(), treeless_parse_stats());
        let tree = parse_streamed_with(source, chunk, max_tokens, StreamedBuild::Tree);
        assert_eq!(
            (direct_parse_stats(), treeless_parse_stats()),
            stats,
            "the tree build offered items to the direct or tree-less parse"
        );
        assert_eq!(
            format!("{:?}", direct.directives),
            format!("{:?}", tree.directives),
            "direct and tree paths differ on {item:?}"
        );
        assert_eq!(
            format!("{:?}", direct.errors),
            format!("{:?}", tree.errors),
            "direct and tree paths report differently on {item:?}"
        );
        counts.push(after - before);
    }
    assert_eq!(
        counts[0], counts[1],
        "the chunking changed what was taken: {item:?}"
    );
    counts[0]
}

#[test]
fn test_direct_parse_takes_every_documented_shape_and_declines_the_rest() {
    // ---- Taken: every shape of the module docs' grammar. ----
    let taken: &[(&str, &str)] = &[
        (
            "a plain transaction",
            "2024-01-02 * \"p\"\n  Assets:A  1.00 USD\n  Assets:B\n",
        ),
        (
            "the `!` flag",
            "2024-01-02 ! \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "the `txn` flag",
            "2024-01-02 txn \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "no strings",
            "2024-01-02 *\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "payee, narration, tags and links",
            "2024-01-02 * \"p\" \"n\" #t1 #t2 ^l1 ^l2\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a blank before the header's newline",
            "2024-01-02 * \"n\" \n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a negative amount",
            "2024-01-02 * \"n\"\n  Assets:A  -1 USD\n  Assets:B  1 USD\n",
        ),
        (
            "a negated zero",
            "2024-01-02 * \"n\"\n  Assets:A  -0 USD\n  Assets:B\n",
        ),
        (
            "a posting's comment",
            "2024-01-02 * \"n\"\n  Assets:A  1 USD ; why\n  Assets:B ; and\n",
        ),
        (
            "a blank after a posting",
            "2024-01-02 * \"n\"\n  Assets:A  1 USD \n  Assets:B \n",
        ),
        (
            "an empty cost",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {}\n  Assets:B\n",
        ),
        (
            "an empty cost with a blank",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL { }\n  Assets:B\n",
        ),
        (
            "a per-unit cost",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {5 USD}\n  Assets:B\n",
        ),
        (
            "every cost component, blanks around them",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL { 5 USD , 2024-01-01 , \"lot\" }\n  Assets:B\n",
        ),
        (
            "cost components in another order",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {\"lot\", 2024-01-01, 5 USD}\n  Assets:B\n",
        ),
        (
            "a unit price",
            "2024-01-02 * \"n\"\n  Assets:A  1 EUR @ 1.1 USD\n  Assets:B\n",
        ),
        (
            "a total price",
            "2024-01-02 * \"n\"\n  Assets:A  2 EUR @@ 2.2 USD\n  Assets:B\n",
        ),
        (
            "a cost and a price in its currency",
            "2024-01-02 * \"n\"\n  Assets:A  -1 HOOL {5 USD} @ 6 USD\n  Assets:B\n",
        ),
        (
            "metadata on the transaction and its postings",
            "2024-01-02 * \"n\"\n  key: \"v\"\n  num: 3\n  Assets:A  1 USD\n    pk: Assets:A\n  Assets:B\n    pk: 2024-01-01\n",
        ),
        (
            "a posting's metadata at the posting's own indent",
            "2024-01-02 * \"n\"\n  Assets:A  1 USD\n  pk: TRUE\n  Assets:B\n",
        ),
        (
            "a metadata value the recorder looks at, without a defect",
            "2024-01-02 * \"n\"\n  ex: 2 * 3\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a transaction after a blank line",
            "\n2024-01-02 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        ("a price", "2024-01-02 price HOOL 5.00 USD\n"),
        (
            "a price with a blank before its newline",
            "2024-01-02 price HOOL 5 USD \n",
        ),
        ("a balance", "2024-01-02 balance Assets:A 5.00 USD\n"),
    ];
    let mut wrong = Vec::new();
    for (what, item) in taken {
        let n = parsed_directly(item);
        if n != 1 {
            wrong.push(format!("{n} read from its tokens, not 1: {what}: {item:?}"));
        }
    }
    // Several items, each its own: a body ends at the next item, and a
    // price or a transaction at a line of blanks.
    for source in [
        "2024-01-02 price HOOL 5 USD\n2024-01-03 balance Assets:A 1 USD\n2024-01-04 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        "2024-01-02 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n2024-01-03 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n2024-01-04 price HOOL 5 USD\n",
        "2024-01-02 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n  \n2024-01-03 * \"n\"\n  Assets:A  1 USD\n    key: 1\n\n2024-01-04 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        "2024-01-02 price HOOL 5 USD\n  \n2024-01-03 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n  \t\n2024-01-04 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
    ] {
        let several = parsed_directly(source);
        if several != 3 {
            wrong.push(format!(
                "{several} of three items read from their tokens: {source:?}"
            ));
        }
    }
    // The file's own first item, which is never offered (with or without a
    // BOM), and items after a leading BOM (their spans and starts shift by
    // its three bytes, as on the tree path).
    let plain = "2024-01-02 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n";
    for (what, source, expected) in [
        ("the first item of the file", plain.to_string(), 0),
        (
            "items after a leading BOM",
            format!("\u{feff}{BEFORE}{plain}2024-01-03 price HOOL 5 USD\n"),
            2,
        ),
        (
            "a first item after a leading BOM",
            format!("\u{feff}{plain}"),
            0,
        ),
    ] {
        let n = parsed_directly_in(&source);
        if n != expected {
            wrong.push(format!("{n} read from its tokens, not {expected}: {what}"));
        }
    }
    // A flagged item does not taint the clean one after it.
    let after_flagged = parsed_directly(
        "2024-01-02 * \"n\"\n  key: 1\n  key: 2\n  Assets:A  1 USD\n  Assets:B\n2024-01-03 price HOOL 5 USD\n",
    );
    if after_flagged != 1 {
        wrong.push(format!(
            "{after_flagged} read from its tokens, not 1: a clean item after a flagged one"
        ));
    }
    // Pinned to the tree path by the item before it: an `open` (a chunk
    // never ends right after one), and an item whose last line starts
    // inside a multi-line string (a chunk never ends on such a line).
    for (what, source) in [
        (
            "right after an `open`",
            format!("2024-01-01 open Assets:A\n{plain}"),
        ),
        (
            "right after a multi-line string",
            format!("{BEFORE}2024-01-01 note Assets:A \"two\nlines\"\n{plain}"),
        ),
    ] {
        let n = parsed_directly_in(&source);
        if n != 0 {
            wrong.push(format!("{n} read from its tokens, not 0: {what}"));
        }
    }

    // ---- Declined: the shapes the module docs leave to the tree-less path. ----
    let declined: &[(&str, &str)] = &[
        (
            "a comment before the item",
            "; c\n2024-01-02 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a one-letter currency",
            "2024-01-02 * \"n\"\n  Assets:A  1 X\n  Assets:B\n",
        ),
        (
            "a price after a blank line",
            "\n2024-01-02 price HOOL 5 USD\n",
        ),
        (
            "a balance after a blank line",
            "\n2024-01-02 balance Assets:A 5 USD\n",
        ),
        (
            "a price of a one-letter currency",
            "2024-01-02 price X 5 USD\n",
        ),
        ("a balance of no account", "2024-01-02 balance HOOL 5 USD\n"),
        (
            "a price with metadata",
            "2024-01-02 price HOOL 5 USD\n  key: \"v\"\n",
        ),
        (
            "a repeated transaction key",
            "2024-01-02 * \"n\"\n  key: 1\n  key: 2\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a repeated posting key",
            "2024-01-02 * \"n\"\n  Assets:A  1 USD\n    key: 1\n    key: 2\n  Assets:B\n",
        ),
        (
            "a posting's `filename` key",
            "2024-01-02 * \"n\"\n  Assets:A  1 USD\n    filename: \"x\"\n  Assets:B\n",
        ),
        (
            "a posting's `lineno` key",
            "2024-01-02 * \"n\"\n  Assets:A  1 USD\n    lineno: 3\n  Assets:B\n",
        ),
        (
            "a link as a metadata value",
            "2024-01-02 * \"n\"\n  key: ^l\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a metadata value with a defect",
            "2024-01-02 * \"n\"\n  zz: 1/0\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a multi-line narration",
            "2024-01-02 * \"two\nlines\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a multi-line metadata string",
            "2024-01-02 * \"n\"\n  key: \"two\nlines\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "three header strings",
            "2024-01-02 * \"a\" \"b\" \"c\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a string after a tag",
            "2024-01-02 * #t \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "a cost in another currency than the price",
            "2024-01-02 * \"n\"\n  Assets:A  -1 HOOL {5 USD} @ 6 EUR\n  Assets:B\n",
        ),
        (
            "a negative price",
            "2024-01-02 * \"n\"\n  Assets:A  1 EUR @ -1 USD\n  Assets:B\n",
        ),
        (
            "two cost numbers",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {1 USD, 2 USD}\n  Assets:B\n",
        ),
        (
            "two cost dates",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {2024-01-01, 2024-01-01}\n  Assets:B\n",
        ),
        (
            "two cost labels",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {\"a\", \"b\"}\n  Assets:B\n",
        ),
        (
            "a total cost",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {{5 USD}}\n  Assets:B\n",
        ),
        (
            "an invalid cost date",
            "2024-01-02 * \"n\"\n  Assets:A  1 HOOL {2024-02-30}\n  Assets:B\n",
        ),
        (
            "an invalid item date",
            "2024-02-30 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "an amount with no currency",
            "2024-01-02 * \"n\"\n  Assets:A  1\n  Assets:B\n",
        ),
        (
            "a units currency with no number",
            "2024-01-02 * \"n\"\n  Assets:A  USD\n  Assets:B\n",
        ),
        (
            "a posting flag",
            "2024-01-02 * \"n\"\n  ! Assets:A  1 USD\n  Assets:B\n",
        ),
        (
            "an arithmetic amount",
            "2024-01-02 * \"n\"\n  Assets:A  (1 + 2) USD\n  Assets:B\n",
        ),
        (
            "an indented item",
            "  2024-01-02 * \"n\"\n  Assets:A  1 USD\n  Assets:B\n",
        ),
        ("an indented price", "  2024-01-02 price HOOL 5 USD\n"),
        (
            "a balance with a tolerance",
            "2024-01-02 balance Assets:A 5 ~ 0.01 USD\n",
        ),
        ("a negative balance", "2024-01-02 balance Assets:A -5 USD\n"),
    ];
    for (what, item) in declined {
        let n = parsed_directly(item);
        if n != 0 {
            wrong.push(format!("{n} read from its tokens, not 0: {what}: {item:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
