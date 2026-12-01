#![no_main]
//! Differential fuzz target for the streamed parse (ADR-0011): the loader's
//! parse, which converts the tree a chunk of top-level items at a time and
//! drops each chunk's tree, must report exactly what the whole-tree parse
//! reports on every input. Run at the smallest chunks (one item each), with
//! and without trimming the tree builder's token cache, and at a few bytes,
//! so every item boundary of a fuzz input is a chunk boundary.
//!
//! A divergence means a pass reads across top-level items without the
//! streaming boundary carrying what it reads (see ADR-0011, "Cross-item
//! rules").
use libfuzzer_sys::fuzz_target;
use rustledger_parser::{parse_streamed_with, parse_without_occurrences};

fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else {
        return;
    };
    let whole = parse_without_occurrences(src);
    let observe = |r: &rustledger_parser::ParseResult| {
        [
            format!("{:?}", r.directives),
            format!("{:?}", r.errors),
            format!("{:?}", r.options),
            format!("{:?}", r.includes),
            format!("{:?}", r.plugins),
            format!("{:?}", r.comments),
            format!("{:?}", r.warnings),
            format!("{:?}", r.has_leading_bom),
            format!("{:?}", r.__defect_spans()),
        ]
    };
    let expected = observe(&whole);
    for (chunk_bytes, max_cached_tokens) in [(0, 0), (0, usize::MAX), (64, 4)] {
        let streamed = parse_streamed_with(src, chunk_bytes, max_cached_tokens);
        let got = observe(&streamed);
        for (field, (a, b)) in [
            "directives",
            "errors",
            "options",
            "includes",
            "plugins",
            "comments",
            "warnings",
            "has_leading_bom",
            "defect_spans",
        ]
        .iter()
        .zip(expected.iter().zip(&got))
        {
            assert_eq!(
                a, b,
                "streamed (chunk={chunk_bytes}, max_tokens={max_cached_tokens}) vs whole: {field} diverged"
            );
        }
    }
});
