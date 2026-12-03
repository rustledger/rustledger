#![no_main]
//! Differential fuzz target for the streamed parse (ADR-0011): the loader's
//! parse, which converts the tree a chunk of top-level items at a time and
//! drops each chunk's tree, must report exactly what the whole-tree parse
//! reports on every input. Run at the smallest chunks (one item each), with
//! and without trimming the tree builder's token cache, and at a few bytes,
//! so every item boundary of a fuzz input is a chunk boundary.
//!
//! The parallel streamed parse (ADR-0011, "Parallel regions") is held to the
//! same result, with a region at every boundary its scan finds (regions of
//! one byte) and at a few dozen bytes, at the loader's cap of 4 threads and
//! with no cap, on the global rayon pool.
//!
//! Every configuration runs at every setting of the loader's parse: the tree
//! path, the tree-less parse (ADR-0012) and the direct parse (ADR-0013), and
//! each is held to the whole-tree parse.
//!
//! A divergence means a pass reads across top-level items without the
//! streaming boundary (or the region merge) carrying what it reads (see
//! ADR-0011, "Cross-item rules").
use libfuzzer_sys::fuzz_target;
use rustledger_parser::{
    StreamedBuild, parse_streamed_parallel_with, parse_streamed_with, parse_without_occurrences,
};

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
    let mut results = Vec::new();
    for build in [
        StreamedBuild::Tree,
        StreamedBuild::Treeless,
        StreamedBuild::Direct,
    ] {
        for (chunk_bytes, max_cached_tokens) in [(0, 0), (0, usize::MAX), (64, 4)] {
            results.push((
                format!(
                    "streamed (chunk={chunk_bytes}, max_tokens={max_cached_tokens}, build={build:?})"
                ),
                parse_streamed_with(src, chunk_bytes, max_cached_tokens, build),
            ));
        }
        for (chunk_bytes, max_cached_tokens, region_bytes, max_threads) in
            [(0, 0, 1, 4), (2_048, 16_384, 1, usize::MAX), (64, 4, 48, 4)]
        {
            results.push((
                format!(
                    "parallel (chunk={chunk_bytes}, max_tokens={max_cached_tokens}, region={region_bytes}, threads={max_threads}, build={build:?})"
                ),
                parse_streamed_parallel_with(
                    src,
                    chunk_bytes,
                    max_cached_tokens,
                    region_bytes,
                    max_threads,
                    build,
                ),
            ));
        }
    }
    for (config, result) in &results {
        let got = observe(result);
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
            assert_eq!(a, b, "{config} vs whole: {field} diverged");
        }
    }
});
