//! Lossless concrete syntax tree (CST) for Beancount.
//!
//! Phase 1 of the parser-CST migration tracked in #1262. Sits inside
//! `rustledger-parser` (no new crate) — phases 2-5 will move the
//! existing AST-style parser internals to delegate to this module
//! and eventually delete the old code paths.
//!
//! # Phase 1 surface
//!
//! - [`SyntaxKind`]: every token and node kind that can appear in the
//!   tree. `num_enum::TryFromPrimitive` for the u16 → enum conversion.
//! - [`BeancountLanguage`]: the rowan `Language` impl + type aliases
//!   ([`SyntaxNode`], [`SyntaxToken`], [`SyntaxElement`]).
//! - [`lossless_kind_tokens`]: drive the lossless lexer (`tokenize_lossless`)
//!   and recover the leading BOM byte-by-byte.
//! - [`parse_flat`]: produce a flat `SOURCE_FILE` tree that round-trips
//!   byte-identically against the source.
//!
//! # Trivia attachment policy (phase 2.0)
//!
//! Phase 1 emits a flat tree, where trivia attachment is a non-
//! question. Phase 2.1+ introduces structural nodes (`DIRECTIVE`,
//! then `POSTING` / `AMOUNT` / `COST_SPEC` / `META_ENTRY` / ...)
//! that wrap token runs. Phase 2.0 pins **the
//! Directive-Terminator Rule**: every directive owns its content
//! tokens PLUS its terminating `NEWLINE`.
//!
//! Short version:
//!
//! - **Same-line trailing** trivia (whitespace + EOL comment
//!   before the terminator) lives INSIDE the directive.
//! - **Inter-directive leading** trivia (blank lines, mid-file
//!   comment blocks) lives INSIDE the NEXT directive.
//! - **File-leading** trivia (before the first content token) is
//!   a direct child of `SOURCE_FILE`.
//! - **File-trailing** trivia (after the file-final directive's
//!   terminator) is also a direct child of `SOURCE_FILE`.
//!
//! Fully symmetric: every directive has the same children shape
//! (optional leading + content + optional same-line trailing +
//! terminator `NEWLINE`). No EOF special case.
//!
//! Phase 2.0 ships NO production helper — the policy is enforced
//! via tree-shape regression tests in `cst::trivia` (private
//! submodule). Phase 2.1's structured parser writes its own
//! streaming, state-aware predicate that produces trees matching
//! those shapes. If the parser drifts, the regression tests fire.
//! See the `trivia` module rustdoc for the full spec, rationale,
//! and recursive-application notes for phase 2.1's grammar.

pub mod ast;
#[cfg(test)]
mod bc_lexer_drift;
pub(crate) mod certify;
mod convert;
mod cost_spec_shape;
mod direct;
mod directive_header;
mod flat;
pub(crate) mod format;
mod green;
mod line_checks;
mod lossless_tokens;
pub(crate) mod meaning;
mod oracle;
mod parser;
mod syntax_kind;
mod tree_builder;
mod trivia;
mod txn_header;

/// Whether `token` is the flag of its transaction header or posting; see
/// `convert::is_flag_token`. Re-exposed here for `ParseResult::is_currency_flag_at`.
pub(crate) fn is_flag_token(token: &crate::SyntaxToken) -> bool {
    convert::is_flag_token(token)
}
pub use convert::{
    PARALLEL_MIN_REGION_BYTES, PARALLEL_PARSE_THREADS, PARALLEL_REGION_BYTES,
    PARALLEL_REGIONS_PER_FILE, StreamedBuild, direct_parse_stats, parallel_parse_stats,
    parallel_region_bytes, parse_red_only, parse_streamed_parallel, parse_streamed_parallel_with,
    parse_streamed_with, parse_streamed_without_occurrences, parse_via_cst, parse_via_cst_opts,
    transaction_holds_invalid_token, treeless_fallback_stats, treeless_parse_stats,
};
pub(crate) use convert::{parse_date_token, token_has_stray_bom};
// Formatter exports do NOT re-export through `cst` — the sole
// import path for the formatter is `rustledger_parser::format`
// (the crate-root sub-module that re-exports the six symbols
// directly from `crate::cst::format`). Round-6 sealed the
// `cst::format` path so there is exactly one import shape per
// formatter symbol from outside the crate.
pub use lossless_tokens::{lossless_kind_tokens, verify_lexer};
#[doc(hidden)]
pub(crate) use oracle::beancount::drops_statement;

/// Whether beancount discards the directive `source` starts with.
///
/// Its grammar builds no statement there, by the reduction trace of its own
/// parse (the error oracle). `source` is the directive's own text from its
/// first token, with what follows it (its next line, at least), so an
/// invalid token there that fails the statement counts too. beancount checks
/// nothing of a directive it does not build, so the validator asks this
/// before it reports such a directive's findings (a `balance` whose
/// tolerance stands after its currency, `1 USD ~ 0.1`, is one).
#[must_use]
pub fn beancount_drops_directive(source: &str) -> bool {
    drops_statement(source)
}

/// The directives of `result` (a parse of `source`) that beancount discards,
/// as indices into `result.directives`, ascending.
///
/// beancount's grammar builds no statement for a directive a syntax error
/// fails (`Assets:A  1 $ USD` in a transaction, `open Assets:A NZD NZD GBP`),
/// so nothing of it reaches its entries: no posting moves a balance, no
/// `open` opens its account, and no check runs on it. rledger's parser keeps
/// such a directive under error recovery, for the editor; the loader leaves
/// these out of the ledger it loads, so every report agrees with
/// beancount's: a posting to an account whose `open` is discarded is
/// `never opened`, as there (#3081 did this for transactions; every kind is
/// asked now). Only a directive a parse error starts in is asked
/// ([`beancount_drops_directive`] over its text and the line after it), so
/// a clean source costs one pass over its errors; one whose next line alone
/// fails it is not named here (its builder checks are dropped by the
/// reconciler, #3233). The validator asks the same of a
/// directive it reads from source text (`dropped_by_beancount` in
/// `rustledger-validate`, for the surfaces that validate a parse directly).
#[must_use]
pub fn directives_beancount_drops(source: &str, result: &crate::ParseResult) -> Vec<usize> {
    if result.errors.is_empty() {
        return Vec::new();
    }
    let mut starts: Vec<usize> = result.errors.iter().map(|e| e.span.start()).collect();
    starts.sort_unstable();
    // The end of the line starting at `at`, its `\n` included.
    let line_end = |at: usize| {
        source.get(at..).map_or(at, |rest| {
            rest.find('\n').map_or(source.len(), |n| at + n + 1)
        })
    };
    let error_in = |from: usize, to: usize| {
        let k = starts.partition_point(|&s| s < from);
        starts.get(k).is_some_and(|&s| s < to)
    };
    result
        .directives
        .iter()
        .enumerate()
        .filter_map(|(i, d)| {
            let end = d.span.end().min(source.len());
            // From the start of its header line: a token before the directive
            // on that line is part of the statement beancount reads (a second
            // BOM at the start of the file, which the tree keeps as a token
            // of its own before line 1's directive, is the start of the
            // invalid token beancount reads there). A byte-0 BOM is stripped,
            // as rledger and the error oracle strip it (P1).
            let file_start = source.len() - crate::bom::strip_leading(source).0.len();
            let start = source
                .as_bytes()
                .get(..d.span.start().min(source.len()))
                .and_then(|before| before.iter().rposition(|&b| b == b'\n'))
                .map_or(file_start, |nl| nl + 1);
            // Its own lines: the header, and the indented lines after it.
            // An error on a later column-0 line alone (one that starts with
            // an invalid token) is not asked about here: the span runs on
            // over such lines to the next directive, so they are cut off.
            // (The entry's builder checks are dropped by the reconciler,
            // and its postings move no balance; #3233.)
            let own_end = {
                let mut at = line_end(start);
                while at < end
                    && source
                        .as_bytes()
                        .get(at)
                        .is_some_and(|b| matches!(b, b' ' | b'\t'))
                {
                    at = line_end(at);
                }
                at.min(end)
            };
            if !error_in(start, own_end.max(start + 1)) {
                return None;
            }
            let text = source.get(start..line_end(end))?;
            beancount_drops_directive(text).then_some(i)
        })
        .collect()
}
pub use oracle::beancount::{
    deviation_overlays as __beancount_deviation_overlays,
    gate_skips_grammar as __beancount_gate_skips_grammar,
    overlaid_slots as __beancount_overlaid_slots, reference_errors as __beancount_reference_errors,
    reference_tokens as __beancount_reference_tokens,
};
pub use parser::{parse_flat, parse_structured};
pub use syntax_kind::{BeancountLanguage, SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken};
