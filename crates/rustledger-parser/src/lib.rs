//! Beancount parser built on a Logos lexer + structured CST.
//!
//! [`parse`] tokenizes via [`logos_lexer`], constructs a lossless
//! CST through [`parse_structured`], and walks it via the
//! converter in `cst::convert` to produce a [`ParseResult`] with
//! the typed AST plus errors, options, includes, plugins,
//! comments, and currency occurrences.
//!
//! # Features
//!
//! - Full Beancount syntax support (all 12 directive types)
//! - Error recovery (continues parsing after errors)
//! - Precise source locations for error reporting
//! - Support for includes, options, plugins
//!
//! # Example
//!
//! ```ignore
//! use rustledger_parser::parse;
//!
//! let source = r#"
//! 2024-01-15 * "Coffee Shop" "Morning coffee"
//!   Expenses:Food:Coffee  5.00 USD
//!   Assets:Cash
//! "#;
//!
//! let result = parse(source);
//! assert!(result.errors.is_empty());
//! assert_eq!(result.directives.len(), 1);
//! ```

#![forbid(unsafe_code)]
#![warn(missing_docs)]
// Never-panic surface: the parser must handle malformed input gracefully (no
// panics — see AGENTS.md), so production code must not `unwrap`/`expect`.
// `not(test)` scopes the deny to non-test builds, exempting this crate's own
// `#[cfg(test)]` code (it compiles with `cfg(test)`); integration tests under
// `tests/` are separate crates. Proven-safe production sites (parser invariants
// like "the root is always SOURCE_FILE") carry an audited `#[allow]` with reason.
#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used))]

pub mod bom;
pub mod cst;
mod diagnostics;
mod error;
#[cfg(test)]
mod linear_time;
pub mod logos_lexer;

/// Opinionated CST-backed formatter entries.
///
/// **Sole** import path for the formatter surface - `format_source`,
/// `format_source_with_parsed`, `try_format_source`, `format_node`,
/// `format_node_range`, `format_node_with_alignment`,
/// `format_node_range_with_alignment`, `format_parsed_range`, `PostingAlignment`,
/// `compute_alignment`, `canonicalize_directives`, `Canonicalizer`,
/// `CanonicalizeError`, `FormatOptions`, `LineEnding`. The
/// flat crate-root re-exports were removed in round-5 and the
/// duplicate `crate::cst::format` path was sealed in round-6 of
/// the PR #1284 reviews, so a future deprecation can be done at
/// exactly one site.
pub mod format {
    #[doc(hidden)]
    pub use crate::cst::certify::FormatReport;
    #[doc(hidden)]
    pub use crate::cst::format::{
        __format_source_report, __format_source_report_with_options,
        __try_format_source_grouped_at_exit,
    };
    pub use crate::cst::format::{
        CanonicalizeError, Canonicalizer, FormatOptions, GroupingStyle, LineEnding,
        PostingAlignment, canonicalize_directives, compute_alignment, display_width, format_node,
        format_node_grouped, format_node_range, format_node_range_grouped,
        format_node_range_with_alignment, format_node_with_alignment, format_parsed_range,
        format_parsed_range_with_options, format_parsed_with_options, format_source,
        format_source_grouped, format_source_with_options, format_source_with_parsed,
        format_source_with_parsed_grouped, try_format_source, try_format_source_grouped,
    };
    #[doc(hidden)]
    pub use crate::cst::meaning::{
        __comment_stream, __defect_lines, __error_lines, __same_meaning, same_directive,
    };
}

pub use cst::{
    BeancountLanguage, PARALLEL_MIN_REGION_BYTES, PARALLEL_PARSE_THREADS, PARALLEL_REGION_BYTES,
    PARALLEL_REGIONS_PER_FILE, StreamedBuild, SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken,
    beancount_drops_directive, direct_parse_stats, directives_beancount_drops,
    lossless_kind_tokens, parallel_parse_stats, parallel_region_bytes, parse_flat,
    parse_streamed_parallel, parse_streamed_parallel_with, parse_streamed_with,
    parse_streamed_without_occurrences, parse_structured, parse_via_cst, parse_via_cst_opts,
    transaction_holds_invalid_token, treeless_fallback_stats, treeless_parse_stats, verify_lexer,
};

// Rowan types CST consumers need. Flat re-exports at the crate
// root match the surrounding `SyntaxNode` / `SyntaxToken` shape -
// downstream `use rustledger_parser::{SyntaxNode, TextRange};`
// resolves both halves uniformly without a sub-module hop.
//
// The set covers what LSP handlers need for tree walking:
// - `TextRange` / `TextSize`: byte-offset ranges on every node
// - `TokenAtOffset`: cursor-position lookup
// - `WalkEvent`: preorder / postorder traversal for folding-range
//   and semantic-tokens implementations
// - `NodeOrToken`: pattern-matching `SyntaxElement` children
// - `Direction`: sibling iteration
//
// `GreenNode` is deliberately NOT re-exported - it's the
// thread-safe storage backing for `SyntaxNode` but downstream
// consumers should walk via the cursor API, not the green tree.
//
// **Stability.** These types are versioned in lockstep with this
// crate, NOT with `rowan` directly. A rowan minor bump that
// changes any of these will require a coordinated bump of this
// crate so the re-export contract holds at THIS crate's semver.
pub use error::{
    COST_PRICE_CURRENCY_MISMATCH, EntryCheck, NumberError, ParseError, ParseErrorKind,
};
pub use logos_lexer::{
    is_valid_account_name, is_valid_account_name_strict, is_valid_currency, leading_date_len,
};
pub use rowan::{Direction, NodeOrToken, TextRange, TextSize, TokenAtOffset, WalkEvent};
pub use rustledger_core::{
    FIRST_PLACEHOLDER_FILE_ID, InternedStr, SYNTHESIZED_FILE_ID, Span, Spanned, is_source_file_id,
};

use rustledger_core::Directive;

/// Result of parsing a beancount file.
///
/// Marked `#[non_exhaustive]` so external consumers must go through
/// [`parse`] rather than constructing the struct by literal. Future
/// field additions (e.g., diagnostic metadata, source-map back-
/// references) then land as non-breaking changes.
#[derive(Debug)]
#[non_exhaustive]
pub struct ParseResult {
    /// Successfully parsed directives.
    pub directives: Vec<Spanned<Directive>>,
    /// Options found in the file.
    pub options: Vec<(String, String, Span)>,
    /// Include directives found.
    pub includes: Vec<(String, Span)>,
    /// Plugin directives found.
    pub plugins: Vec<(String, Option<String>, Span)>,
    /// Standalone comments found in the file.
    pub comments: Vec<Spanned<String>>,
    /// Parse errors encountered.
    pub errors: Vec<ParseError>,
    /// Deprecation warnings.
    pub warnings: Vec<ParseWarning>,
    /// Every `Currency` token the parser consumed, paired with its
    /// interned value and source-byte range.
    ///
    /// Source-position-aware tooling (LSP rename / references /
    /// document-highlight) walks this list to produce edits, locations,
    /// and highlights without resorting to string search of the source,
    /// which produces false positives in comments, payee strings,
    /// account-name segments, etc. The order matches source order
    /// because the parser fills it as tokens are consumed (and the
    /// parser is strictly forward-advancing, including on error
    /// recovery).
    ///
    /// **Flags are not currencies.** A one-letter transaction or
    /// posting flag (`T` in `2024-01-16 T "Transfer"`, `P` before a
    /// posting's account) lexes as a `Currency` token too, but it is
    /// left out of this list: it is the directive's flag, and a rename
    /// or highlight of a currency `T` must not touch it.
    ///
    /// **Error-recovery contract.** Tokens consumed during a
    /// directive that ultimately fails to parse remain in this list.
    /// Rationale: the lexer's classification of a token as a
    /// `Currency` is independent of whether the surrounding syntax is
    /// valid, and tooling that wants to rename or highlight a
    /// currency the user typed should follow that classification.
    /// Do not "clean up" partially-consumed entries after a parse
    /// failure - that would hide real currency identifiers from
    /// downstream tooling while the user is mid-edit.
    ///
    /// **`file_id` is always 0 in parser output.** The parser
    /// processes one file at a time and doesn't know its own file
    /// id. The loader sets the correct id on each entry via
    /// `.with_file_id(n)` when assembling a multi-file `SourceMap`,
    /// the same way it does for `directives`. Per-file consumers
    /// (today: every LSP handler) can ignore `file_id`; future
    /// multi-file consumers must remember to thread it through.
    pub currency_occurrences: Vec<Spanned<rustledger_core::Currency>>,
    /// Every `Account` token the parser consumed, paired with its
    /// interned value and source-byte range.
    ///
    /// Mirrors [`Self::currency_occurrences`] for the account
    /// shape. The CST conversion (`walk_descendants_once`) tracks
    /// every `ACCOUNT` token whose ancestors do NOT include an
    /// `ERROR_NODE`. The LSP rename handler (phase 5.4) walks
    /// this list to emit exact-span edits without resorting to
    /// per-directive substring search, which used to produce
    /// false positives wherever an account-name fragment appeared
    /// inside a payee string, a STRING-typed metadata value, or a
    /// comment. ACCOUNT-typed metadata values (e.g.
    /// `counterparty: Assets:Bank`) DO produce an `ACCOUNT` token
    /// at the lexer level and ARE included in this list - so a
    /// rename of `Assets:Bank` correctly rewrites that metadata
    /// value too.
    ///
    /// **Migration status (#1262 phase 5.4).** Only the LSP
    /// rename handler currently consumes this index. The sibling
    /// handlers `references`, `document_highlight`, and
    /// `linked_editing` still walk the typed AST with substring
    /// search for accounts (see those modules' rustdoc); migrating
    /// them to consume `account_occurrences` is tracked as a
    /// phase 5.5+ follow-up.
    ///
    /// **Error-recovery contract.** Two notions of "failing
    /// directive" need to be distinguished:
    ///
    /// - A directive that PARSES SYNTACTICALLY but whose
    ///   typed-AST conversion errors (e.g.,
    ///   [`crate::ParseErrorKind::InvalidBookingMethod`] on an
    ///   `open Assets:Bank "GARBAGE"`). The ACCOUNT node is
    ///   intact in the CST and NOT inside an `ERROR_NODE`. The
    ///   token IS tracked - tooling can still rename it during
    ///   the mid-edit state.
    /// - A directive so garbled that the CST wraps the region
    ///   in an `ERROR_NODE`. The ACCOUNT token is inside an
    ///   `ERROR_NODE` and is NOT tracked. This is deliberate -
    ///   the recovery boundary is fuzzy and including such
    ///   tokens would surface as confusing rename hits inside
    ///   garbage source.
    ///
    /// # Limitations
    ///
    /// The list is undifferentiated: declarations (from
    /// open/close/balance/pad/note/document) and references
    /// (from posting accounts and ACCOUNT-typed metadata) are
    /// mixed together. There is no equivalent of the
    /// [`Self::commodity_declaration_spans`] helper used for currencies
    /// (the account case has six declaration directive shapes vs.
    /// the single `Commodity` shape, so no symmetric helper
    /// exists yet). A future go-to-definition migration will need
    /// either a re-walk over `directives` or an additional
    /// `account_declarations: Vec<Span>` field.
    ///
    /// **`file_id` is always 0 in parser output** - same loader
    /// contract as `currency_occurrences`.
    pub account_occurrences: Vec<Spanned<rustledger_core::Account>>,
    /// `true` iff the parsed source began with a UTF-8 BOM (strict
    /// byte 0).
    ///
    /// This is the **single source of truth** for downstream consumers
    /// that need to know whether to preserve a leading BOM on output
    /// (notably `format_source`). Do NOT inspect the source bytes
    /// directly; the parser already handled the strip/detect logic in
    /// one place ([`crate::bom::strip_leading`]) and stored the result
    /// here. Reproducing the check elsewhere is exactly the contract-
    /// drift class of bug this field was introduced to eliminate.
    ///
    /// Span coordinates in this `ParseResult` are in the **original
    /// source frame** - i.e., if `has_leading_bom` is true, spans
    /// already include the 3-byte BOM offset and index directly into
    /// the caller's source.
    pub has_leading_bom: bool,
    /// The lossless CST root the converter walked to produce
    /// everything above. Stored as a [`rowan::GreenNode`], which
    /// is `Send + Sync` and reference-counted internally, so an
    /// `Arc<ParseResult>` (the shape the LSP caches per document)
    /// shares this handle across handler invocations without
    /// re-parsing.
    ///
    /// **Prefer [`Self::syntax_node`]** over reading this field
    /// directly. The method is the supported entry point: it
    /// returns a [`SyntaxNode`] (the cursor-API view), keeps the
    /// `rowan::GreenNode` type name out of consumer code, and
    /// shields callers from minor rowan upgrades that touch the
    /// `GreenNode` shape. The field is public for two reasons —
    /// the exhaustive destructure in
    /// [`__baseline_canonical_payload`] needs to bind it, and
    /// `Arc::clone`-style sharing patterns benefit from direct
    /// access — but downstream code should reach for the method.
    ///
    /// **Byte-offset frame: post-BOM.** The CST is built from
    /// the BOM-stripped source — the parser strips a strict-
    /// byte-0 UTF-8 BOM (see [`crate::bom::strip_leading`]) and
    /// feeds the stripped slice to `parse_structured`. So every
    /// `TextRange` / `TextSize` reachable through this tree is
    /// in the **post-BOM** byte frame: an offset of `0` here
    /// corresponds to byte `BOM_LEN == 3` of the original source
    /// when [`Self::has_leading_bom`] is `true`. This differs
    /// from the typed-AST fields above ([`Self::directives`],
    /// [`Self::currency_occurrences`], [`Self::account_occurrences`],
    /// [`Self::errors`], …), whose spans the converter
    /// pre-shifts back into the *original*-source frame so
    /// downstream consumers can index directly into the caller's
    /// source bytes. CST-walking consumers must apply the
    /// equivalent shift themselves: subtract `BOM_LEN` when
    /// translating an original-source offset down to a CST
    /// offset (e.g., `cst.token_at_offset(orig - BOM_LEN)`), and
    /// add `BOM_LEN` back when emitting an original-source
    /// position from a `TextRange`. The LSP `selection_range`
    /// handler does this — see its rustdoc and the
    /// `bom_prefixed_source_does_not_shift_ranges` regression
    /// test.
    ///
    /// **Canonical-payload exclusion.** This field is deliberately
    /// NOT fed into [`__baseline_canonical_payload`]. The green
    /// node is a redundant cache of the source bytes; the
    /// existing `directives` / `currency_occurrences` /
    /// `account_occurrences` / `errors` fields already capture
    /// everything downstream consumers track for drift detection.
    /// Adding the green node's `Debug` output would multiply
    /// the fingerprint size without surfacing any new drift
    /// signal. The corresponding `assert_field_in_hash` arm is
    /// also intentionally absent in `tests/corpus_baseline.rs`.
    /// A negative-form test (`__canonical_payload_excludes_syntax_root`
    /// in this file) pins the exclusion: it confirms that mutating
    /// `syntax_root` while every other field is equal does NOT
    /// change the canonical payload bytes.
    pub syntax_root: rowan::GreenNode,
    /// File-wide alignment columns the formatter would use for
    /// this source — pre-computed at parse time so hot formatting
    /// paths skip the `O(N_postings)` per-call walk.
    ///
    /// `PostingAlignment` is `Copy`; pass it directly into the
    /// `_with_alignment` variants of the formatter
    /// ([`crate::format::format_node_with_alignment`],
    /// [`crate::format::format_node_range_with_alignment`],
    /// [`crate::format::format_source_with_parsed`]) to reuse this
    /// cached value. The LSP `format_document` /
    /// `range_formatting` fallback handlers, the FFI `format.source`
    /// endpoint, and the WASM `ParsedLedger::format` bridge all
    /// consume the cache to skip both the redundant parse and the
    /// redundant alignment walk.
    ///
    /// **Computed on first ask, then cached.** Nothing populates this at
    /// parse time any more; the first call to [`ParseResult::alignment`]
    /// computes it from `syntax_root` and every later call is free. Because
    /// the value is derived from the tree WHEN ASKED rather than snapshotted
    /// at parse time, the staleness hazard the old eager field carried — a
    /// consumer mutating `directives` or `syntax_root` through their `pub`
    /// handles and leaving a stale alignment behind — only exists if the
    /// mutation happens after something already forced the cache.
    ///
    /// **Equivalence pinned.**
    /// `parse_result_alignment_cache::*` (7 fixtures) assert that
    /// `parse(s).alignment()` equals
    /// `compute_alignment(&SourceFile::cast(parse(s).syntax_node()).unwrap())`
    /// across representative fixtures, so a `compute_alignment` change that
    /// breaks the contract fails CI. `parse_leaves_the_alignment_uncomputed_until_asked`
    /// separately pins that parsing does not force it — the value is the same
    /// either way, so nothing else would notice the cost coming back.
    ///
    /// **Canonical-payload exclusion.** Excluded from
    /// [`__baseline_canonical_payload`] for the same reason as
    /// `syntax_root`: it's a redundant derivation of `directives`
    /// content. Mutating it without changing `directives` would
    /// silently flip the corpus hash; including it in the
    /// payload would change the hash for every source with a
    /// non-default alignment (i.e. essentially every real
    /// Beancount file). The exclusion is pinned by
    /// `canonical_payload_excludes_alignment`.
    /// Lazily computed; see [`ParseResult::alignment`].
    alignment: std::sync::OnceLock<crate::format::PostingAlignment>,
    /// The spans of every parse error found before the passes that quiet
    /// errors beancount does not report (bison's recovery window, the rest
    /// of a line after an invalid token): a superset of [`Self::errors`]'
    /// spans, in the original-source frame.
    ///
    /// A quieted error still marks text the parser could not read. The
    /// formatter copies every directive holding one verbatim, as it does a
    /// directive holding a reported error: rebuilt from its typed values, the
    /// directive would lose that text (`include E` after a failed line
    /// became `include`).
    ///
    /// Excluded from [`__baseline_canonical_payload`]: what it adds over
    /// `errors` is a formatter-internal input, not an observable.
    pub(crate) defect_spans: Vec<Span>,
}

impl ParseResult {
    /// The spans of every parse error found before the passes that quiet
    /// what beancount does not report: a superset of [`Self::errors`]'
    /// spans. **Internal**: for the formatter round-trip oracle, which lets
    /// a line inside bison's recovery window gain a reported error the
    /// formatter's normalization uncovers, as long as the line was already
    /// unread text.
    #[doc(hidden)]
    #[must_use]
    pub fn __defect_spans(&self) -> &[Span] {
        &self.defect_spans
    }

    /// The currency token at byte `offset`, if the lexer read one there.
    ///
    /// A cursor sitting at either end of the token counts, as it does for
    /// an editor's word-at-cursor. Editor surfaces (the LSP and the WASM
    /// editor) use this instead of a word-character scan, which splits
    /// `/6J` at the `/` and `BRK.B` at the `.`: the token span is the
    /// lexer's own classification, so it cannot drift from the parser.
    #[must_use]
    pub fn currency_at(&self, offset: usize) -> Option<&Spanned<rustledger_core::Currency>> {
        self.currency_occurrences
            .iter()
            .find(|occ| occ.span.start() <= offset && offset <= occ.span.end())
    }

    /// Spans of the *declared* currency token of each `commodity`
    /// directive: exactly one per directive, the first currency token
    /// within its span.
    ///
    /// Editor surfaces use this to tell a declaration from a use. "The
    /// occurrence lies inside a `commodity` directive" is not enough: the
    /// directive's metadata can hold a currency or an amount
    /// (`2024-01-01 commodity USD` / `  alias: EUR`), and `EUR` there is a
    /// use. The first currency inside the span is the declared one, because
    /// the declared currency is read before the indented metadata.
    ///
    /// A `HashSet`, so "is this occurrence a declaration?" is O(1).
    #[must_use]
    pub fn commodity_declaration_spans(&self) -> std::collections::HashSet<Span> {
        self.directives
            .iter()
            .filter(|d| matches!(&d.value, Directive::Commodity(_)))
            .filter_map(|d| {
                self.currency_occurrences
                    .iter()
                    .find(|o| o.span.start() >= d.span.start() && o.span.end() <= d.span.end())
                    .map(|o| o.span)
            })
            .collect()
    }

    /// How many times `currency` is used: its occurrences in
    /// [`Self::currency_occurrences`], less its `commodity` declarations
    /// ([`Self::commodity_declaration_spans`]).
    ///
    /// Every position that yields a currency token counts: amounts (posting
    /// units, `balance`, `price`), cost specs, `@`/`@@` prices, `open`
    /// constraint lists, and currency or amount metadata and `custom`
    /// values. The "Used in" count of the LSP hover and of the WASM editor
    /// hover (`getHoverInfo`), so the two cannot disagree (#3559).
    #[must_use]
    pub fn currency_usage_count(&self, currency: &str) -> usize {
        let declarations = self.commodity_declaration_spans();
        self.currency_occurrences
            .iter()
            .filter(|o| o.value == currency && !declarations.contains(&o.span))
            .count()
    }

    /// The account token at byte `offset`, if the parser read one there.
    ///
    /// The account counterpart of [`Self::currency_at`], with the same
    /// end-inclusive rule. An account may hold any non-ASCII character
    /// (`Assets:A😀`, a combining mark, #2906), which a word-character scan
    /// over prose would either split the name at or, if it took every
    /// non-ASCII character, run across `、` and `。` in a narration; the
    /// token span is the lexer's own, so neither happens.
    #[must_use]
    pub fn account_at(&self, offset: usize) -> Option<&Spanned<rustledger_core::Account>> {
        // Occurrences are in source order and do not overlap, so the first
        // one ending at or after `offset` is the only candidate.
        let i = self
            .account_occurrences
            .partition_point(|occ| occ.span.end() < offset);
        self.account_occurrences
            .get(i)
            .filter(|occ| occ.span.start() <= offset)
    }

    /// Whether a one-letter flag that lexes as a currency token starts
    /// at byte `offset` (the `T` in `2024-01-16 T "Transfer"`, a `P`
    /// before a posting's account).
    ///
    /// Such a flag is not a currency, so it is not in
    /// [`Self::currency_occurrences`] and [`Self::currency_at`] does
    /// not return it. Editor surfaces that fall back to a word scan use
    /// this to keep the flag from being read as the currency of the
    /// same name. Every other flag (`*`, `!`, `#`, a `FLAG` letter such
    /// as `?`, and the `txn` keyword) is false here: none of them can be
    /// read as a currency, and `txn` must stay a word so its keyword
    /// hover still works. The flag is the one `Transaction::flag` /
    /// `Posting::flag` read, so it cannot disagree with the parsed
    /// directive.
    #[must_use]
    pub fn is_currency_flag_at(&self, offset: usize) -> bool {
        let bom_offset = if self.has_leading_bom { 3 } else { 0 };
        let Some(offset) = offset.checked_sub(bom_offset) else {
            return false;
        };
        let root = self.syntax_node();
        let Ok(offset) = u32::try_from(offset) else {
            return false;
        };
        let offset = TextSize::from(offset);
        if offset >= root.text_range().end() {
            return false;
        }
        root.token_at_offset(offset).any(|t| {
            t.kind() == SyntaxKind::CURRENCY
                && t.text_range().start() == offset
                && crate::cst::is_flag_token(&t)
        })
    }

    /// Whether the U+FEFF at byte `offset` is a stray mid-file BOM: one the
    /// lexer could not place in a token, which `BomInDirectiveBody` reports.
    ///
    /// A BOM inside a string literal is string content (beancount keeps it,
    /// #2910) and one inside a comment is part of the comment, so both are
    /// false here, as is the leading BOM the parser strips and any offset
    /// that does not start a U+FEFF. Editor surfaces that remove stray BOMs
    /// (the LSP's "Remove BOM" quick fix) use this rather than every U+FEFF
    /// in a diagnostic's span: a line-wide span can hold a string's BOM too.
    /// It is the same per-token rule the parser's diagnostics use, so the
    /// two cannot disagree.
    #[must_use]
    pub fn is_stray_bom_at(&self, offset: usize) -> bool {
        let bom_offset = if self.has_leading_bom { 3 } else { 0 };
        let Some(offset) = offset.checked_sub(bom_offset) else {
            return false;
        };
        let root = self.syntax_node();
        let Ok(offset) = u32::try_from(offset) else {
            return false;
        };
        let offset = TextSize::from(offset);
        if offset >= root.text_range().end() {
            return false;
        }
        root.token_at_offset(offset).any(|t| {
            t.text_range().contains(offset)
                && crate::cst::token_has_stray_bom(t.kind(), t.text())
                && t.text()
                    .get(usize::from(offset - t.text_range().start())..)
                    .is_some_and(|rest| rest.starts_with(crate::bom::BOM_CHAR))
        })
    }

    /// Cursor-API view of the lossless CST that produced this
    /// `ParseResult`. Equivalent to
    /// `SyntaxNode::new_root(self.syntax_root.clone())`.
    ///
    /// Construction is an `Arc` bump (the green node's internal
    /// refcount); cheap enough to call per request. This is the
    /// supported entry point for CST consumers — prefer it over
    /// reading [`Self::syntax_root`] directly, so the `rowan`
    /// dependency stays an implementation detail.
    #[must_use]
    pub fn syntax_node(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.syntax_root.clone())
    }

    /// File-wide alignment columns the formatter would use, computed on
    /// first call and cached.
    ///
    /// This used to be computed eagerly by every parse and stored as a
    /// public field. `compute_alignment` walks the tree through the RED ast
    /// accessors (`Posting::flag`, `Amount::is_arithmetic`, ...), and rowan
    /// allocates a `Box<NodeData>` per red node with no recycling — so every
    /// caller paid a full formatter pass whether or not it ever formatted
    /// anything. Measured by ablation, it was 5.7%-12.3% of ALL instructions
    /// depending on workload, and ~34% of the process's allocations.
    ///
    /// Only the formatter reads it (`format_source_with_parsed`, and through
    /// it the LSP, `rledger format` and `doctor roundtrip`), so it is now
    /// paid for by those callers alone. The caching contract they relied on
    /// is unchanged: the first call computes, every later call is free, and
    /// the value equals a fresh `compute_alignment` on the same tree — which
    /// is what `parse_result_alignment_cache::*` pins.
    ///
    /// `OnceLock`, deliberately, not `OnceCell`: `ParseResult` is shared as
    /// `Arc<ParseResult>` across the LSP's threads and there is a
    /// compile-time assertion below that it stays `Send + Sync`.
    ///
    /// # Panics
    ///
    /// Panics if `syntax_root` is not a `SOURCE_FILE`, matching
    /// [`crate::format::format_node_grouped`]. It always is — `parse_via_cst`
    /// builds the root — and the alternative considered here, falling back to
    /// `PostingAlignment::default()`, is worse than a panic: it would format
    /// the whole file to the wrong columns while looking like it worked.
    #[must_use]
    pub fn alignment(&self) -> crate::format::PostingAlignment {
        *self.alignment.get_or_init(|| {
            use crate::cst::ast::AstNode as _;
            // Precondition as in `format_node_grouped`, which panics on the
            // same breach rather than guessing an alignment.
            #[allow(clippy::expect_used)]
            let source_file = crate::cst::ast::SourceFile::cast(self.syntax_node())
                .expect("ParseResult::syntax_root is always a SOURCE_FILE");
            crate::cst::format::compute_alignment(
                &source_file,
                crate::cst::format::GroupingStyle::default(),
            )
        })
    }
}

// Compile-time assertion: `ParseResult` is shared as
// `Arc<ParseResult>` across the LSP's main thread and its
// background worker (see `rustledger-lsp/src/main_loop.rs`).
// A future field whose type is not `Send + Sync` (e.g. an `Rc`,
// a `Cell`, or a non-thread-safe handle) would silently break
// the LSP build at the call site, far from the parser change
// that caused it. This assertion fences the invariant at the
// definition site so the parser crate's own build fails first.
const _: fn() = || {
    const fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<ParseResult>();
};

/// A warning from the parser (non-fatal).
#[derive(Debug, Clone)]
pub struct ParseWarning {
    /// The warning message.
    pub message: String,
    /// Location in source.
    pub span: Span,
}

impl ParseWarning {
    /// Create a new warning.
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
        }
    }
}

/// Parse beancount source code.
///
/// Routes through the CST-backed implementation
/// ([`parse_via_cst`]): a lossless Logos lexer feeds a structured
/// CST builder, and the converter in `crate::cst::convert` walks
/// the resulting tree to produce the [`ParseResult`].
///
/// # Arguments
///
/// * `source` - The beancount source code to parse
///
/// # Returns
///
/// A `ParseResult` containing directives, options, includes, plugins, and errors.
#[must_use]
pub fn parse(source: &str) -> ParseResult {
    parse_via_cst(source)
}

/// Parse a date as the parser reads a `DATE` token.
///
/// The rule is beancount's: `text` must lex as one `DATE` token (a year of
/// four or more ASCII digits, then a month and a day, joined by `-` or `/`;
/// see [`leading_date_len`]), whose fields are read as integers (`2024-01-15`,
/// `2024/1/15` and `02024-001-015` are all 2024-01-15), with a year from 1 to
/// 9999 and a real month and day. `24-01-15` is refused, as the parser
/// refuses it.
///
/// For callers that build directives from text outside the parser (embedder
/// input), so a date they accept is one the parser accepts (#2856).
///
/// # Errors
///
/// Returns why `text` is not such a date (`day 30 out of range for 2024-02`,
/// `year 0 out of range`), as the parser's `InvalidDateValue` error states it.
pub fn parse_date(text: &str) -> Result<rustledger_core::NaiveDate, String> {
    if leading_date_len(text) != Some(text.len()) {
        return Err("not a date (a year of four or more digits, a month and a day)".to_string());
    }
    cst::parse_date_token(text).ok_or_else(|| diagnostics::describe_invalid_date(text))
}

/// Parse beancount source for the processing pipeline, **without** collecting
/// the `currency_occurrences` / `account_occurrences` indices.
///
/// Those two indices are consumed only by the LSP. The loader / CLI processing
/// path (`rustledger_loader::load` and friends) never reads them, so skipping
/// their collection avoids the largest per-token allocation+CPU cost in the
/// parser (one `Account::new` / `Currency::new` plus an in-`ERROR_NODE` ancestor
/// walk per `ACCOUNT` / `CURRENCY` token). The returned [`ParseResult`] is
/// identical to [`parse`]'s except both occurrence vectors are empty.
///
/// Editor / LSP callers that need rename / references / highlight data must use
/// [`parse`] instead.
#[must_use]
pub fn parse_without_occurrences(source: &str) -> ParseResult {
    parse_via_cst_opts(source, /* collect_occurrences = */ false)
}

/// Parse beancount source code, returning only directives and errors.
///
/// This is a simpler interface when you don't need options/includes/plugins.
#[must_use]
pub fn parse_directives(source: &str) -> (Vec<Spanned<Directive>>, Vec<ParseError>) {
    let result = parse(source);
    (result.directives, result.errors)
}

/// Canonical hash-payload serialization for the corpus baseline
/// (#1262 phase 0). **Internal**: this exists only so the baseline
/// integration test can hash a `ParseResult` without listing fields
/// outside the defining crate.
///
/// Returns a byte string that uniquely identifies the `ParseResult`'s
/// observable content. Directives route through `serde_json::to_value`
/// to normalize metadata order (an `FxHashMap` order until #2835, the
/// map's insertion order since); all
/// other fields use `Debug` formatting, which is deterministic for
/// `Vec`-based types.
///
/// **Why this lives in `rustledger-parser` instead of the test:**
/// `ParseResult` is `#[non_exhaustive]`, which blocks exhaustive
/// destructuring from external crates (including the integration
/// test). Performing the destructure here forces the compiler to
/// flag any field added to `ParseResult` that the canonical
/// serialization does not feed into its output. Without this, a new
/// `ParseResult` field could silently exit the baseline fingerprint -
/// the BOM-flag-omission class of bug the round-3 review caught.
///
/// **Add a new field?** Add a binding (NOT `_`) AND a hasher feed
/// line to the destructure below. The compiler enforces the binding;
/// reviewers must enforce the feed.
///
/// **Determinism precondition:** this routes directives through
/// `serde_json::to_value`, which is only sort-stable when
/// `serde_json`'s `preserve_order` feature is **off**. Cargo feature
/// unification can flip this on workspace-wide; the unit test
/// `serde_json_object_is_sorted` in this crate's tests catches that
/// flip before the canonical hash silently desyncs.
#[doc(hidden)]
#[must_use]
pub fn __baseline_canonical_payload(result: &ParseResult) -> Vec<u8> {
    let ParseResult {
        directives,
        options,
        includes,
        plugins,
        comments,
        errors,
        warnings,
        currency_occurrences,
        account_occurrences,
        has_leading_bom,
        syntax_root,
        alignment,
        defect_spans,
    } = result;
    // Both `syntax_root` and `alignment` are redundant
    // derivations of fields already in the canonical payload
    // (`syntax_root` of the source bytes captured by
    // `directives`/`occurrences`/`errors`; `alignment` of the
    // posting widths inside `directives`). Bind them so the
    // compiler still flags future field additions on this
    // exhaustive destructure, but discard them from the canonical
    // payload. Pinned by `canonical_payload_excludes_syntax_root`
    // and `canonical_payload_excludes_alignment`.
    let _ = syntax_root;
    let _ = alignment;
    let _ = defect_spans;
    let mut out: Vec<u8> = Vec::new();
    let directives_json = serde_json::to_value(directives)
        .map_or_else(|e| format!("serialize-error:{e}"), |v| v.to_string());
    out.extend_from_slice(b"directives:");
    out.extend_from_slice(directives_json.as_bytes());
    out.extend_from_slice(b"\noptions:");
    out.extend_from_slice(format!("{options:?}").as_bytes());
    out.extend_from_slice(b"\nincludes:");
    out.extend_from_slice(format!("{includes:?}").as_bytes());
    out.extend_from_slice(b"\nplugins:");
    out.extend_from_slice(format!("{plugins:?}").as_bytes());
    out.extend_from_slice(b"\ncomments:");
    out.extend_from_slice(format!("{comments:?}").as_bytes());
    out.extend_from_slice(b"\nerrors:");
    out.extend_from_slice(format!("{errors:?}").as_bytes());
    out.extend_from_slice(b"\nwarnings:");
    out.extend_from_slice(format!("{warnings:?}").as_bytes());
    out.extend_from_slice(b"\ncurrency_occurrences:");
    out.extend_from_slice(format!("{currency_occurrences:?}").as_bytes());
    out.extend_from_slice(b"\naccount_occurrences:");
    out.extend_from_slice(format!("{account_occurrences:?}").as_bytes());
    out.extend_from_slice(b"\nhas_leading_bom:");
    out.extend_from_slice(format!("{has_leading_bom:?}").as_bytes());
    out
}

#[cfg(test)]
mod canonical_payload_determinism {
    //! Guard against cargo feature unification silently enabling
    //! `serde_json/preserve_order` workspace-wide. When `preserve_order`
    //! is OFF, `serde_json::Value::Object` is BTreeMap-backed and sorts
    //! its keys; when ON, it's IndexMap-backed and preserves insertion
    //! order. `__baseline_canonical_payload` relies on the sort-stable
    //! behavior to neutralize `FxHashMap` iteration order in directive
    //! metadata. A workspace crate flipping the feature on would make
    //! canonical hashes vary with hashbrown state across machines -
    //! the very class of bug the canonicalization was added to
    //! prevent. This test fails fast and points at the cargo-feature
    //! cause instead of letting the corpus baseline mysteriously drift.
    use serde_json::json;

    #[test]
    fn serde_json_object_is_sorted() {
        // Insertion order `b, a` would survive under `preserve_order`.
        // Default features sort to `a, b`.
        let v = json!({ "b": 1, "a": 2 });
        let s = v.to_string();
        assert!(
            s.starts_with("{\"a\""),
            "serde_json::Value::Object is not sorting keys (got {s}). \
             This means cargo feature unification turned on \
             serde_json/preserve_order somewhere in the workspace. \
             The corpus baseline's canonical hash assumes sorted \
             Object keys to neutralize FxHashMap iteration order in \
             directive metadata. Find the crate that enabled \
             `serde_json = {{ ..., features = [\"preserve_order\"] }}` \
             and remove it, or thread an alternative canonicalization \
             through __baseline_canonical_payload.",
        );
    }
}

#[cfg(test)]
mod cached_syntax_root_matches_fresh_parse {
    //! The `selection_range` handler (and any future CST-walking
    //! handler) consumes [`ParseResult::syntax_root`] instead of
    //! re-invoking [`crate::parse_structured`]. The safety
    //! argument is "the cached green root is the same tree the
    //! converter walked, which is the same tree a fresh
    //! `parse_structured` would return."
    //!
    //! Today that argument is trivially true because the cache is
    //! populated directly from the converter's `source_file`.
    //! But if a future change introduces post-conversion CST
    //! mutation (span rewrites, error-recovery splicing, trivia
    //! reattachment) the cached root would diverge from a fresh
    //! re-parse — silently, since nothing else compares the two
    //! trees. This test pins the invariant across a small fixture
    //! set covering empty source, every directive kind, error
    //! recovery, mid-file BOM, and metadata-bearing transactions.
    use super::{cst::ast::AstNode as _, cst::ast::SourceFile, parse};

    fn assert_round_trip(label: &str, source: &str) {
        let parsed = parse(source);
        let (stripped, _bom) = crate::bom::strip_leading(source);
        let fresh = SourceFile::parse_stripped(stripped)
            .syntax()
            .green()
            .to_owned();
        assert_eq!(
            parsed.syntax_root, fresh,
            "cached syntax_root diverged from fresh parse_structured for {label}: \n\
             this means something is mutating the green tree between converter \
             capture and consumer access. The two are supposed to be identical."
        );
    }

    #[test]
    fn empty_source() {
        assert_round_trip("empty", "");
    }

    #[test]
    fn simple_directive() {
        assert_round_trip("open", "2024-01-01 open Assets:Bank USD\n");
    }

    #[test]
    fn every_directive_shape() {
        assert_round_trip(
            "directive zoo",
            r#"option "title" "Test"
plugin "myplugin"
include "other.beancount"
2024-01-01 open Assets:Bank USD
2024-01-01 commodity USD
2024-06-15 * "Coffee"
  Assets:Bank  -5.00 USD
  Expenses:Food
2024-12-31 close Assets:Bank
2024-01-31 balance Assets:Bank 100 USD
2024-01-15 pad Assets:Bank Equity:Opening
2024-01-15 note Assets:Bank "deposit pending"
2024-01-15 event "location" "SF"
2024-01-15 price USD 1.00 EUR
"#,
        );
    }

    #[test]
    fn with_parse_errors() {
        // Trigger error recovery (unterminated string, garbled
        // directive) to ensure the post-pass `fixup_directive_spans`
        // and error-node wrapping don't drift between cache and
        // fresh re-parse.
        assert_round_trip(
            "broken",
            "2024-01-01 open Assets:Bank \"unterminated\n2024-01-02 garbage line here\n",
        );
    }

    #[test]
    fn with_metadata_and_comments() {
        assert_round_trip(
            "metadata",
            r#"; standalone comment
2024-01-01 open Assets:Bank USD
  payee_account: Assets:Other
2024-06-15 * "Coffee"  ; eol comment
  memo: "morning"
  Assets:Bank  -5.00 USD
"#,
        );
    }
}

#[cfg(test)]
mod canonical_payload_excludes_syntax_root {
    //! Pins the deliberate exclusion of `ParseResult::syntax_root`
    //! from [`__baseline_canonical_payload`]. The exclusion is
    //! documented in three places (the field's rustdoc, the
    //! destructure comment in `__baseline_canonical_payload`, and
    //! the CHANGELOG entry under `[Unreleased] / Features`) but
    //! none of those are executable. A future contributor
    //! mechanically pattern-matching on "all fields get an arm"
    //! could add a `syntax_root` feed to the canonical payload —
    //! the corpus manifest would silently drift on every source
    //! that touched the green tree.
    //!
    //! This test mutates `syntax_root` while leaving every other
    //! field equal, and asserts the canonical payload bytes are
    //! unchanged.
    use super::{__baseline_canonical_payload, parse};

    #[test]
    fn mutating_syntax_root_does_not_change_canonical_payload() {
        let src_a = "2024-01-01 open Assets:Bank USD\n";
        // A different source produces a different green tree but
        // we want every OTHER field equal; pick a source that
        // produces an identical typed ParseResult on every field
        // EXCEPT `syntax_root`. Empty source is the simplest
        // counterexample for "syntax_root differs"; we go further
        // and synthesize the mutation explicitly to keep the test
        // independent of the converter's behavior.
        let parsed_a = parse(src_a);
        let mut mutated = parse(src_a);
        // Replace the green tree with a freshly-parsed but
        // structurally-different one. `parse("")` gives an empty
        // SOURCE_FILE green root; the original has an OPEN_DIRECTIVE
        // child. Other fields will differ for `parse("")`, so we
        // construct the mutation by swapping ONLY the field.
        mutated.syntax_root = parse("").syntax_root;

        let payload_original = __baseline_canonical_payload(&parsed_a);
        let payload_mutated = __baseline_canonical_payload(&mutated);
        assert_eq!(
            payload_original, payload_mutated,
            "canonical payload changed after mutating only `syntax_root`. \
             Either the destructure in `__baseline_canonical_payload` \
             grew a `syntax_root` feed line (revert that — the field \
             is deliberately excluded; see its rustdoc), or another \
             field now reads from `syntax_root` indirectly. Either \
             way the corpus manifest is about to drift."
        );
    }
}

#[cfg(test)]
mod canonical_payload_excludes_alignment {
    //! Pins the deliberate exclusion of `ParseResult::alignment`
    //! from [`__baseline_canonical_payload`]. Same shape as
    //! `canonical_payload_excludes_syntax_root`: mutate the field,
    //! re-hash, assert unchanged.
    //!
    //! Including `alignment` in the canonical payload would change
    //! the corpus hash for every source whose postings determine
    //! non-default column widths — i.e. essentially every real
    //! Beancount file. The field is a derivation of `directives`
    //! content (already in the payload via the typed-AST hash);
    //! it carries no independent drift signal.
    use super::{__baseline_canonical_payload, parse};
    use crate::cst::format::PostingAlignment;

    /// `parse` must NOT compute the alignment.
    ///
    /// This is the whole point of the change and nothing else asserts it: the
    /// value is identical either way, so an eager computation would be
    /// invisible to every other test while costing 7.6%-12.4% of the
    /// program's instructions depending on workload.
    ///
    /// Checks the cache is empty after `parse`, that asking fills it, and
    /// that the answer still equals a fresh `compute_alignment` on the same
    /// tree.
    #[test]
    fn parse_leaves_the_alignment_uncomputed_until_asked() {
        use crate::cst::ast::AstNode as _;

        let src = "\
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
";
        let parsed = parse(src);
        assert!(
            parsed.alignment.get().is_none(),
            "parse computed the alignment eagerly — that is the cost this \
             change removed, and it is invisible in output because the value \
             is the same either way",
        );

        let asked = parsed.alignment();
        assert!(
            parsed.alignment.get().is_some(),
            "asking must populate the cache",
        );

        let fresh = crate::cst::format::compute_alignment(
            &crate::cst::ast::SourceFile::cast(parsed.syntax_node()).expect("root casts"),
            crate::cst::format::GroupingStyle::default(),
        );
        assert_eq!(
            asked, fresh,
            "the lazily-computed value must equal a fresh computation",
        );
    }

    #[test]
    fn mutating_alignment_does_not_change_canonical_payload() {
        let src = "\
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
";
        let parsed = parse(src);
        let mutated = parse(src);
        // Synthesize a different PostingAlignment value: bump number_col
        // by 100. Real-world alignment would never be this wide
        // for the fixture, so we get a guaranteed-different cache.
        //
        // `set` rather than assignment now that the cache is a `OnceLock`.
        // It succeeds precisely because `parse` no longer fills it — which is
        // the point of this change, so a failure here would mean the eager
        // computation came back.
        mutated
            .alignment
            .set(PostingAlignment {
                number_col: parsed.alignment().number_col + 100,
                number_width: parsed.alignment().number_width + 7,
            })
            .expect("parse must leave the alignment cache empty");

        let payload_original = __baseline_canonical_payload(&parsed);
        let payload_mutated = __baseline_canonical_payload(&mutated);
        assert_eq!(
            payload_original, payload_mutated,
            "canonical payload changed after mutating only `alignment`. \
             Either the destructure in `__baseline_canonical_payload` \
             grew an `alignment` feed line (revert that — the field \
             is deliberately excluded), or another field now reads \
             from `alignment` indirectly. Either way the corpus \
             manifest is about to drift across every source with \
             postings.",
        );
    }
}

#[cfg(test)]
mod parse_result_alignment_cache {
    //! Pins the equivalence between `ParseResult::alignment` (the
    //! pre-computed cache populated by `parse_via_cst`) and a
    //! fresh `compute_alignment` call on the same syntax tree.
    //! A converter change that forgets to refresh the cache, or a
    //! `compute_alignment` change that breaks the cache's
    //! semantics, fails this test before reaching the LSP.
    use super::parse;
    use crate::cst::ast::{AstNode, SourceFile};
    use crate::cst::format::compute_alignment;

    fn assert_equivalent(label: &str, source: &str) {
        let result = parse(source);
        let source_file = SourceFile::cast(result.syntax_node())
            .expect("ParseResult::syntax_node() must be a SOURCE_FILE");
        let fresh = compute_alignment(&source_file, crate::cst::format::GroupingStyle::default());
        assert_eq!(
            result.alignment(),
            fresh,
            "ParseResult::alignment() diverged from a fresh \
             compute_alignment call for {label}: cached = {:?}, fresh = {:?}. \
             The accessor and this test must agree on how the alignment is \
             derived from the tree — most likely the accessor's \
             `GroupingStyle` no longer matches the one used here, or \
             compute_alignment's semantics changed.",
            result.alignment(),
            fresh,
        );
    }

    #[test]
    fn empty_source() {
        assert_equivalent("empty", "");
    }

    #[test]
    fn open_only_no_postings() {
        assert_equivalent("open only", "2024-01-01 open Assets:Bank USD\n");
    }

    #[test]
    fn single_transaction() {
        assert_equivalent(
            "single txn",
            "\
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
",
        );
    }

    #[test]
    fn multi_transaction_varying_widths() {
        assert_equivalent(
            "varying widths",
            "\
2024-01-15 * \"A\"
  Assets:Bank  -5.00 USD
  Expenses:Food
2024-02-15 * \"B\"
  Assets:Investment:Long:Path  -123456.78 USD
  Expenses:Tax  100.00 USD
",
        );
    }

    #[test]
    fn arithmetic_amounts() {
        assert_equivalent(
            "arithmetic amounts",
            "\
2024-01-15 * \"Split\"
  Assets:Bank  -10.00 + 5.00 USD
  Expenses:Misc
",
        );
    }

    #[test]
    fn parse_errors() {
        // Even on parse-error files the cache must match a fresh
        // call. The LSP fallback path consumes the cache through
        // a broken file, so equivalence under error recovery is
        // load-bearing.
        assert_equivalent(
            "broken",
            "\
2024-01-15 * \"x\"
  Assets:Bank  -5.00 USD
}}}garbage
2024-02-15 * \"y\"
  Assets:Other  100.00 USD
",
        );
    }

    /// Mid-transaction recovery: when the WIDEST transaction's body
    /// breaks (becomes `ERROR_NODE` because a posting is
    /// syntactically incomplete), its postings are EXCLUDED from
    /// `compute_alignment` because the wrapping Transaction node
    /// fails the `ast::Directive::Transaction::cast` check inside
    /// the alignment walk. The cache reflects only the
    /// successfully-parsed transactions' alignment; this is the
    /// behavior the LSP fallback observes when format-on-type fires
    /// during a mid-edit broken state. The test pins the
    /// equivalence (cache matches fresh call) so the producer-side
    /// invariant holds even in this awkward transitional state.
    ///
    /// Note for users: as the user keeps typing and the parser
    /// recovers/breaks the wrapping Transaction across edits, the
    /// alignment columns may visibly shift. This is unavoidable
    /// without speculatively recovering wide-account information
    /// from the broken transaction's source bytes — out of scope
    /// for the cache.
    #[test]
    fn mid_transaction_error_node() {
        // First transaction has wide accounts (Assets:Investment:Long:Path)
        // but is broken — the posting line ends with garbage that
        // the recovery should wrap into an ERROR_NODE around the
        // whole transaction. Second transaction (narrow accounts)
        // parses cleanly. The cache's alignment reflects only the
        // narrow transaction's widths.
        assert_equivalent(
            "mid-transaction breakage",
            "\
2024-01-15 * \"wide broken\"
  Assets:Investment:Long:Path  -123456.78 USD }}}
  Expenses:Tax
2024-02-15 * \"narrow clean\"
  Assets:Bank  -5.00 USD
  Expenses:Food
",
        );
    }
}

#[cfg(test)]
mod currency_at {
    //! [`ParseResult::currency_at`] returns the lexer's currency token at a
    //! byte offset, ends inclusive, so editor surfaces see `/6J` and
    //! `BRK.B` whole (#2807).

    use super::parse;

    #[test]
    fn test_currency_usage_count_excludes_only_the_declaration() {
        // USD: declared (not a use), then a constraint, a cost, a total
        // price and a balance. EUR: only in the commodity's metadata, which
        // is a use, not a declaration.
        let source = r#"2024-01-01 commodity USD
  alias: EUR
2024-01-01 open Assets:Cash USD
2024-01-01 open Assets:Broker
2024-01-02 *
  Assets:Broker  1 STOCK {10 USD}
  Assets:Cash   -10 USD @@ 10 USD
2024-01-03 balance Assets:Cash -10 USD
"#;
        let result = parse(source);
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        assert_eq!(result.commodity_declaration_spans().len(), 1);
        assert_eq!(result.currency_usage_count("USD"), 5);
        assert_eq!(result.currency_usage_count("EUR"), 1);
        assert_eq!(result.currency_usage_count("STOCK"), 1);
        assert_eq!(result.currency_usage_count("GBP"), 0);
    }

    #[test]
    fn test_currency_at_returns_whole_token() {
        let source = "2024-01-01 open Assets:Futures /6J,BRK.B\n";
        let result = parse(source);
        let at = |offset| {
            result
                .currency_at(offset)
                .map(|o| (o.value.to_string(), o.span.start(), o.span.end()))
        };
        for offset in [31, 32, 34] {
            assert_eq!(
                at(offset),
                Some(("/6J".to_string(), 31, 34)),
                "offset {offset}"
            );
        }
        assert_eq!(at(37), Some(("BRK.B".to_string(), 35, 40)));
        assert_eq!(at(20), None, "inside an account");
    }

    #[test]
    fn test_currency_occurrences_exclude_one_letter_flags() {
        // A `T` header flag and a `P` posting flag, next to a real currency
        // `T`: only the currency tokens are occurrences.
        let source = "2024-01-01 commodity T\n\
                      2024-01-16 T \"Transfer\"\n  \
                      P Assets:Cash 1 T\n  \
                      Assets:Bank\n";
        let result = parse(source);
        let texts: Vec<(String, usize)> = result
            .currency_occurrences
            .iter()
            .map(|o| (o.value.to_string(), o.span.start()))
            .collect();
        let currency_def = source.find("commodity T").unwrap() + "commodity ".len();
        let currency_use = source.find("1 T").unwrap() + 2;
        assert_eq!(
            texts,
            vec![
                ("T".to_string(), currency_def),
                ("T".to_string(), currency_use)
            ]
        );
        let header_flag = source.find("16 T").unwrap() + 3;
        assert_eq!(result.currency_at(header_flag), None, "header flag");
        let posting_flag = source.find("P Assets").unwrap();
        assert_eq!(result.currency_at(posting_flag), None, "posting flag");
        // The red walker agrees.
        let red = crate::cst::parse_red_only(source);
        assert_eq!(
            format!("{:?}", red.currency_occurrences),
            format!("{:?}", result.currency_occurrences)
        );
    }

    #[test]
    fn test_is_currency_flag_at_reads_one_letter_flags_only() {
        for bom in ["", "\u{feff}"] {
            let source = format!(
                "{bom}2024-01-01 commodity T\n2024-01-16 T \"Transfer\"\n  P Assets:Cash 1 T\n  Assets:Bank\n"
            );
            let result = parse(&source);
            let header_flag = source.find("16 T").unwrap() + 3;
            let posting_flag = source.find("P Assets").unwrap();
            let currency = source.find("1 T").unwrap() + 2;
            assert!(
                result.is_currency_flag_at(header_flag),
                "header flag, bom {bom:?}"
            );
            assert!(
                result.is_currency_flag_at(posting_flag),
                "posting flag, bom {bom:?}"
            );
            assert!(
                !result.is_currency_flag_at(currency),
                "currency, bom {bom:?}"
            );
            assert!(
                !result.is_currency_flag_at(header_flag + 1),
                "after the flag"
            );
            assert!(!result.is_currency_flag_at(source.len()), "end of source");
            assert!(!result.is_currency_flag_at(usize::MAX), "past the end");
        }
        // Other flags are not currency-shaped, and `txn` must stay a word for
        // its keyword hover: none of them counts.
        let source = "2024-01-03 txn \"Broker\" \"Buy\"\n  ! Assets:A 1 USD\n  * Assets:B\n\
                      2024-01-04 * \"x\"\n  Assets:A 1 USD\n  Assets:B\n\
                      2024-01-05 ! \"x\"\n  Assets:A 1 USD\n  Assets:B\n";
        let result = parse(source);
        for needle in ["txn", "! Assets", "* Assets", "* \"x\"", "! \"x\""] {
            let offset = source.find(needle).unwrap();
            assert!(!result.is_currency_flag_at(offset), "{needle:?}");
        }
    }
}
