//! Opinionated CST-backed formatter (phase 4.1 of #1262).
//!
//! [`format_source`] is a pure function `&str → String`: it
//! reparses the input into a CST and emits text in one canonical
//! form per AST shape. Two semantically-equivalent inputs produce
//! byte-identical output; idempotence (`f(f(x)) == f(x)`) follows
//! trivially.
//!
//! Replaces the pre-#1262 source-level formatter that took
//! `(source, ParseResult, FormatConfig)` and re-emitted via the
//! AST-driven `rustledger_core::format` path. Typed-directive
//! synthesis (`rustledger_core::format::format_directives`) still
//! lives in `rustledger-core` for callers that build a directive
//! from scratch (e.g., `rledger add`, importer extract, FFI
//! `format.entry`) — that's a different shape of input and is
//! out of scope here.
//!
//! # Typed-directive emit: known coupling
//!
//! The typed-directive path is a two-pass shim: callers run
//! `core::format::format_directives` to get bean-format-style text,
//! then run that text back through [`format_source`] for the
//! canonical pass. This keeps the FINAL byte sequence single-
//! sourced (always emitted by this module), but it means
//! `core::format` is permanently load-bearing as a parser-clean
//! intermediate and every canonical-form rule needs the legacy
//! emitter to produce SOMETHING the new parser accepts.
//!
//! Call sites (`rustledger-ffi-wasi::router::canonical_format_directives`,
//! `rustledger::cmd::add_cmd::canonical_format_directive`,
//! `rustledger::cmd::extract_cmd`) all guard the round-trip with
//! an explicit `parse(&raw)` step that bails on parse errors, so a
//! divergence between the two emitters surfaces as a hard error
//! instead of silently dropping content.
//!
//! The eventual fix is a typed-directive emit path on this module
//! (`format_directive(&Directive) -> String`) that bypasses the
//! source-string round-trip. Tracked in a follow-up issue.
//!
//! # Canonical form (locked in the PR-decision comment on #1262)
//!
//! - Indent inside a directive body: 2 spaces. Tabs converted.
//! - Blank lines between directives: preserved from the source
//!   (#1325). Grouped directives (consecutive `open`s, a `price`
//!   feed) stay grouped; the formatter does not insert or collapse
//!   blank lines, matching Python `bean-format`. The same holds for
//!   blank lines around comments: before, between and after comment
//!   lines, and at the very start and end of the file (#2506).
//! - Blank lines inside a directive: 0.
//! - Number lexical form: thousands separators dropped; user
//!   decimal-place count preserved.
//! - Comment content: verbatim.
//! - Comment positions: normalized to the attachment slot
//!   (header-trailing / inter-directive / body-internal /
//!   posting-trailing).
//! - Cost spec spacing: `{cost CCY}` (no inner padding).
//! - Tag/link order on a transaction header: source order, after
//!   the strings.
//! - Trailing newline at EOF: a last line without one gets one;
//!   blank lines after it are kept, as bean-format keeps them, and
//!   an empty file stays empty (#2506). A last line copied as written
//!   (it holds a parse error) gets none.
//! - Line endings: LF on every line the formatter writes; CRLF inputs
//!   normalized. Text copied as written (an item holding a parse error)
//!   keeps its own.
//! - Leading BOM: dropped (kept before a second BOM, which is text).
//!
//! No `FormatConfig` parameter. One canonical form, no knobs.

use super::certify::{self, FormatReport, Item, Plan};
use crate::cst::ast::{self, AstNode, AstToken, SourceFile};

/// Pre-computed alignment data for a whole source file.
///
/// Bean-format-style two-axis alignment. The **number field** is a
/// fixed-width slot starting at column `number_col` and `number_width`
/// chars wide, into which each posting's number / arithmetic
/// expression is right-justified. Shorter numbers are left-padded
/// with spaces, so the currency column (right after the field) is
/// uniform across the whole file even when individual numbers have
/// different widths or signs.
///
/// - `number_col`   = INDENT + max(account width with optional `flag `) + 2
/// - `number_width` = max rendered width of any posting's number /
///   arithmetic expression (sign included)
///
/// `PostingAlignment` is `Copy` and `Default` (the all-zero state);
/// the default is the alignment used for files that contain no
/// postings (no transactions, or transactions with no AMOUNT).
/// Marked `#[non_exhaustive]` so that a future column-derivation
/// rule can add fields without breaking downstream consumers.
///
/// **Name choice.** The type is qualified by its semantic purpose
/// (posting layout column widths) so the public path
/// `rustledger_parser::format::PostingAlignment` doesn't compete
/// with future generic "alignment" types (text justification,
/// memory layout, etc.).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct PostingAlignment {
    /// 0-indexed column, in display cells ([`display_width`]), at which the
    /// right-justified number field starts.
    pub number_col: usize,
    /// Width of the number field; shorter numbers are left-padded
    /// with spaces so the currency column stays uniform.
    pub number_width: usize,
}

/// How numerals are grouped, resolved per currency.
///
/// `Copy` on purpose: it is threaded as a sibling of [`PostingAlignment`]
/// through the width pre-pass and the emitters, which must agree about a
/// numeral's width or the currency column drifts — the #1290 failure. It is
/// NOT a field of `PostingAlignment`: that type is `pub`, `Eq` and cached on
/// `ParseResult`, so it cannot carry a lifetime. The invariant that pairs a
/// cached alignment with the style it was measured under is stated on
/// `format_node_with_style` (crate-internal).
#[derive(Debug, Clone, Copy, Default)]
pub struct GroupingStyle<'a> {
    ctx: Option<&'a rustledger_core::DisplayContext>,
}

impl<'a> GroupingStyle<'a> {
    /// Grouping as declared by a ledger's display context.
    ///
    /// Returns the no-grouping style when the context groups nothing, so the
    /// overwhelmingly common case costs no per-numeral lookups.
    #[must_use]
    pub fn from_context(ctx: &'a rustledger_core::DisplayContext) -> Self {
        Self {
            ctx: ctx.renders_any_commas().then_some(ctx),
        }
    }

    /// Whether this style groups anything at all.
    ///
    /// Lets a caller keep the fast precomputed-alignment path when nothing is
    /// declared, which is the overwhelming majority of ledgers.
    #[must_use]
    pub const fn groups_anything(self) -> bool {
        self.ctx.is_some()
    }

    /// Whether a numeral in `currency` is grouped. `None` for numerals with no
    /// currency in scope (metadata values, `custom` values), which take the
    /// ledger-wide default.
    #[must_use]
    pub fn groups(self, currency: Option<&str>) -> bool {
        match (self.ctx, currency) {
            (None, _) => false,
            (Some(c), Some(cur)) => c.render_commas_for(cur),
            (Some(c), None) => c.render_commas(),
        }
    }
}

/// Two-space indent for directive bodies (postings, metadata).
const INDENT: &str = "  ";

/// The number of terminal cells `s` occupies in a monospaced editor.
///
/// East Asian Wide and Fullwidth characters take 2, combining marks and other
/// zero-width characters 0, and ambiguous-width characters 1 (as most
/// terminals render them). Emoji take what `unicode-width` gives them (2 for
/// emoji-presentation characters).
///
/// Deliberately different from bean-format 3.2.3, which never lines such
/// amounts up (#2852): its alignment regex needs each account component after
/// the root to start with an uppercase letter or a digit, and every character
/// to be a letter, a digit or a hyphen. So a line like
/// `Expenses:생활  12345 KRW`, or one with an emoji or a combining mark in the
/// account, is left as written, and a line that does match (`Expenses:X생활`,
/// fullwidth `Ｆｏｏｄ`) is padded by code points (Python's `len()`), which
/// puts a wide character's amount further right on screen.
/// So files with wide or combining characters in an account name format
/// differently from bean-format; ASCII-only alignment is unchanged by this.
/// See `docs/reference/compatibility.md`, "Amount Alignment With Wide
/// Characters".
///
/// Every alignment computation goes through this function, so the width
/// pre-pass (`compute_alignment`) and the emitter (`emit_posting`) cannot
/// disagree; [`PostingAlignment`]'s columns are in these cells. Callers
/// outside the formatter that place text against those columns (the LSP's
/// inferred-amount inlay hint) must measure with it too.
#[must_use]
pub fn display_width(s: &str) -> usize {
    // Printable ASCII takes one cell per byte. unicode-width agrees, but
    // reaches that answer through its tables and its sequence rules (emoji
    // and variation-selector sequences, `\r\n`), which only apply when some
    // byte is outside that range: the check is on the whole string, so a
    // sequence that starts with an ASCII character (a keycap, `1\u{FE0F}`)
    // takes the table path. Pinned against unicode-width by
    // `test_display_width_printable_ascii_matches_unicode_width`.
    if s.bytes().all(|b| matches!(b, b' '..=b'~')) {
        return s.len();
    }
    unicode_width::UnicodeWidthStr::width(s)
}

/// Format a Beancount source file in opinionated canonical form.
///
/// Reparses internally — callers that already have a CST in hand
/// and want to avoid the double-parse can use [`format_node`].
///
/// Returns canonical text. A non-empty output ends with a newline;
/// the file's leading and trailing blank lines are kept, as
/// bean-format keeps them, and an empty file formats to an empty
/// string (#2506). The one exception: a last line copied as written
/// (one holding a parse error) gets no newline, which would be a change
/// to text the formatter does not own (a lone capital is beancount's
/// invalid token at the end of the file, not before a `\n`).
///
/// **Parse errors.** Text the parser cannot read is never deleted.
/// An unparsable top-level line is copied verbatim (#1335), and so
/// is a whole directive that holds a parse error (#2794), since
/// rebuilding it from its typed values would drop the unread text.
/// Such text is copied byte for byte, its own line endings and blanks
/// included, so a broken file stays broken where it was.
///
/// **Certified (ADR 0009).** The output is reparsed and checked, item
/// by item, to read as the input did; a directive whose canonical form
/// does not is copied as written instead, and the result is returned
/// only if formatting it again gives it again. Pinned by the round-trip
/// oracle (`tests/format_roundtrip_properties.rs`,
/// `fuzz_format_roundtrip`), which requires that nothing was demoted.
///
/// **Line endings.** The source is parsed as written, in one frame: the
/// lexer reads `\r\n` as a line ending and a stray `\r` run before one as
/// trivia. Every line the formatter writes ends in `\n` (or `\r\n` under
/// [`LineEnding::Crlf`]); a bare `\r` with more of the line after it does
/// not end a line, so a classic-Mac `\r`-only file stays the broken file it
/// is (copied as written) rather than being turned into a different, valid
/// one.
#[must_use]
pub fn format_source(source: &str) -> String {
    format_source_grouped(source, GroupingStyle::default())
}

/// [`format_source`], with the thousands-separator rule supplied by the caller.
///
/// The style comes from the LEDGER, not from the tool: `option
/// "render_commas"` and per-commodity `render_commas:`, resolved by whoever
/// holds the options (the CLI after a load, the LSP from its ledger state, the
/// FFI session from its own). That is what keeps this a canonical form rather
/// than a knob — the output is still a function of the input, the declaration
/// simply travels with it.
///
/// `format_source` passes [`GroupingStyle::default`], so every existing caller
/// and every ledger that has not opted in is byte-for-byte unaffected.
#[must_use]
pub fn format_source_grouped(source: &str, style: GroupingStyle<'_>) -> String {
    format_certified(
        source,
        None,
        FormatOptions {
            grouping: style,
            ..FormatOptions::default()
        },
    )
    .0
}

/// The line ending the formatter writes.
///
/// It applies to the text the formatter writes itself: every line of a
/// directive it rebuilds, the blank lines and comments between directives,
/// the final newline. Text it copies as written (a line it cannot parse, a
/// string literal) keeps its own line endings.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LineEnding {
    /// `\n`, the canonical form.
    #[default]
    Lf,
    /// `\r\n`, for an editor that keeps a Windows-authored file's line
    /// endings (the LSP on a CRLF document).
    Crlf,
}

/// Options of a formatting run: the ledger's grouping style and the line
/// ending to write. The default is the canonical form.
#[derive(Debug, Clone, Copy, Default)]
pub struct FormatOptions<'a> {
    /// The thousands-separator rule declared by the ledger (see
    /// [`format_source_grouped`]).
    pub grouping: GroupingStyle<'a>,
    /// The line ending written (see [`LineEnding`]).
    pub line_ending: LineEnding,
}

/// [`format_source`] under `options`.
#[must_use]
pub fn format_source_with_options(source: &str, options: FormatOptions<'_>) -> String {
    format_certified(source, None, options).0
}

/// [`format_source_grouped`], with the certifier's [`FormatReport`].
/// **Internal**: for tests and fuzzing.
#[doc(hidden)]
#[must_use]
pub fn __format_source_report(source: &str, style: GroupingStyle<'_>) -> (String, FormatReport) {
    __format_source_report_with_options(
        source,
        FormatOptions {
            grouping: style,
            ..FormatOptions::default()
        },
    )
}

/// [`format_source_with_options`], with the certifier's [`FormatReport`]:
/// what the LSP gets on a CRLF document ([`LineEnding::Crlf`]).
/// **Internal**: for tests and fuzzing.
#[doc(hidden)]
#[must_use]
pub fn __format_source_report_with_options(
    source: &str,
    options: FormatOptions<'_>,
) -> (String, FormatReport) {
    format_certified(source, None, options)
}

/// Format `source` (parsed as `cached`, if given) through the certified
/// driver (ADR 0009, `certify.rs`) with the beancount frontend.
fn format_certified(
    source: &str,
    cached: Option<&crate::ParseResult>,
    options: FormatOptions<'_>,
) -> (String, FormatReport) {
    format_certified_frontend(source, cached, options, false)
}

/// [`format_certified`], leaving the certifier's parse of the output to the
/// process exit when `at_exit` (see [`Beancount::at_exit`]).
fn format_certified_frontend(
    source: &str,
    cached: Option<&crate::ParseResult>,
    options: FormatOptions<'_>,
    at_exit: bool,
) -> (String, FormatReport) {
    format_certified_cached(source, cached, None, options, at_exit)
}

/// [`format_certified_frontend`], with `cache` the tree cache `cached` was
/// parsed with (if any), which the certifier's parse of the output carries
/// on with.
fn format_certified_cached(
    source: &str,
    cached: Option<&crate::ParseResult>,
    cache: Option<super::tree_builder::TreeCache>,
    options: FormatOptions<'_>,
    at_exit: bool,
) -> (String, FormatReport) {
    let frontend = Beancount {
        options,
        keep: None,
        at_exit,
        cache: std::cell::Cell::new(cache),
    };
    let input = frontend.reading(source, cached);
    let result = certify::format_certified(&frontend, &input);
    if at_exit {
        std::mem::forget(input);
        std::mem::forget(frontend);
    }
    result
}

/// The beancount frontend of the certified formatter: how a beancount text
/// is segmented into items, emitted, and read for meaning (see
/// [`certify::Frontend`]).
pub(super) struct Beancount<'o> {
    options: FormatOptions<'o>,
    /// Range formatting: how many bytes at the start and at the end of every
    /// text read are outside the range, copied as written (their items
    /// forced opaque). The same counts hold for the input and its output,
    /// since the text outside the range is the same.
    keep: Option<(usize, usize)>,
    /// The caller exits once it has the result (the `rledger format` CLI on
    /// its last file): the reading of the output is not freed, as the
    /// process exit frees it at no cost. Never set for a library caller,
    /// which would leak it.
    at_exit: bool,
    /// The tree cache the frontend parses every text with. The output the
    /// certifier reads back holds mostly the input's tokens (its accounts,
    /// currencies, dates, numbers, strings and keys), which a cache shared
    /// with the input's parse finds instead of building again. A cache only
    /// decides which equal tree elements are shared (see `tree_builder`):
    /// every parse is the parse it would be with a fresh cache.
    cache: std::cell::Cell<Option<super::tree_builder::TreeCache>>,
}

/// A parse the formatter reads, borrowed from the caller or its own.
pub(super) enum Parsed<'p> {
    Borrowed(&'p crate::ParseResult),
    Owned(Box<crate::ParseResult>),
}

impl std::ops::Deref for Parsed<'_> {
    type Target = crate::ParseResult;

    fn deref(&self) -> &crate::ParseResult {
        match self {
            Self::Borrowed(p) => p,
            Self::Owned(p) => p,
        }
    }
}

/// One beancount text, read for formatting: its parse (of the bytes as
/// written, the one frame every decision is made in), the ranges of it
/// holding an error, and the range being formatted.
pub(super) struct Reading<'s> {
    source: &'s str,
    parsed: Parsed<'s>,
    broken: ErrorRanges,
    /// Range formatting: the part of the tree formatted, in the CST frame;
    /// everything outside it is copied as written.
    range: Option<(usize, usize)>,
}

impl Beancount<'_> {
    /// Read `source`, reusing `cached` (a parse of `source`) if given, else
    /// parsing it with the frontend's tree cache.
    fn reading<'s>(&self, source: &'s str, cached: Option<&'s crate::ParseResult>) -> Reading<'s> {
        // The full parse, not just the tree: its errors locate the directives
        // that must be copied verbatim (#2794).
        let parsed = cached.map_or_else(
            || {
                let mut cache = self.cache.take();
                let parsed = super::convert::parse_without_occurrences_cached(source, &mut cache);
                self.cache.set(cache);
                Parsed::Owned(Box::new(parsed))
            },
            Parsed::Borrowed,
        );
        Reading::new(source, parsed, self.keep)
    }
}

impl<'s> Reading<'s> {
    /// The reading of `source`, parsed as `parsed`. `keep` is the range
    /// formatting's byte counts kept at either end.
    fn new(source: &'s str, parsed: Parsed<'s>, keep: Option<(usize, usize)>) -> Self {
        let broken = ErrorRanges::new(&parsed);
        let bom = if parsed.has_leading_bom { 3 } else { 0 };
        let range = keep.map(|(prefix, suffix)| {
            (
                prefix.saturating_sub(bom),
                source.len().saturating_sub(suffix).saturating_sub(bom),
            )
        });
        Self {
            source,
            parsed,
            broken,
            range,
        }
    }

    /// The bytes of the leading BOM the parser stripped, if any.
    fn bom(&self) -> usize {
        if self.parsed.has_leading_bom { 3 } else { 0 }
    }
}

impl certify::Frontend for Beancount<'_> {
    type Reading<'s>
        = Reading<'s>
    where
        Self: 's;
    type Meaning<'r> = super::meaning::Meaning<'r>;

    fn read<'s>(&'s self, text: &'s str) -> Reading<'s> {
        self.reading(text, None)
    }

    fn text<'r>(&self, reading: &'r Reading<'_>) -> &'r str {
        reading.source
    }

    /// Each top-level node is an item; a top-level WHITESPACE token directly
    /// before a node is the indentation of its first line, which the walk
    /// writes with the node (#2786), so it belongs to the item. An item is
    /// opaque if it is not a directive, holds an error, or lies outside the
    /// range being formatted.
    fn items(&self, reading: &Reading<'_>) -> Vec<Item> {
        let bom = reading.bom();
        let mut items = Vec::new();
        let mut indent: Option<rowan::TextSize> = None;
        // Over the green root: no red cursor per top-level element.
        let root = reading.parsed.syntax_node();
        let mut at = root.text_range().start();
        for child in root.green().children() {
            let r = rowan::TextRange::at(at, child.text_len());
            at = r.end();
            match child {
                rowan::NodeOrToken::Node(n) => {
                    let start = indent.take().unwrap_or_else(|| r.start());
                    let outside = reading.range.is_some_and(|range| !inside_range(r, range));
                    let kind =
                        <crate::BeancountLanguage as rowan::Language>::kind_from_raw(n.kind());
                    items.push(Item {
                        range: (usize::from(start) + bom, usize::from(r.end()) + bom),
                        opaque: outside
                            || !super::meaning::is_directive_kind(kind)
                            || reading.broken.overlaps(r),
                        content: super::meaning::content_range(n, usize::from(r.start())).is_some(),
                    });
                }
                rowan::NodeOrToken::Token(t) => {
                    indent =
                        (<crate::BeancountLanguage as rowan::Language>::kind_from_raw(t.kind())
                            == crate::SyntaxKind::WHITESPACE)
                            .then(|| r.start());
                }
            }
        }
        items
    }

    fn emit(&self, reading: &Reading<'_>, plan: &mut Plan) -> String {
        let node = reading.parsed.syntax_node();
        let style = self.options.grouping;
        let alignment = if style.groups_anything() {
            SourceFile::cast(node.clone())
                .map(|sf| compute_alignment(&sf, style))
                .unwrap_or_default()
        } else {
            reading.parsed.alignment()
        };
        plan.written.clear();
        let mut out = Out::new(self.options.line_ending);
        if reading.parsed.has_leading_bom
            && (reading.range.is_some()
                || node
                    .first_token()
                    .is_some_and(|t| t.kind() == crate::SyntaxKind::BOM))
        {
            // The leading BOM is dropped, unless another BOM follows it (the
            // parser reads that one as text, and with the first gone it would
            // be the leading BOM the next pass drops), or it is outside the
            // range being formatted.
            out.push_str(crate::bom::BOM);
        }
        walk_source_file(
            &node,
            alignment,
            style,
            &reading.broken,
            plan,
            reading.range,
            &mut out,
        );
        out.into_string()
    }

    fn node_contents(&self, reading: &Reading<'_>) -> Vec<(usize, usize)> {
        let bom = reading.bom();
        let root = reading.parsed.syntax_node();
        let mut at = usize::from(root.text_range().start());
        let mut contents = Vec::new();
        for child in root.green().children() {
            if let rowan::NodeOrToken::Node(n) = child
                && let Some((first, last)) = super::meaning::content_range(n, at)
            {
                contents.push((first + bom, last + bom));
            }
            at += usize::from(child.text_len());
        }
        contents
    }

    fn meanings<'r>(
        &self,
        reading: &'r Reading<'_>,
    ) -> Vec<(std::ops::Range<usize>, super::meaning::Meaning<'r>)> {
        super::meaning::meanings(&reading.parsed)
    }

    fn same(a: &super::meaning::Meaning<'_>, b: &super::meaning::Meaning<'_>) -> bool {
        a.same(b)
    }

    fn comments(&self, reading: &Reading<'_>) -> Vec<(usize, certify::CommentEvent)> {
        super::meaning::comment_events(reading.source, &reading.parsed)
    }

    fn errors(&self, reading: &Reading<'_>) -> Vec<usize> {
        reading
            .parsed
            .errors
            .iter()
            .map(|e| e.span.start())
            .collect()
    }

    fn defects(&self, reading: &Reading<'_>) -> Vec<usize> {
        reading
            .parsed
            .defect_spans
            .iter()
            .map(rustledger_core::Span::start)
            .collect()
    }

    fn discard(&self, reading: Reading<'_>) {
        if self.at_exit {
            std::mem::forget(reading);
        }
    }
}

/// Whether `child` (a CST range) lies inside the formatted `range`.
fn inside_range(child: rowan::TextRange, (start, end): (usize, usize)) -> bool {
    usize::from(child.start()) >= start && usize::from(child.end()) <= end
}

/// Like [`format_source`] but reuses the caller's
/// [`crate::ParseResult`] instead of re-parsing `source`.
///
/// Skips both expensive pre-passes the bare `format_source` runs
/// every call: the lex+parse from `SourceFile::parse(&normalized)`,
/// and the `O(N_postings)` `compute_alignment` walk. Both pieces
/// are already on `parse_result` (in `syntax_root` and
/// `alignment` respectively, populated by `parse_via_cst`). For
/// any consumer that already holds a `ParseResult` — the LSP
/// `format_document` handler, the FFI `format.source` endpoint,
/// the WASM `ParsedLedger::format` bridge — this entry skips two
/// redundant traversals of the file.
///
/// **Output equivalence with `format_source`.** Pinned by
/// `parse_result_alignment_cache::format_source_with_parsed_matches_format_source_under_fallback`
/// (the fallback exercises broken sources) and
/// `cst::format::tests::format_source_with_parsed_matches_format_source`
/// (the cache path exercises clean sources) across LF / CRLF /
/// BOM / parse-error / mixed-line-ending fixtures. The equivalence
/// holds by construction: `format_source` parses the source as written
/// too, and both run the same certified driver on that one parse.
///
/// **CRLF.** This function writes LF; an editor keeping a Windows-
/// authored file's line endings asks the formatter to write CRLF
/// ([`format_parsed_with_options`], [`LineEnding::Crlf`]).
///
/// **Stale `parse_result` is the caller's responsibility.** The
/// producer-side cache invariant (see
/// [`crate::ParseResult::alignment`] rustdoc) says
/// `parse_result` must come from a fresh `parse(source)` with
/// the same `source`. A `debug_assert_eq!` compares the CST's
/// text length against `source.len() - bom_offset` to catch the
/// most common mismatched-pair class (different documents have
/// different lengths) in debug builds; release builds skip the
/// check. Identical-length mismatches still pass silently —
/// the rustdoc-level contract remains the source of truth.
///
/// Formats under the DEFAULT grouping style, always: it reuses
/// `ParseResult::alignment`, which is measured ungrouped, and the two
/// must agree. A caller that needs a ledger's separators wants
/// [`format_node_grouped`], which measures its own alignment.
///
/// # Panics
///
/// Panics if `parse_result.syntax_root` is not a `SOURCE_FILE`
/// (always true for results produced by [`crate::parse`]).
///
/// In debug builds, panics on a `(parse_result, source)`
/// length-mismatch via `debug_assert_eq!`. Release builds
/// silently emit possibly-wrong output (pairing `source` with the
/// `parse_result` it came from is the caller's responsibility).
#[must_use]
pub fn format_source_with_parsed(parse_result: &crate::ParseResult, source: &str) -> String {
    format_source_with_parsed_grouped(parse_result, source, GroupingStyle::default())
}

/// [`format_source_with_parsed`] under a caller-supplied grouping style.
///
/// See [`format_source_grouped`]. The cached parse is reused, and the
/// alignment is measured under `style` unless it is the default (the cached
/// alignment is measured ungrouped).
///
/// # Panics
///
/// As [`format_source_with_parsed`].
#[must_use]
pub fn format_source_with_parsed_grouped(
    parse_result: &crate::ParseResult,
    source: &str,
    style: GroupingStyle<'_>,
) -> String {
    format_parsed_with_options(
        parse_result,
        source,
        FormatOptions {
            grouping: style,
            ..FormatOptions::default()
        },
    )
}

/// [`format_source_with_parsed`] under `options` (grouping style and line
/// ending; see [`FormatOptions`]).
///
/// # Panics
///
/// As [`format_source_with_parsed`].
#[must_use]
pub fn format_parsed_with_options(
    parse_result: &crate::ParseResult,
    source: &str,
    options: FormatOptions<'_>,
) -> String {
    let node = parse_result.syntax_node();
    // Defensive length check (debug-only). Catches the most
    // common form of `(parse_result, source)` mismatched pair —
    // different documents with different lengths. The CST's
    // text range is BOM-stripped, so we add back the BOM bytes
    // if the parser saw one.
    //
    // Computed outside the `debug_assert_eq!` to avoid clippy's
    // `debug_assert_with_mut_call` (`syntax_node()` does an Arc
    // bump, which clippy treats as state mutation in a debug
    // context).
    let cst_len =
        usize::from(node.text_range().len()) + if parse_result.has_leading_bom { 3 } else { 0 };
    debug_assert_eq!(
        cst_len,
        source.len(),
        "format_source_with_parsed called with a `source` whose length doesn't \
         match the CST stored in `parse_result`. The two arguments came from \
         different documents — the cache path will emit text for the wrong \
         buffer.",
    );
    format_certified(source, Some(parse_result), options).0
}

/// Like [`format_source`], but returns the parse errors instead
/// of silently formatting around them.
///
/// `format_source` is intentionally infallible — the canonical
/// formatter must still emit *something* for a file the parser
/// could only recover from. Tooling that wants to refuse to
/// rewrite a file with parse errors (the `rledger format` CLI,
/// the LSP `format` handler) previously had to call `parse`
/// out-of-band, inspect `errors`, then call `format_source` on
/// the SAME input — a contract two functions cooperated on
/// implicitly, and the kind of pairing a future caller could
/// easily forget. This helper makes the contract explicit.
///
/// Returns `Ok(formatted)` if and only if `parse(source).errors`
/// would be empty. Otherwise returns the parse errors verbatim,
/// in the same order the parser emitted them.
///
/// # Errors
///
/// Returns `Err(Vec<ParseError>)` containing every parse error
/// the underlying [`parse`](crate::parse) call would surface for
/// `source`. The caller decides whether to abort, render the
/// errors, or fall back to a non-canonical pass.
pub fn try_format_source(source: &str) -> Result<String, Vec<crate::ParseError>> {
    try_format_source_grouped(source, GroupingStyle::default())
}

/// [`try_format_source`], with the grouping style supplied by the caller.
///
/// # Errors
///
/// As [`try_format_source`].
pub fn try_format_source_grouped(
    source: &str,
    style: GroupingStyle<'_>,
) -> Result<String, Vec<crate::ParseError>> {
    try_format(source, style, false)
}

/// [`try_format_source_grouped`] for a process that exits once it has the
/// result: the parse of `source` and the certifier's parse of the output are
/// not freed, which costs as much as a tenth of the run (a parse holds
/// every directive, posting and metadata value, and its tree), and which
/// the process exit does for free. **Internal**: for the `rledger format`
/// CLI on the last file it formats. Any other caller leaks both parses.
///
/// # Errors
///
/// As [`try_format_source`].
#[doc(hidden)]
pub fn __try_format_source_grouped_at_exit(
    source: &str,
    style: GroupingStyle<'_>,
) -> Result<String, Vec<crate::ParseError>> {
    try_format(source, style, true)
}

/// [`try_format_source_grouped`], leaving both parses to the process exit
/// when `at_exit`.
fn try_format(
    source: &str,
    style: GroupingStyle<'_>,
    at_exit: bool,
) -> Result<String, Vec<crate::ParseError>> {
    // Without the LSP's occurrence indices: the formatter never reads them,
    // and the parse is otherwise `parse`'s, its errors included.
    // With a tree cache the certifier's parse of the output carries on with.
    let mut cache = None;
    let result = super::convert::parse_without_occurrences_cached(source, &mut cache);
    if !result.errors.is_empty() {
        return Err(result.errors);
    }
    // Reuse the parse we already produced for the error gate rather than
    // letting `format_source_grouped` re-parse.
    let options = FormatOptions {
        grouping: style,
        ..FormatOptions::default()
    };
    let (out, _) = format_certified_cached(source, Some(&result), cache, options, at_exit);
    if at_exit {
        std::mem::forget(result);
    }
    Ok(out)
}
/// Render typed Beancount `Directive`s in the canonical form
/// emitted by [`format_source`].
///
/// Two-pass pipeline:
///
/// 1. Synthesize a source string via the typed-directive emitter
///    in `rustledger_core::format::format_directives`. That
///    emitter is `Directive → text`; its output is bean-format-
///    style, parser-clean, and used here purely as an
///    intermediate.
/// 2. Re-parse the synthesized text. If the legacy emitter
///    produced something the new parser cannot fully accept,
///    return [`CanonicalizeError::ReparseFailed`] rather than
///    silently emitting the recoverable subset — that silent-loss
///    failure mode is what the older `crates/rustledger/tests/
///    format_compat.rs` (deleted in phase 4.1, distinct from the
///    phase 4.2 file-pair suite at `crates/rustledger-parser/
///    tests/format_compat/`) used to guard against. The new file-
///    pair suite exercises `format_source`, not this two-pass
///    shim; a future change to `canonicalize_directives`'s error
///    semantics needs its own dedicated regression test.
/// 3. Run the re-parsed text through [`format_source`] for the
///    canonical pass.
///
/// Single source of truth for the synthesize → canonicalize
/// shim. Every consumer that builds a typed `Directive` in memory
/// and wants canonical text — `rledger add`, `rledger extract`,
/// the FFI `format.entry` / `format.entries` endpoints — should
/// call this function instead of reinventing the pipeline.
///
/// A caller rendering many small batches one after another (BQL `PRINT`,
/// one call per entry) uses a [`Canonicalizer`] instead: the same
/// pipeline, with one tree cache kept across the calls.
pub fn canonicalize_directives<'a, I>(
    directives: I,
    config: &rustledger_core::format::FormatConfig,
) -> Result<String, CanonicalizeError>
where
    I: IntoIterator<Item = &'a rustledger_core::Directive>,
    I::IntoIter: ExactSizeIterator,
{
    Canonicalizer::new().canonicalize(directives, config)
}

/// [`canonicalize_directives`], for a caller that calls it many times.
///
/// BQL `PRINT` renders each entry on its own (one batch would align amounts
/// across entries), so it canonicalizes thousands of one-entry texts. Each
/// reparse of such a text built its syntax tree with a tree cache of its own
/// (the tree builder's blank table, token map and its front, and node map),
/// allocated and grown from empty only to be dropped after a few dozen
/// tokens. A `Canonicalizer` keeps one tree cache for all its calls, so an
/// account, a currency or a posting's amount node seen in an earlier entry is
/// found there.
///
/// Every call is exactly [`canonicalize_directives`]: the same pipeline,
/// the same checks, the same output; the cache only decides which equal
/// tree elements are shared. It grows with the distinct tokens of what it
/// has rendered, and is freed with the `Canonicalizer`.
#[derive(Default)]
pub struct Canonicalizer {
    cache: Option<super::tree_builder::TreeCache>,
}

impl std::fmt::Debug for Canonicalizer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Canonicalizer").finish_non_exhaustive()
    }
}

impl Canonicalizer {
    /// A canonicalizer with an empty cache.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// [`canonicalize_directives`] of `directives`, with this
    /// canonicalizer's cache.
    ///
    /// # Errors
    ///
    /// As [`canonicalize_directives`].
    pub fn canonicalize<'a, I>(
        &mut self,
        directives: I,
        config: &rustledger_core::format::FormatConfig,
    ) -> Result<String, CanonicalizeError>
    where
        I: IntoIterator<Item = &'a rustledger_core::Directive>,
        I::IntoIter: ExactSizeIterator,
    {
        canonicalize_with(directives, config, &mut self.cache)
    }
}

/// The one implementation of [`canonicalize_directives`] and
/// [`Canonicalizer::canonicalize`].
fn canonicalize_with<'a, I>(
    directives: I,
    config: &rustledger_core::format::FormatConfig,
    cache: &mut Option<super::tree_builder::TreeCache>,
) -> Result<String, CanonicalizeError>
where
    I: IntoIterator<Item = &'a rustledger_core::Directive>,
    I::IntoIter: ExactSizeIterator,
{
    // Take the count off the ExactSizeIterator without
    // collecting — the legacy emitter only walks the iterator
    // once, so we don't need to materialize a Vec just to know
    // how many directives the caller passed.
    let iter = directives.into_iter();
    let input_count = iter.len();
    let raw = rustledger_core::format::format_directives(iter, config);
    // Without the LSP's occurrence indices, which nothing here reads: BQL
    // `PRINT` calls this once per entry.
    let parse_result = super::convert::parse_without_occurrences_cached(&raw, cache);
    if !parse_result.errors.is_empty() {
        return Err(CanonicalizeError::ReparseFailed {
            errors: parse_result
                .errors
                .iter()
                .map(ToString::to_string)
                .collect(),
        });
    }
    // Count check covers the only Directive variants we have
    // today (12, all of which surface on parse_result.directives).
    // If a future `rustledger_core::Directive` variant is added
    // that the parser routes to a different `ParseResult`
    // collection (e.g., a typed Pushtag whose legacy text the
    // parser puts on a `pragmas` field), this check needs to
    // include that field too — otherwise a perfectly healthy
    // round-trip would always report DirectiveCountMismatch. The
    // compile-time `_directive_variant_fixture_coverage` match
    // pins the variant set we're committed to here; any new
    // variant breaks that match and surfaces this same
    // maintenance need.
    let reparsed_count = parse_result.directives.len();
    if reparsed_count != input_count {
        return Err(CanonicalizeError::DirectiveCountMismatch {
            input: input_count,
            reparsed: reparsed_count,
        });
    }
    // The second pass re-canonicalizes LAYOUT over the core emitter's text.
    // It must carry the same grouping rule, or it would strip the separators
    // the first pass just wrote — which is exactly why this shim used to
    // preserve precision but not grouping.
    let style = config
        .number_display
        .as_ref()
        .map_or_else(GroupingStyle::default, GroupingStyle::from_context);
    // Format the tree already in hand rather than `format_source_grouped`,
    // which would parse `raw` a second time only to find the error ranges
    // that the check above has already shown to be empty. `raw` comes from
    // the core emitter, so it has no BOM and no `\r` outside strings for
    // `format_source`'s normalization to act on.
    Ok(format_node_grouped(&parse_result.syntax_node(), style))
}

/// Error returned by [`canonicalize_directives`].
///
/// Marked `#[non_exhaustive]` so that adding a future variant
/// (e.g. a `CanonicalizationTimeout` for an async path, or a new
/// guard for a future canonical-form rule) does not become a
/// SemVer-breaking change. Consumers must use a `_ => …` arm.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub enum CanonicalizeError {
    /// The synthesized intermediate failed to re-parse cleanly.
    /// Carries the rendered error messages so callers can surface
    /// a diagnostic; the source text itself is not retained
    /// because it's an internal intermediate the caller has no
    /// control over.
    ReparseFailed {
        /// One rendered message per parse error from the
        /// intermediate text. Capped at the parser's own error
        /// limit so this field is bounded.
        errors: Vec<String>,
    },
    /// The synthesized intermediate parsed cleanly but produced a
    /// different directive count than the input. This indicates
    /// the legacy emitter and the new parser disagree on what
    /// constitutes a directive — typically a future
    /// `rustledger_core::Directive` variant whose legacy text the
    /// CST parser silently swallows as comments / error-recovery
    /// trivia. Without this guard, the call would round-trip to
    /// truncated text with no error returned.
    DirectiveCountMismatch {
        /// Number of directives the caller passed in.
        input: usize,
        /// Number of directives the parser recovered from the
        /// synthesized text.
        reparsed: usize,
    },
}

impl std::fmt::Display for CanonicalizeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ReparseFailed { errors } => {
                let preview: Vec<&str> = errors.iter().take(3).map(String::as_str).collect();
                write!(
                    f,
                    "canonical formatter failed to re-parse the synthesized \
                     directive text ({} error(s)): {}",
                    errors.len(),
                    preview.join("; ")
                )
            }
            Self::DirectiveCountMismatch { input, reparsed } => write!(
                f,
                "the canonical formatter could not emit {input} directive(s) \
                 without loss ({reparsed} survived the round-trip). This is \
                 an rledger bug; please report it with the input directives.",
            ),
        }
    }
}

impl std::error::Error for CanonicalizeError {}

#[cfg(test)]
thread_local! {
    /// A fault the certifier's tests inject into the emitter, standing in
    /// for an emitter bug: given the canonical text of a directive, the text
    /// to write instead (`None` keeps it).
    pub(super) static EMIT_FAULT: std::cell::Cell<Option<fn(&str) -> Option<String>>> =
        const { std::cell::Cell::new(None) };
}

/// Format a `SOURCE_FILE` syntax node in opinionated canonical form.
///
/// The bare-node entry for callers that already parsed the CST
/// (typically LSP formatting providers). Output rules are the
/// same as [`format_source`] for a tree without parse errors.
///
/// A tree does not carry its parse errors, so this rebuilds every
/// directive, including one that holds an error, and the text the
/// parser could not read in it is lost. Format a source with parse
/// errors through [`format_source`], which copies such a directive
/// verbatim (#2794).
///
/// Internally runs [`compute_alignment`] on `node` to derive the
/// file-wide column targets. Hot paths that hold a precomputed
/// `PostingAlignment` (e.g., via [`crate::ParseResult::alignment`]) should
/// call [`format_node_with_alignment`] instead to skip the
/// per-call walk. Equivalence pinned by
/// `format_node_equals_format_node_with_alignment` in this file's
/// tests.
#[must_use]
pub fn format_node(node: &crate::SyntaxNode) -> String {
    // The SOURCE_FILE precondition is asserted by `format_node_grouped`.
    format_node_grouped(node, GroupingStyle::default())
}

/// [`format_node`], with the thousands-separator rule supplied by the caller.
#[must_use]
pub fn format_node_grouped(node: &crate::SyntaxNode, style: GroupingStyle<'_>) -> String {
    format_tree(node, style, &ErrorRanges::default())
}

/// [`format_node_grouped`], copying verbatim every directive that overlaps
/// one of `broken`'s ranges.
fn format_tree(node: &crate::SyntaxNode, style: GroupingStyle<'_>, broken: &ErrorRanges) -> String {
    // Precondition as in `format_node`.
    #[allow(clippy::expect_used)]
    let source_file =
        SourceFile::cast(node.clone()).expect("format_node_grouped called on non-SOURCE_FILE node");
    let alignment = compute_alignment(&source_file, style);
    format_node_with_style(node, alignment, style, broken, &mut Plan::default())
}

/// How one top-level node is written by the whole-file walk, which range
/// formatting runs too (ADR 0009 phase C), so the two cannot disagree on
/// which directives are rebuilt and which are copied verbatim (#2803).
struct NodeEmitter<'a, 'g> {
    alignment: PostingAlignment,
    group: GroupingStyle<'g>,
    broken: &'a ErrorRanges,
}

impl NodeEmitter<'_, '_> {
    /// Write the top-level node `n`. `line_indent` is a top-level
    /// WHITESPACE token directly before it (see the whole-file walk).
    /// `forced` copies a directive verbatim although it holds no error (the
    /// certifier demoted it; see [`Plan`]).
    ///
    /// Returns the byte range of `out` the node was written to (the blank
    /// lines before it, which are the gap it follows, left out), or `None`
    /// when it writes nothing.
    fn emit(
        &self,
        n: &crate::SyntaxNode,
        line_indent: Option<&crate::SyntaxToken>,
        forced: bool,
        spacing: &mut TopLevelSpacing,
        out: &mut Out,
    ) -> Option<(usize, usize)> {
        if let Some(directive) = ast::Directive::cast(n.clone())
            && !forced
            && !self.broken.overlaps(n.text_range())
        {
            spacing.blank_lines(leading_blank_lines(directive.syntax()));
            spacing.flush(out);
            let start = out.len();
            emit_directive(&directive, self.alignment, self.group, out);
            #[cfg(test)]
            if let Some(fault) = EMIT_FAULT.with(std::cell::Cell::get)
                && let Some(bad) = fault(&out[start..])
            {
                out.truncate(start);
                for c in bad.chars() {
                    out.push(c);
                }
            }
            spacing.after_node(false);
            Some((start, out.len()))
        } else if n.kind() == crate::SyntaxKind::ERROR_NODE || ast::Directive::can_cast(n.kind()) {
            // A directive lands here only when a parse error falls inside it
            // (#2794): rebuilt from its typed values it would lose the text
            // the parser could not read, and the error with it, so it is
            // copied verbatim like an ERROR_NODE. The rest of that directive
            // is not normalized either; it is once the error is fixed.
            //
            // Preserve unparsable content verbatim (#1335): `format` must
            // never delete the author's text. Org-mode `*` section headers
            // (and any comments grouped with them) parse into ERROR_NODEs;
            // emit them as-is rather than dropping them. Treated like a
            // directive for spacing: an ERROR_NODE is a top-level content
            // block, so the author's blank lines around it (before it, and
            // before the next directive) are preserved, not flushed.
            let verbatim = Verbatim::of(n);
            spacing.blank_lines(verbatim.leading_blank_lines);
            spacing.flush(out);
            let start = out.len();
            if verbatim.leading_blank_lines == 0
                && let Some(ws) = line_indent
            {
                out.push_str(ws.text());
            }
            for t in &verbatim.tokens {
                out.push_str(t.text());
            }
            spacing.after_node(!verbatim.ends_line);
            // The node's own trailing blank lines are the gap after it.
            spacing.blank_lines(verbatim.trailing_blank_lines);
            Some((start, out.len()))
        } else {
            // Any other non-directive node: nothing to emit.
            None
        }
    }
}

/// The part of a top-level node copied byte for byte: from the start of its
/// first line holding anything but blanks to the end of its last such line,
/// that line's own line ending included (CRLF stays CRLF). The blank lines
/// before and after it are the gaps between items, which the walk writes.
///
/// Read from the node's tokens, the tree's one reading of the text: a blank
/// line is a `NEWLINE` token with only `WHITESPACE` before it.
struct Verbatim {
    tokens: Vec<crate::SyntaxToken>,
    leading_blank_lines: usize,
    trailing_blank_lines: usize,
    /// Whether the copied text ends with its line ending (not at the end of
    /// the file without one).
    ends_line: bool,
}

impl Verbatim {
    fn of(node: &crate::SyntaxNode) -> Self {
        let tokens: Vec<crate::SyntaxToken> = node
            .descendants_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .collect();
        let newline = |t: &crate::SyntaxToken| t.kind() == crate::SyntaxKind::NEWLINE;
        let blank = |t: &crate::SyntaxToken| {
            matches!(
                t.kind(),
                crate::SyntaxKind::NEWLINE | crate::SyntaxKind::WHITESPACE
            )
        };
        let Some(first) = tokens.iter().position(|t| !blank(t)) else {
            return Self {
                leading_blank_lines: tokens.iter().filter(|t| newline(t)).count(),
                tokens: Vec::new(),
                trailing_blank_lines: 0,
                ends_line: true,
            };
        };
        let start = tokens[..first]
            .iter()
            .rposition(newline)
            .map_or(0, |i| i + 1);
        let last = tokens.iter().rposition(|t| !blank(t)).unwrap_or(first);
        let end = tokens[last + 1..]
            .iter()
            .position(newline)
            .map(|i| last + 1 + i + 1);
        let leading_blank_lines = tokens[..start].iter().filter(|t| newline(t)).count();
        let (end, ends_line) = match end {
            Some(end) => (end, true),
            // The node runs to the end of the file without a line ending:
            // copied to its very end, its last blanks included.
            None => (tokens.len(), false),
        };
        let trailing_blank_lines = tokens[end..].iter().filter(|t| newline(t)).count();
        Self {
            tokens: tokens[start..end].to_vec(),
            leading_blank_lines,
            trailing_blank_lines,
            ends_line,
        }
    }
}

/// The text the formatter writes. `push('\n')` writes the formatter's own
/// line ending, as opposed to the line endings it copies from the source
/// (inside a string literal, in a verbatim item), which `push_str` writes.
///
/// That distinction is what lets the emitter put a trailing comment at the
/// end of the line it is writing (#3046) without lexing its own output again:
/// [`Out::end_line_with`] holds the comment until the next line ending the
/// formatter writes itself, so a `\n` inside a multi-line string is never
/// taken for the end of the line. It is also what makes the line ending a
/// choice of the writer ([`LineEnding`]) instead of a rewrite of finished
/// text.
pub(super) struct Out {
    text: String,
    /// Written just before the next line ending the formatter writes.
    line_suffix: Option<String>,
    ending: LineEnding,
    /// Where the last comment written ([`push_comment_text`]) ends: a
    /// comment's text is its own, so [`Out::push`] never adds a blank after
    /// one.
    comment_end: Option<usize>,
}

impl Out {
    pub(super) const fn new(ending: LineEnding) -> Self {
        Self {
            text: String::new(),
            line_suffix: None,
            ending,
            comment_end: None,
        }
    }

    /// Write a character. `'\n'` writes the formatter's own line ending,
    /// preceded by the pending line suffix ([`Out::end_line_with`]), if any.
    ///
    /// Under [`LineEnding::Crlf`], a line that ends in a lone capital (a
    /// one-letter currency: `open A G`, `1 G`, `USD,G`) keeps a blank before
    /// the `\r\n`: beancount reads a lone capital as a token only before a
    /// space, a tab or a `\n`, so `G\r` is an invalid token, the certifier
    /// found the output broken where the input was clean, and kept the whole
    /// file as written. `\n` needs no blank (`G\n` reads as the currency),
    /// and LF output keeps none, as bean-format writes it.
    fn push(&mut self, c: char) {
        if c == '\n' {
            if let Some(suffix) = self.line_suffix.take() {
                self.text.push_str(&suffix);
            } else if self.writes_crlf()
                && self.comment_end != Some(self.text.len())
                && ends_with_lone_capital(&self.text)
            {
                self.text.push(' ');
            }
            self.text.push_str(match self.ending {
                LineEnding::Lf => "\n",
                LineEnding::Crlf => "\r\n",
            });
        } else {
            self.text.push(c);
        }
    }

    /// Write text as it is: copied text, never the formatter's own line
    /// ending.
    fn push_str(&mut self, s: &str) {
        self.text.push_str(s);
    }

    /// Write `n` spaces (a posting's alignment padding): what `n` calls of
    /// `push(' ')` write, in one extension of the text.
    fn push_spaces(&mut self, n: usize) {
        self.text.extend(std::iter::repeat_n(' ', n));
    }

    /// The text written so far, to append copied text to in place (as
    /// [`Out::push_str`] does) without building it in a `String` of its own
    /// first. Never for the formatter's own line endings.
    const fn copied_text(&mut self) -> &mut String {
        &mut self.text
    }

    /// Write `suffix` (a same-line trailing comment) at the end of the line
    /// being written: just before the next line ending the formatter writes
    /// itself, never before a `\n` copied inside a string literal (#3046).
    ///
    /// Written in place rather than spliced into finished text: the splice
    /// had to shift every line ending recorded after the insertion point,
    /// a scan of the whole output per commented line, which made formatting
    /// a ledger with a comment on every transaction quadratic.
    fn end_line_with(&mut self, suffix: String) {
        self.line_suffix = Some(suffix);
    }

    /// Drop a line suffix no line ending was written for (an emitter that
    /// wrote no line ending of its own), so it cannot land on a later line.
    fn clear_line_suffix(&mut self) {
        self.line_suffix = None;
    }

    /// Note that a comment ends here (see [`Out::push`]).
    const fn mark_comment_end(&mut self) {
        self.comment_end = Some(self.text.len());
    }

    /// Whether the formatter writes CRLF line endings.
    const fn writes_crlf(&self) -> bool {
        matches!(self.ending, LineEnding::Crlf)
    }

    #[cfg(test)]
    fn truncate(&mut self, len: usize) {
        self.text.truncate(len);
    }

    pub(super) fn into_string(self) -> String {
        self.text
    }
}

impl std::ops::Deref for Out {
    type Target = str;

    fn deref(&self) -> &str {
        &self.text
    }
}

/// The byte ranges of a tree that hold a parse error, sorted and merged.
///
/// The formatter rebuilds a directive from its typed values, so text the
/// parser could not read into one (`junk` after `open Assets:A`, a stray `"`,
/// a `!` after `pushtag`) is part of no value and the rebuild deletes it,
/// taking the parse error with it (#2794). A directive that overlaps one of
/// these ranges is therefore copied verbatim, as a top-level `ERROR_NODE` is
/// (#1335).
///
/// The ranges come from the parser's own error list rather than from a scan
/// of the tree for error-shaped tokens: errors arise from many rules (error
/// tokens, header defects, catch-all body lines, shape checks), and a second
/// classifier here would drift from them (Canonical-Function Discipline).
#[derive(Default)]
pub(super) struct ErrorRanges {
    ranges: Vec<(usize, usize)>,
}

impl ErrorRanges {
    /// The ranges of `parsed`'s errors, quieted ones included
    /// (`ParseResult::defect_spans`: beancount reports no error inside
    /// bison's recovery window, but the text there is still unread), in the
    /// tree's frame. An empty span still marks the byte it sits on.
    fn new(parsed: &crate::ParseResult) -> Self {
        let bom_offset = if parsed.has_leading_bom { 3 } else { 0 };
        let mut spans: Vec<(usize, usize)> = parsed
            .errors
            .iter()
            .map(|e| e.span)
            .chain(parsed.defect_spans.iter().copied())
            .map(|span| {
                let start = span.start().saturating_sub(bom_offset);
                let end = span.end().saturating_sub(bom_offset).max(start + 1);
                (start, end)
            })
            .collect();
        spans.sort_unstable();
        let mut merged: Vec<(usize, usize)> = Vec::with_capacity(spans.len());
        for (start, end) in spans {
            match merged.last_mut() {
                Some(last) if start <= last.1 => last.1 = last.1.max(end),
                _ => merged.push((start, end)),
            }
        }
        Self { ranges: merged }
    }

    /// Whether `range` shares a byte with any error range.
    pub(super) fn overlaps(&self, range: rowan::TextRange) -> bool {
        let (start, end) = (usize::from(range.start()), usize::from(range.end()));
        // The merged ranges are disjoint and sorted, so their ends ascend:
        // the first one ending after `start` is the only candidate.
        let i = self.ranges.partition_point(|&(_, e)| e <= start);
        self.ranges.get(i).is_some_and(|&(s, _)| s < end)
    }
}

/// Like [`format_node`] but skips the per-call
/// [`compute_alignment`] walk by accepting a precomputed
/// `PostingAlignment`.
///
/// The cache pattern: parse → take `ParseResult::alignment` (the
/// pre-computed file-wide alignment, populated by `parse_via_cst`)
/// → call this function. Subsequent formatting calls on the same
/// `ParseResult` pay only the per-call emit cost, not the
/// `O(N_postings)` pre-pass.
///
/// `alignment` MUST match what `compute_alignment(&SourceFile::cast(node).unwrap())` would
/// return for the given `node` — passing a mismatched alignment
/// is allowed but produces output with non-canonical column
/// widths. Use `PostingAlignment::default()` for files known to have no
/// postings (no transactions, or transactions with no AMOUNT).
///
/// # Panics
///
/// Panics if `node`'s kind is not `SOURCE_FILE`.
#[must_use]
pub fn format_node_with_alignment(node: &crate::SyntaxNode, alignment: PostingAlignment) -> String {
    format_node_with_style(
        node,
        alignment,
        GroupingStyle::default(),
        &ErrorRanges::default(),
        &mut Plan::default(),
    )
}

/// [`format_node_with_alignment`] with an explicit grouping style.
///
/// Deliberately NOT public. It is the one shape that can be called wrongly —
/// see the invariant below — and every public entry point either measures the
/// alignment itself (`format_node_grouped`) or is fixed to the default style,
/// which is what `ParseResult::alignment` is measured under. Keeping this
/// private makes the mismatch unstatable from outside the crate rather than
/// merely documented.
///
/// INVARIANT: `alignment` must have been produced by [`compute_alignment`] with
/// this same `style`. Grouping changes a numeral's width, so an alignment
/// measured under a different style puts the currency column in the wrong place
/// — the #1290 non-convergence, reintroduced. The `_grouped` entry points
/// derive both from one value and cannot mismatch; a caller reusing a cached
/// `ParseResult::alignment` (computed at parse time, before any options are
/// known) must pass `GroupingStyle::default()`.
#[must_use]
fn format_node_with_style(
    node: &crate::SyntaxNode,
    alignment: PostingAlignment,
    group: GroupingStyle<'_>,
    broken: &ErrorRanges,
    plan: &mut Plan,
) -> String {
    let mut out = Out::new(LineEnding::Lf);
    walk_source_file(node, alignment, group, broken, plan, None, &mut out);
    out.into_string()
}

/// The whole-file walk behind [`format_node_with_style`], writing into `out`
/// (which may already hold the file's leading BOM).
fn walk_source_file(
    node: &crate::SyntaxNode,
    alignment: PostingAlignment,
    group: GroupingStyle<'_>,
    broken: &ErrorRanges,
    plan: &mut Plan,
    range: Option<(usize, usize)>,
    out: &mut Out,
) {
    // Precondition check (debug-only). The bare `format_node`
    // delegate already validated the kind via the
    // `SourceFile::cast` it performs for `compute_alignment`, so
    // for the most common call path (bare → with_alignment) the
    // debug_assert is a redundant no-op in release. External
    // direct callers of this entry point (FFI, future LSP
    // handlers calling `format_node_with_alignment` with a
    // `parse_result.alignment()` cache) get the panic in debug
    // builds; in release, a wrong-kind `node` produces empty or
    // malformed output rather than panicking — acceptable for
    // a precondition that's guaranteed by the call's typed
    // contract.
    debug_assert_eq!(
        node.kind(),
        crate::SyntaxKind::SOURCE_FILE,
        "format_node_with_alignment called on non-SOURCE_FILE node (got {:?})",
        node.kind(),
    );
    // Walk every direct child in source order so file-level comments
    // (file-leading per phase-2.0 trivia attachment, plus file-
    // trailing) interleave correctly with directives. Inter-directive
    // and same-line trailing comments live INSIDE the next/owning
    // directive and surface from `emit_directive`'s leading-trivia
    // pass.
    //
    // Blank-line policy at the top level: PRESERVE the author's blank
    // lines between directives rather than normalizing to exactly one.
    // Between two directives, emit as many blank lines as the source
    // had — including zero, so deliberately grouped runs (consecutive
    // `open`s, a dense `price` feed) stay grouped instead of being
    // double-spaced (#1325). This matches Python `bean-format` and the
    // rest of the beancount formatter lineage (fava,
    // beancount-language-server, beancount-mode), all of which leave
    // blank-line structure untouched and only realign amounts.
    //
    // The same holds around comments (#2506): a blank line between a
    // comment and a directive, or between two comments, is kept, and a
    // comment group written flush against a directive stays flush (so a
    // `; ====\n; HEADER\n; ====` section header keeps its grouping).
    // Blank lines at the very start and the very end of the file are kept
    // too, as bean-format keeps them, so a file bean-format leaves alone
    // keeps every one of its lines (#2506).
    let mut spacing = TopLevelSpacing::default();
    // A top-level WHITESPACE token directly before an `ERROR_NODE` is the
    // indentation of the node's first line. Only before the first node (the
    // file-leading region, comments and blank lines included) does the parser
    // leave it outside the node; later it is inside. It is carried over here
    // to keep the line verbatim. Dropping it would move an indented `*` line
    // to column 0, where it is a silenced org-mode heading instead of a
    // reported error (#2786).
    let mut indent: Option<crate::SyntaxToken> = None;
    // The position of the next top-level node among the root's child nodes:
    // the item index of `plan`.
    let mut item = 0usize;
    // Range formatting (`range`, in the tree's frame): what lies outside the
    // range is copied as written, spacing included, and the walk inside
    // starts and ends as the whole-file walk does at the file's edges.
    let mut outside_last = false;
    for el in node.children_with_tokens() {
        if let Some(range) = range
            && !inside_range(el.text_range(), range)
        {
            spacing.flush(out);
            spacing = TopLevelSpacing::default();
            indent = None;
            let start = out.len();
            out.push_str(&el.to_string());
            if el.as_node().is_some() {
                plan.record(item, Some((start, out.len())));
                item += 1;
            }
            outside_last = true;
            continue;
        }
        outside_last = false;
        let line_indent = indent.take();
        match el {
            rowan::NodeOrToken::Node(n) => {
                let emitter = NodeEmitter {
                    alignment,
                    group,
                    broken,
                };
                let written = emitter.emit(
                    &n,
                    line_indent.as_ref(),
                    plan.forced(item),
                    &mut spacing,
                    out,
                );
                plan.record(item, written);
                item += 1;
            }
            rowan::NodeOrToken::Token(t) => {
                // A `CR_BLANK` (a line-start run holding a stray `\r`) is
                // carried the same way: kept before a line copied as written,
                // where dropping it would change how the line lexes (`\r*` is
                // an error, `*` a heading), and dropped before a directive,
                // which reads at column 0 either way.
                if matches!(
                    t.kind(),
                    crate::SyntaxKind::WHITESPACE | crate::SyntaxKind::CR_BLANK
                ) {
                    indent = Some(t);
                } else {
                    // An indented comment line here (only the file-leading
                    // region leaves one outside every node) keeps its indent.
                    // The indent is read: beancount reports such a line
                    // (`unexpected INDENT`) and rledger accepts it on purpose
                    // but still keeps bison's recovery after it quiet, so an
                    // indented line after it is clean (`\t;\n\t+`) where after
                    // a column-0 comment it is an error. Where the comment is
                    // after a directive that takes no metadata the comment
                    // line is itself reported, and moved to column 0 it would
                    // be an ordinary comment, the error gone.
                    let keep_indent = line_indent
                        .as_ref()
                        .filter(|_| super::convert::is_comment_kind(t.kind()));
                    spacing.top_level_token(&t, keep_indent.map(crate::SyntaxToken::text), out);
                }
            }
        }
    }
    // Blank lines after the last item are the file's trailing ones.
    spacing.flush(out);
    // A last line without its newline gets one, if the formatter wrote it; an
    // empty file stays empty, as bean-format leaves it. A line copied as
    // written keeps going without one: the newline would be a change to text
    // the formatter does not own, and can change how it reads (`A; ` gains a
    // comment, a lone capital at the end of the file becomes a flag).
    if !out.is_empty() && !out.ends_with('\n') && !spacing.open_line && !outside_last {
        out.push('\n');
    }
}

/// Blank-line bookkeeping for the top-level walk, shared by whole-file and
/// range formatting so the two keep the same lines (#2506).
///
/// The author's blank lines are kept wherever they sit: between directives
/// (#1325), around comments, and at the start and end of the file (#2506),
/// as bean-format keeps them. Blank lines are held in `pending` and written
/// ahead of the next item, or by a final [`Self::flush`] at the end.
///
/// A blank line is a `NEWLINE` token ending a line that held no comment; the
/// `NEWLINE` ending a top-level comment's own line is not one.
#[derive(Default)]
struct TopLevelSpacing {
    /// Blank lines seen since the last emitted item.
    pending: usize,
    /// Whether the current top-level line holds a comment.
    line_has_comment: bool,
    /// Whether a BOM token was written on the current line, which is still
    /// open: its `NEWLINE` is written as it comes.
    bom_line_open: bool,
    /// Whether the last thing written is a verbatim copy that ends the file
    /// without a line ending.
    open_line: bool,
}

impl TopLevelSpacing {
    /// Count `n` blank lines (a node's leading gap).
    const fn blank_lines(&mut self, n: usize) {
        self.pending += n;
    }

    /// Write the held blank lines ahead of the item about to be emitted.
    fn flush(&mut self, out: &mut Out) {
        for _ in 0..self.pending {
            out.push('\n');
        }
        self.pending = 0;
    }

    /// A directive or error node was emitted; it ends with its own newline,
    /// unless `open` (a verbatim copy at the end of the file).
    const fn after_node(&mut self, open: bool) {
        self.line_has_comment = false;
        self.bom_line_open = false;
        self.open_line = open;
    }

    /// A top-level token: a comment is emitted on its own line, a `NEWLINE`
    /// ends a comment's line or is a blank line, anything else is ignored.
    /// `indent` is written before a comment (a reported, indented comment line).
    fn top_level_token(&mut self, t: &crate::SyntaxToken, indent: Option<&str>, out: &mut Out) {
        match t.kind() {
            crate::SyntaxKind::COMMENT
            | crate::SyntaxKind::PERCENT_COMMENT
            | crate::SyntaxKind::SHEBANG
            | crate::SyntaxKind::EMACS_DIRECTIVE => {
                self.flush(out);
                out.push_str(indent.unwrap_or_default());
                push_comment_text(out, t.text());
                out.push('\n');
                self.line_has_comment = true;
                self.bom_line_open = false;
            }
            crate::SyntaxKind::NEWLINE => {
                if self.bom_line_open {
                    out.push('\n');
                    self.bom_line_open = false;
                } else if self.line_has_comment {
                    self.line_has_comment = false;
                } else {
                    self.blank_lines(1);
                }
            }
            // A BOM in the tree is one after the file's leading BOM, which the
            // parser strips: text, kept verbatim. Skipping it deleted it, and
            // the error the parser reports for it where it has one.
            crate::SyntaxKind::BOM => {
                self.flush(out);
                out.push_str(t.text());
                self.bom_line_open = true;
            }
            _ => {}
        }
    }
}

/// Format the subset of `node`'s top-level children that intersect
/// `range`, returning the snapped byte range and the canonical-form
/// replacement text.
///
/// This is the building block for the LSP `textDocument/rangeFormatting`
/// provider: the client sends a `Range`, the server snaps it up to
/// the smallest set of top-level structural nodes (directives or
/// standalone comments) that intersect the selection, formats those
/// nodes the same way [`format_node`] formats the whole file, and
/// returns a single `TextEdit` replacing the snapped range. The
/// alternative — formatting a substring of the source — would have
/// to either invent a partial canonical form (creating a second
/// truth alongside the whole-file canonical form, the failure mode
/// that bit #1252) or refuse to format anything that crosses a
/// structural boundary. Snapping up to top-level boundaries is the
/// only choice that lets the same canonical-form rules apply.
///
/// **Same driver as the whole file (ADR 0009).** The whole file goes
/// through the certified driver, every item outside the snap copied as
/// written: the replacement is whole-file formatting restricted to the
/// snap, certified the same way (pinned by `range_format_equals_whole`).
///
/// **Frame.** `range` is in the *CST* byte frame — the same frame
/// the syntax node's `TextRange`s use. The LSP handler is
/// responsible for shifting `bom_offset` at the input/output
/// boundary (mirrors the [`super::super::SyntaxNode`] /
/// `selection_range` handler convention; see
/// `ParseResult::syntax_root` rustdoc for the rationale).
///
/// **Behavior.**
///
/// - If `range` intersects no top-level Directive or standalone
///   COMMENT/SHEBANG/EMACS token, returns `None`. The LSP handler
///   surfaces `None` directly (serialized as `null` per LSP, not
///   as `[]`); the client treats it as "nothing to format".
/// - If the computed snap range would cover any top-level
///   `ERROR_NODE` byte, returns `None`. **Range formatting refuses
///   to delete user content the parser couldn't classify.** The
///   whole-file path copies an `ERROR_NODE` verbatim instead
///   (#1335); the range path refuses, because the user pressing
///   "Format Selection" expects either a clean reformat or a
///   no-op. A *directive* that holds a parse error is different:
///   [`format_parsed_range`] copies it verbatim, as the whole-file
///   path does (#2803). A bare tree carries no error list, so this
///   entry reads the tree's text again to find them, with the same
///   result.
/// - Otherwise returns `Some((snap, text))` where `snap` is the
///   union of the included children's text ranges (so it begins at
///   the first included child's start and ends at the last
///   included child's end, including each child's leading-trivia
///   prefix per the phase-2.0 Directive-Terminator Rule) and
///   `text` is the canonical-form replacement.
/// - Cursor-only selection (`range.is_empty()`): the child at the
///   cursor is included if the cursor is strictly inside it OR is
///   exactly at the child's start. Boundary at the child's end
///   belongs to the next child, not the previous one — matches
///   the standard "end-of-line cursor is start-of-next-line"
///   convention.
///
/// **Posting alignment.** The pre-pass uses the FULL `SourceFile`, not
/// the selected subset. A selection that formats one transaction
/// in a file with many other transactions inherits the file's
/// alignment columns, so the formatted output stays visually
/// aligned with un-formatted postings elsewhere. The opposite
/// policy (per-selection alignment) would create a jarring
/// visual jump every time the user re-formats a sub-range.
///
/// **Round-trip invariant.** For any `range` that contains every
/// top-level child, the returned text equals the result of
/// [`format_node`] on the same node. Pinned by
/// `format_node_range_full_range_matches_format_node` in this
/// file's test module.
///
/// Returns `None` if `node`'s kind is not `SOURCE_FILE` (the precondition is
/// still that callers pass the parse root) or if `range` intersects no top-level
/// child.
#[must_use]
pub fn format_node_range(
    node: &crate::SyntaxNode,
    range: rowan::TextRange,
) -> Option<(rowan::TextRange, String)> {
    format_node_range_grouped(node, range, GroupingStyle::default())
}

/// [`format_node_range`], kept for callers holding a precomputed alignment.
///
/// Range formatting now runs the whole-file driver,
/// which measures the file's alignment itself, so `alignment` is not
/// used (it had to equal that measurement anyway). Prefer
/// [`format_parsed_range`], which reuses the caller's parse.
#[must_use]
pub fn format_node_range_with_alignment(
    node: &crate::SyntaxNode,
    range: rowan::TextRange,
    _alignment: PostingAlignment,
) -> Option<(rowan::TextRange, String)> {
    // The range is formatted by the whole-file driver, which measures the
    // file's alignment itself; a caller's alignment must equal it anyway.
    format_node_range_grouped(node, range, GroupingStyle::default())
}

/// [`format_node_range`] under an explicit grouping style, measuring the
/// alignment itself.
///
/// Reads the tree's text again (a tree carries no parse errors); prefer
/// [`format_parsed_range_with_options`], which reuses the caller's parse.
pub fn format_node_range_grouped(
    node: &crate::SyntaxNode,
    range: rowan::TextRange,
    style: GroupingStyle<'_>,
) -> Option<(rowan::TextRange, String)> {
    // A tree carries no parse errors; reading its text again finds them, so
    // a directive holding one is copied as written here too.
    SourceFile::cast(node.clone())?;
    let parsed = crate::parse_without_occurrences(&node.to_string());
    format_parsed_range_with_options(
        &parsed,
        range,
        FormatOptions {
            grouping: style,
            ..FormatOptions::default()
        },
    )
}

/// [`format_node_range`] for a tree that may hold parse errors.
///
/// A directive that overlaps one of `parse_result`'s errors is copied verbatim
/// instead of being rebuilt from its typed values, which would delete the text
/// the parser could not read (#2803). This is the same rule, from the same
/// `ErrorRanges`, as the whole-file error-tolerant formatter
/// ([`format_source`], #2794), so the two agree on which directives they
/// keep as written.
///
/// `range` is in the CST frame, as for [`format_node_range`]. Under the
/// default `style` the alignment cached on `parse_result` is reused;
/// otherwise it is measured under `style` (the cache is measured ungrouped).
///
#[must_use]
pub fn format_parsed_range(
    parse_result: &crate::ParseResult,
    range: rowan::TextRange,
    style: GroupingStyle<'_>,
) -> Option<(rowan::TextRange, String)> {
    format_parsed_range_with_options(
        parse_result,
        range,
        FormatOptions {
            grouping: style,
            ..FormatOptions::default()
        },
    )
}

/// [`format_parsed_range`] under `options`: the grouping style, and the line
/// ending written (an editor keeping a CRLF document's line endings).
#[must_use]
pub fn format_parsed_range_with_options(
    parse_result: &crate::ParseResult,
    range: rowan::TextRange,
    options: FormatOptions<'_>,
) -> Option<(rowan::TextRange, String)> {
    let node = parse_result.syntax_node();
    SourceFile::cast(node.clone())?;
    let snap = range_snap(&node, range)?;
    // The whole file through the certified driver (ADR 0009), with every
    // item outside the snap copied as written: range formatting is
    // whole-file formatting restricted to the range, certified the same way.
    let bom = if parse_result.has_leading_bom { 3 } else { 0 };
    let mut source = String::with_capacity(usize::from(node.text_range().len()) + bom);
    if parse_result.has_leading_bom {
        source.push_str(crate::bom::BOM);
    }
    source.push_str(&node.to_string());
    let prefix = usize::from(snap.start()) + bom;
    let suffix = source.len() - (usize::from(snap.end()) + bom);
    let frontend = Beancount {
        options,
        keep: Some((prefix, suffix)),
        at_exit: false,
        cache: std::cell::Cell::new(None),
    };
    let input = frontend.reading(&source, Some(parse_result));
    let (out, _) = certify::format_certified(&frontend, &input);
    // The text outside the snap is copied as written, so the output differs
    // from the source only between the same prefix and suffix. The edit
    // replaces the snap alone, so an output that changed anything outside it
    // would be applied wrongly: that is a bug (asserted in debug builds and
    // tests), and a release build makes no change rather than a wrong one.
    let (head, tail) = (&source[..prefix], &source[source.len() - suffix..]);
    let outside_kept = out.len() >= prefix + suffix && out.starts_with(head) && out.ends_with(tail);
    debug_assert!(
        outside_kept,
        "range formatting changed text outside the range: {source:?} -> {out:?} \
         (prefix {prefix}, suffix {suffix})"
    );
    let replacement = if outside_kept {
        &out[prefix..out.len() - suffix]
    } else {
        &source[prefix..source.len() - suffix]
    };
    Some((snap, replacement.to_string()))
}

/// The snapped range a range formatting of `range` replaces: the smallest set
/// of top-level directives and comments the selection touches (see
/// [`format_node_range`]), or `None` when it touches none, or covers a region
/// the parser could not read.
fn range_snap(node: &crate::SyntaxNode, range: rowan::TextRange) -> Option<rowan::TextRange> {
    // Precondition check (debug-only). Same rationale as
    // `format_node_with_alignment`: the bare delegate already
    // validated the kind, so the most common call path (bare →
    // with_alignment) gets no release-build cost from this
    // assert. External direct callers — the LSP range_formatting
    // fallback, FFI, future format-on-type — get a debug-build
    // panic; release-build wrong-kind input produces no output
    // (rather than panicking).
    debug_assert_eq!(
        node.kind(),
        crate::SyntaxKind::SOURCE_FILE,
        "format_node_range_with_alignment called on non-SOURCE_FILE node (got {:?})",
        node.kind(),
    );

    // First pass: identify the included children and the snap range.
    // We pick:
    //   - Directive nodes whose `text_range` intersects `range`
    //   - top-level COMMENT/PERCENT_COMMENT/SHEBANG/EMACS_DIRECTIVE
    //     tokens whose range intersects `range`
    // ERROR_NODE and other non-Directive nodes are not included (the
    // whole-file walk copies an ERROR_NODE verbatim, #1335; the range
    // path declines instead, below); a selection that lands only on them
    // returns None.
    let mut snap_start: Option<rowan::TextSize> = None;
    let mut snap_end: Option<rowan::TextSize> = None;
    let mut any_included = false;
    for el in node.children_with_tokens() {
        let (kind, child_range) = (el.kind(), el.text_range());
        let is_formattable = match &el {
            rowan::NodeOrToken::Node(n) => ast::Directive::cast(n.clone()).is_some(),
            rowan::NodeOrToken::Token(_) => super::convert::is_comment_kind(kind),
        };
        if !is_formattable {
            continue;
        }
        if !range_intersects(child_range, range) {
            continue;
        }
        any_included = true;
        snap_start = Some(snap_start.map_or(child_range.start(), |s| s.min(child_range.start())));
        // A directive owns the NEWLINE that ends it; a top-level comment
        // token does not, but its emitted line ends with one. Take the
        // comment's own NEWLINE into the snap, so the replacement covers
        // the line it writes instead of adding a blank line on every run
        // (#2838). Blanks between the comment and its NEWLINE (a stray `\r`
        // run, `; c\r\r\n`, is WHITESPACE) are on the same line: the
        // whole-file formatter drops them with the line ending it rewrites,
        // so the snap takes them too; stopping at them left the source's
        // line ending after the written one, a blank line the whole file
        // does not have. On the last line, without a NEWLINE, the blanks up
        // to the end of the file are taken for the same reason.
        let end = match &el {
            rowan::NodeOrToken::Token(t) => {
                let mut blanks_end = child_range.end();
                let mut next = t.next_sibling_or_token();
                while let Some(n) = next.as_ref()
                    && n.kind() == crate::SyntaxKind::WHITESPACE
                {
                    blanks_end = n.text_range().end();
                    next = n.next_sibling_or_token();
                }
                match next {
                    Some(n) if n.kind() == crate::SyntaxKind::NEWLINE => n.text_range().end(),
                    None => blanks_end,
                    Some(_) => child_range.end(),
                }
            }
            rowan::NodeOrToken::Node(_) => child_range.end(),
        };
        snap_end = Some(snap_end.map_or(end, |e| e.max(end)));
    }
    if !any_included {
        return None;
    }
    // `any_included` guarantees both bounds were set in the loop above; bail
    // (return `None`) rather than `unwrap` if somehow not.
    let (Some(snap_start), Some(snap_end)) = (snap_start, snap_end) else {
        return None;
    };
    let snap = rowan::TextRange::new(snap_start, snap_end);

    // ERROR_NODE intersection bail: if the snap range covers any
    // top-level ERROR_NODE byte, refuse to format and return None.
    // Range formatting must not silently delete content the parser
    // could not classify — without this guard, a selection
    // spanning two valid directives with an ERROR_NODE between
    // them would emit a TextEdit that replaces all three with
    // just the two formatted directives, deleting the user's
    // in-progress source bytes.
    //
    // The whole-file path copies an ERROR_NODE verbatim instead (#1335);
    // the range path declines, since "Format Selection" should give a
    // clean reformat or a no-op. The cost is occasional
    // "format-selection did nothing" UX while a parse error sits
    // inside the snap; the benefit is no data loss.
    for el in node.children_with_tokens() {
        if !matches!(el.kind(), crate::SyntaxKind::ERROR_NODE) {
            continue;
        }
        let er = el.text_range();
        // Strict-overlap check: an ERROR_NODE whose end touches
        // snap.start (or start touches snap.end) is adjacent, not
        // overlapping — those are safe to emit alongside.
        if er.end() > snap.start() && er.start() < snap.end() {
            return None;
        }
    }

    Some(snap)
}

/// Whether `child` (a CST node's text range) intersects the
/// caller's selection. Zero-width selections (a cursor with no
/// extent) are handled specially: the cursor counts as "inside"
/// a child if the cursor is strictly inside the child's range or
/// is exactly at the child's start. Boundary at the child's end
/// is NOT a match — it belongs to the next child, matching
/// editors' "end-of-line cursor = start of next line" convention.
fn range_intersects(child: rowan::TextRange, sel: rowan::TextRange) -> bool {
    if sel.is_empty() {
        child.contains(sel.start()) || sel.start() == child.start()
    } else {
        child.start() < sel.end() && sel.start() < child.end()
    }
}

/// Compute the file-wide alignment columns for a parsed `SourceFile`.
///
/// Walks every Transaction's postings once, takes the max LHS
/// width (account + optional `flag `) and max number-text width,
/// and derives the column targets from them.
///
/// **`O(N_postings)`.** Public so consumers can pre-compute the
/// alignment once (typically at parse time) and pass the cached
/// `PostingAlignment` into [`format_node_with_alignment`] or
/// [`format_node_range_with_alignment`] — eliminates the per-call
/// walk in hot formatting paths (LSP format-on-type through a
/// parse error, repeat-format scripts, etc.).
///
/// **Tree-shape precondition.** `sf` must be a `SourceFile` whose
/// CST was produced by `parse_structured` (directly or transitively
/// via `parse_via_cst` / `parse`). Hand-built partial trees (e.g.,
/// a `GreenNodeBuilder` invocation for snippet formatting) silently
/// return `PostingAlignment::default()` because their wrapping
/// nodes fail the `ast::Directive::Transaction::cast` check.
/// Likewise, transactions wrapped in `ERROR_NODE` by mid-edit
/// error recovery are excluded — see
/// `parse_result_alignment_cache::mid_transaction_error_node` for
/// the pinned behavior. The function never panics on a partial
/// tree; it just returns the all-zero alignment for the no-postings
/// case.
///
/// **Pinning the contract.** `ParseResult::alignment` is populated
/// by calling this function during `parse_via_cst`; the equivalence
/// between the cached value and a fresh call is guaranteed by the
/// `parse_result_alignment_cache::*` regression tests (7 fixtures) in
/// this module.
#[must_use]
pub fn compute_alignment(sf: &SourceFile, style: GroupingStyle<'_>) -> PostingAlignment {
    let mut max_lhs: usize = 0;
    let mut max_num: usize = 0;
    // Tracks postings that actually render a number — the only ones that
    // participate in alignment. A file whose postings render no numbers
    // gets `PostingAlignment::default()`, matching the type docs.
    let mut any_aligned_posting = false;
    // Over the green tree: the walk runs once per reading of every text the
    // formatter reads (the input and the certifier's reading of the output),
    // and a red walk allocates a cursor for every directive, posting and
    // metadata entry on the way. The nodes visited are the ones
    // `sf.directives()` casts to `Directive::Transaction` and, under each,
    // the child nodes `Posting::cast` accepts.
    let kind = |n: &rowan::GreenNodeData| {
        <crate::BeancountLanguage as rowan::Language>::kind_from_raw(n.kind())
    };
    let transactions = sf
        .syntax()
        .green()
        .children()
        .filter_map(rowan::NodeOrToken::into_node)
        .filter(|n| kind(n) == crate::SyntaxKind::TRANSACTION);
    for t in transactions {
        for child in t.children().filter_map(rowan::NodeOrToken::into_node) {
            if kind(child) != crate::SyntaxKind::POSTING {
                continue;
            }
            let p = ast::GreenPosting(child);
            let mut lhs = 0usize;
            if let Some((_, flag)) = p.flag_text() {
                lhs += display_width(flag) + 1; // `! ` etc.
            }
            if let Some(account) = p.account_text() {
                lhs += display_width(account);
            }

            // Only postings that render a number drive the alignment
            // column. `bean-format` computes the number column from the
            // prefixes of number-bearing lines only, so two kinds of
            // posting must NOT push the column right:
            //   - amount-less postings (the elided balancing leg, or a
            //     long account with no amount), and
            //   - currency-only amounts (`Assets:Cash USD`), which
            //     `emit_posting` prints with no number at all.
            // Counting either is why `rledger format` and `bean-format`
            // disagreed and round-tripping never converged (issue #1290).
            // `amount_number_text` is the shared predicate that keeps
            // this pre-pass in lockstep with `emit_posting`.
            if let Some(amt) = p.amount_green()
                && let Some(text) = amount_number_text(amt, style)
            {
                any_aligned_posting = true;
                max_lhs = max_lhs.max(lhs);
                max_num = max_num.max(display_width(&text));
            }
        }
    }
    if !any_aligned_posting {
        return PostingAlignment::default();
    }
    // 2 spaces between the longest account end and the number field,
    // matching the conventional Beancount layout.
    PostingAlignment {
        number_col: INDENT.len() + max_lhs + 2,
        number_width: max_num,
    }
}

/// The rendered number / arithmetic-expression text of an amount *if it
/// renders a number*, or `None` when it renders nothing (a currency-only
/// amount like `USD`, whose value text is empty). EXCLUDES the trailing
/// currency; sign (if any) is included.
///
/// This is the single source of truth for "does this posting line have a
/// number?". Both the file-wide alignment pre-pass ([`compute_alignment`])
/// and the emitter ([`emit_posting`]) consult it, so they can never
/// disagree about which postings participate in alignment — the bug
/// class behind #1290 (amount-less postings) and its currency-only
/// sibling.
fn amount_number_text<'a>(
    amt: ast::GreenAmount<'a>,
    group: GroupingStyle<'_>,
) -> Option<std::borrow::Cow<'a, str>> {
    let text = amount_value_text(amt, group);
    (!text.is_empty()).then_some(text)
}

/// Render an amount's value portion (number or arithmetic
/// expression) as a string, EXCLUDING the trailing currency.
/// Mirrors the value half of [`format_amount`]. Borrowed from the tree for
/// the common shape (an unsigned number with nothing to regroup): this runs
/// for every posting in the alignment pass and again in the emitter.
fn amount_value_text<'a>(
    amt: ast::GreenAmount<'a>,
    group: GroupingStyle<'_>,
) -> std::borrow::Cow<'a, str> {
    if amt.is_arithmetic() {
        let mut buf = String::new();
        emit_amount_subnode_expression(amt.green_tokens(), group, &mut buf);
        return std::borrow::Cow::Owned(buf);
    }
    let minus = amt.sign_is_minus();
    let Some(n) = amt.number_text() else {
        return std::borrow::Cow::Borrowed(if minus { "-" } else { "" });
    };
    // `amt.currency()` is a CST child lookup, and `groups()` ignores the
    // currency entirely under the default style — so resolving it first
    // costs a tree walk to answer a question already settled. That is per
    // posting, per PARSE, because `compute_alignment` runs on every parse
    // (see `convert.rs`), long before anything asks to be formatted. It
    // measured 1.35% of the load pipeline's instructions.
    //
    // Same short-circuit `emit_amount_expression` already applies to
    // `run_currency`; these two sites were missed when that was added.
    let grouped = group.groups_anything() && group.groups(amt.currency_text());
    let number = canonical_number(n, grouped);
    if minus {
        let mut buf = String::with_capacity(number.len() + 1);
        buf.push('-');
        buf.push_str(&number);
        std::borrow::Cow::Owned(buf)
    } else {
        number
    }
}

fn emit_directive(
    d: &ast::Directive,
    align: PostingAlignment,
    group: GroupingStyle<'_>,
    out: &mut Out,
) {
    // Leading inter-directive trivia: COMMENT tokens that sit
    // BEFORE the directive's first content token. Per phase-2.0
    // trivia attachment, these live inside the directive's syntax
    // node — emit them as their own lines BEFORE the canonical
    // content.
    emit_leading_comments(d.syntax(), out);

    // A same-line trailing comment goes at the end of the directive's header
    // line: before the first line ending the emitter writes. For single-line
    // directives that is the only one and the comment lands on the directive
    // line; for multi-line transactions it lands on the header line (where
    // the source had it), not after the body. A multi-line string in the
    // header (narration, query, custom value, note, ...) carries `\n` bytes
    // of its own; `Out` never takes one of those for the end of the line, so
    // the comment cannot move into the string and change its value (#3046).
    if let Some(c) = collect_trailing_comment(d.syntax()) {
        out.end_line_with(format!(" {c}"));
    }

    match d {
        ast::Directive::Open(d) => emit_open(d, group, out),
        ast::Directive::Close(d) => emit_close(d, group, out),
        ast::Directive::Commodity(d) => emit_commodity(d, group, out),
        ast::Directive::Note(d) => emit_note(d, group, out),
        ast::Directive::Event(d) => emit_event(d, group, out),
        ast::Directive::Query(d) => emit_query(d, group, out),
        ast::Directive::Pad(d) => emit_pad(d, group, out),
        ast::Directive::Document(d) => emit_document(d, group, out),
        ast::Directive::Price(d) => emit_price(d, group, out),
        ast::Directive::Balance(d) => emit_balance(d, group, out),
        ast::Directive::Custom(d) => emit_custom(d, group, out),
        ast::Directive::Option(d) => emit_option(d, out),
        ast::Directive::Include(d) => emit_include(d, out),
        ast::Directive::Plugin(d) => emit_plugin(d, out),
        ast::Directive::Pushtag(d) => emit_pushtag(d, out),
        ast::Directive::Poptag(d) => emit_poptag(d, out),
        ast::Directive::Pushmeta(d) => emit_pushmeta(d, group, out),
        ast::Directive::Popmeta(d) => emit_popmeta(d, out),
        ast::Directive::Transaction(d) => emit_transaction(d, align, group, out),
    }
    out.clear_line_suffix();
}

/// Whether `line` is one column-0 marker, which beancount reads as a bare
/// token (`unexpected FLAG`, `HASH`, `ASTERISK` or `COLON`). A line that
/// beancount ignores only because of the whitespace or `\r` after its marker
/// (`crate::logos_lexer::beancount_ignores_line` needs one more byte) becomes
/// such a line once that is trimmed or folded away, so the formatter keeps a
/// space there (#2779).
const fn is_lone_marker(line: &str) -> bool {
    matches!(
        line.as_bytes(),
        [b'#' | b'!' | b'&' | b'?' | b':' | b'%' | b'*']
    )
}

/// Write a comment token's text, without its line ending. A comment that is
/// one marker (`#\r\n`, `!\r\n`, `%\r\n`: the `\r` is trivia after the
/// comment) keeps a space after it, so the formatted line is still one
/// beancount ignores and not a bare-marker error (#2779). bean-format keeps
/// such a line's trailing whitespace too; a `\r` cannot survive the LF
/// output, so a space stands in for it.
fn push_comment_text(out: &mut Out, text: &str) {
    let text = text.trim_end_matches(['\n', '\r']);
    out.push_str(text);
    if is_lone_marker(text) {
        out.push(' ');
    }
    out.mark_comment_end();
}

/// Whether `text` ends in a lone capital the formatter wrote as a token of
/// its own: an ASCII capital after a blank or a comma (an open's currency
/// list, `USD,G`), or alone. Such a capital is beancount's `CAPITAL`
/// (`crate::logos_lexer::is_lone_capital_text`), and must be followed by a
/// space, a tab or a `\n` (see [`Out::push`]). A capital that ends a longer
/// token (`USD`, `Assets:Z`, `#G`) is not one.
fn ends_with_lone_capital(text: &str) -> bool {
    let bytes = text.as_bytes();
    let Some((&last, before)) = bytes.split_last() else {
        return false;
    };
    last.is_ascii_uppercase()
        && crate::logos_lexer::is_lone_capital_text(&text[text.len() - 1..])
        && matches!(before.last(), None | Some(b' ' | b'\t' | b','))
}

/// Number of blank lines the author left immediately before this
/// directive's first visible line (its leading comment, if any, else
/// its content). Each NEWLINE in the leading trivia that precedes the
/// first comment / content token is exactly one blank line: the
/// previous directive owns its own terminator NEWLINE (the Directive-
/// Terminator Rule), so this node's leading NEWLINEs are purely the
/// blank gap, with no off-by-one. WHITESPACE-only "blank" lines count
/// too (the NEWLINE that ends them is included). Scanning stops at the
/// first comment or content token, so a blank line sitting *between* a
/// leading comment and the directive's content is not counted here
/// (that gap is collapsed by `emit_leading_comments`, as before).
fn leading_blank_lines(node: &crate::SyntaxNode) -> usize {
    let mut blanks = 0;
    for el in ast::children_with_green_tokens(node) {
        let rowan::NodeOrToken::Token(t) = el else {
            break;
        };
        match t.kind() {
            crate::SyntaxKind::NEWLINE => blanks += 1,
            crate::SyntaxKind::WHITESPACE | crate::SyntaxKind::CR_BLANK => {}
            // First comment or content token — past the leading gap.
            _ => break,
        }
    }
    blanks
}

/// Walk the directive's direct-child tokens until the first
/// non-trivia token, emitting each line comment (every kind
/// `convert::is_comment_kind` accepts) on its own line. Other whitespace and
/// the newlines in the leading region are ignored — the canonical form
/// controls inter-directive blank-line spacing separately.
///
/// An indented comment keeps its indent, as one outside every node does (the
/// top-level walk in `format_source_with`): beancount reports such a line
/// (`unexpected INDENT`) after some lines and not others, and moved to
/// column 0 it would be an ordinary comment, that error gone. bean-format
/// keeps it as written too.
fn emit_leading_comments(node: &crate::SyntaxNode, out: &mut Out) {
    // Blank lines AFTER the first comment (between comments, and between the
    // last comment and the directive) are the author's and are kept (#2506).
    // Those before the first comment are `leading_blank_lines`, which the
    // caller writes. A NEWLINE ending a comment's own line is not a blank.
    let mut seen_comment = false;
    let mut line_has_comment = false;
    let mut pending = 0usize;
    // The blanks that start the current line, if any: the indent of a
    // comment after them.
    let mut at_line_start = true;
    let mut indent: Option<String> = None;
    for el in ast::children_with_green_tokens(node) {
        let rowan::NodeOrToken::Token(t) = el else {
            break;
        };
        match t.kind() {
            k if super::convert::is_comment_kind(k) => {
                for _ in 0..pending {
                    out.push('\n');
                }
                pending = 0;
                out.push_str(indent.take().as_deref().unwrap_or_default());
                push_comment_text(out, t.text());
                at_line_start = false;
                out.push('\n');
                seen_comment = true;
                line_has_comment = true;
            }
            crate::SyntaxKind::NEWLINE => {
                at_line_start = true;
                indent = None;
                if line_has_comment {
                    line_has_comment = false;
                } else if seen_comment {
                    pending += 1;
                }
            }
            crate::SyntaxKind::WHITESPACE => {
                if at_line_start {
                    indent = Some(t.text().to_string());
                }
                at_line_start = false;
            }
            // A `CR_BLANK` is no indent: the comment after it is a column-0
            // one, and the run is dropped.
            crate::SyntaxKind::CR_BLANK => {
                indent = None;
                at_line_start = false;
            }
            _ => break,
        }
    }
    for _ in 0..pending {
        out.push('\n');
    }
}

/// Return the directive's same-line trailing comment (if any) —
/// the COMMENT token that appears between the LAST non-trivia
/// content token and the directive-terminating NEWLINE on the
/// header line. Returns the verbatim comment text (no trailing
/// newline).
fn collect_trailing_comment(node: &crate::SyntaxNode) -> Option<String> {
    // Over the green node, not the red one: this runs for every directive
    // and every posting the emitter writes, and a red cursor is allocated
    // for each child visited.
    //
    // The header line ends at the FIRST direct-child NEWLINE that follows at
    // least one non-trivia content token (for single-line directives there
    // is only one NEWLINE; for transactions the header line is the first,
    // after which postings/metadata follow). Child nodes are not looked
    // into. With no such NEWLINE (the directive ends the file without one),
    // the header line runs to the last token: a trailing comment on the last
    // line of a file without a final newline is still found (it was once
    // dropped there).
    //
    // The trailing comment is the last token before that NEWLINE that is not
    // WHITESPACE, if it is a comment.
    let kind = |t: &rowan::GreenTokenData| {
        <crate::BeancountLanguage as rowan::Language>::kind_from_raw(t.kind())
    };
    let green = node.green();
    let mut saw_content = false;
    let mut last: Option<&rowan::GreenTokenData> = None;
    for child in green.children() {
        let rowan::NodeOrToken::Token(t) = child else {
            continue;
        };
        let k = kind(t);
        if k == crate::SyntaxKind::NEWLINE && saw_content {
            break;
        }
        if !matches!(
            k,
            crate::SyntaxKind::WHITESPACE | crate::SyntaxKind::CR_BLANK
        ) {
            last = Some(t);
        }
        if !matches!(
            k,
            crate::SyntaxKind::WHITESPACE
                | crate::SyntaxKind::CR_BLANK
                | crate::SyntaxKind::NEWLINE
        ) && !super::convert::is_comment_kind(k)
        {
            saw_content = true;
        }
    }
    last.filter(|&t| super::convert::is_comment_kind(kind(t)))
        .map(|t| t.text().to_string())
}

// ---- Single-line directives ------------------------------------

fn emit_open(d: &ast::OpenDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let account = d
        .account()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    out.push_str(&date);
    out.push_str(" open ");
    out.push_str(&account);
    // The currency constraint list is comma-separated (`USD,EUR`), not
    // space-separated — emitting spaces produces invalid beancount (#1405).
    //
    // beancount's `currency_list COMMA currency` also reduces from `%empty`, so
    // one comma BEFORE the first currency is valid (`Assets:A , USD`). It means
    // nothing, but it is the author's text, so it is kept (as `,USD`) rather
    // than deleted (#2802).
    let leading_comma = d
        .syntax()
        .children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .skip_while(|t| t.kind() != crate::SyntaxKind::ACCOUNT)
        .skip(1)
        .find(|t| t.kind() != crate::SyntaxKind::WHITESPACE)
        .is_some_and(|t| t.kind() == crate::SyntaxKind::COMMA);
    // A one-letter currency glued to the comma after it is beancount's
    // invalid token (`G,H` holds `G,`), so the comma after one is written
    // ` ,` (`crate::logos_lexer::is_lone_capital_text`).
    let mut after_lone_capital = false;
    for (i, currency) in d.currencies().enumerate() {
        out.push_str(match (i, leading_comma) {
            (0, false) => " ",
            (0, true) => " ,",
            _ if after_lone_capital => " ,",
            _ => ",",
        });
        out.push_str(currency.text());
        after_lone_capital = crate::logos_lexer::is_lone_capital_text(currency.text());
    }
    if let Some(booking) = d.booking_method() {
        // `booking.text()` includes the surrounding quotes.
        out.push(' ');
        out.push_str(booking.text());
    }
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_close(d: &ast::CloseDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let account = d
        .account()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    out.push_str(&date);
    out.push_str(" close ");
    out.push_str(&account);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_commodity(d: &ast::CommodityDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let currency = d
        .currency()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    out.push_str(&date);
    out.push_str(" commodity ");
    out.push_str(&currency);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_note(d: &ast::NoteDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let account = d
        .account()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    let text = d.text().map(|s| s.text().to_string()).unwrap_or_default();
    out.push_str(&date);
    out.push_str(" note ");
    out.push_str(&account);
    out.push(' ');
    out.push_str(&text);
    // beancount v3 accepts tags and links on a note header, and dropping them
    // here silently deleted user data on every `rledger format` run (#2184).
    emit_header_tags_and_links(d.syntax(), out);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_event(d: &ast::EventDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let event_type = d
        .event_type()
        .map(|s| s.text().to_string())
        .unwrap_or_default();
    let value = d.value().map(|s| s.text().to_string()).unwrap_or_default();
    out.push_str(&date);
    out.push_str(" event ");
    out.push_str(&event_type);
    out.push(' ');
    out.push_str(&value);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_query(d: &ast::QueryDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let name = d.name().map(|s| s.text().to_string()).unwrap_or_default();
    let query = d.query().map(|s| s.text().to_string()).unwrap_or_default();
    out.push_str(&date);
    out.push_str(" query ");
    out.push_str(&name);
    out.push(' ');
    out.push_str(&query);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_pad(d: &ast::PadDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let target = d
        .target_account()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    let source = d
        .source_account()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    out.push_str(&date);
    out.push_str(" pad ");
    out.push_str(&target);
    out.push(' ');
    out.push_str(&source);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

/// Re-emit the trailing `#tag` / `^link` tokens of a directive header.
///
/// The typed AST has no accessor for them, so this walks direct-child tokens.
/// Two things make that harder than it sounds, and both are bugs that have
/// been fixed here before:
///
/// - Skip LEADING trivia. A blank line before a non-first directive attaches
///   its NEWLINE inside the node, so a walk that stopped at "the first
///   NEWLINE" would stop before the header and drop every tag (#1321 in the
///   transaction path, and #2189 in the converter, which had the same shape).
/// - Skip leading COMMENT lines too, not just whitespace. A comment before a
///   non-first directive attaches inside this node (Directive-Terminator
///   Rule); treating it as content would flip `seen_content`, break at the
///   comment's own NEWLINE, and drop the real header tags.
///
/// `document` carried this walk alone while `note` had none, so formatting a
/// note deleted its tags and links (#2184). Sharing it is what keeps the two
/// from drifting apart again.
fn emit_header_tags_and_links(node: &crate::SyntaxNode, out: &mut Out) {
    let mut seen_content = false;
    for el in ast::children_with_green_tokens(node) {
        let rowan::NodeOrToken::Token(t) = el else {
            // A child NODE is header content, not a reason to stop. For today's
            // two callers it can only be a META_ENTRY, which sits past the
            // header newline the walk has already broken on -- but stopping
            // here would mean a header that ever gains a child node silently
            // loses the tags after it, and nothing would say so.
            seen_content = true;
            continue;
        };
        match t.kind() {
            crate::SyntaxKind::TAG | crate::SyntaxKind::LINK => {
                out.push(' ');
                out.push_str(t.text());
                seen_content = true;
            }
            crate::SyntaxKind::NEWLINE if seen_content => break,
            k if k.is_trivia() => {}
            _ => seen_content = true,
        }
    }
}

fn emit_document(d: &ast::DocumentDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let account = d
        .account()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    let path = d.path().map(|s| s.text().to_string()).unwrap_or_default();
    out.push_str(&date);
    out.push_str(" document ");
    out.push_str(&account);
    out.push(' ');
    out.push_str(&path);
    emit_header_tags_and_links(d.syntax(), out);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_price(d: &ast::PriceDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let base = d
        .base_currency()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    let quote = d
        .quote_currency()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    out.push_str(&date);
    out.push_str(" price ");
    out.push_str(&base);
    out.push(' ');
    emit_amount_expression(d.syntax(), group, out);
    out.push(' ');
    out.push_str(&quote);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_balance(d: &ast::BalanceDirective, group: GroupingStyle<'_>, out: &mut Out) {
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let account = d
        .account()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    let currency = d
        .currency()
        .map(|t| t.text().to_string())
        .unwrap_or_default();
    out.push_str(&date);
    out.push_str(" balance ");
    out.push_str(&account);
    out.push(' ');
    emit_amount_expression(d.syntax(), group, out);
    // `balance ACCOUNT AMOUNT [~ TOLERANCE] CURRENCY` — ONE currency, trailing,
    // covering both numbers. The tolerance's own `CURRENCY` token (if the source
    // repeated it) is deliberately dropped: emitting it as well produced
    // `0.00 USD ~ 1234.5 USD`, which is not the beancount form.
    if let Some((tolerance, _tol_currency)) = balance_tolerance(d.syntax(), group) {
        out.push_str(" ~ ");
        out.push_str(&tolerance);
    }
    out.push(' ');
    out.push_str(&currency);
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

fn emit_custom(d: &ast::CustomDirective, group: GroupingStyle<'_>, out: &mut Out) {
    // `custom` / `pushmeta` values are not denominated in anything, so
    // they take the ledger-wide default.
    let run_group = group.groups(None);
    let date = d.date().map(|t| t.text().to_string()).unwrap_or_default();
    let custom_type = d
        .custom_type()
        .map(|s| s.text().to_string())
        .unwrap_or_default();
    out.push_str(&date);
    out.push_str(" custom ");
    out.push_str(&custom_type);
    // Walk raw tokens after the type STRING and emit each value
    // with single-space separation. NUMBER + CURRENCY adjacent
    // counts as an Amount; emitted together with one space.
    let tokens: Vec<crate::SyntaxToken> = d
        .syntax()
        .children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| !is_trivia_kind(t.kind()))
        .collect();
    // `seen_type` skips the leading DATE + CUSTOM_KW + type-STRING
    // tokens (already emitted above as the directive header); once
    // it flips true, every subsequent non-trivia token is a value
    // argument and gets emitted with single-space separation. An
    // adjacent NUMBER + CURRENCY pair is glued with a single space
    // (canonical Amount shape); the CURRENCY is NOT eaten as a
    // standalone arg next iteration.
    //
    // Beancount custom directives accept any mix of value kinds
    // including DATE — a `custom "type" 2024-06-15 100.00 USD`
    // shape has a DATE in value position. The previous version
    // skipped every DATE after seen_type, silently dropping such
    // user-provided date arguments.
    //
    // Spacing inside a number expression follows
    // `write_canonical_token_sequence`: parens stay tight and a unary sign
    // binds to its operand, so a value the typed printer parenthesizes to
    // keep it apart from the number before it (`0 (-1) USD`, see
    // `rustledger_core::format`'s `push_custom_values`) reads `(-1)`, not
    // `( - 1 )`. A sign is unary unless a NUMBER or `)` precedes it; after
    // any other value (`"x" -1`, `1 USD -1`) it starts a value of its own.
    // Only blanks move, never a token, so no value can merge or split.
    let mut seen_type = false;
    let mut prev: Option<crate::SyntaxKind> = None;
    let mut prev_was_unary = false;
    let mut prev_was_lone_capital = false;
    let mut i = 0;
    while i < tokens.len() {
        use crate::SyntaxKind as K;
        let t = &tokens[i];
        if !seen_type {
            if t.kind() == K::STRING {
                seen_type = true;
            }
            i += 1;
            continue;
        }
        let kind = t.kind();
        let tight = !prev_was_lone_capital
            && (prev == Some(K::L_PAREN)
                || prev_was_unary
                || (kind == K::R_PAREN && prev.is_some()));
        if !tight {
            out.push(' ');
        }
        prev_was_unary =
            matches!(kind, K::MINUS | K::PLUS) && !matches!(prev, Some(K::NUMBER | K::R_PAREN));
        prev = Some(kind);
        prev_was_lone_capital =
            kind == K::CURRENCY && crate::logos_lexer::is_lone_capital_text(t.text());
        if t.kind() == crate::SyntaxKind::NUMBER {
            out.push_str(&canonical_number(t.text(), run_group));
            if matches!(
                tokens.get(i + 1).map(rowan::SyntaxToken::kind),
                Some(crate::SyntaxKind::CURRENCY)
            ) {
                out.push(' ');
                out.push_str(tokens[i + 1].text());
                prev = Some(K::CURRENCY);
                prev_was_lone_capital =
                    crate::logos_lexer::is_lone_capital_text(tokens[i + 1].text());
                i += 2;
                continue;
            }
        } else {
            out.push_str(t.text());
        }
        i += 1;
    }
    out.push('\n');
    emit_meta_entries_of(d.syntax(), group, out);
}

// ---- Top-level non-dated directives -----------------------------

fn emit_option(d: &ast::OptionDirective, out: &mut Out) {
    let key = d.key().map(|s| s.text().to_string()).unwrap_or_default();
    let value = d.value().map(|s| s.text().to_string()).unwrap_or_default();
    out.push_str("option ");
    out.push_str(&key);
    out.push(' ');
    out.push_str(&value);
    out.push('\n');
}

fn emit_include(d: &ast::IncludeDirective, out: &mut Out) {
    let path = d.path().map(|s| s.text().to_string()).unwrap_or_default();
    out.push_str("include ");
    out.push_str(&path);
    out.push('\n');
}

fn emit_plugin(d: &ast::PluginDirective, out: &mut Out) {
    let module = d.module().map(|s| s.text().to_string()).unwrap_or_default();
    out.push_str("plugin ");
    out.push_str(&module);
    if let Some(config) = d.config() {
        out.push(' ');
        out.push_str(config.text());
    }
    out.push('\n');
}

// ---- State directives (no metadata) -----------------------------

fn emit_pushtag(d: &ast::PushtagDirective, out: &mut Out) {
    let tag = d.tag().map(|t| t.text().to_string()).unwrap_or_default();
    out.push_str("pushtag ");
    out.push_str(&tag);
    out.push('\n');
}

fn emit_poptag(d: &ast::PoptagDirective, out: &mut Out) {
    let tag = d.tag().map(|t| t.text().to_string()).unwrap_or_default();
    out.push_str("poptag ");
    out.push_str(&tag);
    out.push('\n');
}

fn emit_pushmeta(d: &ast::PushmetaDirective, group: GroupingStyle<'_>, out: &mut Out) {
    // `custom` / `pushmeta` values are not denominated in anything, so
    // they take the ledger-wide default.
    let run_group = group.groups(None);
    let key = d.key().map(|t| t.text().to_string()).unwrap_or_default();
    out.push_str("pushmeta ");
    out.push_str(&key);
    // Walk the value tokens after META_KEY, single-space separated.
    let mut past_key = false;
    for el in d.syntax().children_with_tokens() {
        let rowan::NodeOrToken::Token(t) = el else {
            continue;
        };
        if !past_key {
            if t.kind() == crate::SyntaxKind::META_KEY {
                past_key = true;
            }
            continue;
        }
        if is_trivia_kind(t.kind()) {
            continue;
        }
        out.push(' ');
        if t.kind() == crate::SyntaxKind::NUMBER {
            out.push_str(&canonical_number(t.text(), run_group));
        } else {
            out.push_str(t.text());
        }
    }
    out.push('\n');
}

fn emit_popmeta(d: &ast::PopmetaDirective, out: &mut Out) {
    let key = d.key().map(|t| t.text().to_string()).unwrap_or_default();
    out.push_str("popmeta ");
    out.push_str(&key);
    out.push('\n');
}

// ---- Transaction + Posting --------------------------------------

fn emit_transaction(
    d: &ast::Transaction,
    align: PostingAlignment,
    group: GroupingStyle<'_>,
    out: &mut Out,
) {
    out.push_str(d.date_text().unwrap_or(""));
    out.push(' ');
    let flag = transaction_flag_string(d);
    out.push_str(flag);
    let flag_end = out.len();
    let (payee, narration) = d.payee_and_narration_text();
    if let Some(payee) = payee {
        out.push(' ');
        out.push_str(payee);
    }
    if let Some(narration) = narration {
        out.push(' ');
        out.push_str(narration);
    }
    // Header-region tags/links — emitted in source order
    // (typed `.tags()` / `.links()` accessors return each kind
    // grouped, which loses interleaving like `#a ^l #b`). Walk
    // direct-child tokens, stopping at the header-terminating
    // NEWLINE.
    //
    // `seen_content` guards against LEADING trivia: for any directive
    // after the first, the preceding blank line's NEWLINE attaches
    // inside this node before the date (the Directive-Terminator Rule).
    // The header terminator is the first NEWLINE *after* the date, not
    // a leading one — otherwise this loop would break immediately and
    // emit no header tags (#1321).
    let mut seen_content = false;
    for el in ast::children_with_green_tokens(d.syntax()) {
        let rowan::NodeOrToken::Token(t) = el else {
            break;
        };
        match t.kind() {
            crate::SyntaxKind::TAG | crate::SyntaxKind::LINK => {
                out.push(' ');
                out.push_str(t.text());
                seen_content = true;
            }
            crate::SyntaxKind::NEWLINE if seen_content => break,
            // Leading trivia before the date: whitespace, blank-line
            // NEWLINEs, AND comment lines (a comment before a non-first
            // directive attaches inside this node per the Directive-
            // Terminator Rule). Skipping only WHITESPACE/NEWLINE would
            // let a leading comment flip `seen_content`, break at the
            // comment's NEWLINE, and drop the real header tags/links.
            k if k.is_trivia() => {}
            // DATE / flag / STRING etc. — header content has begun.
            _ => seen_content = true,
        }
    }
    // A letter flag the header ends with (`2024-05-12 P`) cannot be followed
    // by a `\r`: beancount reads `P\r` as one invalid token (bean-check
    // 3.2.3: `Invalid token: 'P'`), where `P\n` and `P \r\n` are a flag.
    // So when the formatter writes CRLF, a space stands in between, as it
    // does after a lone-marker comment (`push_comment_text`). A trailing
    // comment, written at the end of the line (`Out::end_line_with`), already
    // puts one there.
    // LF output keeps no trailing blank: `P\n` reads as the flag, and
    // bean-format writes it that way.
    if out.len() == flag_end
        && out.writes_crlf()
        && flag.ends_with(|c: char| c.is_ascii_alphabetic())
        && collect_trailing_comment(d.syntax()).is_none()
    {
        out.push(' ');
    }
    out.push('\n');
    // Body: a single source-order walk over the transaction's children,
    // emitting — in the order they appear — POSTING / META_ENTRY nodes, any
    // body-internal COMMENT lines (#1332: the formatter must not delete the
    // author's comments), and trailing body-line TAG / LINK continuation
    // tokens (valid Beancount per the body-line exemption).
    //
    // `seen_content` / `past_header` skip the header region exactly as the
    // header loop above does, so the header-trailing comment (spliced onto
    // the header line by `emit_directive`) and the header tags/links (already
    // emitted inline above) are not duplicated here. A leading blank-line
    // NEWLINE for any directive past the first is trivia and must not flip
    // `past_header` early (#1321).
    let mut past_header = false;
    let mut seen_content = false;
    // A body tag/link line is written without its line ending until the
    // source line ends, so a comment after the tag on the same line
    // (`  #tag ; c`) stays on that line as a trailing comment: written on a
    // line of its own, it was a different comment (trailing in the input,
    // standalone in the output), and the certifier demoted the transaction.
    let mut tag_line_open = false;
    // Over the green children: only a posting is read through its red node
    // (`emit_posting`), so a metadata entry gets no red cursor.
    for el in ast::green_children(d.syntax()) {
        match el {
            rowan::NodeOrToken::Node(n) => {
                if tag_line_open {
                    out.push('\n');
                    tag_line_open = false;
                }
                // A POSTING / META_ENTRY node is definitively past the header.
                past_header = true;
                match n.kind() {
                    crate::SyntaxKind::POSTING => {
                        if let Some(p) = n.red().and_then(ast::Posting::cast) {
                            emit_posting(&p, align, group, out);
                        }
                    }
                    crate::SyntaxKind::META_ENTRY => {
                        emit_meta_entry(n.green(), INDENT, group, out);
                    }
                    _ => {}
                }
            }
            rowan::NodeOrToken::Token(t) => {
                if !past_header {
                    match t.kind() {
                        crate::SyntaxKind::NEWLINE if seen_content => past_header = true,
                        k if k.is_trivia() => {}
                        // DATE / flag / STRING / header TAG / LINK: still header.
                        _ => seen_content = true,
                    }
                    continue;
                }
                // Body tokens: preserve comment-only lines and emit
                // continuation tags/links, each on its own indented line.
                match t.kind() {
                    k if super::convert::is_comment_kind(k) => {
                        if tag_line_open {
                            out.push(' ');
                        } else {
                            out.push_str(INDENT);
                        }
                        push_comment_text(out, t.text());
                        out.push('\n');
                        tag_line_open = false;
                    }
                    crate::SyntaxKind::TAG | crate::SyntaxKind::LINK => {
                        if tag_line_open {
                            out.push('\n');
                        }
                        out.push_str(INDENT);
                        out.push_str(t.text());
                        tag_line_open = true;
                    }
                    crate::SyntaxKind::NEWLINE if tag_line_open => {
                        out.push('\n');
                        tag_line_open = false;
                    }
                    _ => {}
                }
            }
        }
    }
    if tag_line_open {
        out.push('\n');
    }
}

fn transaction_flag_string(d: &ast::Transaction) -> &str {
    use crate::cst::ast::TransactionFlagKind;
    match d.flag_text() {
        None => "*",
        Some((kind, text)) => match kind {
            TransactionFlagKind::Star | TransactionFlagKind::Txn => "*",
            TransactionFlagKind::Pending => "!",
            TransactionFlagKind::Hash => "#",
            TransactionFlagKind::Letter | TransactionFlagKind::CurrencyLetter => text,
        },
    }
}

fn emit_posting(
    p: &ast::Posting,
    align: PostingAlignment,
    group: GroupingStyle<'_>,
    out: &mut Out,
) {
    // Posting-trailing comment (same-line, before the posting-line
    // NEWLINE): written before the first line ending the emitter writes for
    // the posting, not before a `\n` inside a string literal. A cost-spec
    // label can be a multi-line string (`{"lab\nel"}`), and its `\n` is part
    // of the value (#3046).
    if let Some(c) = collect_trailing_comment(p.syntax()) {
        out.end_line_with(format!(" {c}"));
    }

    out.push_str(INDENT);
    let mut col = INDENT.len();
    if let Some((_, flag)) = p.flag_text() {
        out.push_str(flag);
        out.push(' ');
        col += display_width(flag) + 1;
    }
    let account_text = p.account_text().unwrap_or("");
    out.push_str(account_text);
    col += display_width(account_text);

    if let Some(amt) = p.amount_green() {
        // `amount_number_text` is the shared "does this render a number?"
        // predicate (see `compute_alignment`); a currency-only amount
        // returns `None` and prints no number.
        if let Some(value) = amount_number_text(amt, group) {
            // Two stages of padding:
            //   1) Account end → start of number field (`number_col`).
            //      Fall back to 2 spaces when the LHS already exceeds
            //      the file-wide max (over-long account name).
            //   2) Inside the number field, left-pad to right-justify
            //      to `number_width`. Effect: the currency column
            //      lands at a single uniform position file-wide even
            //      when numbers have different widths or signs.
            let field_pad = align.number_col.saturating_sub(col).max(2);
            let justify_pad = align.number_width.saturating_sub(display_width(&value));
            out.push_spaces(field_pad + justify_pad);
            out.push_str(&value);
            if let Some(c) = amt.currency_text() {
                out.push(' ');
                out.push_str(c);
            }
            if let Some(cs) = p.cost_spec() {
                out.push(' ');
                out.push_str(&format_cost_spec(&cs, group));
            }
            if let Some(pa) = p.price_annotation() {
                out.push(' ');
                out.push_str(&format_price_annotation(&pa, group));
            }
        } else {
            // No NUMBER, but the posting may still carry a currency, a cost
            // spec or a price. `Assets:Other USD` is valid beancount that
            // constrains interpolation to USD, and a units-less posting with
            // a cost or price is malformed but is still what the author
            // wrote. Emitting nothing here deleted all of it (#2142).
            //
            // Two spaces rather than the aligned number column: there is no
            // number to align, and `compute_alignment` deliberately excludes
            // these postings from the column width so a long currency-only
            // account cannot widen the file.
            for part in [
                amt.currency_text().map(str::to_string),
                p.cost_spec().map(|cs| format_cost_spec(&cs, group)),
                p.price_annotation()
                    .map(|pa| format_price_annotation(&pa, group)),
            ]
            .into_iter()
            .flatten()
            {
                out.push_str("  ");
                out.push_str(&part);
            }
        }
    } else {
        // No amount node at all, yet a cost spec or price annotation parsed:
        // the CST attaches them after the account whether or not an AMOUNT
        // was recognized. Same rule as above, keep whatever is there.
        //
        // An earlier version of this fix handled only the cost spec, so
        // `Assets:MSFT @@ 2000.00 USD` still lost its price. Both are listed
        // here so neither can be forgotten again.
        for part in [
            p.cost_spec().map(|cs| format_cost_spec(&cs, group)),
            p.price_annotation()
                .map(|pa| format_price_annotation(&pa, group)),
        ]
        .into_iter()
        .flatten()
        {
            out.push_str("  ");
            out.push_str(&part);
        }
    }
    out.push('\n');
    // Posting body: emit attached metadata AND posting-internal comment
    // lines in source order, indented 4 (deeper than the posting's 2).
    // Comment-only lines inside a posting attach as COMMENT tokens of the
    // POSTING node; walking children-with-tokens preserves them (#1337)
    // instead of dropping them. The posting's own header line is skipped via
    // the seen_content/past_header guard, so the same-line trailing comment
    // (spliced above) is not duplicated here.
    let mut past_header = false;
    let mut seen_content = false;
    for el in ast::green_children(p.syntax()) {
        match el {
            rowan::NodeOrToken::Node(n) => {
                // Header child nodes (AMOUNT / COST_SPEC / PRICE_ANNOTATION)
                // are emitted inline above and must NOT flip `past_header` —
                // only the posting-line NEWLINE does. Otherwise the same-line
                // trailing comment, which follows the AMOUNT node, would be
                // re-emitted here as a body comment. META_ENTRY nodes only
                // appear in the body, after `past_header` is already set.
                if n.kind() == crate::SyntaxKind::META_ENTRY {
                    emit_meta_entry(n.green(), "    ", group, out);
                }
            }
            rowan::NodeOrToken::Token(t) => {
                if !past_header {
                    match t.kind() {
                        crate::SyntaxKind::NEWLINE if seen_content => past_header = true,
                        k if k.is_trivia() => {}
                        _ => seen_content = true,
                    }
                    continue;
                }
                if super::convert::is_comment_kind(t.kind()) {
                    out.push_str("    ");
                    push_comment_text(out, t.text());
                    out.push('\n');
                }
            }
        }
    }
}

/// Format an `AMOUNT` (units + currency) in canonical form. For
/// arithmetic shapes, emits the expression with single-space
/// separators (parens tight); for plain shapes, emits
/// `NUMBER CURRENCY` with thousands separators stripped.
fn format_amount(amt: &ast::Amount, group: GroupingStyle<'_>) -> String {
    let mut out = String::new();
    if amt.is_arithmetic() {
        emit_amount_subnode_expression(ast::green_child_tokens(amt.syntax()), group, &mut out);
        if let Some(c) = amt.currency() {
            if !out.is_empty() {
                out.push(' ');
            }
            out.push_str(c.text());
        }
        return out;
    }
    if let Some(sign) = amt.sign()
        && sign.is_minus()
    {
        out.push('-');
    }
    if let Some(n) = amt.number() {
        // `amt.currency()` is a CST child lookup, and `groups()` ignores the
        // currency entirely under the default style — so resolving it first
        // costs a tree walk to answer a question already settled. That is per
        // posting, per PARSE, because `compute_alignment` runs on every parse
        // (see `convert.rs`), long before anything asks to be formatted. It
        // measured 1.35% of the load pipeline's instructions.
        //
        // Same short-circuit `emit_amount_expression` already applies to
        // `run_currency`; these two sites were missed when that was added.
        let grouped = group.groups_anything()
            && group.groups(amt.currency().as_ref().map(ast::CurrencyName::text));
        out.push_str(&canonical_number(n.text(), grouped));
    }
    if let Some(c) = amt.currency() {
        if !out.is_empty() && !out.ends_with('-') {
            out.push(' ');
        }
        out.push_str(c.text());
    }
    out
}

/// Canonical form for cost specs: `{cost CCY}` (single-brace
/// per-unit), `{{cost CCY}}` (double-brace total), `{# cost CCY}`
/// (per-unit + total via opener), or the in-brace `{N # T CCY}`
/// shape preserved as-is with single-space normalization.
///
/// Commas separating cost components (`{N CCY, DATE, "label"}`)
/// stay tight against the preceding token; every other adjacent
/// token pair is joined with a single space.
fn format_cost_spec(cs: &ast::CostSpec, group: GroupingStyle<'_>) -> String {
    let (open, close) = if cs.is_total() {
        ("{{", "}}")
    } else if cs.is_per_unit_plus_total() {
        ("{#", "}")
    } else {
        ("{", "}")
    };
    // Collect inner content tokens (skip opener/closer/whitespace),
    // then route through write_canonical_token_sequence so the spacing rule
    // is identical to balance/price/AMOUNT-subnode arithmetic — most
    // importantly, unary `+`/`-` stays tight (`{-500 USD}`, not
    // `{- 500 USD}`) and COMMA stays tight.
    let inner_tokens: Vec<ast::GreenToken<'_>> = ast::green_child_tokens(cs.syntax())
        .filter(|t| {
            !matches!(
                t.kind(),
                crate::SyntaxKind::L_BRACE
                    | crate::SyntaxKind::R_BRACE
                    | crate::SyntaxKind::L_DOUBLE_BRACE
                    | crate::SyntaxKind::R_DOUBLE_BRACE
                    | crate::SyntaxKind::L_BRACE_HASH
                    | crate::SyntaxKind::WHITESPACE
                    | crate::SyntaxKind::NEWLINE
            )
        })
        .collect();
    let mut inner = String::new();
    write_canonical_token_sequence(&inner_tokens, group, &mut inner);
    // A one-letter currency glued to the closer is an invalid token
    // (`{1 G}` holds `G}`), so it keeps a blank before it.
    if inner_tokens.last().is_some_and(lone_capital_currency) {
        inner.push(' ');
    }
    // The `{#` opener is a two-character marker; canonical form
    // separates it from the first inner token with a single space
    // (matching the rendering in this function's rustdoc). `{` and
    // `{{` don't get inner padding per the canonical-form spec.
    if cs.is_per_unit_plus_total() && !inner.is_empty() {
        format!("{open} {inner}{close}")
    } else {
        format!("{open}{inner}{close}")
    }
}

/// Canonical price annotation: `@ amount` (per-unit) or
/// `@@ amount` (total).
fn format_price_annotation(pa: &ast::PriceAnnotation, group: GroupingStyle<'_>) -> String {
    let op = if pa.is_total() { "@@" } else { "@" };
    match pa.amount() {
        Some(a) => format!("{op} {}", format_amount(&a, group)),
        None => op.to_string(),
    }
}

// ---- Helpers ---------------------------------------------------

/// True for tokens that don't contribute content to the canonical
/// form: whitespace, newlines, every comment kind, and the
/// leading-file `BOM` token.
const fn is_trivia_kind(kind: crate::SyntaxKind) -> bool {
    matches!(
        kind,
        crate::SyntaxKind::WHITESPACE
            | crate::SyntaxKind::CR_BLANK
            | crate::SyntaxKind::NEWLINE
            | crate::SyntaxKind::COMMENT
            | crate::SyntaxKind::PERCENT_COMMENT
            | crate::SyntaxKind::SHEBANG
            | crate::SyntaxKind::EMACS_DIRECTIVE
            | crate::SyntaxKind::BOM
    )
}

/// Render a `NUMBER` token in canonical form: the user's decimal-place count
/// is preserved, and digit grouping is imposed by `group` rather than by what
/// the source happened to contain.
///
/// `group == false` → `1,000.00` becomes `1000.00`. `group == true` → the
/// reverse: `1000.00` becomes `1,000.00`. Either way this is a TOTAL rewrite of
/// the grouping, so the formatter still yields one form per value — the rule
/// changes, not the guarantee.
///
/// Groups are always three digits, because that is the only shape the lexer
/// accepts (`(\d{1,3}(,\d{3})*|\d+)(\.\d*)?`). Anything else — Indian lakh
/// grouping, say — would emit text this parser then REJECTS, so widening this
/// needs a lexer change first, not just a formatter one.
fn canonical_number(text: &str, group: bool) -> std::borrow::Cow<'_, str> {
    // The overwhelmingly common numeral is already canonical: no separators to
    // strip and no grouping requested. Borrow it rather than allocating a copy
    // per numeral on the default formatter path.
    if !group && !text.contains(',') {
        return std::borrow::Cow::Borrowed(text);
    }
    let bare = text.replace(',', "");
    if !group {
        return std::borrow::Cow::Owned(bare);
    }
    let (int_part, frac) = match bare.split_once('.') {
        Some((i, f)) => (i, Some(f)),
        None => (bare.as_str(), None),
    };
    // Defensive: a non-digit integer part is not ours to regroup. Unreachable
    // for a lexed NUMBER, whose sign is a separate token.
    if int_part.is_empty() || !int_part.bytes().all(|b| b.is_ascii_digit()) {
        return std::borrow::Cow::Owned(bare);
    }
    let n = int_part.len();
    let mut out = String::with_capacity(bare.len() + n / 3);
    for (i, c) in int_part.chars().enumerate() {
        if i > 0 && (n - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    if let Some(f) = frac {
        out.push('.');
        out.push_str(f);
    }
    std::borrow::Cow::Owned(out)
}

/// Emit the arithmetic expression of a `PRICE` / `BALANCE`
/// directive: tokens from the first expression-starting token
/// (`NUMBER`, unary `+`/`-`, or `(`) up to (but not including) the
/// first `CURRENCY` at paren-depth 0. Spacing rules per
/// [`write_canonical_token_sequence`].
///
/// **Why the predicate must allow `PLUS` / `MINUS` / `L_PAREN`,
/// not just `NUMBER`.** A previous version skipped tokens until
/// it hit a `NUMBER`, which silently dropped leading unary signs
/// and opening parens — flipping the sign on inputs like
/// `2024-01-15 price USD -1.00 EUR` (formatted to `1.00 EUR`) and
/// corrupting parenthesized expressions like
/// `2024-01-15 balance Assets:A (1 + 2) USD` (formatted to
/// `1 + 2) USD USD`). Sign drift in BALANCE / PRICE is silent data
/// corruption — a balance assertion that previously asserted a
/// debit would assert a credit after a round-trip.
fn emit_amount_expression(node: &crate::SyntaxNode, group: GroupingStyle<'_>, out: &mut Out) {
    let raw: Vec<ast::GreenToken<'_>> = ast::green_child_tokens(node)
        .filter(|t| !is_trivia_kind(t.kind()))
        .skip_while(|t| {
            !matches!(
                t.kind(),
                crate::SyntaxKind::NUMBER
                    | crate::SyntaxKind::PLUS
                    | crate::SyntaxKind::MINUS
                    | crate::SyntaxKind::L_PAREN
            )
        })
        .collect();
    let mut depth: i32 = 0;
    let mut first_currency_idx: Option<usize> = None;
    for (i, t) in raw.iter().enumerate() {
        match t.kind() {
            crate::SyntaxKind::L_PAREN => depth += 1,
            crate::SyntaxKind::R_PAREN => depth -= 1,
            // A `~ tolerance` clause ENDS the asserted amount. `emit_balance`
            // emits it separately via `balance_tolerance`, so running past the
            // tilde here emitted it twice: `0.00 ~ 1234.5 USD` came out as
            // `0.00 ~ 1234.5 USD ~ 1234.5 USD`. Stable but wrong, and very
            // likely not valid beancount — its balance grammar takes at most
            // one tolerance.
            crate::SyntaxKind::TILDE if depth == 0 && first_currency_idx.is_none() => {
                first_currency_idx = Some(i);
            }
            crate::SyntaxKind::CURRENCY if depth == 0 && first_currency_idx.is_none() => {
                first_currency_idx = Some(i);
            }
            _ => {}
        }
    }
    let end = first_currency_idx.unwrap_or(raw.len());
    write_canonical_token_sequence(&raw[..end], group, out.copied_text());
}

/// Emit an `AMOUNT` subnode's expression region: every non-trivia
/// token minus the trailing `CURRENCY` (caller re-emits the
/// currency itself). Used by [`format_amount`] for arithmetic
/// posting amounts like `-(1.00 + 2.00) USD`.
fn emit_amount_subnode_expression<'a>(
    tokens: impl Iterator<Item = ast::GreenToken<'a>>,
    group: GroupingStyle<'_>,
    out: &mut String,
) {
    let mut tokens: Vec<ast::GreenToken<'a>> =
        tokens.filter(|t| !is_trivia_kind(t.kind())).collect();
    if let Some(last) = tokens.last()
        && last.kind() == crate::SyntaxKind::CURRENCY
    {
        tokens.pop();
    }
    write_canonical_token_sequence(&tokens, group, out);
}

/// Single dispatcher for the canonical spacing rules used by EVERY
/// token-sequence emit path: balance / price arithmetic, AMOUNT
/// subnodes, cost-spec interiors, and metadata values. There is no
/// separate path; each call site collects the relevant non-trivia
/// tokens and routes them through here so the rules cannot drift
/// between contexts.
///
/// Rules:
///
/// - single space between adjacent operands / binary operators
/// - no space after `(` or before `)` (parens stay tight)
/// - no space after a unary `+` / `-` (one that opens the run
///   or follows `(` or another operator)
/// - no space before `,` (commas in cost-spec component lists
///   stay tight against the preceding token)
/// - except after a one-letter currency, which is always followed by a
///   space: beancount lexes a lone capital only before a blank, and
///   `{1 G}` or `{1 G, 2024-01-01}` hold the invalid tokens `G}` and
///   `G,` (`lone_capital_currency`)
///
/// **Adding a new `SyntaxKind` to the formatter implies thinking
/// about its effect on every call site of this function.** A new
/// operator-like kind added to `is_op` will silently change cost-
/// spec and metadata spacing too; a new bracket-like kind needs
/// its own rule. The corpus-level idempotence test
/// (`idempotence_corpus_sweep`) is the safety net that catches
/// drifts.
/// The currency a token run is denominated in: the LAST `CURRENCY` token in it.
///
/// A cost spec (`{1234.56 USD}`) and a balance tolerance carry their own
/// currency, and it is the one whose declaration governs their numerals. Taking
/// the ledger default instead is how `{1,234,567.89 USD}` came out grouped
/// while a plain `1234567.89 USD` posting in the same file stayed bare — USD
/// had declared `render_commas: FALSE` and only one of the two honored it.
fn run_currency<'a>(tokens: &[ast::GreenToken<'a>]) -> Option<&'a str> {
    tokens
        .iter()
        .rev()
        .find(|t| t.kind() == crate::SyntaxKind::CURRENCY)
        .map(|t| t.text())
}

fn write_canonical_token_sequence(
    tokens: &[ast::GreenToken<'_>],
    group: GroupingStyle<'_>,
    out: &mut String,
) {
    // `&&` short-circuits, so a ledger that declares no grouping never pays
    // for the currency scan. `format` walks whole ledgers; see the
    // `profile_format` example.
    let run_group = group.groups_anything() && group.groups(run_currency(tokens));
    let is_op = |k: crate::SyntaxKind| {
        matches!(
            k,
            crate::SyntaxKind::PLUS
                | crate::SyntaxKind::MINUS
                | crate::SyntaxKind::STAR
                | crate::SyntaxKind::SLASH
        )
    };
    let mut prev_kind: Option<crate::SyntaxKind> = None;
    let mut prev_was_unary = false;
    let mut prev_was_lone_capital = false;
    for t in tokens {
        let kind = t.kind();
        let is_unary = is_op(kind)
            && match prev_kind {
                None => true,
                Some(p) => p == crate::SyntaxKind::L_PAREN || is_op(p),
            };
        let need_space = match prev_kind {
            None => false,
            Some(prev) => {
                prev_was_lone_capital
                    || (prev != crate::SyntaxKind::L_PAREN
                        && kind != crate::SyntaxKind::R_PAREN
                        && kind != crate::SyntaxKind::COMMA
                        && !prev_was_unary)
            }
        };
        if need_space {
            out.push(' ');
        }
        if kind == crate::SyntaxKind::NUMBER {
            out.push_str(&canonical_number(t.text(), run_group));
        } else {
            out.push_str(t.text());
        }
        prev_kind = Some(kind);
        prev_was_unary = is_unary;
        prev_was_lone_capital = lone_capital_currency(t);
    }
}

/// Whether `token` is a one-letter currency, which must be followed by a
/// blank or a line end: glued to anything else it is beancount's invalid
/// token (`crate::logos_lexer::is_lone_capital_text`). `{1 G}` reads as
/// `{1` and the invalid token `G}`, so the formatter writes `{1 G }`.
fn lone_capital_currency(token: &ast::GreenToken<'_>) -> bool {
    token.kind() == crate::SyntaxKind::CURRENCY
        && crate::logos_lexer::is_lone_capital_text(token.text())
}

/// Extract a balance directive's optional tolerance — the
/// `NUMBER` after the first `TILDE`, plus an optional trailing
/// `CURRENCY` at paren-depth 0.
fn balance_tolerance(
    node: &crate::SyntaxNode,
    group: GroupingStyle<'_>,
) -> Option<(String, Option<String>)> {
    // `balance Assets:A 100.00 ~ 0.05 USD` — one currency covers the asserted
    // amount and the tolerance, and it trails both, so resolve it up front
    // rather than mid-walk.
    let run_group = group.groups_anything() && {
        // Only materialized when something groups — see above.
        let toks: Vec<ast::GreenToken<'_>> = ast::green_child_tokens(node).collect();
        group.groups(run_currency(&toks))
    };
    // The tolerance is an EXPRESSION, not a number: `~ 0.005 + 0.005 USD` and
    // `~ 0.005 * 2 USD` are both legal and both mean 0.010. Keeping only the
    // first NUMBER -- which this did -- rewrote them as `~ 0.005 USD`, halving
    // the tolerance. That reparsed cleanly and asserted something else, so
    // `rledger format` could turn a passing ledger into a failing one with no
    // diagnostic on either side. Same bug as #1944 in the parser's
    // `extract_balance_tolerance`, which was fixed there and left here.
    let mut past_tilde = false;
    let mut expr: Vec<String> = Vec::new();
    let mut currency: Option<String> = None;
    for el in node.children_with_tokens() {
        let rowan::NodeOrToken::Token(t) = el else {
            continue;
        };
        if !past_tilde {
            if t.kind() == crate::SyntaxKind::TILDE {
                past_tilde = true;
            }
            continue;
        }
        match t.kind() {
            crate::SyntaxKind::NUMBER => {
                expr.push(canonical_number(t.text(), run_group).into_owned());
            }
            crate::SyntaxKind::PLUS
            | crate::SyntaxKind::MINUS
            | crate::SyntaxKind::STAR
            | crate::SyntaxKind::SLASH => expr.push(t.text().to_string()),
            // Parens bind to their neighbors rather than taking spaces, so
            // they are joined below rather than pushed as operands.
            crate::SyntaxKind::L_PAREN => expr.push("(".to_string()),
            crate::SyntaxKind::R_PAREN => expr.push(")".to_string()),
            crate::SyntaxKind::CURRENCY if !expr.is_empty() && currency.is_none() => {
                currency = Some(t.text().to_string());
            }
            _ => {}
        }
    }
    if expr.is_empty() {
        return None;
    }
    // A `+`/`-` is UNARY when nothing that can end an operand precedes it, and
    // a unary sign binds to its number: `~ -0.01`, not `~ - 0.01`. The amount
    // on the same line already renders `-1.00` tight, so spacing it here made
    // one directive disagree with itself (`-1.00 ~ - 0.01 USD`).
    let ends_operand = |t: &str| t == ")" || t.starts_with(|c: char| c.is_ascii_digit());
    let mut rendered = String::new();
    let mut tight_next = false;
    for (i, tok) in expr.iter().enumerate() {
        let prev = i.checked_sub(1).and_then(|j| expr.get(j));
        let unary = matches!(tok.as_str(), "+" | "-") && prev.is_none_or(|p| !ends_operand(p));
        let needs_space = i > 0 && tok != ")" && !tight_next && prev.is_none_or(|p| p != "(");
        if needs_space {
            rendered.push(' ');
        }
        rendered.push_str(tok);
        tight_next = unary;
    }
    Some((rendered, currency))
}

// ---- Metadata --------------------------------------------------

/// Walk a directive's direct-child `META_ENTRY` nodes and emit
/// each on its own indented line in canonical form (`indent + KEY:
/// value\n`). Most directive types don't have a `.meta_entries()`
/// accessor on their typed wrapper; we walk the syntax node
/// directly to stay uniform.
fn emit_meta_entries_of(node: &crate::SyntaxNode, group: GroupingStyle<'_>, out: &mut Out) {
    // Source-order walk so body-internal COMMENT lines are preserved
    // alongside the metadata entries (#1332). The header region (up to and
    // including the header-terminating NEWLINE) is skipped so the
    // header-trailing comment — spliced onto the header line by
    // `emit_directive` — is not duplicated here.
    let mut past_header = false;
    let mut seen_content = false;
    for el in ast::green_children(node) {
        match el {
            rowan::NodeOrToken::Node(n) => {
                past_header = true;
                if n.kind() == crate::SyntaxKind::META_ENTRY {
                    emit_meta_entry(n.green(), INDENT, group, out);
                }
            }
            rowan::NodeOrToken::Token(t) => {
                if !past_header {
                    match t.kind() {
                        crate::SyntaxKind::NEWLINE if seen_content => past_header = true,
                        k if k.is_trivia() => {}
                        _ => seen_content = true,
                    }
                    continue;
                }
                if super::convert::is_comment_kind(t.kind()) {
                    out.push_str(INDENT);
                    push_comment_text(out, t.text());
                    out.push('\n');
                }
            }
        }
    }
}

/// Canonical emit for a single `META_ENTRY`. Walks non-trivia
/// tokens, prints them with single-space separation, and
/// normalizes numbers via [`canonical_number`]. The `META_KEY`
/// token already includes the trailing colon (e.g. `note:`); the
/// value side gets the same NUMBER + CURRENCY gluing rule the
/// rest of the formatter uses elsewhere.
///
/// Two semantically-equivalent inputs (e.g. `foo: "bar"` and
/// `foo:    "bar"`) produce byte-identical output — the
/// gofmt-style invariant the file rustdoc promises.
fn emit_meta_entry(
    m: &rowan::GreenNodeData,
    indent: &str,
    group: GroupingStyle<'_>,
    out: &mut Out,
) {
    out.push_str(indent);
    // Split the META_ENTRY's non-trivia tokens into [META_KEY,
    // value*]. The META_KEY token already includes the trailing
    // colon (e.g. `note:`); the value tokens go through
    // write_canonical_token_sequence so the spacing rules — unary +/-
    // tight, COMMA tight, paren-tight, NUMBER canonicalized — are
    // shared with the balance/price/cost-spec/posting-amount paths.
    let mut content = ast::green_node_tokens(m).filter(|t| {
        !matches!(
            t.kind(),
            crate::SyntaxKind::WHITESPACE | crate::SyntaxKind::NEWLINE
        )
    });
    if let Some(key) = content.next() {
        out.push_str(key.text());
    }
    // On the stack for the usual value of a few tokens: this runs for every
    // metadata entry, twice per certified format.
    let value_tokens: smallvec::SmallVec<[ast::GreenToken<'_>; 8]> = content.collect();
    if !value_tokens.is_empty() {
        out.push(' ');
        // Written as copied text: the sequence holds no line ending of the
        // formatter's own (a `\n` inside a string token is the string's).
        write_canonical_token_sequence(&value_tokens, group, out.copied_text());
    }
    out.push('\n');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_input_yields_empty_output() {
        // bean-format leaves an empty file empty (#2506); this used to be
        // a single newline.
        assert_eq!(format_source(""), "");
    }

    #[test]
    fn open_directive_canonical() {
        let src = "2024-01-15   open    Assets:Cash\n";
        assert_eq!(format_source(src), "2024-01-15 open Assets:Cash\n");
    }

    #[test]
    fn open_with_currencies_and_booking_canonical() {
        // The currency constraint list is comma-separated; emitting spaces
        // produced invalid beancount (#1405).
        let src = "2024-01-15 open Assets:Brokerage USD,EUR \"STRICT\"\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 open Assets:Brokerage USD,EUR \"STRICT\"\n"
        );
    }

    /// Regression for #1405: `format` must keep the open currency list
    /// comma-separated, not rewrite it space-separated (invalid syntax), and
    /// the result must be idempotent.
    #[test]
    fn open_currency_list_stays_comma_separated() {
        let src = "2026-01-01 open Assets:Wallet USD,EUR\n";
        let once = format_source(src);
        assert_eq!(once, "2026-01-01 open Assets:Wallet USD,EUR\n");
        assert_eq!(format_source(&once), once, "format must be idempotent");
    }

    #[test]
    fn close_directive_canonical() {
        let src = "2024-12-31 close Assets:Cash\n";
        assert_eq!(format_source(src), "2024-12-31 close Assets:Cash\n");
    }

    #[test]
    fn commodity_directive_canonical() {
        let src = "2024-01-01 commodity HOOL\n";
        assert_eq!(format_source(src), "2024-01-01 commodity HOOL\n");
    }

    #[test]
    fn blank_lines_between_directives_preserved() {
        // #1325: the formatter preserves the author's inter-directive
        // blank lines rather than normalizing to exactly one (matching
        // Python bean-format and the rest of the beancount lineage).

        // Grouped (no blank in source) stays grouped — not double-spaced.
        let grouped = "2024-01-01 open Assets:A\n2024-01-02 open Assets:B\n";
        assert_eq!(format_source(grouped), grouped);

        // One blank is preserved as one.
        let one = "2024-01-01 open Assets:A\n\n2024-01-02 open Assets:B\n";
        assert_eq!(format_source(one), one);

        // Two blanks are preserved as two (not collapsed).
        let two = "2024-01-01 open Assets:A\n\n\n2024-01-02 open Assets:B\n";
        assert_eq!(format_source(two), two);

        // A whitespace-only "blank" line still counts as one blank line
        // (its trailing whitespace is stripped, leaving an empty line).
        let ws_blank = "2024-01-01 open Assets:A\n   \n2024-01-02 open Assets:B\n";
        assert_eq!(
            format_source(ws_blank),
            "2024-01-01 open Assets:A\n\n2024-01-02 open Assets:B\n"
        );
    }

    #[test]
    fn trailing_newline_always_present() {
        let src = "2024-01-01 open Assets:A";
        let formatted = format_source(src);
        assert!(formatted.ends_with('\n'));
        assert!(!formatted.ends_with("\n\n"));
    }

    #[test]
    fn idempotent_on_canonical_input() {
        let src = "2024-01-01 open Assets:A\n\n2024-01-02 close Assets:A\n";
        let once = format_source(src);
        let twice = format_source(&once);
        assert_eq!(once, twice);
    }

    #[test]
    fn note_canonical() {
        let src = "2024-01-15   note   Assets:Cash   \"a note\"\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 note Assets:Cash \"a note\"\n"
        );
    }

    #[test]
    fn event_canonical() {
        let src = "2024-01-15  event  \"location\"   \"NYC\"\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 event \"location\" \"NYC\"\n"
        );
    }

    #[test]
    fn query_canonical() {
        let src = "2024-01-15 query \"q1\" \"SELECT account\"\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 query \"q1\" \"SELECT account\"\n"
        );
    }

    #[test]
    fn pad_canonical() {
        let src = "2024-01-15  pad   Assets:A   Equity:Opening\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 pad Assets:A Equity:Opening\n"
        );
    }

    #[test]
    fn document_with_tags_and_links_canonical() {
        let src = "2024-06-01 document Assets:Bank \"stmt.pdf\" #q1 ^scan42 #urgent\n";
        assert_eq!(
            format_source(src),
            "2024-06-01 document Assets:Bank \"stmt.pdf\" #q1 ^scan42 #urgent\n"
        );
    }

    #[test]
    fn issue_1321_document_tags_links_idempotent_across_directives() {
        // Same class as the transaction case, in `document` directives:
        // the 2nd+ document's trailing tags/links were dropped on a
        // reformat (found by the #1323 corpus idempotence check). Assert
        // the fixed-point property: re-formatting must not change (and
        // must not drop the tags/links of the second document).
        let src = "\
2013-05-18 document Assets:Bank \"/a.pdf\" #tag1 ^link1
2013-05-19 document Assets:Bank \"/b.pdf\" #tag2 ^link2
";
        let once = format_source(src);
        assert_eq!(format_source(&once), once, "format must be idempotent");
        assert!(
            once.contains("#tag2") && once.contains("^link2"),
            "the second document's tags/links must survive formatting; got:\n{once}"
        );
    }

    #[test]
    fn issue_1321_header_tags_links_idempotent_across_transactions() {
        // Header tags/links must stay on the header line for EVERY
        // transaction, not just the first. Regression for #1321 where
        // the 2nd+ transaction's header tags/links got migrated to
        // continuation lines.
        let src = "\
2024-01-15 * \"x\" #tag1 ^link1 #tag2 ^link2
  Assets:Cash    -1.00 USD
  Expenses:Misc   1.00 USD

2024-01-16 * \"x\" #tag1 ^link1 #tag2 ^link2
  Assets:Cash    -1.00 USD
  Expenses:Misc   1.00 USD
";
        assert_eq!(
            format_source(src),
            src,
            "format must be a no-op (idempotent)"
        );
    }

    #[test]
    fn issue_1321_comment_before_transaction_keeps_header_tags() {
        // A comment line before a transaction is leading trivia attached
        // inside the transaction node (Directive-Terminator Rule), exactly
        // like a blank line. Skipping only WHITESPACE/NEWLINE let the
        // comment flip `seen_content`, break at the comment's NEWLINE, and
        // migrate the real header tags/links to continuation lines. The
        // header tags/links must stay on the header line. (Found by the
        // Copilot review of the #1321 fix.)
        let src = "\
2024-01-15 * \"first\" #h1 ^l1
  Assets:Cash    -1.00 USD
  Expenses:Misc   1.00 USD

; a comment before the second transaction
2024-01-16 * \"second\" #tag1 ^link1
  Assets:Cash    -2.00 USD
  Expenses:Misc   2.00 USD
";
        assert_eq!(
            format_source(src),
            src,
            "a leading comment must not migrate header tags/links to continuation lines"
        );
    }

    #[test]
    fn issue_1321_comment_before_document_keeps_tags() {
        // Document-directive variant of the comment-trivia case above.
        let src = "\
2013-05-18 document Assets:Bank \"/a.pdf\" #tag1 ^link1
; a comment before the second document
2013-05-19 document Assets:Bank \"/b.pdf\" #tag2 ^link2
";
        let once = format_source(src);
        assert_eq!(format_source(&once), once, "format must be idempotent");
        assert!(
            once.contains("\"/b.pdf\" #tag2 ^link2"),
            "the second document's tags/links must stay on its header line; got:\n{once}"
        );
    }

    #[test]
    fn issue_1332_body_comments_in_metadata_preserved() {
        // The formatter must NOT delete comment-only lines inside a
        // directive body (#1332). Here two commented-out `; price:` lines
        // sit between metadata entries in a `commodity` body; they must
        // survive, interleaved in source order, and the result is idempotent.
        let src = "\
2023-06-04 commodity EAM-VEUR ; cSpell: word VEUR
  name: \"Vanguard FTSE Developed Europe UCITS ETF EUR Dist\"
  ; price: \"EUR:alphavantage/price:VEUR.AS:EUR\"
  ; price: \"EUR:yahoo/VEUR.AS\"
  price: \"EUR:pricehist.beanprice.yahoo/VEUR.AS\"
";
        assert_eq!(
            format_source(src),
            src,
            "body comments must be preserved verbatim"
        );
        assert_eq!(format_source(&format_source(src)), format_source(src));
    }

    #[test]
    fn issue_1332_body_comments_between_postings_preserved() {
        // Same class, inside a transaction body: a comment-only line between
        // postings must survive (in source order, 2-space indent). Asserted
        // via preservation + idempotence rather than an exact match, since
        // amount alignment is also canonicalized.
        let src = "\
2024-01-15 * \"Cafe\" \"Latte\"
  Expenses:Coffee   4.50 USD
  ; was 5.00 before the discount
  Assets:Checking
";
        let out = format_source(src);
        assert!(
            out.contains("\n  ; was 5.00 before the discount\n"),
            "the body comment must be preserved on its own indented line; got:\n{out}"
        );
        // Order: the comment stays between the two postings.
        let coffee = out.find("Expenses:Coffee").unwrap();
        let comment = out.find("; was 5.00").unwrap();
        let checking = out.find("Assets:Checking").unwrap();
        assert!(
            coffee < comment && comment < checking,
            "comment must stay between postings:\n{out}"
        );
        assert_eq!(format_source(&out), out, "format must be idempotent");
    }

    #[test]
    fn issue_1335_org_headers_and_grouped_comments_preserved() {
        // The formatter must not delete unparsable content (#1335).
        // Org-mode `*` section headers parse into ERROR_NODEs, and comments
        // grouped with them get swallowed into the same node — previously all
        // dropped. They must survive, and the result must be idempotent.
        let src = "\
* Section A
;; comment between headers
;; second line
* Section B
2013-01-01 open Assets:X
";
        let out = format_source(src);
        // Use the exact `;;` needles: a single-`;` substring would still match
        // `;; ...` even if one `;` were dropped, weakening the regression.
        for needle in [
            "* Section A",
            ";; comment between headers",
            ";; second line",
            "* Section B",
            "2013-01-01 open Assets:X",
        ] {
            assert!(
                out.contains(needle),
                "lost {needle:?} on format; got:\n{out}"
            );
        }
        assert_eq!(format_source(&out), out, "format must be idempotent");
    }

    #[test]
    fn issue_1335_org_header_then_directive_keeps_header() {
        // A lone org header before a directive: the header is an ERROR_NODE
        // and must be kept (the comment here attaches to the directive and
        // was already preserved).
        let src = "* Accounts\n2013-01-01 open Assets:X\n";
        let out = format_source(src);
        assert!(
            out.contains("* Accounts"),
            "org header dropped; got:\n{out}"
        );
        assert_eq!(format_source(&out), out);
    }

    #[test]
    fn issue_1335_blank_lines_around_org_header_preserved() {
        // An ERROR_NODE is a top-level content block: the author's blank line
        // between an org header and the following directive is preserved (it
        // is not flushed), and the result is idempotent.
        let src = "* Accounts\n\n2013-01-01 open Assets:X\n";
        assert_eq!(
            format_source(src),
            src,
            "blank around org header must be kept"
        );
        assert_eq!(format_source(&format_source(src)), format_source(src));
    }

    #[test]
    fn issue_1337_posting_internal_comments_preserved() {
        // A comment on its own line inside a posting attaches as a COMMENT
        // token of the POSTING node; it must be preserved (#1337), not
        // dropped, and stay between its posting and the next.
        let src = "\
2024-01-15 * \"x\"
  Assets:A   1.00 USD
    ; posting-internal note
  Assets:B
";
        let out = format_source(src);
        assert!(
            out.contains("; posting-internal note"),
            "posting-internal comment dropped; got:\n{out}"
        );
        let a = out.find("Assets:A").unwrap();
        let c = out.find("; posting-internal note").unwrap();
        let b = out.find("Assets:B").unwrap();
        assert!(a < c && c < b, "comment must stay between postings:\n{out}");
        assert_eq!(format_source(&out), out, "format must be idempotent");
    }

    #[test]
    fn price_canonical_strips_thousands_separators() {
        let src = "2024-01-15 price USD  1,234.56 EUR\n";
        assert_eq!(format_source(src), "2024-01-15 price USD 1234.56 EUR\n");
    }

    #[test]
    fn price_arithmetic_canonicalizes_spacing() {
        let src = "2024-01-15 price USD 1/2 EUR\n";
        assert_eq!(format_source(src), "2024-01-15 price USD 1 / 2 EUR\n");
    }

    #[test]
    fn balance_canonical() {
        let src = "2024-01-15  balance  Assets:Cash   100.00  USD\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 balance Assets:Cash 100.00 USD\n"
        );
    }

    #[test]
    fn balance_with_tolerance_canonical() {
        // Beancount's form is `AMOUNT ~ TOLERANCE CURRENCY` — ONE trailing
        // currency covering both numbers, per its Precision & Tolerances docs
        // (`319.020 ~ 0.002 RGAGX`). This test previously asserted
        // `100.00 USD ~ 0.01 USD`, repeating the currency; that is not the
        // beancount form, and the emitter produced it by running the amount
        // expression past the tilde and then emitting the tolerance again.
        let src = "2024-01-15 balance Assets:Cash  100.00  ~  0.01 USD\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 balance Assets:Cash 100.00 ~ 0.01 USD\n"
        );
        // Input that repeats the currency is a syntax error in beancount, and
        // here too (#2802), so the error-tolerant formatter keeps it as
        // written rather than rewriting a line it cannot vouch for.
        let repeated = "2024-01-15 balance Assets:Cash 100.00 USD ~ 0.01 USD\n";
        assert!(!crate::parse(repeated).errors.is_empty());
        assert_eq!(format_source(repeated), repeated);
    }

    #[test]
    fn balance_arithmetic_canonical() {
        let src = "2024-01-15 balance Assets:Cash  0.25 + 0.75  USD\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 balance Assets:Cash 0.25 + 0.75 USD\n"
        );
    }

    #[test]
    fn custom_canonical() {
        let src = "2024-01-01 custom \"budget\" Expenses:Food 500.00 USD\n";
        assert_eq!(
            format_source(src),
            "2024-01-01 custom \"budget\" Expenses:Food 500.00 USD\n"
        );
    }

    /// Parens stay tight and a unary sign binds to its number in a custom
    /// value, as in an amount; a `-` after a number stays the binary
    /// operator beancount reads it as (`0 -1` is the one value `-1`).
    #[test]
    fn custom_expression_spacing() {
        for (src, want) in [
            (
                "2024-01-01 custom \"x\" 0 ( - 1 )  USD \"y\"  - 1 1 USD -2\n",
                "2024-01-01 custom \"x\" 0 (-1) USD \"y\" -1 1 USD -2\n",
            ),
            (
                "2024-01-01 custom \"x\" 0 -1 2*(3 + -4)\n",
                "2024-01-01 custom \"x\" 0 - 1 2 * (3 + -4)\n",
            ),
        ] {
            assert_eq!(format_source(src), want, "{src:?}");
            let before = crate::parse(src);
            let after = crate::parse(want);
            assert!(before.errors.is_empty() && after.errors.is_empty());
            assert_eq!(
                before.directives[0].value, after.directives[0].value,
                "{src:?}"
            );
        }
    }

    #[test]
    fn option_canonical() {
        let src = "option   \"title\"   \"My Ledger\"\n";
        assert_eq!(format_source(src), "option \"title\" \"My Ledger\"\n");
    }

    #[test]
    fn include_canonical() {
        let src = "include  \"other.beancount\"\n";
        assert_eq!(format_source(src), "include \"other.beancount\"\n");
    }

    #[test]
    fn plugin_canonical_with_config() {
        let src = "plugin  \"beancount.plugins.unrealized\"  \"Unrealized\"\n";
        assert_eq!(
            format_source(src),
            "plugin \"beancount.plugins.unrealized\" \"Unrealized\"\n"
        );
    }

    #[test]
    fn plugin_canonical_without_config() {
        let src = "plugin   \"my.plugin\"\n";
        assert_eq!(format_source(src), "plugin \"my.plugin\"\n");
    }

    /// `rledger format` rewrites the source text, so tags and links stay in
    /// the order written, duplicates included, on every directive that takes
    /// them. The model's tags are a sorted set since #2545; that must not leak
    /// into the formatter and reorder a user's file.
    #[test]
    fn tags_and_links_keep_written_order() {
        let src = "2024-01-02 * \"x\" #zeta #alpha #zeta ^l2 ^l1\n  Assets:Cash  1 USD\n  Assets:Cash\n\n\
                   2024-01-03 document Assets:Cash \"r.pdf\" #zeta #alpha ^l2 ^l1\n\n\
                   2024-01-04 note Assets:Cash \"hi\" #zeta #alpha ^l2 ^l1\n";
        let out = format_source(src);
        assert!(
            out.contains("\"x\" #zeta #alpha #zeta ^l2 ^l1\n"),
            "transaction: {out}"
        );
        assert!(
            out.contains("\"r.pdf\" #zeta #alpha ^l2 ^l1\n"),
            "document: {out}"
        );
        assert!(out.contains("\"hi\" #zeta #alpha ^l2 ^l1\n"), "note: {out}");
    }

    #[test]
    fn pushtag_poptag_canonical() {
        // No blank line in the source — preserved as grouped (#1325).
        let src = "pushtag  #active\npoptag  #active\n";
        assert_eq!(format_source(src), "pushtag #active\npoptag #active\n");
    }

    #[test]
    fn pushmeta_popmeta_canonical() {
        // No blank line in the source — preserved as grouped (#1325).
        let src = "pushmeta location: \"NYC\"\npopmeta location:\n";
        assert_eq!(
            format_source(src),
            "pushmeta location: \"NYC\"\npopmeta location:\n"
        );
    }

    // ---- Transaction tests ------------------------------------

    #[test]
    fn transaction_minimal_two_postings_aligns_amounts() {
        let src = "\
2024-01-15 * \"Coffee\"
  Assets:Cash       -5.00 USD
  Expenses:Coffee    5.00 USD
";
        // max LHS = 15 (Expenses:Coffee); number_col = 17.
        // max number width = 6 (`-5.00`); number_width = 6.
        // Posting 1: account end at col 13, pad 4 → `-5.00` (width 6,
        //   no left-pad) → currency at col 24.
        // Posting 2: account end at col 17, pad 2 → ` 5.00` (width
        //   5 left-padded by 1) → currency at col 24.
        let expected = "\
2024-01-15 * \"Coffee\"
  Assets:Cash      -5.00 USD
  Expenses:Coffee   5.00 USD
";
        assert_eq!(format_source(src), expected);
    }

    /// Regression for #1290: an amount-less posting (the common elided
    /// balancing leg) must NOT widen the number column, even when its
    /// account is longer than every amount-bearing account. `bean-format`
    /// computes the column only from number-bearing lines, so counting
    /// `Expenses:Food` here would make `rledger format` and `bean-format`
    /// disagree and never converge on round-trip.
    #[test]
    fn transaction_elided_posting_does_not_widen_amount_column() {
        let src = "\
2024-01-15 * \"Coffee\"
  Assets:Cash  -5.00 USD
  Expenses:Food
";
        // Only Assets:Cash (11) bears an amount; Expenses:Food (13) is
        // elided and is ignored for alignment. number_col = 2+11+2 = 15.
        let expected = "\
2024-01-15 * \"Coffee\"
  Assets:Cash  -5.00 USD
  Expenses:Food
";
        assert_eq!(format_source(src), expected);
        // Idempotent: re-formatting the output is a no-op.
        assert_eq!(format_source(expected), expected);
    }

    /// Regression for #1290 using the reporter's exact fixture: a long
    /// elided account (`Expenses:Thingamabobs`) alongside a short
    /// amount-bearing one (`Assets:Money`). Pre-fix the number was
    /// pushed right to clear the long account; `bean-format` keeps it
    /// two spaces after `Assets:Money`. Also confirms the thousands
    /// separator is stripped.
    #[test]
    fn transaction_long_elided_account_matches_bean_format() {
        let src = "\
2024-07-20 * \"Commas should stay\"
  Assets:Money  -1,024 USD
  Expenses:Thingamabobs
";
        let expected = "\
2024-07-20 * \"Commas should stay\"
  Assets:Money  -1024 USD
  Expenses:Thingamabobs
";
        assert_eq!(format_source(src), expected);
        assert_eq!(format_source(expected), expected);
    }

    /// Regression for the currency-only gap (#1307, found in review): a
    /// currency-only posting (`... USD`, no number) renders no number,
    /// so — like an elided posting — it must not widen the alignment
    /// column even when its account is the longest. Only `Assets:Bank`
    /// bears a number here, so the number stays two spaces after it. The
    /// assertion checks the numbered line directly, independent of how
    /// the currency-only line itself renders.
    #[test]
    fn transaction_currency_only_posting_does_not_widen_amount_column() {
        let out = format_source(
            "2024-01-15 * \"x\"\n  Assets:Bank  -5.00 USD\n  Assets:LongCashReserve USD\n",
        );
        assert!(
            out.contains("  Assets:Bank  -5.00 USD"),
            "number column must align to the numbered posting, not the longer \
             currency-only one; got:\n{out}"
        );
    }

    /// A posting with no NUMBER keeps its currency, cost and price.
    ///
    /// `emit_posting` renders the amount only when `amount_number_text`
    /// yields a number, and everything else was inside that branch, so a
    /// posting without one lost its currency, its cost spec and its price
    /// annotation. The tokens were not reformatted, they were deleted, and
    /// what the author wrote could not be recovered from the output (#2142).
    ///
    /// `Assets:Other USD` is VALID beancount that constrains interpolation to
    /// USD, so this was data loss on correct input, not only on malformed
    /// input. The malformed shapes matter too: `format` runs on editor save,
    /// so mistyping a units number and saving deleted the rest of the line.
    #[test]
    fn issue_2142_numberless_posting_keeps_currency_cost_and_price() {
        // Each expectation names the WHOLE posting line, not a fragment.
        // An earlier version asserted only `"USD"` for the currency-only
        // case, which the OTHER posting (`-5.00 USD`) satisfies, so the test
        // would have passed while the currency-only posting still lost its
        // currency. A test written to prove content survives must not be
        // satisfiable by unrelated content.
        for (name, src, must_contain) in [
            (
                "currency only",
                "2024-01-15 * \"x\"\n  Assets:Bank  -5.00 USD\n  Assets:Other USD\n",
                "Assets:Other  USD",
            ),
            // `@@` with no number for the units is a parse error, as in
            // beancount ("Total price on a posting without units", #2802), so
            // the error-tolerant formatter copies the transaction as written.
            (
                "price with no amount node at all",
                "2013-05-18 * \"x\"\n  Assets:MSFT @@ 2000.00 USD\n  Assets:Cash  -2000.00 USD\n",
                "Assets:MSFT @@ 2000.00 USD",
            ),
            (
                "cost with no amount node at all",
                "2013-05-18 * \"x\"\n  Assets:MSFT {12.00 USD}\n  Assets:Cash  -120.00 USD\n",
                "Assets:MSFT  {12.00 USD}",
            ),
            (
                "total price without units",
                "2013-05-18 * \"x\"\n  Assets:MSFT  MSFT @@ 2000.00 USD\n  Assets:Cash  -2000.00 USD\n",
                "Assets:MSFT  MSFT @@ 2000.00 USD",
            ),
            (
                "cost without units",
                "2013-05-18 * \"x\"\n  Assets:MSFT  MSFT {12.00 USD}\n  Assets:Cash  -120.00 USD\n",
                "Assets:MSFT  MSFT  {12.00 USD}",
            ),
            (
                "per-unit price without units",
                "2013-05-18 * \"x\"\n  Assets:MSFT  MSFT @ 12.00 USD\n  Assets:Cash  -120.00 USD\n",
                "Assets:MSFT  MSFT  @ 12.00 USD",
            ),
        ] {
            let out = format_source(src);
            assert!(
                out.contains(must_contain),
                "{name}: formatting deleted {must_contain:?}; got:\n{out}"
            );
            // And formatting the result again must not change it further: a
            // fix that re-emitted the tokens in a shape it could not reparse
            // would show up here rather than in the assertion above.
            assert_eq!(
                format_source(&out),
                out,
                "{name}: not idempotent; got:\n{out}"
            );
        }
    }

    #[test]
    fn transaction_payee_and_narration() {
        let src =
            "2024-01-15 * \"Starbucks\" \"Coffee\"\n  Assets:Cash -5.00 USD\n  Expenses:Coffee\n";
        let out = format_source(src);
        assert!(
            out.contains("2024-01-15 * \"Starbucks\" \"Coffee\"\n"),
            "got: {out}"
        );
    }

    #[test]
    fn transaction_pending_flag() {
        let src = "2024-01-15 ! \"Pending\"\n  Assets:Cash -5.00 USD\n  Expenses:Misc\n";
        let out = format_source(src);
        assert!(out.starts_with("2024-01-15 ! \"Pending\"\n"), "got: {out}");
    }

    #[test]
    fn transaction_txn_keyword_normalized_to_star() {
        // The `txn` keyword form is canonical-form equivalent to `*`.
        let src = "2024-01-15 txn \"x\"\n  Assets:Cash -1.00 USD\n  Expenses:Misc\n";
        let out = format_source(src);
        assert!(out.starts_with("2024-01-15 * \"x\"\n"), "got: {out}");
    }

    #[test]
    fn transaction_header_tags_and_links() {
        let src =
            "2024-01-15 * \"x\" #tag1 ^link1 #tag2\n  Assets:Cash -1.00 USD\n  Expenses:Misc\n";
        let out = format_source(src);
        assert!(
            out.starts_with("2024-01-15 * \"x\" #tag1 ^link1 #tag2\n"),
            "got: {out}"
        );
    }

    #[test]
    fn transaction_auto_balance_posting_no_amount() {
        let src = "2024-01-15 * \"x\"\n  Assets:Cash  -5.00 USD\n  Expenses:Misc\n";
        let out = format_source(src);
        // The auto-balance posting has no amount; should just be
        // the indented account name.
        assert!(out.contains("\n  Expenses:Misc\n"), "got: {out}");
    }

    #[test]
    fn transaction_posting_with_cost_spec() {
        let src = "2024-01-15 * \"buy\"\n  Assets:Brokerage  10 HOOL {500.00 USD}\n  Assets:Cash  -5000.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("10 HOOL {500.00 USD}"), "got: {out}");
    }

    #[test]
    fn transaction_posting_with_total_cost_spec() {
        let src = "2024-01-15 * \"buy\"\n  Assets:Brokerage  10 HOOL {{5000.00 USD}}\n  Assets:Cash  -5000.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("10 HOOL {{5000.00 USD}}"), "got: {out}");
    }

    #[test]
    fn transaction_posting_with_per_unit_price() {
        let src = "2024-01-15 * \"buy\"\n  Assets:Brokerage  10 HOOL @ 500.00 USD\n  Assets:Cash  -5000.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("10 HOOL @ 500.00 USD"), "got: {out}");
    }

    #[test]
    fn transaction_posting_with_total_price() {
        let src = "2024-01-15 * \"buy\"\n  Assets:Brokerage  10 HOOL @@ 5000.00 USD\n  Assets:Cash  -5000.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("10 HOOL @@ 5000.00 USD"), "got: {out}");
    }

    #[test]
    fn transaction_posting_with_flag() {
        let src = "2024-01-15 * \"x\"\n  ! Assets:Cash  -5.00 USD\n  Expenses:Misc  5.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("\n  ! Assets:Cash"), "got: {out}");
    }

    #[test]
    fn transaction_negative_amount() {
        let src = "2024-01-15 * \"x\"\n  Assets:Cash -5.00 USD\n  Expenses:Misc 5.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("-5.00 USD"), "got: {out}");
        assert!(out.contains(" 5.00 USD"), "got: {out}");
    }

    #[test]
    fn transaction_strips_thousands_separators_in_postings() {
        let src = "2024-01-15 * \"x\"\n  Assets:Cash -1,000.00 USD\n  Expenses:Misc 1,000.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("-1000.00 USD"), "got: {out}");
        assert!(!out.contains("1,000"), "got: {out}");
    }

    #[test]
    fn transaction_arithmetic_amount() {
        let src =
            "2024-01-15 * \"x\"\n  Assets:Cash  -(1.00 + 2.00) USD\n  Expenses:Misc 3.00 USD\n";
        let out = format_source(src);
        // The arithmetic expression should render with single
        // spaces around binary ops and tight parens.
        assert!(
            out.contains("(1.00 + 2.00) USD") || out.contains("-(1.00 + 2.00) USD"),
            "got: {out}"
        );
    }

    #[test]
    fn transaction_idempotent() {
        let src = "\
2024-01-15 * \"Coffee\"
  Assets:Cash       -5.00 USD
  Expenses:Coffee    5.00 USD
";
        let once = format_source(src);
        let twice = format_source(&once);
        assert_eq!(once, twice);
    }

    #[test]
    fn transaction_file_wide_alignment_across_transactions() {
        let src = "\
2024-01-15 * \"x\"
  Assets:Cash -5.00 USD
  Expenses:Misc 5.00 USD

2024-01-16 * \"y\"
  Liabilities:CreditCard:Visa  -100.00 USD
  Expenses:Big  100.00 USD
";
        let out = format_source(src);
        // Cross-posting invariant: the currency column (USD here)
        // lands at the same column on every posting line, even when
        // individual numbers differ in width or sign. The number
        // field is right-justified so the currency column is uniform.
        let usd_cols: Vec<usize> = out
            .lines()
            .filter(|l| l.starts_with("  ") && l.contains(" USD"))
            .filter_map(|l| l.find("USD"))
            .collect();
        assert!(
            usd_cols.len() >= 4,
            "expected ≥4 posting lines, got {usd_cols:?} in {out}"
        );
        let first = usd_cols[0];
        assert!(
            usd_cols.iter().all(|&c| c == first),
            "expected USD column uniform at {first}, got {usd_cols:?} in:\n{out}"
        );
    }

    #[test]
    fn transaction_posting_metadata_indented_four() {
        let src =
            "2024-01-15 * \"x\"\n  Assets:Cash -5.00 USD\n    foo: \"bar\"\n  Expenses:Misc\n";
        let out = format_source(src);
        assert!(out.contains("\n    foo: \"bar\"\n"), "got: {out}");
    }

    // ---- Code-review regression tests -----------------------------
    //
    // Each test pins a bug surfaced by the high-effort code review of
    // PR #1284 and verified at runtime against the unfixed formatter.

    #[test]
    fn cost_spec_per_unit_plus_total_opener_preserved() {
        // Bug: format_cost_spec only branched on is_total() and emitted
        // `{` for the `{#` opener too, dropping the `#` marker and
        // changing semantics from per-unit-plus-total to plain
        // per-unit cost.
        let src = "2024-01-01 * \"buy\"\n  Assets:Brokerage 10 HOOL {# 500.00 USD}\n  Assets:Cash -5000.00 USD\n";
        let out = format_source(src);
        assert!(
            out.contains("{# 500.00 USD}"),
            "expected `{{#` opener preserved; got:\n{out}"
        );
        assert!(!out.contains("{500.00 USD}"), "got:\n{out}");
    }

    #[test]
    fn cost_spec_comma_stays_tight_to_prev_token() {
        // Bug: format_cost_spec's catch-all arm inserted a space
        // before every non-trivia token including COMMA, producing
        // `{500.00 USD , 2024-01-15}` instead of the canonical
        // `{500.00 USD, 2024-01-15}`.
        let src = "2024-01-01 * \"buy\"\n  Assets:Brokerage 10 HOOL {500.00 USD, 2024-01-15}\n  Assets:Cash -5000.00 USD\n";
        let out = format_source(src);
        assert!(
            out.contains("{500.00 USD, 2024-01-15}"),
            "comma must stay tight to USD; got:\n{out}"
        );
        assert!(
            !out.contains("USD ,"),
            "no space allowed before comma; got:\n{out}"
        );
    }

    #[test]
    fn test_format_one_letter_currency_never_glued() {
        // `fuzz_format_roundtrip` (`regressions/fuzz_format_roundtrip/
        // one-letter-cost-currency`): beancount lexes a lone capital only
        // before a blank, so a one-letter currency glued to `}` or `,` is
        // an invalid token (`G}`, `G,`). The emitter wrote `{1G\t}` as
        // `{1 G}`, which no longer parsed, and the certifier had to keep
        // the item as written. Each case: input, then its canonical form,
        // which must certify without demotion and reparse clean.
        let cases = [
            (
                "2024-01-01 *\n  A:B  1 X {1G\t}\n  A:C\n",
                "2024-01-01 *\n  A:B  1 X {1 G }\n  A:C\n",
            ),
            (
                "2024-01-01 *\n  A:B  1 X {{1 G }}\n  A:C\n",
                "2024-01-01 *\n  A:B  1 X {{1 G }}\n  A:C\n",
            ),
            (
                "2024-01-01 *\n  A:B  1 X {# 1 G }\n  A:C\n",
                "2024-01-01 *\n  A:B  1 X {# 1 G }\n  A:C\n",
            ),
            (
                "2024-01-01 *\n  A:B  1 X {1 G , 2024-01-01}\n  A:C\n",
                "2024-01-01 *\n  A:B  1 X {1 G , 2024-01-01}\n  A:C\n",
            ),
            (
                "2024-01-01 *\n  A:B  1 X {2024-01-01, 1 G }\n  A:C\n",
                "2024-01-01 *\n  A:B  1 X {2024-01-01, 1 G }\n  A:C\n",
            ),
            // A multi-letter currency keeps the tight forms.
            (
                "2024-01-01 *\n  A:B  1 X {1 GG , 2024-01-01 }\n  A:C\n",
                "2024-01-01 *\n  A:B  1 X {1 GG, 2024-01-01}\n  A:C\n",
            ),
            (
                "2024-01-01 open A:B G , H , USD , I \"FIFO\"\n",
                "2024-01-01 open A:B G ,H ,USD,I \"FIFO\"\n",
            ),
        ];
        for (src, want) in cases {
            assert!(
                crate::parse(src).errors.is_empty(),
                "fixture must be clean: {src:?}"
            );
            let (out, report) = __format_source_report(src, GroupingStyle::default());
            assert_eq!(out, want, "canonical form of {src:?}");
            assert!(report.is_clean(), "demoted on {src:?}: {report:?}");
            assert!(crate::parse(&out).errors.is_empty(), "{out:?} must parse");
        }
    }

    #[test]
    fn custom_directive_preserves_date_value_arguments() {
        // Bug: emit_custom's post-seen_type match skipped every DATE
        // token, silently dropping legitimate date-typed value
        // arguments. The leading directive date is already skipped
        // via the seen_type=false phase.
        let src = "2024-01-01 custom \"budget\" \"name\" 2024-06-15 100.00 USD\n";
        let out = format_source(src);
        assert!(
            out.contains("2024-06-15"),
            "value-position DATE must survive; got: {out}"
        );
    }

    #[test]
    fn issue_2506_blank_lines_around_comments_preserved() {
        // bean-format (beancount 3.2.3) leaves every one of these files
        // unchanged; rledger deleted each blank line next to a comment.
        let cases = [
            // The issue's file: after a file-leading comment block, before
            // and after a comment between two directives.
            ";; leading block\n\n\n2024-01-01 open Assets:Bank USD\n\n; mid comment\n\n2024-01-02 open Assets:Cash USD\n",
            // A two-line header comment, a blank line, the first directive.
            "; header one\n; header two\n\n2024-01-01 open Assets:Bank USD\n",
            // Blank lines between comments, at the top and mid-file.
            ";; a\n\n;; b\n\n\n2024-01-01 open Assets:B\n; c1\n\n; c2\n2024-01-02 open Assets:C\n",
            // A comment after the last directive, after a blank line.
            "2024-01-01 open Assets:B\n\n; closing remarks\n\n; signed\n",
            // A blank between a comment group and a transaction.
            "; group\n\n2024-01-01 * \"x\"\n  Assets:B  1 USD\n  Assets:C\n",
        ];
        for src in cases {
            assert_eq!(format_source(src), src, "blank lines must be kept");
            let once = format_source(src);
            assert_eq!(format_source(&once), once, "idempotent");
        }
    }

    #[test]
    fn issue_2506_file_edges_preserved() {
        // Blank lines at the very start and end of the file are kept, as
        // bean-format 3.2.3 keeps them (robcohen's decision on #2506): each
        // of these is a file bean-format leaves byte-identical.
        for src in [
            "\n\n;; header\n\n2024-01-01 open Assets:Bank USD\n\n\n",
            "\n2024-01-01 open Assets:B\n",
            "2024-01-01 open Assets:B\n; tail\n\n\n",
            "2024-01-01 * \"x\"\n  Assets:B  1 USD\n  Assets:C\n\n",
            "\n",
            "\n\n\n",
            "",
        ] {
            assert_eq!(format_source(src), src, "edges must be kept: {src:?}");
            let once = format_source(src);
            assert_eq!(format_source(&once), once, "idempotent: {src:?}");
        }
        // A missing final newline is still added (bean-format adds it too).
        assert_eq!(
            format_source("2024-01-01 open Assets:B"),
            "2024-01-01 open Assets:B\n"
        );
    }

    #[test]
    fn file_level_adjacent_comments_stay_tight() {
        // Bug: format_node's top-level walk inserted a blank `\n`
        // separator before every emitted item including comments,
        // breaking section-header blocks like `; ====\n; HEADER\n; ====`
        // by injecting blanks between every adjacent comment line.
        let src = "; ====\n; HEADER\n; ====\n2024-01-01 open Assets:A\n";
        let expected = "; ====\n; HEADER\n; ====\n2024-01-01 open Assets:A\n";
        assert_eq!(format_source(src), expected);
    }

    #[test]
    fn metadata_internal_whitespace_normalized() {
        // Bug: emit_meta_entries_of passed META_ENTRY source text
        // through verbatim, so `foo: "bar"` and `foo:    "bar"` —
        // identical typed ASTs — produced different formatter
        // output, violating the gofmt-style invariant the rustdoc
        // declares.
        let a = "2024-01-01 open Assets:Bank\n  starting: \"foo\"\n";
        let b = "2024-01-01 open Assets:Bank\n  starting:    \"foo\"\n";
        assert_eq!(format_source(a), format_source(b));
    }

    #[test]
    fn metadata_number_thousands_separator_stripped() {
        // Same invariant: numbers inside metadata values share the
        // canonical thousands-separator policy with posting numbers
        // (otherwise the same file would emit inconsistent numeric
        // forms in postings vs. metadata).
        let src = "2024-01-01 open Assets:Bank\n  starting_balance: 1,000.00 USD\n";
        let out = format_source(src);
        assert!(
            out.contains("1000.00 USD"),
            "thousands-sep should strip in metadata too; got: {out}"
        );
        assert!(!out.contains("1,000"), "got: {out}");
    }

    #[test]
    fn bare_cr_line_endings_kept_as_the_broken_line_they_are() {
        // The lexer doesn't treat a bare CR as a line terminator, so a
        // classic-Mac-authored `directive\r…\rdirective\r` is one broken
        // directive, which bean-check rejects too. The formatter keeps it,
        // and its error, verbatim: folding the CRs into line breaks turned
        // the file into a different, valid one. No text is lost either way.
        let src = "2024-01-01 open Assets:A\r2024-01-02 open Assets:B\r";
        let out = format_source(src);
        // A last line copied as written gets no newline: adding one is a
        // change to text the formatter does not own.
        assert_eq!(out, src);
        assert!(!crate::parse(&out).errors.is_empty(), "{out:?}");
    }

    #[test]
    fn crlf_input_canonicalizes_to_lf() {
        // CRLF and bare CR both fold to LF on the way through the
        // canonical pass (the canonical form is LF-only).
        let src = "2024-01-01 open Assets:A\r\n2024-01-02 open Assets:B\r\n";
        let out = format_source(src);
        assert!(
            !out.contains('\r'),
            "canonical output must be LF-only: {out:?}"
        );
        assert!(out.contains("2024-01-01 open Assets:A\n"), "got: {out:?}");
        assert!(out.contains("2024-01-02 open Assets:B\n"), "got: {out:?}");
    }

    #[test]
    fn metadata_value_with_unary_minus_stays_tight() {
        // Bug: emit_meta_entry's tokenized walk inserted a space
        // after a unary `+`/`-`, breaking `key: -5.00 USD` →
        // `key: - 5.00 USD`. Routed through write_canonical_token_sequence
        // so unary detection matches the balance/price/posting paths.
        let src = "2024-01-01 open Assets:Bank\n  threshold: -5.00 USD\n";
        let out = format_source(src);
        assert!(
            out.contains("threshold: -5.00 USD"),
            "unary minus must stay tight in metadata; got: {out}"
        );
        assert!(
            !out.contains("- 5.00"),
            "no space after unary minus; got: {out}"
        );
    }

    #[test]
    fn metadata_value_with_unary_plus_stays_tight() {
        let src = "2024-01-01 open Assets:Bank\n  min: +1.00 USD\n";
        let out = format_source(src);
        assert!(out.contains("min: +1.00 USD"), "got: {out}");
        assert!(!out.contains("+ 1.00"), "got: {out}");
    }

    #[test]
    fn cost_spec_negative_cost_stays_tight() {
        // Bug: format_cost_spec catch-all had no unary-operator
        // handling. `{-500 USD}` formatted to `{- 500 USD}`. Now
        // routes through write_canonical_token_sequence.
        let src = "2024-01-01 * \"x\"\n  Assets:Brokerage 10 HOOL {-500 USD}\n  Assets:Cash -5000.00 USD\n";
        let out = format_source(src);
        assert!(
            out.contains("{-500 USD}"),
            "negative cost spec must stay tight; got:\n{out}"
        );
        assert!(!out.contains("{- "), "got:\n{out}");
    }

    #[test]
    fn cost_spec_arithmetic_with_unary_stays_tight() {
        // `{500 * -2 USD}` formerly emitted `{500 * - 2 USD}` because
        // the cost-spec catch-all didn't understand unary +/-.
        let src = "2024-01-01 * \"x\"\n  Assets:Brokerage 10 HOOL {500 * -2 USD}\n  Assets:Cash -1000.00 USD\n";
        let out = format_source(src);
        assert!(
            out.contains("{500 * -2 USD}"),
            "cost-spec arithmetic unary must stay tight; got:\n{out}"
        );
    }

    // ---- Property tests -------------------------------------------
    //
    // Two invariants the rustdoc's gofmt-style promise depends on,
    // pinned over a hand-curated input matrix:
    //
    // - **Idempotence:** `format_source(format_source(x)) == format_source(x)`.
    // - **Round-trip stability for canonicalize_directives:** the
    //   synthesize-then-canonicalize shim produces text that, when
    //   parsed back, yields the same Directive count and zero parse
    //   errors.
    //
    // The matrix covers every directive kind plus the high-risk
    // edge cases the prior reviews surfaced (unary +/- in metadata,
    // cost-spec arithmetic, CRLF, bare CR, multi-line strings,
    // comments containing quotes, non-Latin accounts). When the
    // upstream compatibility corpus is fetched into
    // `tests/compatibility/files/` the per-file sweep at the bottom
    // also runs; otherwise the file-based test is skipped.

    const IDEMPOTENCE_MATRIX: &[(&str, &str)] = &[
        ("empty", ""),
        // `%` is a comment only as a column-0 line; elsewhere the lexer reads a
        // FLAG (#2802), and a `"` after a column-0 `%` stays in the comment.
        (
            "percent_flag_and_comment",
            "% c \"q\n2024-01-01 % \"n\"\n  % Assets:A  1 USD ; x\n  %Assets:B\n",
        ),
        // An unterminated quote is an error token cut at its own line
        // (#2788); the line-ending helpers must not read the lines after it
        // as one string (#2803). Also with a `\` before the line break,
        // which ends the lexer's string scan.
        (
            "unterminated_quote",
            "2024-01-01 open Assets:A\n2024-01-02 open Assets:B \"\n2024-01-03 open Assets:C\n",
        ),
        (
            "unterminated_quote_backslash_newline",
            "2024-01-01 note Assets:A \"a\\\n2024-01-02 open Assets:C\n",
        ),
        // The same with a later quote: a scan that skipped the `\` with the
        // line break as an escape would pair the first quote with the one
        // before `x`, swallowing a line ending.
        (
            "unterminated_quote_backslash_newline_later_quote",
            "2024-01-01 note Assets:A \"a\\\n2024-01-02 note Assets:C \"x\"\n2024-01-03 open Assets:D\n",
        ),
        ("only_comment", "; header comment\n"),
        ("only_directive", "2024-01-01 open Assets:Cash\n"),
        (
            "two_open_directives",
            "2024-01-01 open Assets:A\n2024-01-02 open Assets:B\n",
        ),
        (
            "transaction_with_cost_and_price",
            "2024-01-15 * \"buy\"\n  Assets:Brokerage 10 HOOL {500.00 USD} @ 510.00 USD\n  Assets:Cash -5000.00 USD\n",
        ),
        (
            "transaction_with_per_unit_plus_total_cost",
            "2024-01-15 * \"x\"\n  Assets:Brokerage 10 HOOL {# 500.00 USD}\n  Assets:Cash -5000.00 USD\n",
        ),
        (
            "transaction_with_arithmetic_amount",
            "2024-01-15 * \"x\"\n  Assets:Cash  -(1.00 + 2.00) USD\n  Expenses:Misc 3.00 USD\n",
        ),
        (
            "balance_with_arithmetic_and_tolerance",
            "2024-01-15 balance Assets:Cash 0.25 + 0.75 ~ 0.01 USD\n",
        ),
        // Regression for Copilot #2: a previous emit_amount_expression
        // skipped tokens until the first NUMBER, which dropped a
        // leading unary `-` and silently flipped the sign — a
        // balance assertion that asserted a debit would assert a
        // credit after a round-trip. These fixtures pin the
        // sign / paren preservation explicitly.
        (
            "balance_leading_unary_minus",
            "2024-01-15 balance Assets:A -1.00 USD\n",
        ),
        (
            "balance_leading_parenthesized_expression",
            "2024-01-15 balance Assets:A (1 + 2) USD\n",
        ),
        (
            "price_leading_unary_minus",
            "2024-01-15 price USD -1.00 EUR\n",
        ),
        (
            "price_with_thousands_separator",
            "2024-01-15 price USD 1,234.56 EUR\n",
        ),
        (
            "metadata_unary_minus",
            "2024-01-01 open Assets:Bank\n  threshold: -5.00 USD\n",
        ),
        (
            "metadata_arithmetic",
            "2024-01-01 open Assets:Bank\n  total: 1000 + 500 USD\n",
        ),
        (
            "cost_spec_with_comma_and_date",
            "2024-01-15 * \"x\"\n  Assets:Brokerage 10 HOOL {500.00 USD, 2024-01-15}\n  Assets:Cash -5000.00 USD\n",
        ),
        (
            "cost_spec_with_negative",
            "2024-01-15 * \"x\"\n  Assets:Brokerage 10 HOOL {-500 USD}\n  Assets:Cash 5000.00 USD\n",
        ),
        (
            "transaction_with_tags_and_links",
            "2024-01-15 * \"x\" #tag1 ^link1 #tag2\n  Assets:Cash -1.00 USD\n  Expenses:Misc 1.00 USD\n",
        ),
        (
            "custom_with_date_value",
            "2024-01-01 custom \"budget\" \"name\" 2024-06-15 100.00 USD\n",
        ),
        (
            "non_latin_account_name",
            "2024-01-15 * \"x\"\n  Активы:Банк -5.00 USD\n  Expenses:Misc 5.00 USD\n",
        ),
        (
            "section_header_comments",
            "; ====\n; HEADER\n; ====\n2024-01-01 open Assets:A\n",
        ),
        (
            "multiline_note_string",
            "2024-01-15 note Assets:Bank \"line 1\nline 2\"\n",
        ),
        (
            "comment_containing_quote",
            "; comment with \"a quote\n2024-01-01 open Assets:A\n",
        ),
        (
            "crlf_input",
            "2024-01-01 open Assets:A\r\n2024-01-02 open Assets:B\r\n",
        ),
        (
            "bare_cr_input",
            "2024-01-01 open Assets:A\r2024-01-02 open Assets:B\r",
        ),
        // Stray `\r` bytes before the line ending are trivia (#2774),
        // including after each comment form and a lone `\r` at EOF.
        (
            "stray_cr_before_line_ending",
            "* Heading\r\r\n# hash\r\r\n#! bang\r\r\n; semi \"q\r\r\n\
             2024-01-01 open Assets:A\r\r\n  key: \"v\"\r\r\n\
             2024-01-02 * \"x\"\r\r\n  Assets:A  1 USD \r\r\n  Equity:B\r \r\n\
             2024-01-03 open Equity:B\r",
        ),
        (
            "file_with_trailing_newlines",
            "2024-01-01 open Assets:A\n\n\n",
        ),
        ("file_without_trailing_newline", "2024-01-01 open Assets:A"),
        // Regression for Copilot #1: collect_trailing_comment
        // previously returned None for a directive with no
        // header-terminating NEWLINE token, which silently dropped
        // a same-line trailing comment at EOF when the file lacked
        // a trailing newline. The canonical formatter restores the
        // trailing newline, but the dropped comment was already
        // gone.
        (
            "trailing_comment_no_final_newline",
            "2024-01-15 open Assets:A ; trailing",
        ),
        (
            "posting_with_trailing_comment",
            "2024-01-15 * \"x\"\n  Assets:Cash -5.00 USD ; pocket\n  Expenses:Misc 5.00 USD\n",
        ),
        (
            "balance_assertion_with_meta",
            "2024-01-15 balance Assets:Cash 100.00 USD\n  source: \"bank\"\n",
        ),
        (
            "options_and_includes",
            "option \"title\" \"My Ledger\"\ninclude \"sub.beancount\"\nplugin \"my.plugin\" \"cfg\"\n",
        ),
        // ---- per-variant coverage ---------------------------------
        ("close_directive", "2024-12-31 close Assets:Cash\n"),
        ("commodity_directive", "2024-01-01 commodity HOOL\n"),
        // Tagged and linked on purpose. Untagged, this fixture could not see
        // a note losing its tags -- which is exactly what happened: the
        // emitters dropped them and every harness in this file passed
        // (#2184).
        (
            "note_directive",
            "2024-01-15 note Assets:Cash \"a note\" #n1 ^l1\n",
        ),
        ("event_directive", "2024-01-15 event \"location\" \"NYC\"\n"),
        (
            "query_directive",
            "2024-01-15 query \"q1\" \"SELECT account\"\n",
        ),
        ("pad_directive", "2024-01-15 pad Assets:A Equity:Opening\n"),
        (
            "document_directive",
            "2024-06-01 document Assets:Bank \"stmt.pdf\" #q1 ^d1\n",
        ),
        // Note: a mid-line `#!` or `#+` is a `#` and the token after
        // it, as in beancount (#2928); only at column 0 does it open
        // the lexer's SHEBANG / EMACS_DIRECTIVE comment token. The
        // fixture places `#+` mid-line and tails it with an
        // unbalanced `"`, which the lexer reads as an unterminated
        // string cut at its line.
        // The line is a parse error (a mid-line `#+` is not a
        // comment in beancount, #2802), so the round-trip body
        // skips it.
        (
            "emacs_directive_mid_line_with_quote",
            "2024-01-15 open Assets:A #+stray \"q\n",
        ),
        // A `"` inside a column-0 `#` comment is comment text: the
        // lexer skips the rest of the line, and the state machine has
        // to stay InComment instead of opening a string that would
        // trap it until the next `"` (#2775). The second fixture puts
        // a string on the following line, so a machine stuck in
        // InString would close on that string's opening quote and
        // disagree with the lexer for the rest of the file.
        (
            "hash_comment_col0_with_quote",
            "# 27\" monitor\n2024-01-15 open Assets:A\n",
        ),
        (
            "hash_comment_col0_quote_then_string",
            "# say \"hi\n2024-01-15 note Assets:A \"x\"\n",
        ),
        // The two edges of the column-0 rule. `#tag` is a TAG token even
        // at line start, so its `"x"` is a real STRING: a machine that
        // opened a comment on any column-0 `#` would disagree on it. And
        // a BOM at line start is layout-transparent to the lexer, so the
        // `#` after it is still a column-0 comment.
        (
            "hash_tag_col0_with_quote",
            "#tag \"x\"\n2024-01-15 open Assets:A\n",
        ),
        (
            "hash_comment_after_mid_file_bom",
            "2024-01-15 open Assets:A\n\u{feff}# 27\" x\n2024-01-16 note Assets:A \"y\"\n",
        ),
        // An org-mode heading with a `"` is heading text: the lexer emits
        // the rest of the line as one token and the state machine must
        // stay out of string state (#2778). The second puts a string on a
        // later line, which a machine stuck in InString would close on.
        (
            "org_heading_with_quote",
            "* Heading with 27\" monitor\n2024-01-15 open Assets:A\n",
        ),
        (
            "org_heading_quote_then_string",
            "** Sub \"heading\n2024-01-15 note Assets:A \"x\"\n",
        ),
        // A column-0 `!`, `&`, `?` or `:` line is one comment token, so a
        // `"` there is comment text (#2779), and the string on the later
        // line is still read as one.
        (
            "flag_line_quote_then_string",
            "! a \"q\n& b \"q\n? c \"q\n: d \"q\n2024-01-15 note Assets:A \"x\"\n",
        ),
        ("pushtag_directive", "pushtag #active\n"),
        ("poptag_directive", "poptag #active\n"),
        ("pushmeta_directive", "pushmeta location: \"NYC\"\n"),
        ("popmeta_directive", "popmeta location:\n"),
        // An indented comment in the gap before a directive keeps its indent,
        // as one before the first directive does (P5).
        (
            "indented_comment_in_leading_gap",
            "2024-01-01 open Assets:A\n\n\t; plain\n  ; two\n2024-01-02 open Assets:B\n",
        ),
    ];

    /// Number of fixtures in [`IDEMPOTENCE_MATRIX`] that legitimately
    /// produce zero typed directives — comment-only / empty /
    /// pragma-only inputs. The round-trip property test skips these
    /// (they have nothing to emit), but every OTHER fixture MUST
    /// exercise the body. Bumping this constant when adding such a
    /// fixture is the only manual maintenance the coverage floor
    /// needs; otherwise the floor (`IDEMPOTENCE_MATRIX.len() -
    /// ROUNDTRIP_KNOWN_ZERO_DIRECTIVE_FIXTURES`) tracks the matrix
    /// automatically.
    ///
    /// Today's zero-directive fixtures (skipped by the round-trip
    /// body), verified by an exhaustive probe against the live
    /// parser:
    ///
    /// - `empty`, `only_comment` — no directives at all.
    /// - `bare_cr_input` — the parser does not recognize bare CR
    ///   (without a following LF) as a directive terminator, so
    ///   the file's two would-be directives never surface as
    ///   structured tokens. The fixture's purpose is the
    ///   line-ending state-machine pass, not the round-trip body.
    /// - `pushtag_directive`, `poptag_directive`,
    ///   `pushmeta_directive`, `popmeta_directive` — pragma
    ///   directives don't surface as `Directive` variants on the
    ///   typed-AST side (the parser also rejects them today, so
    ///   they produce parse errors and the skip-on-errors guard
    ///   triggers).
    /// - `options_and_includes` — option / include / plugin lines
    ///   live on separate `ParseResult` collections, not on
    ///   `.directives`.
    /// - `hash_tag_col0_with_quote`, `hash_comment_after_mid_file_bom`:
    ///   a column-0 `#tag` and a mid-file BOM are parse errors, so the
    ///   skip-on-errors guard triggers. They exist for the line-ending
    ///   state machine's lexer-agreement test (#2775), not the round-trip
    ///   body.
    /// - `emacs_directive_mid_line_with_quote`: a `#+` after a header's
    ///   first token is a parse error, as in beancount (only `;` starts a
    ///   comment mid-line, #2802), so the skip-on-errors guard triggers. It
    ///   exists for the state machine's lexer-agreement test on a mid-line
    ///   `#+` with an unbalanced `"` after it, not the round-trip body.
    /// - `unterminated_quote`, `unterminated_quote_backslash_newline`,
    ///   `unterminated_quote_backslash_newline_later_quote`: an
    ///   unterminated quote is a parse error by design (#2788), so the
    ///   skip-on-errors guard triggers. They exist for the state machine's
    ///   lexer-agreement test on a quote the lexer cuts at its own line
    ///   (#2803), not the round-trip body.
    ///
    /// Note: `comment_containing_quote` DOES exercise the body: it is
    /// paired with a parseable directive, and its comment attaches as
    /// inter-directive trivia under the directive-terminator rule.
    const ROUNDTRIP_KNOWN_ZERO_DIRECTIVE_FIXTURES: usize = 14;

    /// Formatting must not change what the file MEANS.
    ///
    /// The idempotence matrix next door checks that formatting twice equals
    /// formatting once. That property cannot see data loss: dropping a note's
    /// tags is perfectly idempotent, and it passed for as long as the bug
    /// lived (#2184). Stability is not fidelity.
    ///
    /// So: parse, format, parse again, and compare the directive models. Spans
    /// move and are not compared; everything the model holds must survive.
    ///
    /// Known blind spot, worth stating so a future reader does not over-trust
    /// this: a model comparison cannot see data the model never held. When the
    /// PARSER drops something, both sides are equally lossy and compare equal.
    /// `balance X 1.00 USD ~ 0.01 EUR` formats to `1.00 ~ 0.01 USD` -- the EUR
    /// is erased from the file -- and this test passes, because the parser
    /// discarded it before either comparison (#2193). That is why the
    /// note-tag test next door also asserts on output TEXT.
    ///
    /// This could not land with #2184: it failed on
    /// `balance_with_arithmetic_and_tolerance`, where the formatter emitted a
    /// balance that no longer parsed. That was a parser inconsistency (#2191),
    /// fixed in the commit this test arrives with -- the harness found it, and
    /// waited for it rather than hiding it behind an allow-list.
    #[test]
    fn formatting_preserves_the_parsed_directives() {
        let mut checked = 0;
        for (name, src) in IDEMPOTENCE_MATRIX {
            let before = crate::parse(src);
            if !before.errors.is_empty() {
                continue; // error fixtures pin diagnostics, not round-trips
            }
            let formatted = format_source(src);
            let after = crate::parse(&formatted);

            assert!(
                after.errors.is_empty(),
                "{name}: formatter produced output that no longer parses: {:?}\n{formatted}",
                after.errors,
            );
            let b: Vec<_> = before.directives.iter().map(|d| &d.value).collect();
            let a: Vec<_> = after.directives.iter().map(|d| &d.value).collect();
            assert_eq!(
                b, a,
                "{name}: formatting changed the directives it parsed from\n\
                 --- source ---\n{src}\n--- formatted ---\n{formatted}",
            );
            checked += 1;
        }
        // A matrix that stopped yielding clean fixtures would make every
        // assertion above vacuous.
        // 37 of 42 round-trip today; the rest are error fixtures. The floor
        // is just under that rather than a round number a third of the way
        // down: at `> 20` a change that made ten fixtures stop parsing would
        // slip through, and skipping is exactly how this test goes quiet.
        assert!(
            checked >= 35,
            "only {checked} fixtures round-tripped; this test is not covering \
             what it claims to"
        );
    }

    /// Every fixture must survive the TYPED emitter, not just `format_source`.
    ///
    /// `canonicalize_directives` is the path `rledger add`, `rledger extract`
    /// and the FFI `format.entry` endpoints take, and it renders through
    /// `rustledger_core::format::format_directives` -- a different emitter
    /// with its own set of fields it might forget. It forgot a note's and a
    /// document's tags and links, and the fidelity test next door could not
    /// see it because that one exercises `format_source`.
    ///
    /// Same shape as that test, aimed at the other emitter: parse, render,
    /// parse, compare models.
    #[test]
    fn canonicalizing_every_fixture_preserves_the_model() {
        let cfg = rustledger_core::format::FormatConfig::default();
        let mut checked = 0;
        for (name, src) in IDEMPOTENCE_MATRIX {
            let before = crate::parse(src);
            if !before.errors.is_empty() || before.directives.is_empty() {
                continue;
            }
            let ds: Vec<_> = before.directives.iter().map(|d| d.value.clone()).collect();
            let out = match canonicalize_directives(ds.iter(), &cfg) {
                Ok(out) => out,
                // The shim reports a re-parse failure rather than emitting a
                // recoverable subset; that is its contract, not a silent loss.
                Err(e) => panic!("{name}: canonicalize failed: {e:?}"),
            };
            let after = crate::parse(&out);
            assert!(
                after.errors.is_empty(),
                "{name}: typed emitter produced unparsable text: {:?}\n{out}",
                after.errors,
            );
            let a: Vec<_> = after.directives.iter().map(|d| &d.value).collect();
            let b: Vec<_> = ds.iter().collect();
            assert_eq!(
                b, a,
                "{name}: the typed emitter changed the directives\n\
                 --- source ---\n{src}\n--- rendered ---\n{out}",
            );
            checked += 1;
        }
        // Fixtures that parse to no directive at all (comments, options) are
        // skipped above; the floor keeps that from quietly becoming all of them.
        assert!(
            checked >= 30,
            "only {checked} fixtures reached the typed emitter"
        );
    }

    /// A one-letter currency is a token only before a blank, so both
    /// emitters write it with a blank before `,` and `}`. The typed one
    /// (`rustledger_core::format`, `canonicalize_directives`' first pass,
    /// BQL `PRINT`) wrote `{1 G, 2024-01-01}` and `G,H`: its reparse failed
    /// with "invalid token 'G,'". On every shape it now writes text that
    /// reads back to the same directives, and in the form `format_source`
    /// writes.
    #[test]
    fn test_canonicalize_one_letter_currency_reads_back() {
        let src = "2024-01-01 open A:B G ,H ,USD,I \"FIFO\"\n\
                   2024-01-02 * \"t\"\n  A:B  1 X {1 G }\n  A:C\n\
                   2024-01-02 * \"t\"\n  A:B  1 X {1 G , 2024-01-01}\n  A:C\n\
                   2024-01-02 * \"t\"\n  A:B  1 X {1 G , \"label\"}\n  A:C\n\
                   2024-01-02 * \"t\"\n  A:B  1 X {1 G , *}\n  A:C\n\
                   2024-01-02 * \"t\"\n  A:B  1 X {{1 G }}\n  A:C\n\
                   2024-01-02 * \"t\"\n  A:B  1 X {1 # 2 G }\n  A:C\n\
                   2024-01-02 * \"t\"\n  A:B  1 X {1 GG, 2024-01-01}\n  A:C\n\
                   2024-01-02 * \"t\"\n  A:B  1 X @ 1 G\n  A:C\n";
        let parsed = crate::parse(src);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let ds: Vec<_> = parsed.directives.iter().map(|d| d.value.clone()).collect();
        let cfg = rustledger_core::format::FormatConfig::default();
        let out = canonicalize_directives(ds.iter(), &cfg).expect("reparses");
        assert_eq!(out, format_source(src));
        let after = crate::parse(&out);
        assert!(after.errors.is_empty(), "{:?}", after.errors);
        let a: Vec<_> = after.directives.iter().map(|d| &d.value).collect();
        assert_eq!(ds.iter().collect::<Vec<_>>(), a, "{out}");
        // Core's own text, before the canonical pass, reads back too.
        let raw = rustledger_core::format::format_directives(ds.iter(), &cfg);
        assert!(crate::parse(&raw).errors.is_empty(), "{raw}");
        assert!(raw.contains("{1 G , 2024-01-01}"), "{raw}");
        assert!(raw.contains("{{1 G }}"), "{raw}");
        assert!(raw.contains("{1 # 2 G }"), "{raw}");
        assert!(raw.contains("open A:B G ,H ,USD,I"), "{raw}");
    }

    /// The typed-directive emitter must not delete tags either.
    ///
    /// There are TWO live formatters. `format_source` is what `rledger
    /// format` runs; `canonicalize_directives` is what `rledger add`,
    /// `rledger extract` and the FFI `format.entry` endpoints run, and it
    /// synthesizes its intermediate text through
    /// `rustledger_core::format::format_directives`.
    ///
    /// Fixing only the first left the second deleting the same data -- and
    /// deleting MORE of it, since the CST emitter at least kept a document's
    /// tags while the typed one dropped those too. A round-trip through this
    /// shim is what a caller building directives in memory actually gets.
    #[test]
    fn canonicalizing_typed_directives_keeps_tags_and_links() {
        let src = "2024-01-05 note Assets:A \"n\" #ntag ^nlink\n\
                   2024-01-06 document Assets:A \"/x.pdf\" #dtag ^dlink\n\
                   2024-01-07 * \"t\" #ttag ^tlink\n\
                  \x20 Assets:A  1 USD\n\
                  \x20 Equity:O\n";
        let parsed = crate::parse(src);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let directives: Vec<_> = parsed.directives.iter().map(|d| d.value.clone()).collect();

        let out = canonicalize_directives(
            directives.iter(),
            &rustledger_core::format::FormatConfig::default(),
        )
        .expect("fixture must canonicalize");

        for marker in ["#ntag", "^nlink", "#dtag", "^dlink", "#ttag", "^tlink"] {
            assert!(
                out.contains(marker),
                "typed emitter dropped {marker}\n{out}"
            );
        }

        // And the text it produced still means the same thing.
        let after = crate::parse(&out);
        assert!(after.errors.is_empty(), "{:?}\n{out}", after.errors);
        let a: Vec<_> = after.directives.iter().map(|d| &d.value).collect();
        let b: Vec<_> = directives.iter().collect();
        assert_eq!(b, a, "canonicalizing changed the directives\n{out}");
    }

    /// Formatting a note must not change what it means.
    ///
    /// The idempotence matrix next door cannot catch this class: dropping a
    /// note's tags is perfectly idempotent, and it passed for as long as
    /// #2184 lived. Stability is not fidelity, so this parses, formats,
    /// parses again, and compares the models.
    ///
    /// Narrower than the matrix tests above on purpose: those compare models,
    /// and a model comparison is satisfied by two equally-empty sides. This
    /// one names the tags it expects in the output TEXT.
    #[test]
    fn formatting_preserves_a_notes_tags_and_links() {
        // A note past the first, after a blank line and after a comment:
        // both attach trivia inside the directive node, which is what broke
        // the equivalent walk in the converter (#2189).
        let src = "2024-01-01 open Assets:A USD\n\
                   \n\
                   2024-01-05 note Assets:A \"first\" #n1 ^l1\n\
                   \n\
                   2024-01-06 note Assets:A \"after blank\" #n2 ^l2\n\
                   ; a comment line\n\
                   2024-01-07 note Assets:A \"after comment\" #n3\n\
                   2024-01-08 note Assets:A \"with meta\" #n4\n\
                  \x20 key: \"v\"\n\
                   \n\
                   2024-01-09 document Assets:A \"/x.pdf\" #d1 ^l3\n";

        let before = crate::parse(src);
        assert!(before.errors.is_empty(), "{:?}", before.errors);
        let formatted = format_source(src);
        let after = crate::parse(&formatted);
        assert!(
            after.errors.is_empty(),
            "formatted output no longer parses: {:?}\n{formatted}",
            after.errors,
        );

        let b: Vec<_> = before.directives.iter().map(|d| &d.value).collect();
        let a: Vec<_> = after.directives.iter().map(|d| &d.value).collect();
        assert_eq!(
            b, a,
            "formatting changed the directives it parsed from\n\
             --- source ---\n{src}\n--- formatted ---\n{formatted}",
        );

        // The model comparison above is NOT sufficient on its own, and this
        // is not a hypothetical: run it against a tree whose CONVERTER also
        // drops these tags (#2189) and both sides come back tagless and
        // equal, while every tag in the file has been deleted. Assert on the
        // formatter's own output text, which is the thing under change here
        // and cannot be satisfied by a matching pair of empty models.
        for tag in ["#n1", "#n2", "#n3", "#n4", "#d1"] {
            assert!(
                formatted.contains(tag),
                "formatter dropped {tag}\n{formatted}"
            );
        }
        for link in ["^l1", "^l2", "^l3"] {
            assert!(
                formatted.contains(link),
                "formatter dropped {link}\n{formatted}"
            );
            // Every one of these is already canonical, so formatting must be a
            // no-op on the text too. Without this the value assertion above
            // would accept any spelling that happens to evaluate the same.
            assert_eq!(formatted, src, "already-canonical input was rewritten");
        }

        // A unary sign binds to its number; a binary one keeps its spaces.
        // Rendering `~ - 0.01` evaluates the same but makes one directive
        // disagree with itself, since the amount renders `-1.00` tight.
        assert_eq!(
            format_source("2024-01-15 balance Assets:C -1.00 ~ -0.01 USD\n"),
            "2024-01-15 balance Assets:C -1.00 ~ -0.01 USD\n",
        );
        assert_eq!(
            format_source("2024-01-15 balance Assets:C 1.00 ~ (-0.005 + 0.015) USD\n"),
            "2024-01-15 balance Assets:C 1.00 ~ (-0.005 + 0.015) USD\n",
        );
    }

    #[test]
    fn idempotence_matrix() {
        // The gofmt invariant in the file rustdoc: f(f(x)) == f(x)
        // on every accepted input. Each fixture below covers one
        // axis of the canonical-form spec; together they exercise
        // every directive kind and every spacing rule shared via
        // write_canonical_token_sequence.
        for (name, src) in IDEMPOTENCE_MATRIX {
            let once = format_source(src);
            let twice = format_source(&once);
            assert_eq!(
                once, twice,
                "idempotence broken on fixture `{name}`\n--- once ---\n{once}\n--- twice ---\n{twice}",
            );
        }
    }

    /// The number-display context (#1766) threads through the
    /// two-pass canonicalize shim: precision pads. Thousands
    /// separators are deliberately absent — canonical ledger text has
    /// none (this canonicalizer strips them by definition, and
    /// `render_number` agrees so direct emitters match the shim).
    #[test]
    fn canonicalize_directives_honors_number_display_context() {
        use rustledger_core::format::FormatConfig;

        let source = "2024-01-15 balance Assets:Bank 1234.5 USD\n";
        let parsed = crate::parse(source);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);

        let mut ctx = rustledger_core::DisplayContext::new();
        ctx.set_fixed_precision("USD", 2);
        ctx.set_render_commas(true);
        let config = FormatConfig {
            number_display: Some(ctx),
            ..FormatConfig::default()
        };
        let out = canonicalize_directives(parsed.directives.iter().map(|d| &d.value), &config)
            .expect("comma-grouped canonical text must survive the reparse");
        // REVERSED from "precision pads, no separators". The shim's second
        // pass now carries the grouping rule, so a context that asks for
        // separators gets them in ledger text — matching beancount, whose
        // `render_commas` is documented to affect its PRINT command. The
        // machine boundary is the parser, and the grammar admits grouped
        // numerals; csv/json (whose consumers have no grammar) are unaffected.
        assert!(
            out.contains("1,234.50 USD"),
            "precision AND grouping both flow through the shim: {out}"
        );

        // And the default config stays byte-faithful to the value's scale.
        let out = canonicalize_directives(
            parsed.directives.iter().map(|d| &d.value),
            &FormatConfig::default(),
        )
        .expect("canonicalizes");
        assert!(out.contains("1234.5 USD"), "own scale preserved: {out}");
    }

    /// Padded COST and PRICE-annotation numbers survive the shim's
    /// pass 2 (the CST re-canonicalization preserves trailing zeros),
    /// and the pass-1 emitter and the shim agree on every rendered
    /// number — the cross-surface drift guard the `render_number` doc
    /// claims (deep review of #1807).
    #[test]
    fn canonicalize_pads_costs_and_prices_and_agrees_with_pass_one() {
        use rustledger_core::format::FormatConfig;

        let source = "2024-01-10 * \"buy\"\n  Assets:Broker  2 AAPL {150 USD} @ 155.5 USD\n  Assets:Cash  -310.00 USD\n";
        let parsed = crate::parse(source);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);

        let mut ctx = rustledger_core::DisplayContext::new();
        ctx.set_fixed_precision("USD", 2);
        let config = FormatConfig {
            number_display: Some(ctx),
            ..FormatConfig::default()
        };

        let pass_one = rustledger_core::format::format_directives(
            parsed.directives.iter().map(|d| &d.value),
            &config,
        );
        let canonical =
            canonicalize_directives(parsed.directives.iter().map(|d| &d.value), &config)
                .expect("padded cost/price text must survive the reparse");

        for padded in ["{150.00 USD}", "@ 155.50 USD"] {
            assert!(
                pass_one.contains(padded),
                "pass-1 emitter pads {padded}: {pass_one}"
            );
            assert!(
                canonical.contains(padded),
                "the shim preserves the padded {padded}: {canonical}"
            );
        }
    }

    #[test]
    fn canonicalize_directives_roundtrips_every_synthesized_directive() {
        // For each canonical-form fixture: parse → take the typed
        // directives → run them through canonicalize_directives →
        // re-parse the canonical text → assert the parser reports
        // zero errors and the directive count is preserved.
        //
        // This is the proper end-to-end test of the two-pass shim
        // the FFI format.entry and rledger add/extract commands all
        // depend on. Without it, a future Directive variant added
        // to rustledger-core without matching coverage in
        // cst::format would silently round-trip to truncated text.
        //
        // Counter + assertion guards against silent-skip: if the
        // guard at the top of the loop ever filters too many
        // fixtures (e.g. a parser regression that drops directives
        // from previously-clean fixtures), the test fails instead
        // of silently passing with zero coverage.
        use rustledger_core::format::FormatConfig;
        let cfg = FormatConfig::default();
        let mut exercised = 0usize;
        for (name, src) in IDEMPOTENCE_MATRIX {
            let parsed = crate::parse(src);
            if parsed.errors.is_empty() && !parsed.directives.is_empty() {
                let dirs: Vec<&rustledger_core::Directive> =
                    parsed.directives.iter().map(|s| &s.value).collect();
                let formatted = super::canonicalize_directives(dirs.iter().copied(), &cfg)
                    .unwrap_or_else(|e| {
                        panic!("canonicalize_directives error on fixture `{name}`: {e}")
                    });
                let reparsed = crate::parse(&formatted);
                assert!(
                    reparsed.errors.is_empty(),
                    "round-trip parse errors on fixture `{name}`:\n--- formatted ---\n{formatted}\n--- errors ---\n{:?}",
                    reparsed.errors,
                );
                assert_eq!(
                    parsed.directives.len(),
                    reparsed.directives.len(),
                    "directive count drifted on fixture `{name}`\n--- formatted ---\n{formatted}",
                );
                exercised += 1;
            }
        }
        let expected = IDEMPOTENCE_MATRIX
            .len()
            .saturating_sub(ROUNDTRIP_KNOWN_ZERO_DIRECTIVE_FIXTURES);
        assert!(
            exercised >= expected,
            "only {exercised} fixtures exercised the round-trip body, \
             expected at least {expected} (= IDEMPOTENCE_MATRIX.len() - \
             {ROUNDTRIP_KNOWN_ZERO_DIRECTIVE_FIXTURES}). A parser \
             regression or a broken fixture is silently dropping coverage."
        );
    }

    /// One [`super::Canonicalizer`] kept across many calls (BQL `PRINT`'s
    /// use: one directive per call, its cache holding every earlier call's
    /// tokens) gives what a fresh [`super::canonicalize_directives`] gives
    /// on each, errors included. Every directive of every fixture goes
    /// through the one canonicalizer, one at a time and then the fixture
    /// whole, so later calls meet tokens and nodes cached by earlier ones.
    #[test]
    fn test_canonicalizer_reused_matches_canonicalize_directives() {
        use rustledger_core::format::FormatConfig;
        let cfg = FormatConfig::default();
        let mut canonicalizer = super::Canonicalizer::new();
        let mut calls = 0usize;
        let mut check = |dirs: &[&rustledger_core::Directive], name: &str| {
            let fresh = super::canonicalize_directives(dirs.iter().copied(), &cfg)
                .map_err(|e| e.to_string());
            let reused = canonicalizer
                .canonicalize(dirs.iter().copied(), &cfg)
                .map_err(|e| e.to_string());
            assert_eq!(reused, fresh, "fixture `{name}`");
            calls += 1;
        };
        for (name, src) in IDEMPOTENCE_MATRIX {
            let parsed = crate::parse(src);
            let dirs: Vec<&rustledger_core::Directive> =
                parsed.directives.iter().map(|s| &s.value).collect();
            for d in &dirs {
                check(&[*d], name);
            }
            check(&dirs, name);
        }
        // A directive the parser cannot read back (`ReparseFailed`), through
        // the same canonicalizer.
        let unreadable = rustledger_core::Directive::Open(rustledger_core::Open::new(
            rustledger_core::naive_date(2024, 1, 1).expect("a date"),
            "not an account",
        ));
        check(&[&unreadable], "an unreadable open");
        assert!(
            super::canonicalize_directives(std::iter::once(&unreadable), &cfg).is_err(),
            "the open reads back"
        );
        assert!(calls > IDEMPOTENCE_MATRIX.len(), "only {calls} calls made");
    }

    /// Regression for Copilot #2 inline review on PR #1284: a
    /// previous `emit_amount_expression` dropped leading unary
    /// signs and parens, flipping the sign on
    /// `2024-01-15 balance Assets:A
    /// -1.00 USD` to `1.00 USD` — silent data corruption (a debit
    /// asserted as a credit). Byte-exact pins on every shape.
    #[test]
    fn balance_price_preserve_leading_unary_and_parens() {
        // Bare leading minus on balance.
        let src = "2024-01-15 balance Assets:A -1.00 USD\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 balance Assets:A -1.00 USD\n"
        );

        // Bare leading minus on price (sign flip would change
        // every quote on the user's commodity).
        let src = "2024-01-15 price USD -1.00 EUR\n";
        assert_eq!(format_source(src), "2024-01-15 price USD -1.00 EUR\n");

        // Leading parenthesized expression. The previous code
        // dropped the `(`, which made the trailing `)` unbalanced
        // AND made the first-CURRENCY scan find the wrong token.
        let src = "2024-01-15 balance Assets:A (1 + 2) USD\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 balance Assets:A (1 + 2) USD\n"
        );

        // Leading minus on a parenthesized arithmetic expression.
        let src = "2024-01-15 balance Assets:A -(1 + 2) USD\n";
        assert_eq!(
            format_source(src),
            "2024-01-15 balance Assets:A -(1 + 2) USD\n"
        );
    }

    /// Regression for Copilot #1 inline review on PR #1284:
    /// `collect_trailing_comment` used `?` on the header-terminating
    /// NEWLINE, silently dropping same-line trailing comments at
    /// EOF when the file had no final newline. The canonical
    /// formatter restores the trailing newline, but the dropped
    /// comment was already gone — a real-world case for editors
    /// that don't insert a trailing newline on save.
    #[test]
    fn trailing_comment_preserved_at_eof_without_newline() {
        let src = "2024-01-15 open Assets:A ; trailing";
        assert_eq!(format_source(src), "2024-01-15 open Assets:A ; trailing\n");
    }

    #[test]
    fn try_format_source_returns_ok_on_clean_input() {
        let src = "2024-01-15 open Assets:Cash\n";
        let out = super::try_format_source(src).expect("clean input should format");
        assert_eq!(out, super::format_source(src));
    }

    /// Trailing comments are written at the end of the line being written
    /// (`Out::end_line_with`), not spliced into finished text: the header's
    /// lands after a multi-line narration's closing quote, each posting's on
    /// its own line, in both line-ending modes, and one directive's comment
    /// never reaches the next directive.
    #[test]
    fn test_format_trailing_comments_written_in_place() {
        let src = "2024-01-01 open Assets:A ; open c\n\
                   2024-01-02 * \"p\" \"line one\nline two\" ; head c\n  \
                   Assets:A  1 USD ; post a\n  Assets:B ; post b\n\
                   2024-01-03 close Assets:A\n";
        let want = "2024-01-01 open Assets:A ; open c\n\
                    2024-01-02 * \"p\" \"line one\nline two\" ; head c\n  \
                    Assets:A  1 USD ; post a\n  Assets:B ; post b\n\
                    2024-01-03 close Assets:A\n";
        let (out, report) = super::__format_source_report(src, GroupingStyle::default());
        assert_eq!(out, want);
        assert_eq!(report.demoted, 0, "{report:?}");
        assert!(!report.kept_whole_file, "{report:?}");
        let crlf = super::format_source_with_options(
            src,
            super::FormatOptions {
                line_ending: super::LineEnding::Crlf,
                ..super::FormatOptions::default()
            },
        );
        // The `\n` inside the narration is the string's own and stays.
        assert_eq!(
            crlf,
            want.replace('\n', "\r\n")
                .replace("line one\r\nline two", "line one\nline two")
        );
    }

    /// A header that ends with its flag, written with CRLF: a letter flag
    /// keeps a space before the `\r` (beancount reads `P\r` as an invalid
    /// token, and the certifier demoted the transaction), a symbol flag
    /// needs none, and LF output keeps no trailing blank. Every case is
    /// certified (no demotion) and a fixed point.
    #[test]
    fn test_format_crlf_bare_flag_header_certifies() {
        let crlf = |src: &str| {
            super::format_certified(
                src,
                None,
                super::FormatOptions {
                    line_ending: super::LineEnding::Crlf,
                    ..super::FormatOptions::default()
                },
            )
        };
        for flag in [
            "P", "S", "T", "C", "U", "R", "M", "*", "!", "#", "&", "?", "%",
        ] {
            for ending in ["\n", "\r\n"] {
                for gap in ["", " "] {
                    let src = format!(
                        "2024-05-12 {flag}{gap}{ending}  Assets:A 1 USD{ending}  Assets:B{ending}"
                    );
                    let letter = flag.chars().all(|c| c.is_ascii_alphabetic());
                    if letter && gap.is_empty() && ending == "\r\n" {
                        // `P\r` is the input's own parse error: kept as written.
                        assert_eq!(crlf(&src).0, src);
                        continue;
                    }
                    let pad = if letter { " " } else { "" };
                    let want =
                        format!("2024-05-12 {flag}{pad}\r\n  Assets:A  1 USD\r\n  Assets:B\r\n");
                    let (out, report) = crlf(&src);
                    assert_eq!(out, want, "{src:?}");
                    assert_eq!(report.demoted, 0, "{src:?}: {report:?}");
                    assert!(!report.kept_whole_file, "{src:?}: {report:?}");
                    assert_eq!(crlf(&out).0, out, "fixed point: {src:?}");
                    // LF output: no trailing blank after the flag.
                    let (lf, report) =
                        super::__format_source_report(&src, GroupingStyle::default());
                    assert_eq!(lf, want.replace(" \r\n", "\r\n").replace("\r\n", "\n"));
                    assert_eq!(report.demoted, 0, "{src:?}: {report:?}");
                }
            }
            // A trailing comment already separates the flag from the `\r`.
            let (out, report) = crlf(&format!(
                "2024-05-12 {flag} ; c\r\n  Assets:A 1 USD\r\n  Assets:B\r\n"
            ));
            assert_eq!(
                out,
                format!("2024-05-12 {flag} ; c\r\n  Assets:A  1 USD\r\n  Assets:B\r\n")
            );
            assert_eq!(report.demoted, 0, "{flag}: {report:?}");
        }
    }

    /// A line that ends in a one-letter currency, written with CRLF, keeps a
    /// blank before the `\r\n`: beancount reads a lone capital as a token
    /// only before a space, a tab or a `\n`, so `G\r` is an invalid token
    /// (bean-check 3.2.3 too). The emitter trimmed the blank of a valid
    /// `G \r\n`, the certifier found the output broken where the input was
    /// clean, and kept the WHOLE file as written: an LSP format request on
    /// such a CRLF document changed nothing. Every case is certified (no
    /// demotion, file not kept whole), a fixed point, and LF output keeps
    /// no trailing blank.
    #[test]
    fn test_format_crlf_keeps_a_blank_after_a_line_final_one_letter_currency() {
        let crlf = |src: &str| {
            super::format_certified(
                src,
                None,
                super::FormatOptions {
                    line_ending: super::LineEnding::Crlf,
                    ..super::FormatOptions::default()
                },
            )
        };
        let cases = [
            (
                "2024-01-01 open  Assets:Cash  G \r\n",
                "2024-01-01 open Assets:Cash G \r\n",
            ),
            (
                "2024-01-01 open Assets:Cash USD , G \r\n",
                "2024-01-01 open Assets:Cash USD,G \r\n",
            ),
            (
                "2024-01-01 open Assets:Cash G , H \r\n",
                "2024-01-01 open Assets:Cash G ,H \r\n",
            ),
            (
                "2024-01-01  commodity G \r\n",
                "2024-01-01 commodity G \r\n",
            ),
            (
                "2024-01-01 balance Assets:Cash  1 G \r\n",
                "2024-01-01 balance Assets:Cash 1 G \r\n",
            ),
            (
                "2024-01-01 price  G 1 G \r\n",
                "2024-01-01 price G 1 G \r\n",
            ),
            (
                "2024-01-01 * \"x\"\r\n  Assets:Cash 1 G \r\n  Assets:Cash  -1 G \r\n",
                "2024-01-01 * \"x\"\r\n  Assets:Cash   1 G \r\n  Assets:Cash  -1 G \r\n",
            ),
            (
                "2024-01-01 * \"x\"\r\n  Assets:Cash   G \r\n  Assets:Cash  -1 G \r\n",
                "2024-01-01 * \"x\"\r\n  Assets:Cash  G \r\n  Assets:Cash  -1 G \r\n",
            ),
            // A trailing comment already separates the currency from the `\r`,
            // and a comment's own text gains no blank.
            (
                "2024-01-01 open Assets:Cash G  ; c\r\n; see G\r\n",
                "2024-01-01 open Assets:Cash G ; c\r\n; see G\r\n",
            ),
            // A capital ending a longer token is no lone capital.
            (
                "2024-01-01 open  Assets:Z USD\r\n",
                "2024-01-01 open Assets:Z USD\r\n",
            ),
        ];
        for (src, want) in cases {
            assert!(
                crate::parse(src).errors.is_empty(),
                "fixture must be clean: {src:?}"
            );
            let (out, report) = crlf(src);
            assert_eq!(out, want, "canonical CRLF form of {src:?}");
            assert!(report.is_clean(), "{src:?}: {report:?}");
            assert!(crate::parse(&out).errors.is_empty(), "{out:?} must parse");
            assert_eq!(crlf(&out).0, out, "fixed point: {src:?}");
            // LF output: no trailing blank after the currency.
            let (lf, report) = super::__format_source_report(src, GroupingStyle::default());
            assert_eq!(lf, want.replace(" \r\n", "\r\n").replace("\r\n", "\n"));
            assert!(report.is_clean(), "LF {src:?}: {report:?}");
        }
    }

    /// A comment after a tag/link continuation line stays on that line
    /// (`  #tag ; c`, as bean-format keeps it). Written on a line of its own
    /// it was a standalone comment where the input had a trailing one, and
    /// the certifier demoted the whole transaction, postings unaligned.
    #[test]
    fn test_format_tag_line_trailing_comment_stays_on_its_line() {
        for (line, want) in [
            ("  #tag ; c", "  #tag ; c"),
            ("  ^link ; c", "  ^link ; c"),
            ("\t#tag\t;c", "  #tag ;c"),
            // Several on one line are still written one per line; the
            // comment follows the last.
            ("  #a ^b ; c", "  #a\n  ^b ; c"),
            ("  #a\n  ^b ; c", "  #a\n  ^b ; c"),
            ("  #a ; c\n  ^b", "  #a ; c\n  ^b"),
            ("  #a\n  ; own line", "  #a\n  ; own line"),
        ] {
            for meta in ["", "\n  key: \"v\""] {
                let src = format!(
                    "2024-01-19 * \"x\"\n{line}{meta}\n  Assets:A 1 USD\n  Assets:Bank -1 USD\n"
                );
                let (out, report) = super::__format_source_report(&src, GroupingStyle::default());
                assert_eq!(
                    out,
                    format!(
                        "2024-01-19 * \"x\"\n{want}{meta}\n  Assets:A      1 USD\n  Assets:Bank  -1 USD\n"
                    ),
                    "{src:?}"
                );
                assert_eq!(report.demoted, 0, "{src:?}: {report:?}");
                assert!(!report.kept_whole_file, "{src:?}: {report:?}");
            }
        }
    }

    /// The CLI's last-file entry gives what `try_format_source_grouped`
    /// gives: it differs only in what it leaves to the process exit.
    #[test]
    fn test_try_format_source_at_exit_matches_try_format_source() {
        for src in [
            "2024-01-01 open   Assets:A\n2024-01-02 *  \"x\"\n  Assets:A   1 USD\n  Assets:B\n",
            "2024-01-01 open Assets:A\n",
            "this is not a directive at all\n",
            "",
        ] {
            assert_eq!(
                super::__try_format_source_grouped_at_exit(src, GroupingStyle::default()),
                super::try_format_source_grouped(src, GroupingStyle::default()),
                "{src:?}"
            );
        }
    }

    #[test]
    fn try_format_source_returns_err_on_parse_error() {
        // Bare `unparsable` text triggers parser errors. The
        // helper must surface them instead of silently emitting
        // canonical text around a broken file.
        let src = "this is not a directive at all\n";
        let err = super::try_format_source(src).expect_err("garbage should error");
        assert!(!err.is_empty(), "errors must not be empty");
    }

    /// `try_format_source` refuses a file with exactly the errors `parse`
    /// reports, in order (it reads the file without the LSP's occurrence
    /// indices, which change nothing else).
    #[test]
    fn test_try_format_source_reports_the_errors_parse_reports() {
        for src in [
            "this is not a directive at all\n",
            "2024-01-01 open Assets:A USD\n2024-01-02 * \"x\"\n  Assets:A 1 USD {\n  Assets:B\n",
            "2024-01-01 open Assets:A\n  bad line\n2024-01-02 close Assets:A ^l\n",
        ] {
            let err = super::try_format_source(src).expect_err(src);
            assert_eq!(err, crate::parse(src).errors, "{src:?}");
        }
    }

    #[test]
    fn canonicalize_directives_directive_count_mismatch_is_reported() {
        // Drive the new DirectiveCountMismatch error variant.
        // Today's Directive variants all round-trip with matching
        // counts, so this test pins the Display rendering of the
        // variant (the user-facing message). The positive-count-
        // match path is exercised by
        // `canonicalize_directives_positive_count_check` below.
        let err = super::CanonicalizeError::DirectiveCountMismatch {
            input: 3,
            reparsed: 2,
        };
        let msg = format!("{err}");
        assert!(msg.contains("3 directive(s)"), "got: {msg}");
        assert!(msg.contains("2 survived"), "got: {msg}");
        assert!(msg.contains("rledger bug"), "got: {msg}");
    }

    /// Single source of truth for the variant → fixture mapping
    /// used by both the compile-time exhaustiveness check
    /// ([`_directive_variant_fixture_coverage`]) and the runtime
    /// semantic check
    /// ([`directive_variant_fixture_names_resolve_in_matrix`]).
    ///
    /// Each tuple is `(VariantName, fixture_name)`. The
    /// `VariantName` half is the string the runtime check uses to
    /// confirm the fixture parses to that variant; the
    /// `fixture_name` half is what the compile-time match returns
    /// for the same variant. A future `Directive::Hedge` variant
    /// only ships with canonical-form coverage if BOTH a new
    /// arm is added to the compile-time match AND a row here
    /// names a fixture that actually produces a `Hedge` on parse.
    const DIRECTIVE_VARIANT_FIXTURE_MAP: &[(&str, &str)] = &[
        ("Transaction", "transaction_with_cost_and_price"),
        ("Balance", "balance_with_arithmetic_and_tolerance"),
        ("Open", "only_directive"),
        ("Close", "close_directive"),
        ("Commodity", "commodity_directive"),
        ("Pad", "pad_directive"),
        ("Event", "event_directive"),
        ("Query", "query_directive"),
        ("Note", "note_directive"),
        ("Document", "document_directive"),
        ("Price", "price_with_thousands_separator"),
        ("Custom", "custom_with_date_value"),
    ];

    /// Lookup helper: variant tag string → fixture name. Used by
    /// the compile-time match below. Panics if the variant is not
    /// in the map (which would be an internal-consistency bug, not
    /// a user-facing case).
    const fn fixture_for_variant(tag: &str) -> &'static str {
        let mut i = 0;
        while i < DIRECTIVE_VARIANT_FIXTURE_MAP.len() {
            let (v, f) = DIRECTIVE_VARIANT_FIXTURE_MAP[i];
            // const_str equality: compare byte slices.
            let v_bytes = v.as_bytes();
            let t_bytes = tag.as_bytes();
            if v_bytes.len() == t_bytes.len() {
                let mut k = 0;
                let mut eq = true;
                while k < v_bytes.len() {
                    if v_bytes[k] != t_bytes[k] {
                        eq = false;
                        break;
                    }
                    k += 1;
                }
                if eq {
                    return f;
                }
            }
            i += 1;
        }
        panic!("DIRECTIVE_VARIANT_FIXTURE_MAP missing entry for variant tag");
    }

    /// Compile-time check that every `rustledger_core::Directive`
    /// variant has at least one source-text fixture in
    /// [`IDEMPOTENCE_MATRIX`] exercising its emit path. The
    /// function NEVER runs — its body is an exhaustive `match` over
    /// the `Directive` enum. Adding a new variant breaks
    /// compilation unless the author adds a match arm referencing
    /// `fixture_for_variant("NewVariantName")`, AND adds a row to
    /// [`DIRECTIVE_VARIANT_FIXTURE_MAP`] naming the fixture. The
    /// runtime test then confirms the fixture parses to a directive
    /// of that variant.
    ///
    /// The non-`Directive` pragma-style directives (Pushtag,
    /// Poptag, Pushmeta, Popmeta, options, includes, plugins)
    /// don't appear in the typed `Directive` enum; they're covered
    /// by separate fixtures whose names map directly into
    /// `IDEMPOTENCE_MATRIX`.
    #[allow(dead_code)]
    fn _directive_variant_fixture_coverage(d: &rustledger_core::Directive) -> &'static str {
        match d {
            rustledger_core::Directive::Transaction(_) => fixture_for_variant("Transaction"),
            rustledger_core::Directive::Balance(_) => fixture_for_variant("Balance"),
            rustledger_core::Directive::Open(_) => fixture_for_variant("Open"),
            rustledger_core::Directive::Close(_) => fixture_for_variant("Close"),
            rustledger_core::Directive::Commodity(_) => fixture_for_variant("Commodity"),
            rustledger_core::Directive::Pad(_) => fixture_for_variant("Pad"),
            rustledger_core::Directive::Event(_) => fixture_for_variant("Event"),
            rustledger_core::Directive::Query(_) => fixture_for_variant("Query"),
            rustledger_core::Directive::Note(_) => fixture_for_variant("Note"),
            rustledger_core::Directive::Document(_) => fixture_for_variant("Document"),
            rustledger_core::Directive::Price(_) => fixture_for_variant("Price"),
            rustledger_core::Directive::Custom(_) => fixture_for_variant("Custom"),
        }
    }

    #[test]
    fn directive_variant_fixture_names_resolve_in_matrix() {
        // Runtime mirror of the compile-time match above:
        //
        //   (1) every fixture name appears in IDEMPOTENCE_MATRIX;
        //   (2) parsing that fixture produces AT LEAST one
        //       directive of the variant the map row names.
        //
        // Without check (2) the compile-time match is satisfied by
        // any fixture-name string — a future contributor adding
        // a row `("Hedge", "only_comment")` would compile, the
        // lookup would resolve, and Hedge would ship with zero
        // canonical-form coverage. The semantic check rejects that
        // by parsing the named fixture and inspecting the
        // directive variant.
        use rustledger_core::Directive;
        fn matches_variant(d: &Directive, expected: &str) -> bool {
            matches!(
                (d, expected),
                (Directive::Transaction(_), "Transaction")
                    | (Directive::Balance(_), "Balance")
                    | (Directive::Open(_), "Open")
                    | (Directive::Close(_), "Close")
                    | (Directive::Commodity(_), "Commodity")
                    | (Directive::Pad(_), "Pad")
                    | (Directive::Event(_), "Event")
                    | (Directive::Query(_), "Query")
                    | (Directive::Note(_), "Note")
                    | (Directive::Document(_), "Document")
                    | (Directive::Price(_), "Price")
                    | (Directive::Custom(_), "Custom")
            )
        }
        for (variant, name) in DIRECTIVE_VARIANT_FIXTURE_MAP {
            let (_, src) = IDEMPOTENCE_MATRIX
                .iter()
                .find(|(n, _)| *n == *name)
                .unwrap_or_else(|| {
                    panic!(
                        "fixture `{name}` is named by \
                     DIRECTIVE_VARIANT_FIXTURE_MAP but missing from \
                     IDEMPOTENCE_MATRIX"
                    )
                });
            let parsed = crate::parse(src);
            let found = parsed
                .directives
                .iter()
                .any(|s| matches_variant(&s.value, variant));
            assert!(
                found,
                "fixture `{name}` is mapped to `Directive::{variant}` by \
                 DIRECTIVE_VARIANT_FIXTURE_MAP, but parsing it produced \
                 no directive of that variant (got {:?}). This silently \
                 leaves the variant without canonical-form coverage.",
                parsed
                    .directives
                    .iter()
                    .map(|s| std::mem::discriminant(&s.value))
                    .collect::<Vec<_>>()
            );
        }
    }

    /// Coverage-mirror check: every `matrix_name` half of the
    /// `MIRROR_PAIRS` table in the file-pair integration test
    /// (`crates/rustledger-parser/tests/format_compat.rs`) must
    /// exist as an entry in [`IDEMPOTENCE_MATRIX`]. The
    /// integration test asserts the symmetric half (every
    /// `file_pair_name` exists as a directory under `cases/`).
    /// Together the two checks guarantee that retiring a
    /// bug-class fixture from EITHER side forces an edit to
    /// `MIRROR_PAIRS` - which surfaces in review and prevents
    /// the silent one-sided drop the README's "two audience" split
    /// design would otherwise admit.
    ///
    /// Hand-maintained copy of the matrix half of the table.
    /// Editing `MIRROR_PAIRS` in the integration test requires
    /// editing this list too; the test below fires otherwise.
    #[test]
    fn idempotence_matrix_mirrors_format_compat_pairs() {
        const MIRROR_PAIRS_MATRIX_HALF: &[&str] = &[
            "balance_leading_unary_minus",
            "balance_leading_parenthesized_expression",
            "price_leading_unary_minus",
            "cost_spec_with_negative",
            "cost_spec_with_comma_and_date",
            "transaction_with_per_unit_plus_total_cost",
            "metadata_unary_minus",
            "metadata_arithmetic",
            "non_latin_account_name",
            "posting_with_trailing_comment",
            "multiline_note_string",
            "comment_containing_quote",
            "transaction_with_tags_and_links",
            "custom_with_date_value",
            "options_and_includes",
            "balance_assertion_with_meta",
            "crlf_input",
        ];
        let matrix_names: std::collections::BTreeSet<&str> =
            IDEMPOTENCE_MATRIX.iter().map(|(name, _)| *name).collect();
        let missing: Vec<&&str> = MIRROR_PAIRS_MATRIX_HALF
            .iter()
            .filter(|name| !matrix_names.contains(*name))
            .collect();
        assert!(
            missing.is_empty(),
            "IDEMPOTENCE_MATRIX is missing the matrix-half of MIRROR_PAIRS: {missing:?}. \
             Either re-add the entry to IDEMPOTENCE_MATRIX, or edit MIRROR_PAIRS in \
             tests/format_compat.rs to retire the pair from BOTH sides.",
        );
    }

    #[test]
    fn canonicalize_directives_positive_count_check() {
        // Pin the success path of the count check: pass a real
        // multi-directive input through canonicalize_directives and
        // assert that the output round-trips to the SAME directive
        // count. Without this test, a regression that always
        // returned CountMismatch (e.g. `==` instead of `!=` on the
        // count comparison) would be caught only on production
        // calls, not in CI. Together with the Display test above,
        // this gives coverage of both arms of the count guard.
        use rustledger_core::format::FormatConfig;
        let cfg = FormatConfig::default();
        let src = "2024-01-01 open Assets:Cash\n2024-01-02 open Assets:Bank\n2024-01-03 close Assets:Cash\n";
        let parsed = crate::parse(src);
        assert_eq!(
            parsed.directives.len(),
            3,
            "fixture must parse to 3 directives"
        );
        let dirs: Vec<&rustledger_core::Directive> =
            parsed.directives.iter().map(|s| &s.value).collect();
        let formatted = super::canonicalize_directives(dirs.iter().copied(), &cfg)
            .expect("canonicalize_directives should succeed on this input");
        let reparsed = crate::parse(&formatted);
        assert_eq!(
            reparsed.directives.len(),
            3,
            "count check accepted but round-trip dropped directives: {formatted}"
        );
    }

    // ---- format_node_range -----------------------------------------

    /// Parse `source` via the same pipeline `format_source` uses
    /// so the resulting `SyntaxNode`'s `TextRange`s are in the
    /// same byte frame `format_node_range`'s `range` argument
    /// is expected to use (post-BOM-strip).
    /// Returns the syntax node + the BOM-stripped source text so
    /// tests can compute byte offsets by `.find()`.
    fn parse_for_range(source: &str) -> (crate::SyntaxNode, String) {
        let (stripped, _bom) = crate::bom::strip_leading(source);
        let sf = SourceFile::parse(stripped);
        (sf.syntax().clone(), stripped.to_string())
    }

    fn ts(n: usize) -> rowan::TextSize {
        rowan::TextSize::try_from(n).expect("offset fits TextSize")
    }

    /// For any selection covering the whole file, the result text
    /// equals `format_node(node)`. Pins the round-trip invariant
    /// the design rests on: range formatting is the whole-file
    /// formatter restricted to a range, not a parallel canonical
    /// form.
    #[test]
    fn format_node_range_full_range_matches_format_node() {
        let source = "\
2024-01-01 open Assets:Bank USD
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
2024-01-31 close Assets:Bank
";
        let (node, src) = parse_for_range(source);
        let full = rowan::TextRange::new(ts(0), ts(src.len()));
        let (snap, formatted) =
            format_node_range(&node, full).expect("full range must include all directives");
        assert_eq!(
            snap,
            rowan::TextRange::new(ts(0), ts(src.len())),
            "snap range should be the whole file's textual span"
        );
        assert_eq!(formatted, format_node(&node));
    }

    /// The whole-file range matches `format_node` with top-level comments
    /// too: a trailing comment, consecutive comments, and a comment-only file
    /// gained a blank line on the range path before #2838.
    #[test]
    fn format_node_range_full_range_matches_format_node_with_comments() {
        for source in [
            "2024-01-01 open Assets:A\n; c\n",
            "; c\n; d\n",
            "; c\n",
            "; c\n2024-01-01 open Assets:A\n; d\n",
        ] {
            let (node, src) = parse_for_range(source);
            let full = rowan::TextRange::new(ts(0), ts(src.len()));
            let (_, formatted) = format_node_range(&node, full).expect("a range over the file");
            assert_eq!(formatted, format_node(&node), "{source:?}");
        }
    }

    /// A selection that hits only inter-directive whitespace
    /// (no directive intersected, no top-level comment
    /// intersected) returns `None` — the caller surfaces this
    /// as an empty `Vec<TextEdit>`.
    #[test]
    fn format_node_range_trivia_only_returns_none() {
        // The phase-2.0 Directive-Terminator Rule puts every
        // inter-directive blank line on the next directive's
        // leading trivia, so any byte index between two
        // directives is INSIDE the next directive's text_range.
        // The only way to reach a truly trivia-only selection
        // is a source that has no directives at all (file is
        // pure whitespace). That is the case worth pinning —
        // the LSP handler maps `None` to an empty
        // `Vec<TextEdit>`, which is exactly the right "nothing
        // to format" response for a whitespace-only buffer.
        let (empty, _) = parse_for_range("\n\n\n");
        let sel = rowan::TextRange::new(ts(0), ts(3));
        assert!(format_node_range(&empty, sel).is_none());
    }

    /// Selecting only the first directive's content (the
    /// transaction) snaps to that directive and the second
    /// directive is left out of both the snap and the output.
    #[test]
    fn format_node_range_single_directive() {
        let source = "\
2024-01-01 open Assets:Bank USD
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
";
        let (node, src) = parse_for_range(source);
        // Position the selection inside the `open` line. Use
        // the byte offset of the word `open` so the test is
        // robust to whitespace changes in the fixture.
        let open_byte = src.find("open").expect("fixture contains 'open'");
        let sel = rowan::TextRange::new(ts(open_byte), ts(open_byte + "open".len()));
        let (snap, formatted) = format_node_range(&node, sel).expect("intersects 1 directive");

        // Snap should start at byte 0 (the open directive's
        // text_range starts at the file's start) and end at
        // the open directive's terminating newline.
        let open_end = src.find('\n').expect("first directive has terminator") + 1;
        assert_eq!(snap.start(), ts(0));
        assert_eq!(snap.end(), ts(open_end));
        // Output is exactly the open directive's canonical form
        // + its `\n` terminator. No second-directive content.
        assert_eq!(formatted, "2024-01-01 open Assets:Bank USD\n");
    }

    /// Multi-directive selection: the author's inter-directive
    /// blank lines are preserved (a blank stays a blank; grouped
    /// stays grouped), matching whole-file formatting (#1325).
    #[test]
    fn format_node_range_multi_directive_preserves_blank_lines() {
        // #1325: range formatting preserves the author's inter-directive
        // blank lines, identically to whole-file formatting. A source
        // with a blank between the two directives keeps it...
        let spaced = "\
2024-01-01 open Assets:Bank USD

2024-01-31 close Assets:Bank
";
        let (node, src) = parse_for_range(spaced);
        let sel = rowan::TextRange::new(ts(0), ts(src.len()));
        let (snap, formatted) = format_node_range(&node, sel).expect("intersects 2 directives");
        assert_eq!(snap, rowan::TextRange::new(ts(0), ts(src.len())));
        assert_eq!(formatted, spaced, "the blank separator must be preserved");

        // ...and a grouped source (no blank) stays grouped, rather than
        // having a separator inserted.
        let grouped = "\
2024-01-01 open Assets:Bank USD
2024-01-31 close Assets:Bank
";
        let (node2, src2) = parse_for_range(grouped);
        let sel2 = rowan::TextRange::new(ts(0), ts(src2.len()));
        let (_, formatted2) = format_node_range(&node2, sel2).expect("intersects 2 directives");
        assert_eq!(formatted2, grouped, "grouped directives must stay grouped");
    }

    #[test]
    fn format_node_range_first_directive_in_snap_keeps_leading_blank() {
        // Regression (Copilot review of #1325): when the selection
        // covers only the SECOND directive, its predecessor sits outside
        // the snap, but the blank line between them is the second
        // directive's leading trivia and therefore inside the snapped
        // range. Range formatting must re-emit it, not silently delete
        // the blank line above the selection.
        let source = "2024-01-01 open Assets:Bank USD\n\n2024-01-31 close Assets:Bank\n";
        let (node, src) = parse_for_range(source);
        // Cursor inside the second (close) directive only.
        let close_byte = src.find("close").expect("fixture has 'close'");
        let cursor = rowan::TextRange::new(ts(close_byte), ts(close_byte));
        let (snap, formatted) = format_node_range(&node, cursor).expect("intersects close");
        // The leading blank is preserved in the replacement text...
        assert_eq!(formatted, "\n2024-01-31 close Assets:Bank\n");
        // ...so applying the edit leaves the blank line intact.
        let mut result = src;
        result.replace_range(
            usize::from(snap.start())..usize::from(snap.end()),
            &formatted,
        );
        assert_eq!(
            result, source,
            "range-formatting the second directive must not delete the blank above it"
        );
    }

    /// Cursor-only (zero-width) selection inside a directive
    /// snaps to that directive. The cursor convention: inside
    /// or at the directive's start byte counts as inside;
    /// boundary at the directive's end belongs to the next
    /// child.
    #[test]
    fn format_node_range_cursor_inside_directive() {
        let source = "\
2024-01-01 open Assets:Bank USD
2024-01-31 close Assets:Bank
";
        let (node, src) = parse_for_range(source);
        // Cursor on the `c` of `close` (line 2 of the fixture).
        let close_byte = src.find("close").expect("fixture has 'close'");
        let cursor = rowan::TextRange::new(ts(close_byte), ts(close_byte));
        let (snap, formatted) = format_node_range(&node, cursor).expect("intersects close");
        // Snap starts at the close directive's text_range start.
        // Per Directive-Terminator Rule the second directive
        // OWNS the leading inter-directive trivia — so snap
        // starts immediately after the first directive's
        // terminator newline.
        let close_dir_start = src
            .find("\n2024-01-31")
            .map(|n| n + 1)
            .expect("close directive starts on its own line");
        assert_eq!(snap.start(), ts(close_dir_start));
        assert_eq!(snap.end(), ts(src.len()));
        assert_eq!(formatted, "2024-01-31 close Assets:Bank\n");
    }

    /// Cursor exactly at the start of a directive snaps to
    /// that directive (start-boundary inclusion rule).
    #[test]
    fn format_node_range_cursor_at_directive_start_includes_directive() {
        let source = "\
2024-01-01 open Assets:Bank USD
2024-01-31 close Assets:Bank
";
        let (node, _src) = parse_for_range(source);
        // Cursor at byte 0 = start of first directive.
        let cursor = rowan::TextRange::new(ts(0), ts(0));
        let (_snap, formatted) = format_node_range(&node, cursor).expect("intersects open");
        // Only the OPEN should be formatted, not the close.
        assert!(formatted.starts_with("2024-01-01 open"));
        assert!(!formatted.contains("close"));
    }

    /// Selection containing a top-level standalone comment
    /// (file-leading or between-directive comment that the
    /// trivia attachment policy puts on `SOURCE_FILE`) includes
    /// the comment in both the snap and the output.
    #[test]
    fn format_node_range_includes_top_level_comments() {
        let source = "\
; header
2024-01-01 open Assets:Bank USD
";
        let (node, src) = parse_for_range(source);
        let sel = rowan::TextRange::new(ts(0), ts(src.len()));
        let (snap, formatted) = format_node_range(&node, sel).expect("intersects both");
        assert_eq!(snap, rowan::TextRange::new(ts(0), ts(src.len())));
        // Header comment, then directive on the next line. No
        // canonical blank between a file-level comment group
        // and a directive (matches format_node's policy).
        assert_eq!(formatted, "; header\n2024-01-01 open Assets:Bank USD\n");
    }

    /// #2506: range formatting keeps the blank lines around comments that
    /// whole-file formatting keeps, so the two cannot disagree.
    #[test]
    fn format_node_range_keeps_blank_lines_around_comments() {
        let source = ";; lead\n\n2024-01-01 open Assets:A\n\n; mid\n\n2024-01-02 open Assets:B\n";
        let (node, src) = parse_for_range(source);
        let sel = rowan::TextRange::new(ts(0), ts(src.len()));
        let (_, formatted) = format_node_range(&node, sel).expect("intersects");
        assert_eq!(formatted, source);
        // Selecting only the second directive keeps the blank lines of its
        // leading trivia (above and below the comment).
        let start = source.find("2024-01-02").unwrap();
        let sel = rowan::TextRange::new(ts(start), ts(start + 1));
        let (snap, formatted) = format_node_range(&node, sel).expect("intersects");
        let mut applied = source.to_string();
        applied.replace_range(
            usize::from(snap.start())..usize::from(snap.end()),
            &formatted,
        );
        assert_eq!(applied, source, "range edit must not delete blank lines");
    }

    /// A selection that lands entirely inside an `ERROR_NODE`
    /// (no Directive intersected) returns None. Matches
    /// `format_node`'s policy of skipping `ERROR_NODE` children
    /// at the top level.
    #[test]
    fn format_node_range_error_node_only_returns_none() {
        // `}}}` at top level isn't a directive — the parser
        // wraps it in an ERROR_NODE.
        let source = "}}}\n";
        let (node, src) = parse_for_range(source);
        let sel = rowan::TextRange::new(ts(0), ts(src.len()));
        assert!(format_node_range(&node, sel).is_none());
    }

    /// Past-EOF selection still works: the snap clamps to the
    /// last child that intersects within the file. (rowan's
    /// `TextRange` is bounded by usize but `format_node_range`
    /// doesn't validate `range` against file length — bytes past
    /// EOF can never intersect any child, so the rule is
    /// degenerate but well-defined.)
    #[test]
    fn format_node_range_past_eof_clamps() {
        let source = "2024-01-01 open Assets:Bank USD\n";
        let (node, src) = parse_for_range(source);
        let past_eof = rowan::TextRange::new(ts(src.len()), ts(src.len() + 1000));
        // The cursor / range is past EOF — no child intersects.
        assert!(format_node_range(&node, past_eof).is_none());
        // But a range that STRADDLES EOF still snaps to the
        // last intersecting directive.
        let straddle = rowan::TextRange::new(ts(0), ts(src.len() + 1000));
        let (snap, formatted) = format_node_range(&node, straddle).expect("intersects open");
        assert_eq!(snap, rowan::TextRange::new(ts(0), ts(src.len())));
        assert_eq!(formatted, "2024-01-01 open Assets:Bank USD\n");
    }

    /// A cursor inside a posting (sub-directive position) snaps
    /// up to the enclosing transaction — the design pins
    /// "round to top-level directive boundaries, no finer."
    #[test]
    fn format_node_range_cursor_in_posting_snaps_to_transaction() {
        let source = "\
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
";
        let (node, src) = parse_for_range(source);
        // Position the cursor on the `B` of `Bank` in the
        // first posting.
        let bank_byte = src.find("Bank").expect("fixture has Bank");
        let cursor = rowan::TextRange::new(ts(bank_byte), ts(bank_byte));
        let (snap, _formatted) = format_node_range(&node, cursor).expect("intersects transaction");
        // Snap covers the WHOLE transaction (start of file
        // through final posting's newline).
        assert_eq!(snap.start(), ts(0));
        assert_eq!(snap.end(), ts(src.len()));
    }

    /// Selection straddling an `ERROR_NODE` between two valid
    /// directives: snap range would cover the union (including
    /// `ERROR_NODE` bytes), so `format_node_range` returns
    /// `None` instead of silently deleting the error content.
    ///
    /// This is the deliberate divergence from `format_node`'s
    /// whole-file policy. `format_source(broken_source)` does
    /// drop `ERROR_NODE` content — but that path's callers
    /// (`rledger format` CLI, FFI `format.entry`) opt into
    /// content loss by invoking the canonical-form pipeline. The
    /// per-handler LSP `textDocument/rangeFormatting` path has no
    /// such opt-in, so it refuses to delete user content the
    /// parser couldn't classify. See the function's rustdoc for
    /// the per-handler asymmetry rationale.
    #[test]
    fn format_node_range_bails_when_snap_covers_error_node() {
        let source = "\
2024-01-01 open Assets:Bank USD
}}}garbage{{{
2024-01-31 close Assets:Bank
";
        let (node, src) = parse_for_range(source);
        let sel = rowan::TextRange::new(ts(0), ts(src.len()));
        assert!(
            format_node_range(&node, sel).is_none(),
            "selection covering both directives + ERROR_NODE between them must bail \
             to avoid silently deleting the garbage line — got Some output",
        );
    }

    /// Selection that intersects only the FIRST valid directive
    /// in a broken file (no `ERROR_NODE` byte in the snap range)
    /// still formats. Pins that the `ERROR_NODE` bail is precisely
    /// scoped to the snap range, not to "the file has any
    /// `ERROR_NODE` at all".
    #[test]
    fn format_node_range_formats_directive_when_snap_does_not_cover_error_node() {
        let source = "\
2024-01-01 open Assets:Bank USD
}}}garbage{{{
2024-01-31 close Assets:Bank
";
        let (node, src) = parse_for_range(source);
        // Selection covers ONLY the open directive (first line +
        // its terminator). The ERROR_NODE on line 1 sits at byte
        // offset == open_end (length of first line including \n)
        // onward, OUTSIDE the snap range.
        let open_end = src.find('\n').expect("first directive has newline") + 1;
        let sel = rowan::TextRange::new(ts(0), ts(open_end));
        let (snap, formatted) =
            format_node_range(&node, sel).expect("selection covers only the open");
        assert_eq!(snap.start(), ts(0));
        assert_eq!(snap.end(), ts(open_end));
        assert_eq!(formatted, "2024-01-01 open Assets:Bank USD\n");
    }

    /// `format_node_with_alignment(node, compute_alignment(sf))` is
    /// byte-identical to `format_node(node)`. Pins the cache
    /// contract: passing the correct alignment is a pure
    /// optimization, NOT a behavior change.
    #[test]
    fn format_node_equals_format_node_with_alignment() {
        let fixtures: &[(&str, &str)] = &[
            ("empty", ""),
            ("open only", "2024-01-01 open Assets:Bank USD\n"),
            (
                "single txn",
                "\
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
",
            ),
            (
                "multi txn varying widths",
                "\
2024-01-15 * \"A\"
  Assets:Bank  -5.00 USD
  Expenses:Food
2024-02-15 * \"B\"
  Assets:Investment:Long:Path  -123456.78 USD
  Expenses:Tax  100.00 USD
",
            ),
        ];
        for (label, source) in fixtures {
            let (node, _src) = parse_for_range(source);
            let source_file = SourceFile::cast(node.clone()).unwrap();
            let alignment = compute_alignment(&source_file, GroupingStyle::default());
            assert_eq!(
                format_node(&node),
                format_node_with_alignment(&node, alignment),
                "format_node_with_alignment must match format_node for {label}",
            );
        }
    }

    /// `format_node_range_with_alignment(node, range, compute_alignment(sf))`
    /// matches `format_node_range(node, range)` byte-identically.
    /// Same shape as the previous test, for the range path.
    #[test]
    fn format_node_range_matches_format_node_range_with_alignment() {
        let source = "\
2024-01-15 * \"A\"
  Assets:Bank  -5.00 USD
  Expenses:Food
2024-02-15 * \"B\"
  Assets:Investment:Long:Path  -123456.78 USD
  Expenses:Tax  100.00 USD
";
        let (node, src) = parse_for_range(source);
        let source_file = SourceFile::cast(node.clone()).unwrap();
        let alignment = compute_alignment(&source_file, GroupingStyle::default());
        // Pin the equivalence on three ranges: whole file,
        // cursor inside the first transaction, cursor inside the
        // second.
        let sels = [
            rowan::TextRange::new(ts(0), ts(src.len())),
            rowan::TextRange::new(ts(0), ts(10)),
            rowan::TextRange::new(ts(src.len() - 10), ts(src.len())),
        ];
        for sel in sels {
            let uncached = format_node_range(&node, sel);
            let cached = format_node_range_with_alignment(&node, sel, alignment);
            assert_eq!(
                uncached, cached,
                "format_node_range_with_alignment must match \
                 format_node_range for range {sel:?}",
            );
        }
    }

    /// The cached [`crate::ParseResult::alignment`] value matches what
    /// `format_node` would compute on the parsed tree. End-to-end
    /// regression: an LSP caller passing `parse_result.alignment()`
    /// to `format_node_with_alignment` produces the same output
    /// as the bare `format_node` (uncached path).
    #[test]
    fn parse_result_alignment_drives_identical_format_output() {
        let source = "\
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
";
        let parse_result = crate::parse(source);
        let node = parse_result.syntax_node();
        assert_eq!(
            format_node(&node),
            format_node_with_alignment(&node, parse_result.alignment()),
            "ParseResult::alignment must drive identical format output to format_node",
        );
    }

    /// `format_source_with_parsed(parse(s), s) == format_source(s)`
    /// byte-identical across a representative fixture set including
    /// CRLF and BOM-prefixed sources. This is the load-bearing
    /// equivalence for the LSP `format_document` / FFI
    /// `format.source` / WASM `ParsedLedger::format` migrations:
    /// they swap `format_source(source)` for
    /// `format_source_with_parsed(parse_result, source)` on the
    /// assumption that the two produce the same output. Without
    /// this test, a future converter or formatter change that
    /// silently diverged the two paths would break canonical-form
    /// expectations in production.
    #[test]
    fn format_source_with_parsed_matches_format_source() {
        let fixtures: &[(&str, &str)] = &[
            ("empty", ""),
            ("comment only", "; hello\n"),
            (
                "single transaction LF",
                "\
2024-01-15 * \"Coffee\"
  Assets:Bank  -5.00 USD
  Expenses:Food
",
            ),
            (
                "multi transaction varying widths LF",
                "\
2024-01-15 * \"A\"
  Assets:Bank  -5.00 USD
  Expenses:Food
2024-02-15 * \"B\"
  Assets:Investment:Long:Path  -123456.78 USD
  Expenses:Tax  100.00 USD
",
            ),
            (
                "arithmetic amounts LF",
                "\
2024-01-15 * \"Split\"
  Assets:Bank  -10.00 + 5.00 USD
  Expenses:Misc
",
            ),
            (
                "CRLF source",
                "2024-01-15 * \"Coffee\"\r\n  Assets:Bank  -5.00 USD\r\n  Expenses:Food\r\n",
            ),
            ("BOM-prefixed", "\u{FEFF}2024-01-01 open Assets:Bank USD\n"),
            // BOM + CRLF — Windows-authored ledger with a BOM
            // prefix. `format_source` BOM-strips + CRLF→LF
            // normalizes before parsing. The cache path consumes
            // a CST that's BOM-stripped but NOT CRLF-normalized.
            // Byte-identity holds because the formatter rebuilds
            // canonical output from typed values (no trivia
            // passthrough).
            (
                "BOM + CRLF combination",
                "\u{FEFF}2024-01-15 * \"Coffee\"\r\n  Assets:Bank  -5.00 USD\r\n  Expenses:Food\r\n",
            ),
            // Parse-error file — exercises the fallback. Without
            // the `errors.is_empty()` guard, the cache path would
            // emit text for ERROR_NODE-wrapped content while
            // `format_source` would drop those bytes; identity
            // would fail. The fallback delegates to
            // `format_source(source)` so identity holds.
            (
                "parse errors (exercises fallback)",
                "2024-01-15 * \"x\"\n  Assets:Bank  -5.00 USD\n}}}garbage\n",
            ),
            // Bare-`\r` (classic Mac) line terminators: the lexer
            // does not end a line at a bare `\r`, so the CST sees
            // broken syntax and the file is copied as written on
            // both paths.
            (
                "bare CR line terminators (exercises fallback)",
                "2024-01-01 open Assets:Bank USD\r2024-01-02 open Assets:Cash USD\r",
            ),
        ];
        for (label, source) in fixtures {
            let parse_result = crate::parse(source);
            let baseline = format_source(source);
            let cached = format_source_with_parsed(&parse_result, source);
            assert_eq!(
                cached, baseline,
                "format_source_with_parsed must match format_source for {label}: \
                 baseline {baseline:?}, cached {cached:?}",
            );
        }
    }

    /// Mismatched-pair safety: in debug builds, passing a
    /// length-mismatched `(parse_result, source)` pair panics via
    /// the `debug_assert_eq!`. Release builds silently emit text
    /// for the wrong buffer — pairing the two arguments is the
    /// caller's responsibility, per this function's rustdoc.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "source` whose length doesn't match")]
    fn format_source_with_parsed_panics_on_length_mismatch() {
        let parse_result = crate::parse("2024-01-01 open Assets:Bank USD\n");
        // Different length — debug_assert fires.
        let _ = format_source_with_parsed(&parse_result, "different");
    }

    /// A grouping style imposes separators, and the alignment pre-pass measures
    /// the GROUPED width — so the currency column still lines up.
    ///
    /// They agree because `compute_alignment` and the emitters are handed the
    /// SAME `GroupingStyle`. Measuring under one style and emitting under
    /// another is the mismatch that would reproduce #1290, which is why the two
    /// entry points that could express it are crate-private and every public
    /// one either measures its own alignment or is fixed to the default style.
    #[test]
    fn grouped_formatting_aligns_and_is_idempotent() {
        let src = "\
2020-01-02 * \"mixed magnitudes\"
  Assets:Bank                        1234567.89 USD
  Assets:VeryLongAccountName:Nested       12.00 USD
  Income:Sales                      -1234579.89 USD
";
        let grouped = format_source_grouped(src, grouped_style(&all_commas()));
        assert!(
            grouped.contains("1,234,567.89") && grouped.contains("-1,234,579.89"),
            "grouping must be imposed regardless of the source form:\n{grouped}"
        );
        // Currency column uniform => every ` USD` starts at the same column.
        let cols: Vec<usize> = grouped
            .lines()
            .filter(|l| l.contains(" USD"))
            .map(|l| l.find("USD").expect("USD"))
            .collect();
        assert!(
            cols.windows(2).all(|w| w[0] == w[1]),
            "currency column must stay uniform under grouping: {cols:?}\n{grouped}"
        );
        assert_eq!(
            format_source_grouped(&grouped, grouped_style(&all_commas())),
            grouped,
            "grouped formatting must be idempotent"
        );
    }

    /// Grouping is a TOTAL rewrite, not a preserve: it converges from either
    /// direction, so a file whose numerals are inconsistent still normalizes.
    /// That is the property `preserve` would have given up.
    #[test]
    fn grouping_converges_from_either_direction() {
        let mixed = "\
2020-01-02 * \"inconsistent source\"
  Assets:A  1,234,567.89 USD
  Assets:B     -1234567.89 USD
";
        let on = format_source_grouped(mixed, grouped_style(&all_commas()));
        assert_eq!(on.matches(',').count(), 4, "both numerals grouped:\n{on}");
        let off = format_source_grouped(mixed, GroupingStyle::default());
        assert!(!off.contains(','), "both numerals bare:\n{off}");
        // And each is a fixed point of its own rule.
        assert_eq!(format_source_grouped(&on, grouped_style(&all_commas())), on);
        assert_eq!(format_source_grouped(&off, GroupingStyle::default()), off);
    }

    /// The default entry point is untouched: every existing caller, and every
    /// ledger that has not opted in, gets byte-identical output.
    #[test]
    fn default_formatting_still_strips_separators() {
        let src = "2020-01-02 balance Assets:A  1,234.50 USD\n";
        assert_eq!(
            format_source(src),
            "2020-01-02 balance Assets:A 1234.50 USD\n"
        );
        assert_eq!(
            format_source(src),
            format_source_grouped(src, GroupingStyle::default())
        );
    }

    /// Grouped output must re-parse to the SAME values — the formatter may not
    /// emit text its own lexer rejects. Groups are three digits because that is
    /// all `(\d{1,3}(,\d{3})*|\d+)` admits.
    #[test]
    fn grouped_output_reparses_to_the_same_values() {
        for n in [
            "1",
            "12",
            "123",
            "1234",
            "1234567",
            "1234567.891",
            "0.5",
            "1000000",
        ] {
            let src = format!("2020-01-02 balance Assets:A  {n} USD\n");
            let grouped = format_source_grouped(&src, grouped_style(&all_commas()));
            let reparsed = crate::parse(&grouped);
            assert!(
                reparsed.errors.is_empty(),
                "grouped `{n}` -> `{}` must re-parse: {:?}",
                grouped.trim(),
                reparsed.errors
            );
            // And round-trips to the identical value.
            let before = crate::parse(&src);
            let val = |r: &crate::ParseResult| match &r.directives[0].value {
                rustledger_core::Directive::Balance(b) => b.amount.number,
                _ => panic!("balance"),
            };
            assert_eq!(val(&before), val(&reparsed), "value changed for `{n}`");
        }
    }

    /// A ledger-wide context used by the grouping tests.
    fn all_commas() -> rustledger_core::DisplayContext {
        let mut c = rustledger_core::DisplayContext::new();
        c.set_render_commas(true);
        c
    }

    fn grouped_style(ctx: &rustledger_core::DisplayContext) -> GroupingStyle<'_> {
        GroupingStyle::from_context(ctx)
    }

    /// A commodity may opt OUT of the ledger-wide default, so a 4000:1 currency
    /// can be grouped without also grouping two-digit USD amounts — the reason
    /// a single global boolean was not enough (#1892).
    #[test]
    fn grouping_is_resolved_per_commodity() {
        let mut ctx = rustledger_core::DisplayContext::new();
        ctx.set_render_commas(true);
        ctx.set_render_commas_for("USD", false);

        let src = "\
2020-01-02 * \"two currencies\"
  Assets:Local   1234567.89 IQD
  Assets:Dollars 1234567.89 USD
";
        let out = format_source_grouped(src, GroupingStyle::from_context(&ctx));
        assert!(
            out.contains("1,234,567.89 IQD"),
            "the ledger default applies to IQD:\n{out}"
        );
        assert!(
            out.contains("1234567.89 USD") && !out.contains("1,234,567.89 USD"),
            "USD opted out and must stay bare:\n{out}"
        );
    }

    /// The inverse: grouping declared on ONE commodity while the ledger default
    /// is off. This is the shape a user with a single hyperinflated currency
    /// actually wants.
    #[test]
    fn a_single_commodity_can_opt_in() {
        let mut ctx = rustledger_core::DisplayContext::new();
        ctx.set_render_commas_for("IQD", true);

        let src = "\
2020-01-02 * \"two currencies\"
  Assets:Local   1234567.89 IQD
  Assets:Dollars 1234567.89 USD
";
        let out = format_source_grouped(src, GroupingStyle::from_context(&ctx));
        assert!(out.contains("1,234,567.89 IQD"), "IQD opted in:\n{out}");
        assert!(
            out.contains("1234567.89 USD") && !out.contains("1,234,567.89 USD"),
            "USD keeps the (off) default:\n{out}"
        );
    }

    /// A context that groups nothing must produce the no-lookup style, so the
    /// overwhelming majority of ledgers pay nothing per numeral.
    #[test]
    fn a_context_that_groups_nothing_yields_the_default_style() {
        let mut ctx = rustledger_core::DisplayContext::new();
        ctx.set_fixed_precision("USD", 2);
        ctx.set_render_commas_for("USD", false);
        assert!(!ctx.renders_any_commas());
        let src = "2020-01-02 balance Assets:A  1234.50 USD\n";
        assert_eq!(
            format_source_grouped(src, GroupingStyle::from_context(&ctx)),
            format_source(src),
            "no declared grouping must be byte-identical to the default path"
        );
    }

    /// Formatting must not change what a balance ASSERTS.
    ///
    /// The tolerance is an expression: `~ 0.005 + 0.005 USD` and
    /// `~ 0.005 * 2 USD` both mean 0.010. `balance_tolerance` kept only the
    /// first NUMBER and rewrote them as `~ 0.005 USD`, halving the tolerance.
    /// The output reparsed cleanly and asserted something else, so `rledger
    /// format` could turn a passing ledger into a failing one with nothing to
    /// show for it -- the same truncation #1944 fixed in the parser and left
    /// standing here.
    ///
    /// Asserted on the parsed TOLERANCE VALUE rather than the text, because a
    /// text comparison would pass on any spelling that happens to round-trip
    /// while still meaning something new.
    #[test]
    fn formatting_preserves_the_tolerance_value() {
        for (src, want) in [
            ("2024-01-15 balance Assets:C 1.00 ~ 0.01 USD\n", "0.01"),
            (
                "2024-01-15 balance Assets:C 1.00 ~ 0.005 + 0.005 USD\n",
                "0.010",
            ),
            (
                "2024-01-15 balance Assets:C 1.00 ~ (0.005 + 0.005) USD\n",
                "0.010",
            ),
            (
                "2024-01-15 balance Assets:C 1.00 ~ 0.005 * 2 USD\n",
                "0.010",
            ),
            // main dropped this MINUS entirely, so `~ -0.01` formatted to
            // `~ 0.01` -- a second changed value in the same function.
            ("2024-01-15 balance Assets:C 1.00 ~ -0.01 USD\n", "-0.01"),
            (
                "2024-01-15 balance Assets:C 1.00 ~ 0.02 - 0.01 USD\n",
                "0.01",
            ),
            (
                "2024-01-15 balance Assets:C 1.00 ~ -0.005 + 0.015 USD\n",
                "0.010",
            ),
        ] {
            let tolerance = |text: &str| {
                crate::parse(text)
                    .directives
                    .iter()
                    .find_map(|d| match &d.value {
                        rustledger_core::Directive::Balance(b) => Some(b.tolerance()),
                        _ => None,
                    })
                    .flatten()
                    .map(|t| t.to_string())
            };
            assert_eq!(
                tolerance(src).as_deref(),
                Some(want),
                "fixture itself must parse to {want}: {src}"
            );
            let formatted = format_source(src);
            assert_eq!(
                tolerance(&formatted).as_deref(),
                Some(want),
                "formatting changed the asserted tolerance\n  {src}  -> {formatted}"
            );
            // Every one of these is already canonical, so formatting must be a
            // no-op on the TEXT too. Without this the value assertions accept
            // any spelling that happens to evaluate the same -- and one did:
            // rendering a unary minus as `~ - 0.01` keeps the value and makes
            // the directive disagree with itself, since the amount on the same
            // line renders `-1.00` tight.
            assert_eq!(formatted, src, "already-canonical input was rewritten");
        }
    }

    /// `format` must not duplicate a balance tolerance.
    ///
    /// `emit_amount_expression` ran from the first NUMBER to the first
    /// CURRENCY, which SWALLOWED the `~ tolerance` clause; `emit_balance` then
    /// emitted it again via `balance_tolerance`. So
    /// `balance Assets:A 0.00 ~ 1234.5 USD` was rewritten as
    /// `... 0.00 ~ 1234.5 USD ~ 1234.5 USD` — stable across reformats, but
    /// almost certainly not valid beancount, whose balance grammar takes at
    /// most one tolerance. `--check` reported the ORIGINAL as unformatted, so a
    /// CI gate pushed users into the corrupted form.
    ///
    /// Pre-existing on main; unrelated to grouping.
    #[test]
    fn balance_tolerance_is_emitted_exactly_once() {
        for (src, want) in [
            (
                "2020-01-04 balance Assets:A 0.00 ~ 1234.5 USD\n",
                "2020-01-04 balance Assets:A 0.00 ~ 1234.5 USD\n",
            ),
            // No tolerance: unchanged.
            (
                "2020-01-04 balance Assets:A 1234.50 USD\n",
                "2020-01-04 balance Assets:A 1234.50 USD\n",
            ),
            // Arithmetic still terminates at the currency, not the tilde.
            (
                "2020-01-04 balance Assets:A (1 + 5) / 2 USD\n",
                "2020-01-04 balance Assets:A (1 + 5) / 2 USD\n",
            ),
        ] {
            let out = format_source(src);
            assert_eq!(out, want, "formatting {src:?}");
            assert_eq!(format_source(&out), out, "not idempotent for {src:?}");
            // And the output must still parse — a formatter may not emit text
            // its own parser rejects.
            assert!(
                crate::parse(&out).errors.is_empty(),
                "output must re-parse: {out}"
            );
        }
    }
}
