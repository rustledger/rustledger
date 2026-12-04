//! Translate `Token` (with `Span`) into `(SyntaxKind, Range<usize>)`.
//!
//! The Logos lexer now emits `Token::Whitespace` as a first-class
//! token (the `#[logos(skip ...)]` attribute was removed as part of
//! the CST migration). The only piece this layer recovers is the
//! leading UTF-8 BOM — `bom::strip_leading` runs before the lexer and
//! discards it, so we re-inject a `BOM` token at offset `0..3` and
//! shift the lexer's spans by the BOM length.
//!
//! Postcondition: for every byte of `source`, exactly one emitted
//! `(SyntaxKind, Range)` entry covers it. Verified by the inline
//! `assert_tiles` cases in this module's `tests` submodule and, at
//! corpus scale, by the byte-round-trip check in
//! `crates/rustledger-parser/tests/cst_baseline.rs`.

use std::ops::Range;

use crate::bom::strip_leading;
use crate::cst::syntax_kind::SyntaxKind;
use crate::logos_lexer::{Token, TokenIter};

const UTF8_BOM_LEN: usize = 3;

/// Pull-based lossless `(SyntaxKind, Range)` stream: the same entries
/// [`lossless_kind_tokens`] returns, one at a time, without the
/// whole-file `Vec`. The structured parser consumes this directly so
/// neither the intermediate `(Token, Span)` vec nor the projected kind
/// vec is ever materialized (issue #2742: together they peaked at
/// ~4.3 GB on a 173 MB ledger).
pub struct KindTokenIter<'src> {
    inner: TokenIter<'src>,
    bom: Option<Range<usize>>,
    offset: usize,
    /// Set by [`Self::new_stripped`] while the source's first token, which
    /// starts with a BOM, is still to come: see there.
    second_bom: bool,
    /// The rest of an invalid token whose first BOM went out as a `BOM`.
    pending: Option<Range<usize>>,
    /// Whether `bom`, `second_bom` or `pending` is set: one test per token
    /// instead of three.
    at_bom: bool,
}

impl<'src> KindTokenIter<'src> {
    /// Stream `(SyntaxKind, Range)` entries for `source`, covering
    /// every byte exactly once (same tiling as
    /// [`lossless_kind_tokens`]).
    pub fn new(source: &'src str) -> Self {
        Self::with_fast(
            source,
            rustledger_core::fast_paths::on(rustledger_core::fast_paths::FastPath::Lexer),
        )
    }

    /// [`Self::new`] with the lexer's first-byte path (`lex_fast`, and
    /// `TokenIter::next_kind` on it) on or off.
    fn with_fast(source: &'src str, fast: bool) -> Self {
        let (lexer_source, had_bom) = strip_leading(source);
        Self {
            inner: TokenIter::with_fast(lexer_source, /* keep_whitespace = */ true, fast),
            bom: had_bom.then_some(0..UTF8_BOM_LEN),
            offset: if had_bom { UTF8_BOM_LEN } else { 0 },
            second_bom: false,
            pending: None,
            at_bom: had_bom,
        }
    }

    /// Stream the entries for `stripped`, a source whose leading BOM the
    /// caller has already stripped. Nothing is stripped again: a BOM at its
    /// start (a second one in the file) is lexed as one at the start of any
    /// later line is, so what follows it lexes as there (`<BOM>;x` is one
    /// invalid token, not a BOM and then a comment line, which reported
    /// nothing).
    ///
    /// The tree still holds that BOM as a `BOM` token of its own, the shape
    /// [`Self::new`] gives a second BOM, which the formatter keys on (it
    /// keeps the file's leading BOM when a `BOM` token follows it). When the
    /// lexer reads more after it into the same invalid token, the rest is
    /// an `ERROR_TOKEN` right after it. The converter reports the `BOM`.
    pub(crate) fn new_stripped(stripped: &'src str) -> Self {
        Self {
            inner: TokenIter::new(stripped, /* keep_whitespace = */ true),
            bom: None,
            offset: 0,
            second_bom: stripped.starts_with(crate::bom::BOM_CHAR),
            pending: None,
            at_bom: stripped.starts_with(crate::bom::BOM_CHAR),
        }
    }
}

impl<'src> KindTokenIter<'src> {
    /// [`Self::new_stripped`] from `from`, the start of a line of
    /// `stripped`: the parallel parse starts a region there. At 0 it is
    /// [`Self::new_stripped`] (a BOM can start only the source).
    pub(crate) fn new_stripped_at(stripped: &'src str, from: usize) -> Self {
        if from == 0 {
            return Self::new_stripped(stripped);
        }
        Self {
            inner: TokenIter::new_at_line_start(stripped, /* keep_whitespace = */ true, from),
            bom: None,
            offset: 0,
            second_bom: false,
            pending: None,
            at_bom: false,
        }
    }

    /// Whether a stream started at `at` with [`Self::new_stripped_at`]
    /// emits what this one emits from there (see
    /// `TokenIter::lexes_whole_from`); `at` is a line start it has lexed
    /// past, outside any BOM token.
    pub(crate) const fn restartable_at(&self, at: usize) -> bool {
        !self.at_bom && self.inner.lexes_whole_from(at)
    }
}

impl Iterator for KindTokenIter<'_> {
    type Item = (SyntaxKind, Range<usize>);

    /// Inline for every token but the file's first BOM, the one a stripped
    /// source starts with, and the rest of an invalid token after it
    /// (`next_bom`), so a consumer's loop runs the lexer's inline fast path
    /// without a call of its own.
    // Always: a plain `#[inline]` left it out of line, a call per token.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        if self.at_bom {
            let item = self.next_bom();
            self.at_bom = self.bom.is_some() || self.pending.is_some() || self.second_bom;
            return item;
        }
        // The common tokens, kind and span only (`TokenIter::next_kind`).
        if let Some((token, span)) = self.inner.next_kind() {
            return Some((
                map_kind(&token),
                span.start + self.offset..span.end + self.offset,
            ));
        }
        let (token, span) = self.inner.next()?;
        Some((
            map_kind(&token),
            span.start + self.offset..span.end + self.offset,
        ))
    }
}

impl KindTokenIter<'_> {
    /// [`Iterator::next`] while a BOM entry, or the rest of the token it
    /// starts, is still to come.
    #[inline(never)]
    fn next_bom(&mut self) -> Option<(SyntaxKind, Range<usize>)> {
        if let Some(bom) = self.bom.take() {
            return Some((SyntaxKind::BOM, bom));
        }
        if let Some(rest) = self.pending.take() {
            return Some((SyntaxKind::ERROR_TOKEN, rest));
        }
        let (token, span) = self.inner.next()?;
        if std::mem::take(&mut self.second_bom) && matches!(token, Token::Error(_)) {
            // The lexer starts a line-start BOM's token at the BOM, so the
            // first token is the BOM's.
            if span.end > UTF8_BOM_LEN {
                self.pending = Some(UTF8_BOM_LEN..span.end);
            }
            return Some((SyntaxKind::BOM, 0..UTF8_BOM_LEN));
        }
        let start = span.start + self.offset;
        let end = span.end + self.offset;
        Some((map_kind(&token), start..end))
    }
}

/// Tokenize `source` losslessly and emit `(SyntaxKind, Range)` entries
/// covering every byte exactly once.
#[must_use]
pub fn lossless_kind_tokens(source: &str) -> Vec<(SyntaxKind, Range<usize>)> {
    // Pre-size (~4 bytes per token) to avoid reallocation churn — profiling
    // flagged this as the 2nd-largest lexer allocation. Capped (like
    // `tokenize_inner`) so a pathological input can't over-reserve. See
    // `crate::logos_lexer::{tokenize_inner, TOKEN_CAPACITY_CAP}`.
    let mut out: Vec<(SyntaxKind, Range<usize>)> =
        Vec::with_capacity((source.len() / 4).min(crate::logos_lexer::TOKEN_CAPACITY_CAP));
    out.extend(KindTokenIter::new(source));
    out
}

/// Verify mode for the lexer's first-byte path (`FastPath::Lexer` in
/// [`rustledger_core::fast_paths`]): `source` lexed with `lex_fast` and
/// without it gives the same tokens, both as the CST path takes them (kinds
/// and spans, through `TokenIter::next_kind`) and with their text. A
/// difference is reported through `rustledger_core::fast_paths::diverged`,
/// with its line.
///
/// A whole-file pass rather than a check per token, so the parse itself
/// pays nothing for verify mode being possible; the loader runs it on each
/// file it parses under `RLEDGER_VERIFY=1`.
#[doc(hidden)]
pub fn verify_lexer(source: &str) {
    use rustledger_core::fast_paths::{FastPath, diverged};
    // One more piece than there are line breaks before `at`.
    let line = |at: usize| {
        source.as_bytes()[..at.min(source.len())]
            .split(|&b| b == b'\n')
            .count()
    };
    let mut fast = KindTokenIter::with_fast(source, true);
    let mut slow = KindTokenIter::with_fast(source, false);
    loop {
        let (a, b) = (fast.next(), slow.next());
        if a != b {
            let at = a
                .as_ref()
                .or(b.as_ref())
                .map_or(source.len(), |(_, r)| r.start);
            diverged(
                FastPath::Lexer,
                format_args!(
                    "the CST tokens differ at line {} (byte {at}): {a:?} with the first-byte \
                     lexer, {b:?} without",
                    line(at)
                ),
            );
        }
        if a.is_none() {
            break;
        }
    }
    let (stripped, had_bom) = strip_leading(source);
    let offset = if had_bom { UTF8_BOM_LEN } else { 0 };
    let mut fast = TokenIter::with_fast(stripped, true, true);
    let mut slow = TokenIter::with_fast(stripped, true, false);
    loop {
        let (a, b) = (fast.next(), slow.next());
        if a != b {
            let at = offset
                + a.as_ref()
                    .or(b.as_ref())
                    .map_or(stripped.len(), |(_, s)| s.start);
            diverged(
                FastPath::Lexer,
                format_args!(
                    "the tokens differ at line {} (byte {at}): {a:?} with the first-byte \
                     lexer, {b:?} without",
                    line(at)
                ),
            );
        }
        if a.is_none() {
            break;
        }
    }
}

/// Map a lexer `Token` variant to its CST `SyntaxKind`. 1:1 mapping;
/// token payloads (`&str` arguments) are not consulted — the CST
/// carries bytes via the range, not via the variant payload.
// Always: it was left out of line, a call per token.
#[allow(clippy::inline_always)]
#[inline(always)]
const fn map_kind(token: &Token<'_>) -> SyntaxKind {
    match token {
        // Literals
        Token::Date(_) => SyntaxKind::DATE,
        Token::Number(_) => SyntaxKind::NUMBER,
        Token::String(_) => SyntaxKind::STRING,
        Token::Account(_) => SyntaxKind::ACCOUNT,
        Token::Currency(_) => SyntaxKind::CURRENCY,
        Token::Tag(_) => SyntaxKind::TAG,
        Token::Link(_) => SyntaxKind::LINK,
        Token::MetaKey(_) => SyntaxKind::META_KEY,
        Token::Flag(_) => SyntaxKind::FLAG,
        Token::True => SyntaxKind::BOOL_TRUE,
        Token::False => SyntaxKind::BOOL_FALSE,
        Token::Null => SyntaxKind::NULL_KW,

        // Keywords
        Token::Txn => SyntaxKind::TXN_KW,
        Token::Balance => SyntaxKind::BALANCE_KW,
        Token::Open => SyntaxKind::OPEN_KW,
        Token::Close => SyntaxKind::CLOSE_KW,
        Token::Commodity => SyntaxKind::COMMODITY_KW,
        Token::Pad => SyntaxKind::PAD_KW,
        Token::Event => SyntaxKind::EVENT_KW,
        Token::Query => SyntaxKind::QUERY_KW,
        Token::Note => SyntaxKind::NOTE_KW,
        Token::Document => SyntaxKind::DOCUMENT_KW,
        Token::Price => SyntaxKind::PRICE_KW,
        Token::Custom => SyntaxKind::CUSTOM_KW,
        Token::Option_ => SyntaxKind::OPTION_KW,
        Token::Include => SyntaxKind::INCLUDE_KW,
        Token::Plugin => SyntaxKind::PLUGIN_KW,
        Token::Pushtag => SyntaxKind::PUSHTAG_KW,
        Token::Poptag => SyntaxKind::POPTAG_KW,
        Token::Pushmeta => SyntaxKind::PUSHMETA_KW,
        Token::Popmeta => SyntaxKind::POPMETA_KW,
        Token::Pending => SyntaxKind::PENDING_KW,

        // Punctuation
        Token::LBrace => SyntaxKind::L_BRACE,
        Token::RBrace => SyntaxKind::R_BRACE,
        Token::LDoubleBrace => SyntaxKind::L_DOUBLE_BRACE,
        Token::RDoubleBrace => SyntaxKind::R_DOUBLE_BRACE,
        Token::LBraceHash => SyntaxKind::L_BRACE_HASH,
        Token::LParen => SyntaxKind::L_PAREN,
        Token::RParen => SyntaxKind::R_PAREN,
        Token::At => SyntaxKind::AT,
        Token::AtAt => SyntaxKind::AT_AT,
        Token::Colon => SyntaxKind::COLON,
        Token::Comma => SyntaxKind::COMMA,
        Token::Tilde => SyntaxKind::TILDE,
        Token::Pipe => SyntaxKind::PIPE,
        Token::Plus => SyntaxKind::PLUS,
        Token::Minus => SyntaxKind::MINUS,
        Token::Star => SyntaxKind::STAR,
        Token::Slash => SyntaxKind::SLASH,
        Token::Hash => SyntaxKind::HASH,

        // Trivia
        Token::Whitespace(_) => SyntaxKind::WHITESPACE,
        Token::CrBlank(_) => SyntaxKind::CR_BLANK,
        Token::Newline => SyntaxKind::NEWLINE,
        Token::Comment(_) => SyntaxKind::COMMENT,
        Token::PercentComment(_) => SyntaxKind::PERCENT_COMMENT,
        Token::Shebang(_) => SyntaxKind::SHEBANG,
        Token::EmacsDirective(_) => SyntaxKind::EMACS_DIRECTIVE,

        // Indent/DeepIndent are post-processing artifacts from the
        // AST-style `tokenize` — they shouldn't appear in the
        // lossless stream because `tokenize_lossless` keeps the raw
        // Whitespace tokens instead of computing indent levels. If
        // one ever does appear, classify it as Whitespace.
        Token::Indent(_) | Token::DeepIndent(_) => SyntaxKind::WHITESPACE,

        // Errors
        Token::Error(_) => SyntaxKind::ERROR_TOKEN,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The lexer with and without its first-byte path agrees on a file with
    /// every kind of line, a leading BOM and a CRLF line: what verify mode
    /// checks of each parsed file.
    #[test]
    fn test_verify_lexer_accepts_the_lexers_tokens() {
        verify_lexer(
            "\u{feff}option \"title\" \"x\"\r\n2024-01-01 open Assets:A USD\n\n2024-01-02 * \"p\" \"n\" #t ^l\n  key: 12.50\n  Assets:A  1,000.00 USD {2 EUR} @ 3 CHF ; c\n  Assets:A\n* heading\n; comment\n2024-01-03 balance Assets:A 0 USD\n",
        );
    }

    /// Tile-and-cover property: emitted ranges cover `[0, source.len())`
    /// with no gaps and no overlaps.
    fn assert_tiles(source: &str, entries: &[(SyntaxKind, Range<usize>)]) {
        let mut cursor = 0usize;
        for (i, (_kind, range)) in entries.iter().enumerate() {
            assert_eq!(
                range.start, cursor,
                "entry {i} starts at {} but cursor is {cursor}",
                range.start,
            );
            assert!(range.end >= range.start, "entry {i}: end < start");
            cursor = range.end;
        }
        assert_eq!(
            cursor,
            source.len(),
            "entries cover {cursor} of {} bytes",
            source.len(),
        );
    }

    #[test]
    fn empty_source() {
        let entries = lossless_kind_tokens("");
        assert!(entries.is_empty());
        assert_tiles("", &entries);
    }

    #[test]
    fn whitespace_only() {
        let source = "    \t  ";
        let entries = lossless_kind_tokens(source);
        assert_tiles(source, &entries);
        assert!(
            entries.iter().all(|(k, _)| *k == SyntaxKind::WHITESPACE),
            "whitespace-only source should produce only WHITESPACE tokens",
        );
    }

    #[test]
    fn bom_recovered_as_first_token() {
        let source = "\u{FEFF}2024-01-01 open Assets:Bank\n";
        let entries = lossless_kind_tokens(source);
        assert_eq!(entries[0].0, SyntaxKind::BOM);
        assert_eq!(entries[0].1, 0..UTF8_BOM_LEN);
        assert_tiles(source, &entries);
    }

    #[test]
    fn directive_tiles_source() {
        let source = "2024-01-01 open Assets:Bank USD\n2024-01-15 * \"Coffee\"\n  Assets:Bank  -5.00 USD\n  Expenses:Food\n";
        let entries = lossless_kind_tokens(source);
        assert_tiles(source, &entries);
        let reconstructed: String = entries.iter().map(|(_, r)| &source[r.clone()]).collect();
        assert_eq!(reconstructed, source);
    }
}
