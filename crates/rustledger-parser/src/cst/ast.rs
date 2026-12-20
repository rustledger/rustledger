//! Typed AST wrappers over the lossless CST.
//!
//! Phase 3 of #1262. The CST (phase 1-2) preserves every byte of
//! the source as an untyped tree of `SyntaxKind` nodes and tokens.
//! This module adds a thin typed layer on top: newtype wrappers
//! around `SyntaxNode` / `SyntaxToken` with `kind()`-gated
//! constructors (`cast`) and structural accessors (`date()`,
//! `account()`, `amount()`, etc.).
//!
//! Two traits anchor the surface:
//!
//! - [`AstNode`]: typed wrapper around a `SyntaxNode`. Each wrapper
//!   pins its expected `SyntaxKind` via `can_cast` and offers
//!   accessors that walk direct children.
//! - [`AstToken`]: typed wrapper around a `SyntaxToken`. Provides
//!   `text()` for the raw bytes; specific token wrappers (`Date`,
//!   `Account`, `Number`, ...) can layer parsing on top.
//!
//! The wrappers are zero-cost — they store a `SyntaxNode` /
//! `SyntaxToken` by value and forward to it. Cloning is cheap
//! (rowan's nodes/tokens are `Arc`-backed). All accessors return
//! `Option<_>` because the CST is lossless: a malformed input
//! still produces a tree, just one with missing children.
//!
//! # Round-trip
//!
//! Every wrapper exposes `syntax()` returning the underlying
//! `SyntaxNode`/`SyntaxToken`, whose `text()` reproduces the
//! original bytes exactly. Typed-AST consumers that want to
//! modify the source can therefore navigate via accessors and
//! splice via raw text ranges.
#![allow(missing_docs)] // Accessors are self-documenting via function name + return type.

use crate::cst::syntax_kind::{SyntaxKind, SyntaxNode, SyntaxToken};

/// Re-export of rowan's `SyntaxText` — a rope view over a
/// `SyntaxNode`'s text without allocation. Returned by
/// [`ErrorNode::text`] so consumers don't need a direct
/// `rowan` dependency.
pub use rowan::SyntaxText;

/// Typed wrapper around a `SyntaxNode` of a specific
/// `SyntaxKind`.
pub trait AstNode: Sized {
    /// Returns true iff `kind` is the wrapper's expected node
    /// kind. Used by `cast` and by enum dispatch.
    fn can_cast(kind: SyntaxKind) -> bool;

    /// Wrap `syntax` if its kind matches; otherwise `None`.
    fn cast(syntax: SyntaxNode) -> Option<Self>;

    /// The underlying CST node. `text()` reproduces the original
    /// bytes; `children()` / `children_with_tokens()` walk the
    /// tree.
    fn syntax(&self) -> &SyntaxNode;
}

/// Typed wrapper around a `SyntaxToken` of a specific
/// `SyntaxKind`. Like [`AstNode`] but for leaf tokens.
pub trait AstToken: Sized {
    fn can_cast(kind: SyntaxKind) -> bool;
    fn cast(token: SyntaxToken) -> Option<Self>;
    fn syntax(&self) -> &SyntaxToken;

    /// The raw token text (borrowed from the green tree, zero
    /// allocation). Tokens are always contiguous, so a `&str`
    /// slice is well-defined.
    fn text(&self) -> &str {
        self.syntax().text()
    }
}

// ---- Helpers --------------------------------------------------

/// The direct-child tokens of `node`, each as its kind, range and text, read
/// from the green node. `children_with_tokens` allocates a red cursor for
/// every child it steps over; this allocates nothing, so an accessor that
/// scans for one token pays for one cursor (the token it returns, through
/// [`token_at`]) instead of one per child, and an accessor that needs only
/// the token's text (the `*_text` accessors the formatter reads) pays for
/// none. Child nodes are skipped, as the red scans this replaces skip them.
fn child_tokens(
    node: &SyntaxNode,
) -> impl Iterator<Item = (SyntaxKind, rowan::TextRange, &str)> + '_ {
    green_tokens(node.green(), node.text_range().start())
}

/// [`child_tokens`] of a green node starting at `start`.
fn green_tokens(
    green: &rowan::GreenNodeData,
    start: rowan::TextSize,
) -> impl Iterator<Item = (SyntaxKind, rowan::TextRange, &str)> + '_ {
    let mut offset = start;
    green.children().filter_map(move |child| {
        let range = rowan::TextRange::at(offset, child.text_len());
        offset = range.end();
        child.into_token().map(|t| {
            (
                <crate::BeancountLanguage as rowan::Language>::kind_from_raw(t.kind()),
                range,
                t.text(),
            )
        })
    })
}

/// The direct-child token of `node` of `kind` at `range` (one that
/// [`child_tokens`] listed). Found by rowan's search of the green children;
/// a zero-length token can share its offset with a neighbor, so a search
/// that lands on another token falls back to the scan.
fn token_at(
    node: &SyntaxNode,
    (kind, range, _): (SyntaxKind, rowan::TextRange, &str),
) -> Option<SyntaxToken> {
    let is_it = move |t: &SyntaxToken| t.kind() == kind && t.text_range() == range;
    node.child_or_token_at_range(range)
        .and_then(rowan::NodeOrToken::into_token)
        .filter(is_it)
        .or_else(|| {
            node.children_with_tokens()
                .filter_map(rowan::NodeOrToken::into_token)
                .find(is_it)
        })
}

/// First direct-child token of `kind` under `node`.
fn first_token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    let found = child_tokens(node).find(|&(k, _, _)| k == kind)?;
    token_at(node, found)
}

/// Nth (0-indexed) direct-child token of `kind` under `node`.
fn nth_token(node: &SyntaxNode, kind: SyntaxKind, n: usize) -> Option<SyntaxToken> {
    let found = child_tokens(node).filter(|&(k, _, _)| k == kind).nth(n)?;
    token_at(node, found)
}

/// A direct-child token read from the green node: its kind and text, without
/// the red cursor a `SyntaxToken` is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct GreenToken<'a> {
    kind: SyntaxKind,
    text: &'a str,
}

impl<'a> GreenToken<'a> {
    pub(crate) const fn kind(self) -> SyntaxKind {
        self.kind
    }

    pub(crate) const fn text(self) -> &'a str {
        self.text
    }
}

/// The direct children of `node`, in order, as `children_with_tokens` lists
/// them: each child node as its red node, each token as a [`GreenToken`].
/// `children_with_tokens` allocates a red cursor for every child; this
/// allocates one per child node only (`children` steps over the tokens in
/// the green node), which is what a walk that reads tokens for their kind
/// and text needs.
pub(crate) fn children_with_green_tokens(
    node: &SyntaxNode,
) -> impl Iterator<Item = rowan::NodeOrToken<SyntaxNode, GreenToken<'_>>> + '_ {
    let mut nodes = node.children();
    node.green()
        .children()
        .filter_map(move |child| match child {
            // The red children are the green child nodes, in the same order.
            rowan::NodeOrToken::Node(_) => nodes.next().map(rowan::NodeOrToken::Node),
            rowan::NodeOrToken::Token(t) => Some(rowan::NodeOrToken::Token(GreenToken {
                kind: <crate::BeancountLanguage as rowan::Language>::kind_from_raw(t.kind()),
                text: t.text(),
            })),
        })
}

/// The direct children of `node`, in order, as `children_with_tokens` lists
/// them, without a red cursor for any of them: each child node as a
/// [`GreenChild`] (its red node made only if asked for), each token as a
/// [`GreenToken`]. For a walk that needs the red node of a few of the child
/// nodes it visits (a transaction's postings, not its metadata entries).
pub(crate) fn green_children(
    node: &SyntaxNode,
) -> impl Iterator<Item = rowan::NodeOrToken<GreenChild<'_>, GreenToken<'_>>> + '_ {
    let mut offset = node.text_range().start();
    node.green().children().map(move |child| {
        let range = rowan::TextRange::at(offset, child.text_len());
        offset = range.end();
        match child {
            rowan::NodeOrToken::Node(green) => rowan::NodeOrToken::Node(GreenChild {
                parent: node,
                green,
                range,
            }),
            rowan::NodeOrToken::Token(t) => rowan::NodeOrToken::Token(GreenToken {
                kind: <crate::BeancountLanguage as rowan::Language>::kind_from_raw(t.kind()),
                text: t.text(),
            }),
        }
    })
}

/// A child node listed by [`green_children`]: its green node, and its red
/// node on demand.
#[derive(Clone, Copy)]
pub(crate) struct GreenChild<'a> {
    parent: &'a SyntaxNode,
    green: &'a rowan::GreenNodeData,
    range: rowan::TextRange,
}

impl<'a> GreenChild<'a> {
    pub(crate) fn kind(self) -> SyntaxKind {
        <crate::BeancountLanguage as rowan::Language>::kind_from_raw(self.green.kind())
    }

    pub(crate) const fn green(self) -> &'a rowan::GreenNodeData {
        self.green
    }

    /// The red node, as `children()` would have made it: found by rowan's
    /// search of the parent's green children by range, or (a zero-length
    /// node can share its offset with a neighbor) by a scan.
    pub(crate) fn red(self) -> Option<SyntaxNode> {
        let is_it =
            |n: &SyntaxNode| n.text_range() == self.range && std::ptr::eq(n.green(), self.green);
        self.parent
            .child_or_token_at_range(self.range)
            .and_then(rowan::NodeOrToken::into_node)
            .filter(is_it)
            .or_else(|| self.parent.children().find(is_it))
    }
}

/// The direct-child tokens of `node`, in order, as [`GreenToken`]s (child
/// nodes skipped, as `children_with_tokens().filter_map(into_token)` skips
/// them), without a red cursor per token.
pub(crate) fn green_child_tokens(node: &SyntaxNode) -> impl Iterator<Item = GreenToken<'_>> + '_ {
    green_node_tokens(node.green())
}

/// [`green_child_tokens`] of a green node.
pub(crate) fn green_node_tokens(
    green: &rowan::GreenNodeData,
) -> impl Iterator<Item = GreenToken<'_>> + '_ {
    green.children().filter_map(|child| {
        child.into_token().map(|t| GreenToken {
            kind: <crate::BeancountLanguage as rowan::Language>::kind_from_raw(t.kind()),
            text: t.text(),
        })
    })
}

/// Whether a token of `kind`, before a transaction's first non-trivia token,
/// is leading trivia rather than the start of its header: blank-line
/// newlines, top-of-directive whitespace, leading comments.
///
/// Comment-trivia covers all four comment kinds — ledger-style `%` comments
/// and org-mode `#!`/`#+` lines are attached as leading trivia by the
/// Directive-Terminator Rule the same way `;` comments are, so a transaction
/// preceded by any of them must skip them too. BOM stays OUT of the skip
/// set: a mid-file BOM in a transaction header is a corruption to surface,
/// not trivia.
const fn is_header_lead(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::WHITESPACE
            | SyntaxKind::CR_BLANK
            | SyntaxKind::NEWLINE
            | SyntaxKind::COMMENT
            | SyntaxKind::PERCENT_COMMENT
            | SyntaxKind::SHEBANG
            | SyntaxKind::EMACS_DIRECTIVE
    )
}

/// All direct-child tokens of `kind` under `node`.
fn tokens_of_kind(node: &SyntaxNode, kind: SyntaxKind) -> impl Iterator<Item = SyntaxToken> + '_ {
    node.children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(move |t| t.kind() == kind)
}

/// First direct-child node castable to `N`, found in the green node (a
/// red walk of the children allocates a cursor for each one it passes) and
/// materialized alone. A search that lands elsewhere (an empty node shares
/// its offset with a neighbor) falls back to the walk.
fn first_child<N: AstNode>(node: &SyntaxNode) -> Option<N> {
    let mut offset = node.text_range().start();
    let found = node.green().children().find_map(|child| {
        let range = rowan::TextRange::at(offset, child.text_len());
        offset = range.end();
        let kind = <crate::BeancountLanguage as rowan::Language>::kind_from_raw(child.kind());
        (child.as_node().is_some() && N::can_cast(kind)).then_some((kind, range))
    });
    let (kind, range) = found?;
    let is_it = move |n: &SyntaxNode| n.kind() == kind && n.text_range() == range;
    node.child_or_token_at_range(range)
        .and_then(rowan::NodeOrToken::into_node)
        .filter(is_it)
        .or_else(|| node.children().find(is_it))
        .and_then(N::cast)
}

/// All direct-child nodes castable to `N`.
fn children<'a, N: AstNode + 'a>(node: &'a SyntaxNode) -> impl Iterator<Item = N> + 'a {
    node.children().filter_map(N::cast)
}

// ---- Macros ---------------------------------------------------

macro_rules! ast_node {
    ($(#[$meta:meta])* $name:ident, $kind:ident) => {
        $(#[$meta])*
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub struct $name(SyntaxNode);

        impl AstNode for $name {
            fn can_cast(kind: SyntaxKind) -> bool {
                kind == SyntaxKind::$kind
            }
            fn cast(syntax: SyntaxNode) -> Option<Self> {
                Self::can_cast(syntax.kind()).then_some(Self(syntax))
            }
            fn syntax(&self) -> &SyntaxNode {
                &self.0
            }
        }
    };
}

macro_rules! ast_token {
    ($(#[$meta:meta])* $name:ident, $kind:ident) => {
        $(#[$meta])*
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub struct $name(SyntaxToken);

        impl AstToken for $name {
            fn can_cast(kind: SyntaxKind) -> bool {
                kind == SyntaxKind::$kind
            }
            fn cast(token: SyntaxToken) -> Option<Self> {
                Self::can_cast(token.kind()).then_some(Self(token))
            }
            fn syntax(&self) -> &SyntaxToken {
                &self.0
            }
        }
    };
}

// ---- Token wrappers -------------------------------------------

ast_token!(
    /// `DATE` token (e.g., `2024-01-15`).
    Date,
    DATE
);
ast_token!(
    /// `ACCOUNT` token (e.g., `Assets:Cash`).
    Account,
    ACCOUNT
);
ast_token!(
    /// `CURRENCY` token (e.g., `USD`).
    CurrencyName,
    CURRENCY
);
ast_token!(
    /// `STRING` literal (e.g., `"Coffee"`). `text()` includes the
    /// surrounding quotes; use `text_unquoted()` for the content.
    StringLit,
    STRING
);

impl StringLit {
    /// String content with surrounding `"` stripped. Returns
    /// `None` if the raw text isn't a well-formed quoted string.
    /// Borrowed from the green tree (zero allocation).
    ///
    /// The result still contains raw escape sequences (e.g. `\"`); use
    /// [`Self::text_decoded`] for the semantic string value.
    pub fn text_unquoted(&self) -> Option<&str> {
        let raw = self.text();
        let bytes = raw.as_bytes();
        if bytes.len() < 2 || bytes[0] != b'"' || bytes[bytes.len() - 1] != b'"' {
            return None;
        }
        Some(&raw[1..raw.len() - 1])
    }

    /// The semantic string value: surrounding quotes stripped and escape
    /// sequences decoded. `\"`→`"`, `\\`→`\`, `\n`→newline, `\t`→tab, `\r`→CR;
    /// an unknown escape drops the backslash (`\x`→`x`), matching Beancount's
    /// lexer. Returns an owned `String` (decoding may shrink the content).
    /// Returns `None` if the raw text isn't a well-formed quoted string.
    pub fn text_decoded(&self) -> Option<String> {
        // Shared text-based decoder (one source of truth for red + green paths).
        super::convert::decode_string_token(self.text())
    }
}

ast_token!(
    /// `NUMBER` token (e.g., `100.00`).
    Number,
    NUMBER
);
ast_token!(
    /// `META_KEY` token (e.g., `note:`). Note the trailing colon
    /// is part of the token; use `text_without_colon()` to strip it.
    MetaKey,
    META_KEY
);

impl MetaKey {
    /// Key name with the trailing `:` stripped. Borrowed from the
    /// green tree (zero allocation).
    pub fn text_without_colon(&self) -> &str {
        let raw = self.text();
        raw.strip_suffix(':').unwrap_or(raw)
    }
}

ast_token!(
    /// `TAG` token (e.g., `#trip`).
    Tag,
    TAG
);
ast_token!(
    /// `LINK` token (e.g., `^expense-123`).
    Link,
    LINK
);
ast_token!(
    /// `BOOL_TRUE` token literal.
    BoolTrue,
    BOOL_TRUE
);
ast_token!(
    /// `BOOL_FALSE` token literal.
    BoolFalse,
    BOOL_FALSE
);

// ---- Heterogeneous flag/sign token wrappers --------------------
//
// These wrap a SyntaxToken whose kind is one of several
// possibilities (a transaction flag may be STAR, PENDING_KW, FLAG
// letter, HASH, TXN_KW, or single-char CURRENCY). We deliberately
// do NOT implement AstToken for them: AstToken::can_cast is
// kind-only, and the CURRENCY case needs a length check (only
// single-character CURRENCY counts as a ticker-letter flag).
// Inherent cast() runs the full check.
//
// Downstream code that needs exhaustive matching should use the
// `kind()` method paired with the dedicated `*FlagKind` enum
// returned by `classify()` (or `Sign::classify()`), which is
// pinned to the same variant set as `cast`.

/// Exhaustive classification of a [`TransactionFlag`] token.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TransactionFlagKind {
    /// `*` token.
    Star,
    /// `!` (the `PENDING_KW` token).
    Pending,
    /// Single-letter `FLAG` token (e.g. `P` from `posti P`).
    Letter,
    /// `#` token.
    Hash,
    /// `txn` keyword.
    Txn,
    /// Single-character `CURRENCY` token used as the
    /// ticker-letter flag.
    CurrencyLetter,
}

/// Typed wrapper for the transaction-header flag token.
///
/// May be `STAR` (`*`), `PENDING_KW` (`!`), `FLAG` (letter),
/// `HASH` (`#`), `TXN_KW` (`txn`), or single-character `CURRENCY`
/// (ticker-letter flag, e.g. `T`). Use [`Self::classify`] for
/// exhaustive `match` ergonomics, or the `is_*` predicates for
/// boolean checks.
///
/// **Note**: [`Self::cast`] is position-AGNOSTIC — it accepts any
/// token of a flag-eligible kind regardless of where it sits in
/// the tree. To get the leading flag of a transaction, use
/// [`Transaction::flag`] (which scopes the search to the
/// pre-content header region).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TransactionFlag {
    token: SyntaxToken,
    classification: TransactionFlagKind,
}

impl TransactionFlag {
    /// Wrap the token if its kind is a valid transaction flag.
    /// For `CURRENCY`, only single-character forms qualify.
    ///
    /// Single source of truth: this match also derives
    /// [`Self::classify`]'s result, so cast + classify cannot
    /// drift.
    pub fn cast(token: SyntaxToken) -> Option<Self> {
        let classification = Self::classify_token(token.kind(), token.text())?;
        Some(Self {
            token,
            classification,
        })
    }

    /// The classification [`Self::cast`] gives a token of `kind` and `text`,
    /// `None` when it is no transaction flag.
    pub(crate) const fn classify_token(
        kind: SyntaxKind,
        text: &str,
    ) -> Option<TransactionFlagKind> {
        Some(match kind {
            SyntaxKind::STAR => TransactionFlagKind::Star,
            SyntaxKind::PENDING_KW => TransactionFlagKind::Pending,
            SyntaxKind::FLAG => TransactionFlagKind::Letter,
            SyntaxKind::HASH => TransactionFlagKind::Hash,
            SyntaxKind::TXN_KW => TransactionFlagKind::Txn,
            SyntaxKind::CURRENCY if text.len() == 1 => TransactionFlagKind::CurrencyLetter,
            _ => return None,
        })
    }

    pub const fn syntax(&self) -> &SyntaxToken {
        &self.token
    }
    pub fn kind(&self) -> SyntaxKind {
        self.token.kind()
    }
    pub fn text(&self) -> &str {
        self.token.text()
    }

    /// Exhaustive classification — pair with a `match` for
    /// compiler-checked coverage of every variant. Cached at
    /// `cast()` time; no runtime panic risk.
    pub const fn classify(&self) -> TransactionFlagKind {
        self.classification
    }

    pub const fn is_star(&self) -> bool {
        matches!(self.classification, TransactionFlagKind::Star)
    }
    pub const fn is_pending(&self) -> bool {
        matches!(self.classification, TransactionFlagKind::Pending)
    }
    pub const fn is_hash(&self) -> bool {
        matches!(self.classification, TransactionFlagKind::Hash)
    }
    pub const fn is_txn(&self) -> bool {
        matches!(self.classification, TransactionFlagKind::Txn)
    }
    pub const fn is_letter_flag(&self) -> bool {
        matches!(self.classification, TransactionFlagKind::Letter)
    }
    pub const fn is_currency_letter(&self) -> bool {
        matches!(self.classification, TransactionFlagKind::CurrencyLetter)
    }
}

/// Exhaustive classification of a [`PostingFlag`] token.
/// Same as [`TransactionFlagKind`] minus `Txn` (postings cannot
/// carry the `txn` keyword).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PostingFlagKind {
    Star,
    Pending,
    Letter,
    Hash,
    CurrencyLetter,
}

/// Typed wrapper for a posting-line flag token. Same as
/// [`TransactionFlag`] minus the `TXN_KW` variant (postings can't
/// carry the `txn` keyword). Use [`Self::classify`] for
/// exhaustive `match` ergonomics.
///
/// **Note**: [`Self::cast`] is position-AGNOSTIC. To get the
/// leading flag of a posting, use [`Posting::flag`] (which
/// scopes the search to the pre-ACCOUNT region of the posting).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PostingFlag {
    token: SyntaxToken,
    classification: PostingFlagKind,
}

impl PostingFlag {
    /// Single source of truth for cast + classify — drift impossible.
    pub fn cast(token: SyntaxToken) -> Option<Self> {
        let classification = Self::classify_token(token.kind(), token.text())?;
        Some(Self {
            token,
            classification,
        })
    }

    /// The classification [`Self::cast`] gives a token of `kind` and `text`,
    /// `None` when it is no posting flag.
    pub(crate) const fn classify_token(kind: SyntaxKind, text: &str) -> Option<PostingFlagKind> {
        Some(match kind {
            SyntaxKind::STAR => PostingFlagKind::Star,
            SyntaxKind::PENDING_KW => PostingFlagKind::Pending,
            SyntaxKind::FLAG => PostingFlagKind::Letter,
            SyntaxKind::HASH => PostingFlagKind::Hash,
            SyntaxKind::CURRENCY if text.len() == 1 => PostingFlagKind::CurrencyLetter,
            _ => return None,
        })
    }

    pub const fn syntax(&self) -> &SyntaxToken {
        &self.token
    }
    pub fn kind(&self) -> SyntaxKind {
        self.token.kind()
    }
    pub fn text(&self) -> &str {
        self.token.text()
    }

    /// Exhaustive classification — cached at `cast()` time;
    /// no runtime panic risk.
    pub const fn classify(&self) -> PostingFlagKind {
        self.classification
    }

    pub const fn is_star(&self) -> bool {
        matches!(self.classification, PostingFlagKind::Star)
    }
    pub const fn is_pending(&self) -> bool {
        matches!(self.classification, PostingFlagKind::Pending)
    }
    pub const fn is_hash(&self) -> bool {
        matches!(self.classification, PostingFlagKind::Hash)
    }
    pub const fn is_letter_flag(&self) -> bool {
        matches!(self.classification, PostingFlagKind::Letter)
    }
    pub const fn is_currency_letter(&self) -> bool {
        matches!(self.classification, PostingFlagKind::CurrencyLetter)
    }
}

/// Typed wrapper for an amount sign token (`PLUS` or `MINUS`).
///
/// `Sign::cast` is a position-AGNOSTIC kind check: it accepts ANY
/// `PLUS` or `MINUS` token, including operator-position signs
/// inside arithmetic (e.g., the `-` in `10 + -5 USD`). To get the
/// LEADING sign of an `Amount`, use [`Amount::sign`] which scopes
/// to the first non-whitespace token of `AMOUNT`. Calling
/// `Sign::cast` on an arbitrary token does not imply the token
/// occupies the leading-sign position.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Sign(SyntaxToken);

impl Sign {
    pub fn cast(token: SyntaxToken) -> Option<Self> {
        matches!(token.kind(), SyntaxKind::PLUS | SyntaxKind::MINUS).then_some(Self(token))
    }
    pub const fn syntax(&self) -> &SyntaxToken {
        &self.0
    }
    pub fn kind(&self) -> SyntaxKind {
        self.0.kind()
    }
    pub fn text(&self) -> &str {
        self.0.text()
    }
    pub fn is_plus(&self) -> bool {
        self.kind() == SyntaxKind::PLUS
    }
    pub fn is_minus(&self) -> bool {
        self.kind() == SyntaxKind::MINUS
    }
}

// ---- Source file root + Directive enum ------------------------

ast_node!(
    /// Root of a parsed Beancount file. `SourceFile::parse(src)` is
    /// the typed-AST entry point — it wraps `parse_structured`.
    SourceFile,
    SOURCE_FILE
);

impl SourceFile {
    /// Parse `source` into a typed source-file tree.
    #[must_use]
    pub fn parse(source: &str) -> Self {
        let node = crate::cst::parser::parse_structured(source);
        // `parse_structured` always produces a SOURCE_FILE root, so this cast is
        // infallible — a parser invariant, not an input-driven path.
        #[allow(clippy::expect_used)]
        let source_file = Self::cast(node).expect("parse_structured always returns a SOURCE_FILE");
        source_file
    }

    /// [`Self::parse`] of a source whose leading BOM the caller has already
    /// stripped (see `parse_structured_stripped`).
    #[must_use]
    pub(crate) fn parse_stripped(stripped: &str) -> Self {
        let node = crate::cst::parser::parse_structured_stripped(stripped);
        #[allow(clippy::expect_used)]
        let source_file = Self::cast(node).expect("parse_structured always returns a SOURCE_FILE");
        source_file
    }

    /// [`Self::parse_stripped`], recording which lines the converter's defect
    /// checks have to read (`cst::line_checks`), with the tree's tokens and
    /// nodes interned in `cache` when given one.
    pub(super) fn parse_stripped_with_checks(
        stripped: &str,
        cache: Option<&mut Option<super::tree_builder::TreeCache>>,
    ) -> (Self, super::line_checks::LineChecks) {
        let mut recorder = super::line_checks::Recorder::new(stripped);
        let node = crate::cst::parser::build_structured_stripped(stripped, &mut recorder, cache);
        // As in `parse`: the builder always produces a SOURCE_FILE root.
        #[allow(clippy::expect_used)]
        let source_file = Self::cast(node).expect("build_structured always returns a SOURCE_FILE");
        (source_file, recorder.finish())
    }

    /// All recognized directives, in source order.
    pub fn directives(&self) -> impl Iterator<Item = Directive> + '_ {
        self.syntax().children().filter_map(Directive::cast)
    }

    /// All `ERROR_NODE` wrappers (unrecognized / malformed lines).
    pub fn errors(&self) -> impl Iterator<Item = ErrorNode> + '_ {
        self.syntax().children().filter_map(ErrorNode::cast)
    }
}

// Sum-type Directive enum + AstNode impl + per-variant struct
// declarations, all derived from a single variant list. The
// macro is the single source of truth for "what directives
// exist": adding a new directive requires editing exactly one
// line. Drift between any of {can_cast, cast, syntax, per-variant
// struct decl, per-variant AstNode impl} is structurally
// impossible.
//
// Per-variant accessor methods (date(), account(), etc.) stay
// in separate `impl SomeDirective { ... }` blocks below.
macro_rules! directive_enum {
    ($($(#[$variant_meta:meta])* $variant:ident($struct:ident, $kind:ident)),* $(,)?) => {
        // Per-variant struct + AstNode impl, formerly emitted via
        // `ast_node!` invocations. Folded into directive_enum! so
        // the variant list is the only source of truth.
        $(
            $(#[$variant_meta])*
            #[derive(Debug, Clone, PartialEq, Eq, Hash)]
            pub struct $struct(SyntaxNode);

            impl AstNode for $struct {
                fn can_cast(kind: SyntaxKind) -> bool {
                    kind == SyntaxKind::$kind
                }
                fn cast(syntax: SyntaxNode) -> Option<Self> {
                    Self::can_cast(syntax.kind()).then_some(Self(syntax))
                }
                fn syntax(&self) -> &SyntaxNode {
                    &self.0
                }
            }
        )*

        /// Sum type over every recognized top-level directive wrapper.
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub enum Directive {
            $($variant($struct),)*
        }

        impl AstNode for Directive {
            fn can_cast(kind: SyntaxKind) -> bool {
                matches!(kind, $(SyntaxKind::$kind)|*)
            }

            fn cast(node: SyntaxNode) -> Option<Self> {
                Some(match node.kind() {
                    $(SyntaxKind::$kind => Self::$variant($struct(node)),)*
                    _ => return None,
                })
            }

            fn syntax(&self) -> &SyntaxNode {
                match self {
                    $(Self::$variant(d) => d.syntax(),)*
                }
            }
        }
    };
}

directive_enum!(
    /// `DATE open ACCOUNT [CURRENCY[,CURRENCY]*] ["BOOKING"]`.
    Open(OpenDirective, OPEN_DIRECTIVE),
    /// `DATE close ACCOUNT`.
    Close(CloseDirective, CLOSE_DIRECTIVE),
    /// `DATE balance ACCOUNT AMOUNT_TOKENS`. Amount stays flat
    /// (phase 2.2c scopes AMOUNT wrapping to POSTING only); walk
    /// `number()` and `currency()` to read it.
    Balance(BalanceDirective, BALANCE_DIRECTIVE),
    /// `DATE pad ACCOUNT_TARGET ACCOUNT_SOURCE`.
    Pad(PadDirective, PAD_DIRECTIVE),
    /// `DATE event "TYPE" "VALUE"`.
    Event(EventDirective, EVENT_DIRECTIVE),
    /// `DATE query "NAME" "QUERY"`.
    Query(QueryDirective, QUERY_DIRECTIVE),
    /// `DATE note ACCOUNT "TEXT"`.
    Note(NoteDirective, NOTE_DIRECTIVE),
    /// `DATE document ACCOUNT "PATH"`.
    Document(DocumentDirective, DOCUMENT_DIRECTIVE),
    /// `DATE price CURRENCY NUMBER CURRENCY`.
    Price(PriceDirective, PRICE_DIRECTIVE),
    /// `DATE commodity CURRENCY`.
    Commodity(CommodityDirective, COMMODITY_DIRECTIVE),
    /// `pushtag #TAG`.
    Pushtag(PushtagDirective, PUSHTAG_DIRECTIVE),
    /// `poptag #TAG`.
    Poptag(PoptagDirective, POPTAG_DIRECTIVE),
    /// `pushmeta KEY: VALUE`.
    Pushmeta(PushmetaDirective, PUSHMETA_DIRECTIVE),
    /// `popmeta KEY:`.
    Popmeta(PopmetaDirective, POPMETA_DIRECTIVE),
    /// `option "KEY" "VALUE"`.
    Option(OptionDirective, OPTION_DIRECTIVE),
    /// `include "PATH"`.
    Include(IncludeDirective, INCLUDE_DIRECTIVE),
    /// `plugin "MODULE" ["CONFIG"]`.
    Plugin(PluginDirective, PLUGIN_DIRECTIVE),
    /// `DATE custom "TYPE" values...`. Heterogeneous value list
    /// stays flat (phase 2.3); walk the raw token sequence
    /// via `syntax().children_with_tokens()`.
    Custom(CustomDirective, CUSTOM_DIRECTIVE),
    /// `DATE FLAG ["PAYEE"] "NARRATION" #TAG... ^LINK...`
    /// followed by indented `POSTING` lines and `META_ENTRY`
    /// sub-lines.
    Transaction(Transaction, TRANSACTION),
);

impl Directive {
    /// Metadata sub-lines attached to this directive (phase 2.2a
    /// `META_ENTRY` wrapping). Every directive wrapper may carry
    /// indented metadata.
    pub fn meta_entries(&self) -> impl Iterator<Item = MetaEntry> + '_ {
        children(self.syntax())
    }
}

ast_node!(
    /// Wrapper for unrecognized / malformed top-level content
    /// (PR 2.4 `ERROR_NODE`). Typed-AST consumers can use this to
    /// surface error regions to users (e.g., LSP diagnostics).
    ErrorNode,
    ERROR_NODE
);

impl ErrorNode {
    /// The raw bytes of the malformed region as a [`SyntaxText`]
    /// rope view. Zero allocation; use `.to_string()` on the
    /// result if you need an owned `String`, or `format!` /
    /// `Display` for direct output.
    #[must_use]
    pub fn text(&self) -> SyntaxText {
        self.syntax().text()
    }
}

// ---- 10 dated single-line directives (PR 2.1a) -----------------
//
// The 19 directive struct declarations + AstNode impls are
// generated by the `directive_enum!` macro invocation above.
// Per-variant accessor methods live in the `impl` blocks below.

impl OpenDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }
    /// Comma-separated currency constraint list (may be empty).
    pub fn currencies(&self) -> impl Iterator<Item = CurrencyName> + '_ {
        tokens_of_kind(self.syntax(), SyntaxKind::CURRENCY).filter_map(CurrencyName::cast)
    }
    /// Optional booking-method string (e.g., `"STRICT"`).
    pub fn booking_method(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
}

impl CloseDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }
}

impl BalanceDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }
    pub fn number(&self) -> Option<Number> {
        first_token(self.syntax(), SyntaxKind::NUMBER).and_then(Number::cast)
    }
    pub fn currency(&self) -> Option<CurrencyName> {
        first_token(self.syntax(), SyntaxKind::CURRENCY).and_then(CurrencyName::cast)
    }
}

impl PadDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn target_account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }
    pub fn source_account(&self) -> Option<Account> {
        nth_token(self.syntax(), SyntaxKind::ACCOUNT, 1).and_then(Account::cast)
    }
}

impl EventDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn event_type(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
    pub fn value(&self) -> Option<StringLit> {
        nth_token(self.syntax(), SyntaxKind::STRING, 1).and_then(StringLit::cast)
    }
}

impl QueryDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn name(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
    pub fn query(&self) -> Option<StringLit> {
        nth_token(self.syntax(), SyntaxKind::STRING, 1).and_then(StringLit::cast)
    }
}

impl NoteDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }
    pub fn text(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
}

impl DocumentDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }
    pub fn path(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
}

impl PriceDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn base_currency(&self) -> Option<CurrencyName> {
        first_token(self.syntax(), SyntaxKind::CURRENCY).and_then(CurrencyName::cast)
    }
    pub fn number(&self) -> Option<Number> {
        first_token(self.syntax(), SyntaxKind::NUMBER).and_then(Number::cast)
    }
    pub fn quote_currency(&self) -> Option<CurrencyName> {
        nth_token(self.syntax(), SyntaxKind::CURRENCY, 1).and_then(CurrencyName::cast)
    }
}

impl CommodityDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    pub fn currency(&self) -> Option<CurrencyName> {
        first_token(self.syntax(), SyntaxKind::CURRENCY).and_then(CurrencyName::cast)
    }
}

// ---- 4 standalone-keyword directives (PR 2.1a) -----------------

impl PushtagDirective {
    pub fn tag(&self) -> Option<Tag> {
        first_token(self.syntax(), SyntaxKind::TAG).and_then(Tag::cast)
    }
}

impl PoptagDirective {
    pub fn tag(&self) -> Option<Tag> {
        first_token(self.syntax(), SyntaxKind::TAG).and_then(Tag::cast)
    }
}

impl PushmetaDirective {
    pub fn key(&self) -> Option<MetaKey> {
        first_token(self.syntax(), SyntaxKind::META_KEY).and_then(MetaKey::cast)
    }
}

impl PopmetaDirective {
    pub fn key(&self) -> Option<MetaKey> {
        first_token(self.syntax(), SyntaxKind::META_KEY).and_then(MetaKey::cast)
    }
}

// ---- 4 edge directives (PR 2.3) --------------------------------

impl OptionDirective {
    pub fn key(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
    pub fn value(&self) -> Option<StringLit> {
        nth_token(self.syntax(), SyntaxKind::STRING, 1).and_then(StringLit::cast)
    }
}

impl IncludeDirective {
    pub fn path(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
}

impl PluginDirective {
    pub fn module(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
    pub fn config(&self) -> Option<StringLit> {
        nth_token(self.syntax(), SyntaxKind::STRING, 1).and_then(StringLit::cast)
    }
}

impl CustomDirective {
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }
    /// The type-name string (always the first `STRING` after the
    /// `custom` keyword).
    pub fn custom_type(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }
}

// ---- TRANSACTION + body sub-nodes ------------------------------

impl Transaction {
    /// Direct-child tokens of TRANSACTION in the header region
    /// only: leading trivia (whitespace, newlines, comments
    /// attached as inter-directive leading trivia per the
    /// Directive-Terminator Rule) is skipped, then tokens are
    /// collected until the first NEWLINE that terminates the
    /// header line. Body content (`POSTING` / `META_ENTRY` nodes;
    /// flat tokens emitted by `emit_transaction_body`'s catch-all
    /// for malformed indented lines) is excluded.
    pub(super) fn header_tokens(&self) -> impl Iterator<Item = SyntaxToken> + '_ {
        self.syntax()
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .skip_while(|t| is_header_lead(t.kind()))
            .take_while(|t| t.kind() != SyntaxKind::NEWLINE)
    }

    /// [`Self::header_tokens`] as kinds, ranges and texts, read from the green
    /// node ([`child_tokens`]): the accessors below scan the header for one
    /// token and materialize only that one ([`token_at`]), or none for the
    /// `*_text` forms.
    fn header_kinds(&self) -> impl Iterator<Item = (SyntaxKind, rowan::TextRange, &str)> + '_ {
        child_tokens(self.syntax())
            .skip_while(|&(k, _, _)| is_header_lead(k))
            .take_while(|&(k, _, _)| k != SyntaxKind::NEWLINE)
    }

    pub fn date(&self) -> Option<Date> {
        // DATE is in the header, so first_token over the whole node
        // is fine — but for symmetry, scope to header_tokens.
        let found = self
            .header_kinds()
            .find(|&(k, _, _)| k == SyntaxKind::DATE)?;
        token_at(self.syntax(), found).and_then(Date::cast)
    }

    /// The text of [`Self::date`], read without materializing the token.
    pub(crate) fn date_text(&self) -> Option<&str> {
        self.header_kinds()
            .find(|&(k, _, _)| k == SyntaxKind::DATE)
            .map(|(_, _, text)| text)
    }

    /// Transaction flag token. May be `STAR` (`*`), `PENDING_KW`
    /// (`!`), `FLAG` letter, `HASH` (`#`), `TXN_KW`
    /// (the `txn` keyword), single-char `CURRENCY` (ticker-letter
    /// flag), or absent (a header starting with a `STRING`, which is a
    /// syntax error, #2905).
    ///
    /// Scoped to the flag-position region (between `DATE` and the
    /// first `STRING`/`TAG`/`LINK`) so a stray trailing
    /// single-char `CURRENCY` after the narration is NOT
    /// misclassified as a flag.
    pub fn flag(&self) -> Option<TransactionFlag> {
        let (found, _) = self.flag_found()?;
        token_at(self.syntax(), found).and_then(TransactionFlag::cast)
    }

    /// [`Self::flag`]'s classification and text, read without materializing
    /// the token.
    pub(crate) fn flag_text(&self) -> Option<(TransactionFlagKind, &str)> {
        self.flag_found().map(|((_, _, text), kind)| (kind, text))
    }

    /// The flag token [`Self::flag`] returns, found in the green node:
    /// `TransactionFlag::classify_token` decides (a `CURRENCY` qualifies by
    /// its text); whitespace never does.
    fn flag_found(&self) -> Option<((SyntaxKind, rowan::TextRange, &str), TransactionFlagKind)> {
        self.header_kinds()
            .take_while(|&(k, _, _)| {
                !matches!(k, SyntaxKind::STRING | SyntaxKind::TAG | SyntaxKind::LINK)
            })
            .filter(|&(k, _, _)| k != SyntaxKind::WHITESPACE)
            .find_map(|found| {
                TransactionFlag::classify_token(found.0, found.2).map(|kind| (found, kind))
            })
    }

    /// All `STRING` tokens in the header, in source order.
    ///
    /// Scoped to the header (tokens before the terminating
    /// `NEWLINE`), so `STRING` tokens emitted into TRANSACTION by
    /// `emit_transaction_body`'s catch-all for malformed indented
    /// body lines are excluded.
    ///
    /// The 2-string convention (`"payee" "narration"`) is the
    /// canonical form; [`Self::payee`] and [`Self::narration`]
    /// follow it, with the slot rule of #2932. For 3+ strings (malformed but
    /// losslessly parsed), use this method to surface every
    /// header string.
    pub fn strings(&self) -> impl Iterator<Item = StringLit> + '_ {
        self.header_tokens()
            .filter(|t| t.kind() == SyntaxKind::STRING)
            .filter_map(StringLit::cast)
    }

    /// Which header strings are the payee and the narration, by the shared
    /// slot rule [`super::txn_header::header_strings`] (#2932), the one the
    /// directive converters use too.
    pub(super) fn string_slots(&self) -> super::txn_header::HeaderStrings {
        super::txn_header::header_strings(self.header_kinds().map(|(k, _, _)| k))
    }

    /// The payee string, if the header has one.
    ///
    /// `Some(first)` for the canonical `"payee" "narration"` pair, and
    /// `Some(only)` for a lone string right after the flag followed by an
    /// invalid token (`* "p" <bad>`), which kept it in the payee's place
    /// (#2932). `None` for no string, a lone narration, or 3+ strings, which
    /// are ambiguous: use [`Self::strings`] for lossless access.
    pub fn payee(&self) -> Option<StringLit> {
        self.payee_and_narration().0
    }

    /// The narration string. `Some(only)` for a single header string in
    /// the narration's place and `Some(last)` for the `"payee" "narration"`
    /// pair. `None` for no string, a lone payee (see [`Self::payee`]), or 3+
    /// strings: use [`Self::strings`] for lossless access on malformed
    /// headers.
    pub fn narration(&self) -> Option<StringLit> {
        self.payee_and_narration().1
    }

    /// [`Self::payee`] and [`Self::narration`] together: the slot rule reads
    /// the header's kinds from the green node, and only the strings it
    /// picks are materialized. The formatter asks for both on every
    /// transaction it writes.
    pub fn payee_and_narration(&self) -> (Option<StringLit>, Option<StringLit>) {
        let (payee, narration) = self.payee_and_narration_found();
        let lit = |found| token_at(self.syntax(), found?).and_then(StringLit::cast);
        (lit(payee), lit(narration))
    }

    /// The texts of [`Self::payee_and_narration`] (quotes included), read
    /// without materializing the tokens.
    pub(crate) fn payee_and_narration_text(&self) -> (Option<&str>, Option<&str>) {
        let (payee, narration) = self.payee_and_narration_found();
        (payee.map(|(_, _, t)| t), narration.map(|(_, _, t)| t))
    }

    /// The payee and narration tokens by the slot rule, found in the green
    /// node.
    #[allow(clippy::type_complexity)]
    fn payee_and_narration_found(
        &self,
    ) -> (
        Option<(SyntaxKind, rowan::TextRange, &str)>,
        Option<(SyntaxKind, rowan::TextRange, &str)>,
    ) {
        let slots = self.string_slots();
        let nth = |slot: Option<usize>| {
            self.header_kinds()
                .filter(|&(k, _, _)| k == SyntaxKind::STRING)
                .nth(slot?)
        };
        (nth(slots.payee()), nth(slots.narration()))
    }

    /// All `#TAG` tokens attached to the transaction header.
    /// Scoped to the header region (excludes body tokens).
    pub fn tags(&self) -> impl Iterator<Item = Tag> + '_ {
        self.header_tokens()
            .filter(|t| t.kind() == SyntaxKind::TAG)
            .filter_map(Tag::cast)
    }

    /// All `^LINK` tokens attached to the transaction header.
    /// Scoped to the header region (excludes body tokens).
    pub fn links(&self) -> impl Iterator<Item = Link> + '_ {
        self.header_tokens()
            .filter(|t| t.kind() == SyntaxKind::LINK)
            .filter_map(Link::cast)
    }

    /// Whether the header has beancount's shape: its date, one flag, then
    /// strings, then tags and links, with no defect by `txn_header`'s rule
    /// (the one the parser reports header errors by). Every narrow header
    /// edit (`header_edit`) requires it: in a recovered, malformed header no
    /// token is sure to mean what it would in a well-formed one.
    #[must_use]
    pub fn has_well_formed_header(&self) -> bool {
        let tokens = self
            .header_kinds()
            .map(|(k, r, _)| (k, usize::from(r.start())..usize::from(r.end())));
        super::txn_header::first_header_defect(tokens).is_none()
            && self.date_text().is_some()
            && self.flag_found().is_some()
    }

    /// Where a link added to this transaction goes: the end of the header
    /// line's last token (its narration, payee, last tag or link, or its flag
    /// when nothing follows the flag), so before any blanks, a trailing `;`
    /// comment and the line end.
    ///
    /// `None` unless the header has beancount's shape (its date, one flag,
    /// then strings, then tags and links: `txn_header`'s rule, the one the
    /// parser reports header errors by) and ends in one of those tokens. A
    /// recovered, malformed header has no position where an added link is
    /// sure to read back as a link of this transaction.
    #[must_use]
    pub fn link_insertion_offset(&self) -> Option<rowan::TextSize> {
        if !self.has_well_formed_header() {
            return None;
        }
        let tokens: Vec<_> = self
            .header_kinds()
            .map(|(k, r, _)| (k, usize::from(r.start())..usize::from(r.end())))
            .collect();
        let flag = self.flag_found().map(|((_, range, _), _)| range);
        let (kind, range) = tokens.iter().rev().find(|(k, _)| {
            !matches!(
                k,
                SyntaxKind::WHITESPACE | SyntaxKind::CR_BLANK | SyntaxKind::COMMENT
            )
        })?;
        let end = rowan::TextSize::try_from(range.end).ok()?;
        let ends_header = matches!(
            kind,
            SyntaxKind::STRING | SyntaxKind::TAG | SyntaxKind::LINK
        ) || flag.is_some_and(|f| f.end() == end);
        ends_header.then_some(end)
    }

    /// The byte ranges that removing link `^name` from the header line takes
    /// out: each occurrence of the link token on the header, with the blank
    /// run right before it (so `"x" ^a ^b` loses ` ^a` and keeps `"x" ^b`).
    /// Links on tag-and-link continuation lines are not included: removing
    /// one could leave a blank line, which ends the transaction.
    #[must_use]
    pub fn header_link_ranges(&self, name: &str) -> Vec<rowan::TextRange> {
        let mut out = Vec::new();
        let mut blank: Option<rowan::TextRange> = None;
        for (kind, range, text) in self.header_kinds() {
            if kind == SyntaxKind::LINK && text.strip_prefix('^') == Some(name) {
                let start = blank.map_or(range.start(), rowan::TextRange::start);
                out.push(rowan::TextRange::new(start, range.end()));
            }
            blank = (kind == SyntaxKind::WHITESPACE).then_some(range);
        }
        out
    }

    /// Every `^LINK` of the transaction itself: on its header line and on
    /// its tag-and-link continuation lines, but not a link-valued metadata
    /// entry (`key: ^x`), which is a value, not one of its links.
    pub fn all_links(&self) -> impl Iterator<Item = Link> + '_ {
        self.syntax()
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .filter(|t| t.kind() == SyntaxKind::LINK)
            .filter_map(Link::cast)
    }

    /// All `POSTING` sub-lines, in source order.
    pub fn postings(&self) -> impl Iterator<Item = Posting> + '_ {
        children(self.syntax())
    }

    /// Transaction-level `META_ENTRY` sub-lines — those not attached
    /// to a posting (chiefly metadata preceding the first posting).
    pub fn meta_entries(&self) -> impl Iterator<Item = MetaEntry> + '_ {
        children(self.syntax())
    }
}

ast_node!(
    /// `WS [(FLAG | STAR | PENDING_KW | HASH | single-char CURRENCY) WS] ACCOUNT [AMOUNT] [COST_SPEC] [PRICE_ANNOTATION]`.
    Posting,
    POSTING
);

impl Posting {
    /// Posting flag (optional). Same kinds as
    /// [`TransactionFlag`] minus `TXN_KW` — indicates whether
    /// THIS posting is pending, marked, etc.
    pub fn flag(&self) -> Option<PostingFlag> {
        let (found, _) = self.flag_found()?;
        token_at(self.syntax(), found).and_then(PostingFlag::cast)
    }

    /// [`Self::flag`]'s classification and text, read without materializing
    /// the token.
    pub(crate) fn flag_text(&self) -> Option<(PostingFlagKind, &str)> {
        GreenPosting(self.syntax().green()).flag_text()
    }

    /// The flag token [`Self::flag`] returns, found in the green node: the
    /// first token that is not whitespace, if it is no `ACCOUNT` and
    /// `PostingFlag::classify_token` accepts it.
    fn flag_found(&self) -> Option<((SyntaxKind, rowan::TextRange, &str), PostingFlagKind)> {
        let found = child_tokens(self.syntax()).find(|&(k, _, _)| k != SyntaxKind::WHITESPACE)?;
        if found.0 == SyntaxKind::ACCOUNT {
            return None;
        }
        PostingFlag::classify_token(found.0, found.2).map(|kind| (found, kind))
    }

    pub fn account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }

    /// The text of [`Self::account`], read without materializing the token.
    pub(crate) fn account_text(&self) -> Option<&str> {
        GreenPosting(self.syntax().green()).account_text()
    }

    /// Units `AMOUNT` (optional — auto postings have none).
    pub fn amount(&self) -> Option<Amount> {
        first_child(self.syntax())
    }

    /// [`Self::amount`] read from its green node ([`GreenAmount`]), without
    /// materializing it: the first child node of the kind
    /// [`first_child`] looks for.
    pub(crate) fn amount_green(&self) -> Option<GreenAmount<'_>> {
        GreenPosting(self.syntax().green()).amount_green()
    }

    /// `COST_SPEC` annotation, if present.
    pub fn cost_spec(&self) -> Option<CostSpec> {
        first_child(self.syntax())
    }

    /// `PRICE_ANNOTATION`, if present.
    pub fn price_annotation(&self) -> Option<PriceAnnotation> {
        first_child(self.syntax())
    }

    /// Posting-attached metadata (`META_ENTRY` sub-lines following
    /// the posting line at the same or deeper indent).
    pub fn meta_entries(&self) -> impl Iterator<Item = MetaEntry> + '_ {
        children(self.syntax())
    }
}

// ---- AMOUNT / COST_SPEC / PRICE_ANNOTATION / META_ENTRY --------

ast_node!(
    /// Units amount: `[sign] (NUMBER | PAREN_EXPR) ([WS] op
    /// [WS] [sign] (NUMBER | PAREN_EXPR))* [WS CURRENCY]`, or a
    /// bare `CURRENCY`. Phase 2.4 extension supports arithmetic.
    Amount,
    AMOUNT
);

impl Amount {
    /// Sign token (`MINUS` or `PLUS`), if present as the FIRST
    /// non-whitespace child of AMOUNT. Returns `None` if no
    /// sign or if the leading non-whitespace token is something
    /// else (e.g., `L_PAREN`, `NUMBER`, `CURRENCY`).
    pub fn sign(&self) -> Option<Sign> {
        let first = amount_sign(child_tokens(self.syntax()))?;
        token_at(self.syntax(), first).and_then(Sign::cast)
    }

    /// First `NUMBER` child token (the leading operand). For an
    /// arithmetic expression like `10+5 USD`, this is `10`; for
    /// a bare CURRENCY amount this is `None`.
    pub fn number(&self) -> Option<Number> {
        first_token(self.syntax(), SyntaxKind::NUMBER).and_then(Number::cast)
    }

    /// The trailing currency at paren-depth 0.
    ///
    /// For `100 USD`, `100USD`, `(1+2) USD`: returns the trailing
    /// `USD`. For bare currency-only `AMOUNT(CURRENCY)`: returns
    /// the same token. For malformed `(1 USD)` (CURRENCY inside
    /// parens, no outer trailing currency): returns `None`. For
    /// unclosed `(1 USD\n` or stray-closer `1 USD)` (unbalanced
    /// parens): returns `None`, refusing to surface a possibly
    /// paren-internal currency.
    ///
    /// Single forward pass with paren-depth tracking; no
    /// allocation. `emit_amount_operand` keeps paren contents
    /// flat under AMOUNT (no `PAREN_EXPR` sub-node), so depth
    /// tracking is the only structural disambiguator.
    pub fn currency(&self) -> Option<CurrencyName> {
        let found = amount_currency(child_tokens(self.syntax()))?;
        token_at(self.syntax(), found).and_then(CurrencyName::cast)
    }

    /// Returns true iff the amount contains an arithmetic operator
    /// (`+`, `-` between operands, `*`, `/`) or a parenthesized
    /// sub-expression — useful for typed-AST consumers that need
    /// to defer to expression evaluation.
    #[must_use]
    pub fn is_arithmetic(&self) -> bool {
        amount_is_arithmetic(child_tokens(self.syntax()))
    }

    /// This amount read from its green node (the tests pin
    /// [`GreenAmount`] against the accessors above).
    #[cfg(test)]
    pub(crate) fn green_view(&self) -> GreenAmount<'_> {
        GreenAmount(self.syntax().green())
    }
}

/// An `AMOUNT` read from its green node: the text of what the [`Amount`]
/// accessors find, without materializing the node or its tokens. The
/// formatter reads every posting's amount this way, twice per pass (the
/// alignment pre-pass and the emitter). Each accessor runs the scan its
/// [`Amount`] counterpart runs (`amount_sign`, `amount_currency`,
/// `amount_is_arithmetic`), so the two cannot disagree.
#[derive(Clone, Copy)]
pub(crate) struct GreenAmount<'a>(&'a rowan::GreenNodeData);

/// A `POSTING` read from its green node, for a walk of the green tree that
/// has no red node to hand (the formatter's alignment pre-pass). The
/// [`Posting`] accessors of the same names are these, on its green node, so
/// the two cannot disagree.
#[derive(Clone, Copy)]
pub(crate) struct GreenPosting<'a>(pub(crate) &'a rowan::GreenNodeData);

impl<'a> GreenPosting<'a> {
    /// [`Posting::flag_text`]: the first token that is not whitespace, if it
    /// is no `ACCOUNT` and `PostingFlag::classify_token` accepts it.
    pub(crate) fn flag_text(self) -> Option<(PostingFlagKind, &'a str)> {
        let (kind, _, text) =
            green_tokens(self.0, 0.into()).find(|&(k, _, _)| k != SyntaxKind::WHITESPACE)?;
        if kind == SyntaxKind::ACCOUNT {
            return None;
        }
        PostingFlag::classify_token(kind, text).map(|flag| (flag, text))
    }

    /// [`Posting::account_text`]: the text of the first `ACCOUNT` token.
    pub(crate) fn account_text(self) -> Option<&'a str> {
        green_tokens(self.0, 0.into())
            .find(|&(k, _, _)| k == SyntaxKind::ACCOUNT)
            .map(|(_, _, text)| text)
    }

    /// [`Posting::amount_green`]: the first child node an [`Amount`] casts.
    pub(crate) fn amount_green(self) -> Option<GreenAmount<'a>> {
        self.0
            .children()
            .find_map(|child| {
                child.into_node().filter(|n| {
                    Amount::can_cast(
                        <crate::BeancountLanguage as rowan::Language>::kind_from_raw(n.kind()),
                    )
                })
            })
            .map(GreenAmount)
    }
}

impl<'a> GreenAmount<'a> {
    /// The node's direct-child tokens (ranges relative to the node).
    fn tokens(self) -> impl Iterator<Item = (SyntaxKind, rowan::TextRange, &'a str)> {
        green_tokens(self.0, 0.into())
    }

    /// The direct-child tokens, for writing the amount's expression.
    pub(crate) fn green_tokens(self) -> impl Iterator<Item = GreenToken<'a>> {
        self.tokens()
            .map(|(kind, _, text)| GreenToken { kind, text })
    }

    /// Whether [`Amount::sign`] is a `MINUS`.
    pub(crate) fn sign_is_minus(self) -> bool {
        amount_sign(self.tokens()).is_some_and(|(k, _, _)| k == SyntaxKind::MINUS)
    }

    /// The text of [`Amount::number`].
    pub(crate) fn number_text(self) -> Option<&'a str> {
        self.tokens()
            .find(|&(k, _, _)| k == SyntaxKind::NUMBER)
            .map(|(_, _, text)| text)
    }

    /// The text of [`Amount::currency`].
    pub(crate) fn currency_text(self) -> Option<&'a str> {
        amount_currency(self.tokens()).map(|(_, _, text)| text)
    }

    /// [`Amount::is_arithmetic`].
    pub(crate) fn is_arithmetic(self) -> bool {
        amount_is_arithmetic(self.tokens())
    }
}

/// The token [`Amount::sign`] returns: the first that is not whitespace, if
/// it is a `PLUS` or `MINUS`.
fn amount_sign<'a>(
    mut tokens: impl Iterator<Item = (SyntaxKind, rowan::TextRange, &'a str)>,
) -> Option<(SyntaxKind, rowan::TextRange, &'a str)> {
    tokens
        .find(|&(k, _, _)| k != SyntaxKind::WHITESPACE)
        .filter(|&(k, _, _)| matches!(k, SyntaxKind::PLUS | SyntaxKind::MINUS))
}

/// The token [`Amount::currency`] returns: the last `CURRENCY` at paren
/// depth 0, `None` when the parens do not balance.
fn amount_currency<'a>(
    tokens: impl Iterator<Item = (SyntaxKind, rowan::TextRange, &'a str)>,
) -> Option<(SyntaxKind, rowan::TextRange, &'a str)> {
    let mut depth: i32 = 0;
    let mut last_at_depth_0 = None;
    for (kind, range, text) in tokens {
        match kind {
            SyntaxKind::L_PAREN => depth += 1,
            SyntaxKind::R_PAREN => depth -= 1,
            SyntaxKind::CURRENCY if depth == 0 => last_at_depth_0 = Some((kind, range, text)),
            _ => {}
        }
    }
    // Unbalanced parens (unclosed or stray closer): refuse to
    // surface a currency rather than guess.
    if depth != 0 {
        return None;
    }
    last_at_depth_0
}

/// [`Amount::is_arithmetic`] over the amount's direct-child tokens.
fn amount_is_arithmetic<'a>(
    tokens: impl Iterator<Item = (SyntaxKind, rowan::TextRange, &'a str)>,
) -> bool {
    let mut seen_first_operand = false;
    let mut signs = 0usize;
    for (kind, _, _) in tokens {
        match kind {
            SyntaxKind::NUMBER => seen_first_operand = true,
            SyntaxKind::L_PAREN | SyntaxKind::R_PAREN => return true,
            SyntaxKind::STAR | SyntaxKind::SLASH => return true,
            SyntaxKind::PLUS | SyntaxKind::MINUS if seen_first_operand => return true,
            // Stacked signs (`--1`, `- -1`) are an expression: the
            // single-sign shortcut would read `--1` as -1 (#2802).
            SyntaxKind::PLUS | SyntaxKind::MINUS => {
                signs += 1;
                if signs > 1 {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

ast_node!(
    /// Bracketed cost annotation: `{...}` (per-unit), `{#...}`
    /// (per-unit + total), or `{{...}}` (total-only). Contents
    /// stay flat (phase 2.2c); accessors scan the children.
    CostSpec,
    COST_SPEC
);

impl CostSpec {
    /// Returns true iff the opener is `{{` (total-cost form).
    #[must_use]
    pub fn is_total(&self) -> bool {
        first_token(self.syntax(), SyntaxKind::L_DOUBLE_BRACE).is_some()
    }

    /// Returns true iff the opener is `{#` (per-unit + total
    /// form).
    #[must_use]
    pub fn is_per_unit_plus_total(&self) -> bool {
        first_token(self.syntax(), SyntaxKind::L_BRACE_HASH).is_some()
    }

    /// Cost number (first NUMBER child token).
    pub fn number(&self) -> Option<Number> {
        first_token(self.syntax(), SyntaxKind::NUMBER).and_then(Number::cast)
    }

    /// Cost currency (first CURRENCY child token).
    pub fn currency(&self) -> Option<CurrencyName> {
        first_token(self.syntax(), SyntaxKind::CURRENCY).and_then(CurrencyName::cast)
    }

    /// Cost date (first DATE child token), if present.
    pub fn date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }

    /// Cost label (first STRING child token), if present.
    pub fn label(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }

    /// Returns true iff the opener is immediately followed by a
    /// `*` merge marker (e.g., `{*}` or `{* 500 USD}`). A STAR
    /// elsewhere in the cost spec is the multiplication operator
    /// (e.g., `{500 * 2 USD}`), NOT a merge marker; position
    /// matters.
    #[must_use]
    pub fn is_merge(&self) -> bool {
        // Delegates rather than re-deriving: this used to be a hand-mirrored
        // copy of the machine in `cost_spec_from_tokens`, and the 2026-08-01
        // mutation run showed the copy was the only one under test.
        let mut flag = super::convert::MergeFlag::default();
        for el in self.syntax().children_with_tokens() {
            if let rowan::NodeOrToken::Token(t) = el {
                flag.feed(t.kind());
            }
        }
        flag.is_merge()
    }
}

ast_node!(
    /// Price annotation: `AT [WS AMOUNT]` (per-unit) or
    /// `AT_AT [WS AMOUNT]` (total).
    PriceAnnotation,
    PRICE_ANNOTATION
);

impl PriceAnnotation {
    /// Returns true iff the opener is `@@` (total-price form).
    #[must_use]
    pub fn is_total(&self) -> bool {
        first_token(self.syntax(), SyntaxKind::AT_AT).is_some()
    }

    /// The price's inner `AMOUNT`, if present.
    pub fn amount(&self) -> Option<Amount> {
        first_child(self.syntax())
    }
}

ast_node!(
    /// Metadata sub-line: `WS META_KEY ... (NEWLINE | EOF)`.
    /// Key is the `META_KEY` token; value is the remaining flat
    /// content tokens. Use `key()` and `value_*()` accessors.
    MetaEntry,
    META_ENTRY
);

impl MetaEntry {
    pub fn key(&self) -> Option<MetaKey> {
        first_token(self.syntax(), SyntaxKind::META_KEY).and_then(MetaKey::cast)
    }

    /// Value as a typed STRING, if the value is a quoted string.
    pub fn value_string(&self) -> Option<StringLit> {
        first_token(self.syntax(), SyntaxKind::STRING).and_then(StringLit::cast)
    }

    /// Value as a NUMBER token, if the value is numeric.
    pub fn value_number(&self) -> Option<Number> {
        first_token(self.syntax(), SyntaxKind::NUMBER).and_then(Number::cast)
    }

    /// Value as a DATE token, if the value is a date literal.
    pub fn value_date(&self) -> Option<Date> {
        first_token(self.syntax(), SyntaxKind::DATE).and_then(Date::cast)
    }

    /// Value as an ACCOUNT token.
    pub fn value_account(&self) -> Option<Account> {
        first_token(self.syntax(), SyntaxKind::ACCOUNT).and_then(Account::cast)
    }

    /// Value as a CURRENCY token.
    pub fn value_currency(&self) -> Option<CurrencyName> {
        first_token(self.syntax(), SyntaxKind::CURRENCY).and_then(CurrencyName::cast)
    }

    /// Value as a boolean (true / false token).
    pub fn value_bool(&self) -> Option<bool> {
        for el in self.syntax().children_with_tokens() {
            if let rowan::NodeOrToken::Token(t) = el {
                match t.kind() {
                    SyntaxKind::BOOL_TRUE => return Some(true),
                    SyntaxKind::BOOL_FALSE => return Some(false),
                    _ => {}
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Amount, AstNode, AstToken, Directive, Posting, PostingFlag, Sign, SourceFile, SyntaxKind,
        SyntaxToken, Transaction, TransactionFlag,
    };

    fn red_tokens(node: &super::SyntaxNode) -> Vec<SyntaxToken> {
        node.children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .collect()
    }

    /// The accessors read the green tree and materialize one token; each
    /// must find the token the plain red walk finds (the walks they
    /// replaced, kept here as the reference), on well-formed and broken
    /// headers and amounts alike.
    #[test]
    fn test_green_accessors_match_red_walks() {
        let headers = [
            "*",
            "* \"n\"",
            "* \"p\" \"n\"",
            "* \"a\" \"b\" \"c\"",
            "\"n\"",
            "* \"p\" <bad>",
            "* <bad> \"n\" <bad>",
            "* 123 \"n\" <bad>",
            "* \"p\" \"n\" #t ^l",
            "* #t \"n\"",
            "! \"p\"\t\"n\" ; c",
            "txn \"p\" \"n\"",
            "X \"p\" \"n\"",
            "# \"n\"",
            "* \"n\" X",
            "2024-01-02 \"n\"",
        ];
        let postings = [
            "Assets:A 1 USD",
            "! Assets:A -1.50 USD",
            "* Assets:A +2 USD",
            "X Assets:A (1 + 2) USD",
            "Assets:A --1 USD",
            "Assets:A 2*3 USD {1 EUR}",
            "Assets:A USD",
            "Assets:A (1 USD)",
            "Assets:A (1 USD",
            "Assets:A 1 USD)",
            "Assets:A 10/4USD @ 2 EUR",
            "Assets:A",
        ];
        for header in headers {
            for posting in postings {
                let src = format!("; lead\n\n2024-01-01 {header}\n  {posting}\n  Assets:B\n");
                let file = SourceFile::parse(&src);
                for d in file.directives() {
                    let Directive::Transaction(t) = d else {
                        continue;
                    };
                    check_transaction(&t, &src);
                }
            }
        }
    }

    /// `green_children` lists every child `children_with_tokens` lists, in
    /// order and of the same kind and text, and a child node's `red()` is the
    /// red node `children()` gives, on every node of well-formed and broken
    /// trees (zero-length nodes and error recovery included).
    #[test]
    fn test_green_children_match_red_children() {
        let sources = [
            "2024-01-01 * \"p\" \"n\" #t\n  k: 1\n  Assets:A 1 USD {2 EUR}\n    m: \"v\"\n  ; c\n  Assets:B\n",
            "2024-01-01 open Assets:A USD\n  k: TRUE\n2024-01-02 balance Assets:A 1 USD\n",
            "2024-01-01 * \"n\"\n  Assets:A (1 + 2) USD @ 3 EUR\n  Assets:A (1 USD\n  junk junk\n",
            "\u{feff}* heading\n  indented\n2024-01-01 custom \"x\" 1 USD\n\r\n2024-01-01 *\n  Assets:A\n",
            "2024-01-01 * \"a\n b\"\n  Assets:A 1 USD ; t\n  Assets:B -1 USD\n2024-",
        ];
        for src in sources {
            let root = SourceFile::parse(src).syntax().clone();
            for node in root.descendants() {
                let red: Vec<_> = node.children_with_tokens().collect();
                let green: Vec<_> = super::green_children(&node).collect();
                assert_eq!(red.len(), green.len(), "{src:?}");
                for (r, g) in red.iter().zip(&green) {
                    match (r, g) {
                        (rowan::NodeOrToken::Node(r), rowan::NodeOrToken::Node(g)) => {
                            assert_eq!(r.kind(), g.kind(), "{src:?}");
                            assert_eq!(g.red().as_ref(), Some(r), "{src:?}");
                            assert!(std::ptr::eq(r.green(), g.green()), "{src:?}");
                        }
                        (rowan::NodeOrToken::Token(r), rowan::NodeOrToken::Token(g)) => {
                            assert_eq!((r.kind(), r.text()), (g.kind(), g.text()), "{src:?}");
                        }
                        _ => panic!("node/token mismatch in {src:?}"),
                    }
                }
            }
        }
    }

    fn check_transaction(t: &Transaction, src: &str) {
        let header: Vec<SyntaxToken> = t.header_tokens().collect();
        let date = header.iter().find(|t| t.kind() == SyntaxKind::DATE);
        assert_eq!(
            t.date().map(|d| d.syntax().clone()).as_ref(),
            date,
            "{src:?}"
        );
        let flag = header
            .iter()
            .take_while(|t| {
                !matches!(
                    t.kind(),
                    SyntaxKind::STRING | SyntaxKind::TAG | SyntaxKind::LINK
                )
            })
            .find_map(|t| TransactionFlag::cast(t.clone()));
        assert_eq!(t.flag(), flag, "{src:?}");
        let slots = super::super::txn_header::header_strings(header.iter().map(SyntaxToken::kind));
        let strings: Vec<&SyntaxToken> = header
            .iter()
            .filter(|t| t.kind() == SyntaxKind::STRING)
            .collect();
        let nth = |slot: Option<usize>| slot.and_then(|i| strings.get(i).map(|t| (*t).clone()));
        let (payee, narration) = t.payee_and_narration();
        assert_eq!(payee.map(|s| s.0), nth(slots.payee()), "{src:?}");
        assert_eq!(narration.map(|s| s.0), nth(slots.narration()), "{src:?}");
        // The text forms read the same tokens without materializing them.
        assert_eq!(
            t.date_text(),
            t.date().as_ref().map(AstToken::text),
            "{src:?}"
        );
        assert_eq!(
            t.flag_text(),
            t.flag().as_ref().map(|f| (f.classify(), f.text())),
            "{src:?}"
        );
        let (payee, narration) = t.payee_and_narration();
        assert_eq!(
            t.payee_and_narration_text(),
            (
                payee.as_ref().map(AstToken::text),
                narration.as_ref().map(AstToken::text)
            ),
            "{src:?}"
        );
        for p in t.syntax().children().filter_map(Posting::cast) {
            check_posting(&p, src);
        }
    }

    fn check_posting(p: &Posting, src: &str) {
        let tokens = red_tokens(p.syntax());
        let flag = tokens
            .iter()
            .find(|t| t.kind() != SyntaxKind::WHITESPACE)
            .filter(|t| t.kind() != SyntaxKind::ACCOUNT)
            .and_then(|t| PostingFlag::cast(t.clone()));
        assert_eq!(p.flag(), flag, "{src:?}");
        let account = tokens.iter().find(|t| t.kind() == SyntaxKind::ACCOUNT);
        assert_eq!(p.account().map(|a| a.0).as_ref(), account, "{src:?}");
        assert_eq!(
            p.flag_text(),
            p.flag().as_ref().map(|f| (f.classify(), f.text())),
            "{src:?}"
        );
        assert_eq!(
            p.account_text(),
            p.account().as_ref().map(AstToken::text),
            "{src:?}"
        );
        let node = |n: Option<&super::SyntaxNode>| n.cloned();
        let first = |kind| p.syntax().children().find(|n| n.kind() == kind);
        assert_eq!(
            node(p.amount().as_ref().map(AstNode::syntax)),
            first(SyntaxKind::AMOUNT),
            "{src:?}"
        );
        assert_eq!(
            node(p.cost_spec().as_ref().map(AstNode::syntax)),
            first(SyntaxKind::COST_SPEC),
            "{src:?}"
        );
        assert_eq!(
            node(p.price_annotation().as_ref().map(AstNode::syntax)),
            first(SyntaxKind::PRICE_ANNOTATION),
            "{src:?}"
        );
        assert_eq!(
            p.amount_green().map(|g| std::ptr::from_ref(g.0)),
            p.amount()
                .as_ref()
                .map(|a| std::ptr::from_ref(a.syntax().green())),
            "{src:?}"
        );
        let Some(amount) = p.amount() else {
            return;
        };
        check_amount(&amount, src);
    }

    fn check_amount(a: &Amount, src: &str) {
        let tokens = red_tokens(a.syntax());
        let sign = tokens
            .iter()
            .find(|t| t.kind() != SyntaxKind::WHITESPACE)
            .and_then(|t| Sign::cast(t.clone()));
        assert_eq!(a.sign().map(|s| s.0), sign.map(|s| s.0), "{src:?}");
        let number = tokens.iter().find(|t| t.kind() == SyntaxKind::NUMBER);
        assert_eq!(a.number().map(|n| n.0).as_ref(), number, "{src:?}");
        let mut depth = 0i32;
        let mut currency = None;
        for t in &tokens {
            match t.kind() {
                SyntaxKind::L_PAREN => depth += 1,
                SyntaxKind::R_PAREN => depth -= 1,
                SyntaxKind::CURRENCY if depth == 0 => currency = Some(t.clone()),
                _ => {}
            }
        }
        let currency = currency.filter(|_| depth == 0);
        assert_eq!(a.currency().map(|c| c.0), currency, "{src:?}");
        let g = a.green_view();
        assert_eq!(
            g.sign_is_minus(),
            a.sign().is_some_and(|s| s.is_minus()),
            "{src:?}"
        );
        assert_eq!(
            g.number_text(),
            a.number().as_ref().map(AstToken::text),
            "{src:?}"
        );
        assert_eq!(g.is_arithmetic(), a.is_arithmetic(), "{src:?}");
        assert_eq!(
            g.currency_text(),
            a.currency().as_ref().map(AstToken::text),
            "{src:?}"
        );
        let mut seen_operand = false;
        let mut signs = 0usize;
        let arithmetic = tokens.iter().any(|t| match t.kind() {
            SyntaxKind::NUMBER => {
                seen_operand = true;
                false
            }
            SyntaxKind::L_PAREN | SyntaxKind::R_PAREN | SyntaxKind::STAR | SyntaxKind::SLASH => {
                true
            }
            SyntaxKind::PLUS | SyntaxKind::MINUS if seen_operand => true,
            SyntaxKind::PLUS | SyntaxKind::MINUS => {
                signs += 1;
                signs > 1
            }
            _ => false,
        });
        assert_eq!(a.is_arithmetic(), arithmetic, "{src:?}");
    }
}
