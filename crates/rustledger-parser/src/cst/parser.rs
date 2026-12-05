//! CST builders: phase 1 flat ([`parse_flat`]) + phase 2.1-2.4
//! structured ([`parse_structured`]).
//!
//! Both walk the lossless token stream and emit a `GreenNode` whose
//! `text()` is byte-identical to the input source. They differ in
//! what they wrap:
//!
//! - [`parse_flat`] (phase 1) puts every token as a direct child of
//!   a single `SOURCE_FILE` node. Useful for round-trip-only tests
//!   and the kind-sequence corpus baseline.
//! - [`parse_structured`] recognizes:
//!   - **Phase 2.1a**: 14 single-line directive shapes —
//!     `OPEN`/`CLOSE`/`BALANCE`/`PAD`/`EVENT`/`QUERY`/`NOTE`/
//!     `DOCUMENT`/`PRICE`/`COMMODITY` (dated) +
//!     `PUSHTAG`/`POPTAG`/`PUSHMETA`/`POPMETA` (top-level keyword).
//!   - **Phase 2.1b**: `TRANSACTION` — DATE + `STAR` / `PENDING_KW`
//!     (`!`) / `FLAG` / `TXN_KW`, multi-line scope through the last
//!     indented sub-line (postings, metadata, indented comments).
//!
//!   Each wraps in its specific node kind per the Directive-
//!   Terminator Rule (see [`crate::cst::trivia`]).
//!
//!   - **Phase 2.3**: edge directives —
//!     `OPTION_DIRECTIVE` / `INCLUDE_DIRECTIVE` /
//!     `PLUGIN_DIRECTIVE` (top-level keyword) +
//!     `CUSTOM_DIRECTIVE` (dated with arbitrary trailing value
//!     list). Body / metadata shape is identical to PR 2.1a's
//!     dated and standalone-keyword directives — only the header
//!     keyword recognition is new.
//!
//!   - **Phase 2.4**: error recovery — unrecognized / malformed
//!     top-level lines are wrapped in `ERROR_NODE` (terminated by
//!     NEWLINE or EOF per rule 5). Same trivia attachment policy
//!     as recognized directives (rule 2): pending leading trivia
//!     attaches inside the `ERROR_NODE` when it's not the very
//!     first content in the file. AMOUNT now also wraps full
//!     arithmetic expressions (`[sign] (NUMBER | PAREN_EXPR)
//!     ([WS] op [WS] (NUMBER | PAREN_EXPR))* [WS CURRENCY]`),
//!     closing the deferred 2.2c.1 divergence with Python
//!     beancount on `10+5 USD`-shape amounts.
//!
//! Phase 2.2a adds `META_ENTRY` sub-node structure around indented
//! `WS META_KEY ... (NEWLINE | EOF)` sub-lines inside any directive
//! or transaction (per rule 5 of `cst::trivia`, an unterminated
//! final sub-line at EOF still gets wrapped). Phase 2.2b adds
//! `POSTING` sub-node structure around each `WS [(FLAG | STAR |
//! PENDING_KW | HASH | single-char CURRENCY) WS] ACCOUNT ...`
//! posting line inside `TRANSACTION` (the flag arm mirrors
//! `parse_flag` in the legacy AST parser and `identify_directive`'s
//! transaction-trigger arm; single-char `CURRENCY` covers letters
//! like `T`/`V`/`F`/`X` that win the lexer's priority-3 Currency-
//! vs-Flag tie-break). Posting-attached metadata (`META_ENTRY` sub-
//! lines following the posting, indented `>=` the posting) becomes a
//! child of that `POSTING`. Phase 2.2c adds `AMOUNT` / `COST_SPEC` /
//! `PRICE_ANNOTATION` inside `POSTING`. Phase 5 deletes
//! `parse_flat` once `parse_structured` covers every byte in
//! every corpus file.

use std::collections::VecDeque;
use std::ops::Range;

use crate::cst::flat::{FlatItem, TreeSink};
use crate::cst::tree_builder::{TreeBuilder, TreeCache};

use crate::cst::lossless_tokens::{KindTokenIter, lossless_kind_tokens};
use crate::cst::syntax_kind::{SyntaxKind, SyntaxNode};

/// Parse `source` to a flat lossless CST.
///
/// The returned node's text serialization equals `source` byte-for-
/// byte for every UTF-8 input. Every token is a direct child of
/// `SOURCE_FILE`; no structural directive wrapping.
#[must_use]
pub fn parse_flat(source: &str) -> SyntaxNode {
    let mut builder = TreeBuilder::new();
    builder.start_node(SyntaxKind::SOURCE_FILE.into());
    for (kind, range) in lossless_kind_tokens(source) {
        builder.token(kind.into(), &source[range]);
    }
    builder.finish_node();
    SyntaxNode::new_root(builder.finish())
}

/// Parse `source` to a structured lossless CST.
///
/// Recognizes the 14 single-line directive shapes (PR 2.1a) plus
/// `TRANSACTION` (PR 2.1b) plus the 4 edge directives `OPTION` /
/// `INCLUDE` / `PLUGIN` / `CUSTOM` (PR 2.3), and wraps each in its
/// specific node kind. Trivia attaches per the Directive-
/// Terminator Rule.
///
/// Unrecognized / malformed top-level lines are wrapped in an
/// `ERROR_NODE` (PR 2.4) — same trivia attachment policy as
/// recognized directives and the same rule-5 unterminated-at-EOF
/// behavior. Round-trip byte-identical for every UTF-8 input.
#[must_use]
pub fn parse_structured(source: &str) -> SyntaxNode {
    parse_structured_from(source, KindTokenIter::new(source), &mut (), None)
}

/// [`parse_structured`] of a source whose leading BOM the caller has
/// already stripped (`crate::bom::strip_leading`): no BOM is stripped
/// again, so a second BOM at the start of the file is lexed as the text it
/// is, as one on any later line is, rather than read as the file's leading
/// BOM (after which `;x` was a comment line and reported nothing).
#[must_use]
pub fn parse_structured_stripped(stripped: &str) -> SyntaxNode {
    parse_structured_from(
        stripped,
        KindTokenIter::new_stripped(stripped),
        &mut (),
        None,
    )
}

/// [`parse_structured_stripped`], telling `observer` about each line as it
/// builds, and interning the tree's tokens and nodes in the cache `cache`
/// holds when given one (a cache of its own otherwise; see `tree_builder`).
/// The cache is moved into the builder and back, and an empty slot gets a
/// fresh one.
pub(super) fn build_structured_stripped<O: BuildObserver>(
    stripped: &str,
    observer: &mut O,
    cache: Option<&mut Option<TreeCache>>,
) -> SyntaxNode {
    parse_structured_from(
        stripped,
        KindTokenIter::new_stripped(stripped),
        observer,
        cache,
    )
}

type Token = (SyntaxKind, Range<usize>);

/// What the tree builder tells an observer while it builds: each token as it
/// leaves the lexer, and each line in the role the builder gives it. The
/// builder is where a line's role (header, posting, metadata, other body
/// line) is decided, so an observer never re-derives it from the tree.
///
/// `()` observes nothing and costs nothing: it is [`parse_structured`]. The
/// converter builds with `line_checks::Recorder`, which records which lines
/// its defect checks have to read (see `cst::line_checks`).
///
/// Every line is handed over as the builder's own token slice, including the
/// `NEWLINE` that ends it (absent at the end of the file).
pub(super) trait BuildObserver {
    /// A token, in source order, as it enters the builder's window.
    fn token(&mut self, _kind: SyntaxKind, _range: &Range<usize>) {}
    /// A top-level item opens: a node of `kind` starting at `node_start`.
    fn item(&mut self, _kind: SyntaxKind, _node_start: usize) {}
    /// A directive's or transaction's header line. `leading` holds the blank
    /// and comment lines the node takes in before it.
    fn header(&mut self, _leading: &[Token], _line: &[Token]) {}
    /// A posting line, its `AMOUNT` / `COST_SPEC` / `PRICE_ANNOTATION`
    /// tokens in place.
    fn posting(&mut self, _line: &[Token]) {}
    /// A metadata line, attached to the posting before it or not.
    fn meta(&mut self, _line: &[Token], _on_posting: bool) {}
    /// Any other transaction body line (an indented comment, or a line no
    /// posting or metadata takes).
    fn body(&mut self, _line: &[Token]) {}
    /// A `COST_SPEC` node's tokens, inside a posting line.
    fn cost_spec(&mut self, _tokens: &[Token]) {}
    /// The item opened by the last [`Self::item`] is complete.
    fn item_end(&mut self) {}
}

impl BuildObserver for () {}

/// Streamed parse (ADR-0011): takes the tree a chunk at a time instead of
/// whole. Between top-level items, once the items built since the last
/// chunk span at least [`Self::chunk_bytes`], the builder hands them over as
/// a tree of their own ([`Self::chunk`]) and drops them; the tree it returns
/// at the end is then an empty `SOURCE_FILE`.
///
/// A chunk's root is a `SOURCE_FILE` whose first child is a [`Padding`]
/// node as long as all the text before the chunk, so every node in it has
/// the offset it has in the whole tree, and every converter and check reads
/// it as it reads the whole tree. `()` takes nothing: the whole tree.
pub(super) trait ChunkSink<O> {
    /// Whether the tree is handed over in chunks at all.
    const ACTIVE: bool = false;
    /// The smallest chunk, in bytes of source (0: every item).
    fn chunk_bytes(&self) -> usize {
        0
    }
    /// Forget interned tokens past this many (see `TreeBuilder::trim_cache`).
    fn max_cached_tokens(&self) -> usize {
        usize::MAX
    }
    /// The next chunk: `root` covers the stripped text up to `end`.
    fn chunk(&mut self, _root: SyntaxNode, _end: usize, _observer: &mut O) {}
    /// Parallel parse (`convert::parallel`): stop at the first item boundary
    /// at or past this offset where a parse started there goes on as this
    /// one does (not after an `open`, and with nothing the lexer carries
    /// across it), instead of at the end of the text. The last chunk then
    /// ends at that boundary, and the trivia after it is the next region's.
    fn stop_at(&self) -> usize {
        usize::MAX
    }
    /// Whether [`Self::stop_at`] is ever before the end: false compiles the
    /// test out of the sequential parse.
    const STOPS: bool = false;
    /// Tree-less loader parse (ADR-0012, `cst::flat`): whether each item is
    /// offered to [`Self::try_direct`] before it is built into the tree.
    /// False compiles the tree-less branch out.
    const TREELESS: bool = false;
    /// Converts `item` (a top-level node of `kind` starting at `node_start`,
    /// ending at `end`) without a tree, and keeps the result for
    /// [`Self::commit_direct`]; false (nothing kept) when the item must take
    /// the tree path. `placed`: the item's leading trivia is inside its node
    /// and the pending chunk may end before it (not right after an `open`).
    fn try_direct(
        &mut self,
        _item: &FlatItem<'_>,
        _kind: SyntaxKind,
        _node_start: usize,
        _end: usize,
        _placed: bool,
        _observer: &mut O,
    ) -> bool {
        false
    }
    /// Commits what [`Self::try_direct`] or [`Self::try_direct_parse`] kept,
    /// after the chunk before the item was handed over.
    fn commit_direct(&mut self, _end: usize, _observer: &mut O) {}
    /// Direct loader parse (ADR-0013, `cst::direct`): whether each item is
    /// offered to [`Self::try_direct_parse`] before it is built at all. Only
    /// with [`Self::TREELESS`]; false compiles the branch out.
    const DIRECT: bool = false;
    /// Converts the item at `tokens[i]` (a top-level node of `kind` starting
    /// at `node_start`, its leading trivia `leading` inside it) straight
    /// from the tokens, and keeps the result for [`Self::commit_direct`];
    /// returns the index past the item. `None` (nothing kept): the item
    /// takes the tree-less path. `pinned`: the pending chunk may not end
    /// before the item (it ends with an `open`, or on a line that starts
    /// inside a multi-line string).
    #[allow(clippy::too_many_arguments)]
    fn try_direct_parse(
        &mut self,
        _tokens: &[Token],
        _i: usize,
        _kind: SyntaxKind,
        _node_start: usize,
        _leading: &[Token],
        _pinned: bool,
        _observer: &mut O,
    ) -> Option<usize> {
        None
    }
}

impl<O> ChunkSink<O> for () {}

/// Streamed parse (ADR-0011): `PAD` nodes of any length, built from shared
/// leaves, so a chunk's padding costs a few dozen children whatever its
/// length rather than its length in bytes.
pub(super) struct Padding {
    /// `levels[k]` is `2^k` bytes long.
    levels: Vec<rowan::NodeOrToken<rowan::GreenNode, rowan::GreenToken>>,
}

impl Padding {
    /// Leaves up to `2^LEAF_BITS` bytes are tokens of spaces; longer ones
    /// are nodes of two copies of the level below.
    const LEAF_BITS: usize = 12;

    pub(super) const fn new() -> Self {
        Self { levels: Vec::new() }
    }

    fn level(&mut self, k: usize) -> rowan::NodeOrToken<rowan::GreenNode, rowan::GreenToken> {
        let kind: rowan::SyntaxKind = SyntaxKind::PAD.into();
        while self.levels.len() <= k {
            let next = self.levels.len();
            let element = if next <= Self::LEAF_BITS {
                rowan::NodeOrToken::Token(rowan::GreenToken::new(kind, &" ".repeat(1 << next)))
            } else {
                let below = self.levels[next - 1].clone();
                rowan::NodeOrToken::Node(rowan::GreenNode::new(kind, [below.clone(), below]))
            };
            self.levels.push(element);
        }
        self.levels[k].clone()
    }

    /// A `PAD` node `len` bytes long.
    pub(super) fn node(&mut self, len: usize) -> rowan::GreenNode {
        let kind: rowan::SyntaxKind = SyntaxKind::PAD.into();
        let mut children = Vec::new();
        for k in (0..usize::BITS as usize).rev() {
            if len & (1 << k) != 0 {
                children.push(self.level(k));
            }
        }
        rowan::GreenNode::new(kind, children)
    }
}

/// Streamed parse (ADR-0011): [`build_structured_stripped`], handing the tree to
/// `sink` a chunk at a time (see [`ChunkSink`]).
///
/// `start` is where the parse starts: 0, or (parallel parse) an item
/// boundary of the whole text's parse, a line start no lexer state crosses.
/// The first chunk is then padded to `start`, and the items from there are
/// built as the whole parse builds them.
pub(super) fn build_structured_stripped_chunked<O: BuildObserver, S: ChunkSink<O>>(
    stripped: &str,
    observer: &mut O,
    sink: &mut S,
    start: usize,
) -> SyntaxNode {
    parse_structured_from_sink(
        stripped,
        KindTokenIter::new_stripped_at(stripped, start),
        observer,
        None,
        sink,
        start,
    )
}

// Inlined into each of its three callers, as it was before it took a cache:
// with the cache parameter the compiler stopped inlining it into the
// converter's parse, which moved the lexer out of that loop and cost every
// load about 0.9% (the parse of the simple and investment profiling
// ledgers).
#[allow(clippy::inline_always)]
#[inline(always)]
fn parse_structured_from<O: BuildObserver>(
    source: &str,
    stream: KindTokenIter<'_>,
    observer: &mut O,
    cache: Option<&mut Option<TreeCache>>,
) -> SyntaxNode {
    parse_structured_from_sink(source, stream, observer, cache, &mut (), 0)
}

#[allow(clippy::inline_always)]
#[inline(always)]
fn parse_structured_from_sink<O: BuildObserver, S: ChunkSink<O>>(
    source: &str,
    mut stream: KindTokenIter<'_>,
    observer: &mut O,
    cache: Option<&mut Option<TreeCache>>,
    sink: &mut S,
    start: usize,
) -> SyntaxNode {
    // Streamed parse (ADR-0011): the text handed over in chunks so far, and the
    // padding that stands in for it in the next chunk.
    fn flush<O, S: ChunkSink<O>>(
        builder: &mut TreeBuilder,
        observer: &mut O,
        sink: &mut S,
        flushed: &mut usize,
        padding: &mut Padding,
    ) {
        let (kids, len) = builder.take_top_level();
        let mut children = Vec::with_capacity(kids.len() + 1);
        if *flushed > 0 {
            children.push(rowan::NodeOrToken::Node(padding.node(*flushed)));
        }
        children.extend(kids);
        let root = rowan::GreenNode::new(SyntaxKind::SOURCE_FILE.into(), children);
        *flushed += len;
        sink.chunk(SyntaxNode::new_root(root), *flushed, observer);
        builder.trim_cache(sink.max_cached_tokens());
    }
    let mut flushed = start;
    let mut padding = Padding::new();
    // Tree-less loader parse (ADR-0012, `cst::flat`): the flat buffer each item
    // is built into first, whether the builder holds items not yet handed
    // over in a chunk, and the kind of the last of them.
    let treeless = S::ACTIVE && S::TREELESS;
    let mut flat = FlatItem::new(source);
    let mut tree_pending = false;
    let mut last_tree_kind = SyntaxKind::ERROR_NODE;
    // Whether the last of them ends on a line that starts inside a
    // multi-line string (`last_line_starts_in_a_string`).
    let mut last_tree_sealed = false;
    // Whether the parse stopped at `sink.stop_at()` (parallel parse).
    let mut stopped = false;
    let (mut builder, keep) = match cache {
        Some(slot) => (
            TreeBuilder::with_cache(slot.take().unwrap_or_default()),
            Some(slot),
        ),
        None => (TreeBuilder::new(), None),
    };
    builder.start_node(SyntaxKind::SOURCE_FILE.into());

    let mut pending_leading: Vec<(SyntaxKind, Range<usize>)> = Vec::new();
    // A parse that starts past 0 starts at an item boundary, after content.
    let mut seen_first_content = start > 0;

    // Streaming token window. Tokens are pulled from the lexer lazily,
    // one top-level item at a time: every emit helper below terminates
    // at the next non-indented line (blank line, col-0 comment,
    // top-level content) or EOF, so a window that ends at the next
    // top-level content token always holds the full current item plus
    // the single boundary token the helpers test for. The whole-file
    // `Vec` this replaces peaked at 1.6 GB of heap on a 173 MB ledger
    // (issue #2742); this window is item-sized.
    let mut tokens: Vec<(SyntaxKind, Range<usize>)> = Vec::new();
    // Indices (into `tokens`) of buffered top-level content tokens:
    // starts of top-level items, ascending. The window at `i` is
    // complete iff the back is `> i` (or the stream is done).
    let mut item_starts: VecDeque<usize> = VecDeque::new();
    let mut stream_done = false;
    // Line-layout state of the tokens buffered so far (kept across
    // fills): a content token starts a top-level item iff it is the
    // first content of its line and the line has no leading
    // whitespace.
    let mut at_line_start = true;
    let mut line_has_whitespace = false;
    let mut i = 0;

    loop {
        // Drop the consumed prefix so the window stays item-sized.
        //
        // Amortized: only compact once the consumed prefix is at least
        // half the buffer. When no col-0 item follows (every remaining
        // item is indented) the window holds the rest of the file, and
        // draining on every item would shift the whole tail each time:
        // O(N^2) (40k indented transactions took 6.5 s). With the
        // half-buffer rule a drain moves at most as many tokens as it
        // drops, so total movement is O(N). In the common case `i` sits
        // at the next item start, i.e. at the end of an item-sized
        // window, so the condition holds and the window stays small.
        // Below the threshold `i` simply carries over as the read
        // offset; `item_starts` stays in absolute window indices.
        while matches!(item_starts.front(), Some(&k) if k <= i) {
            item_starts.pop_front();
        }
        if i > 0 && i * 2 >= tokens.len() {
            #[cfg(test)]
            test_counters::TOKENS_MOVED.with(|c| c.set(c.get() + (tokens.len() - i)));
            tokens.drain(..i);
            for start in &mut item_starts {
                *start -= i;
            }
            i = 0;
        }

        // Skip the next item's leading trivia (rule 2 accumulates it
        // in `pending_leading`) and pull tokens until the window holds
        // the item's first content token AND the start of the NEXT
        // top-level item; the current item is then fully buffered,
        // because every emit helper below terminates at the next
        // non-indented line (blank line, col-0 comment, top-level
        // content) or EOF.
        //
        // Deviates from Python beancount, deliberately: an indented `;`
        // comment line that no item continues (after a column-0 comment, a
        // blank line, or at the top of the file: `; note` then
        // `  ; continued`) is its indent and its comment, both trivia here,
        // so it is a comment, as it reads. beancount 3.2.3 reports
        // `syntax error, unexpected INDENT` there (its grammar takes an
        // indent only inside an entry). Rejecting a comment is not copied.
        // (After a directive that takes no metadata, `option` or `pushtag`,
        // the line is that directive's, and rejected as beancount does.)
        // Pinned by
        // `test_parse_indented_comment_after_a_column_0_comment_is_accepted`
        // (`tests/bison_recovery_model.rs`); the parse-error parity harness
        // drops beancount's error there (`is_indented_comment_indent_error`).
        loop {
            while i < tokens.len() && tokens[i].0.is_trivia() {
                pending_leading.push((tokens[i].0, tokens[i].1.clone()));
                i += 1;
            }
            if matches!(item_starts.back(), Some(&k) if k > i) || stream_done {
                break;
            }
            let Some((kind, range)) = stream.next() else {
                stream_done = true;
                break;
            };
            observer.token(kind, &range);
            let idx = tokens.len();
            let is_content = !kind.is_trivia();
            if is_content && at_line_start && !line_has_whitespace {
                item_starts.push_back(idx);
            }
            match kind {
                SyntaxKind::NEWLINE => {
                    at_line_start = true;
                    line_has_whitespace = false;
                }
                SyntaxKind::WHITESPACE if at_line_start => line_has_whitespace = true,
                _ if is_content => at_line_start = false,
                _ => {}
            }
            tokens.push((kind, range));
        }

        if i >= tokens.len() {
            break;
        }

        // Non-trivia at the top level. Identify what kind of line
        // starts here. Both branches share the same trivia-
        // attachment + node-emission shape: drain pending trivia
        // around `start_node(kind)` per rule 2 (the FIRST
        // non-trivia content's pending trivia attaches under
        // SOURCE_FILE; subsequent runs attach INSIDE the new
        // node), emit the body, then `finish_node()`.
        let node_kind = identify_directive(&tokens, i, source).unwrap_or(SyntaxKind::ERROR_NODE);
        // The leading trivia is inside the node except before the first
        // content of the file.
        let leading_inside = seen_first_content;
        let node_start = match pending_leading.first() {
            Some((_, range)) if leading_inside => range.start,
            _ => tokens[i].1.start,
        };
        observer.item(node_kind, node_start);
        let mut direct = false;
        // Tree-less parse: whether this item's last line starts inside a
        // multi-line string (the tree path asks only where a chunk could end).
        let mut sealed = false;
        // Direct loader parse (ADR-0013, `cst::direct`): a plain item is
        // converted straight from the tokens, before it is built at all. Its
        // node is the item (`leading_inside`), and it never ends on a line
        // inside a string (the sink refuses one), so `sealed` stays false.
        if treeless && S::DIRECT && leading_inside {
            let pinned =
                tree_pending && (last_tree_kind == SyntaxKind::OPEN_DIRECTIVE || last_tree_sealed);
            if let Some(next) = sink.try_direct_parse(
                &tokens,
                i,
                node_kind,
                node_start,
                &pending_leading,
                pinned,
                observer,
            ) {
                observer.item_end();
                i = next;
                let end = tokens.get(i).map_or(source.len(), |(_, r)| r.start);
                if tree_pending {
                    flush(&mut builder, observer, sink, &mut flushed, &mut padding);
                    tree_pending = false;
                    debug_assert_eq!(flushed, node_start, "the chunk ends at the item");
                }
                sink.commit_direct(end, observer);
                flushed = end;
                direct = true;
            }
        }
        if direct {
            // Converted above.
        } else if treeless {
            // Tree-less loader parse (ADR-0012, `cst::flat`): the item is built
            // into the flat buffer by the same emit functions, then either
            // converted straight from it or replayed into the tree builder.
            let first = pending_leading
                .first()
                .map_or(tokens[i].1.start, |(_, r)| r.start);
            flat.begin(first);
            i = emit_item(
                &mut flat,
                source,
                &tokens,
                i,
                node_kind,
                leading_inside,
                &pending_leading,
                observer,
            );
            observer.item_end();
            let end = tokens.get(i).map_or(source.len(), |(_, r)| r.start);
            sealed = last_line_starts_in_a_string(source, &tokens[..i]);
            // A chunk never ends right after an `open`, nor after an item
            // whose last line starts inside a multi-line string (below), and
            // taking this item out of the tree ends a chunk before it and
            // after it.
            let placed = leading_inside
                && !sealed
                && !(tree_pending
                    && (last_tree_kind == SyntaxKind::OPEN_DIRECTIVE || last_tree_sealed));
            direct = sink.try_direct(&flat, node_kind, node_start, end, placed, observer);
            if direct {
                if tree_pending {
                    flush(&mut builder, observer, sink, &mut flushed, &mut padding);
                    tree_pending = false;
                    debug_assert_eq!(flushed, node_start, "the chunk ends at the item");
                }
                sink.commit_direct(end, observer);
                flushed = end;
            } else {
                flat.replay(&mut builder);
            }
        } else {
            i = emit_item(
                &mut builder,
                source,
                &tokens,
                i,
                node_kind,
                leading_inside,
                &pending_leading,
                observer,
            );
            observer.item_end();
        }
        seen_first_content = true;
        if !direct {
            tree_pending = true;
            last_tree_kind = node_kind;
            last_tree_sealed = sealed;
        }
        pending_leading.clear();
        // Never after an `open`: `convert::open_body_holds_a_failed_line`
        // reads the tokens after it, into the next item, so that item must
        // be in the same chunk.
        if S::ACTIVE && node_kind != SyntaxKind::OPEN_DIRECTIVE {
            // Everything before `i` is built: the item ends where the next
            // token starts.
            let end = tokens.get(i).map_or(source.len(), |(_, r)| r.start);
            // Parallel parse: the region ends here. Never at the end of the
            // text, whose trailing trivia and last chunk are the loop's
            // below, as in a whole parse.
            let mut stop = S::STOPS
                && end >= sink.stop_at()
                && end < source.len()
                && stream.restartable_at(end);
            // A tree-less item left nothing to hand over (`tree_pending` is
            // always set on the tree path).
            let mut hand_over =
                tree_pending && (stop || end - flushed >= sink.chunk_bytes().max(1));
            // Never where the item's last line starts inside a multi-line
            // string either: `convert::previous_line_is_a_gap` reads that
            // string, a token of this item, for an indented first line of the
            // next item (the line before it is the string's statement line,
            // not the comment or blank line its own text may look like), so
            // the next item must be in the same chunk (#3203). Asked only
            // where a chunk could end; the tree-less parse asked it of every
            // item, above.
            if (stop || hand_over)
                && (sealed || (!treeless && last_line_starts_in_a_string(source, &tokens[..i])))
            {
                stop = false;
                hand_over = false;
            }
            if hand_over {
                flush(&mut builder, observer, sink, &mut flushed, &mut padding);
                tree_pending = false;
                debug_assert_eq!(flushed, end, "a chunk covers its text exactly");
            }
            if stop {
                stopped = true;
                break;
            }
        }
    }

    // File-trailing trivia: drain any pending under SOURCE_FILE.
    emit_tokens(&mut builder, source, std::mem::take(&mut pending_leading));

    if S::ACTIVE && !stopped {
        flush(&mut builder, observer, sink, &mut flushed, &mut padding);
        debug_assert_eq!(flushed, source.len(), "the chunks cover the text");
    }
    builder.finish_node();
    let (root, cache) = builder.finish_keeping_cache();
    if let Some(slot) = keep {
        *slot = Some(cache);
    }
    SyntaxNode::new_root(root)
}

/// Test-only instrumentation for [`parse_structured`]'s token window.
#[cfg(test)]
mod test_counters {
    use std::cell::Cell;

    thread_local! {
        /// Total number of retained tokens shifted by window compaction
        /// (`tokens.drain(..i)` moves `tokens.len() - i` entries). A
        /// deterministic proxy for the compaction cost: it must stay
        /// O(N) in the token count, never O(N^2).
        pub(super) static TOKENS_MOVED: Cell<usize> = const { Cell::new(0) };
    }
}

/// Emit one top-level item starting at `tokens[i]`: its node of `node_kind`,
/// with the leading trivia inside it (`leading_inside`) or before it.
/// Returns the index past the item.
///
/// # A deliberate second reading (Canonical-Function Discipline, rule 2)
///
/// This function and the emit functions it calls (`emit_transaction_body`,
/// `emit_posting_line`, `emit_amount`, `emit_cost_spec`,
/// `emit_price_annotation`, `emit_directive_body`) are the canonical
/// definition of which tokens form which node. For a subset of
/// transactions, prices and balances, `cst::direct` (ADR-0013) re-reads
/// these decisions from the tokens, without calling them, in the loader's
/// direct parse. Its module docs name this site. The two are held equal by
/// the debug replay (`convert::debug_check_direct_parse`: every directly
/// parsed item is built again here, with a fresh recorder that must record
/// nothing, and must convert to the same directive), the on-vs-off property
/// test (`test_direct_parse_equals_treeless_parse_on_generated_ledgers`),
/// `streamed_parse_parity` (every comparison at all three
/// `StreamedBuild` settings) and the fuzz modes (`fuzz_streamed_eq_whole`
/// runs all three settings).
///
/// Revisit when you change how a transaction, posting or metadata line is
/// cut here, or when the recorder gains a line check: `cst::direct` must
/// follow, decline the shape, or both paths must be generated from one
/// grammar description (ADR-0013, "Alternatives").
#[allow(clippy::inline_always, clippy::too_many_arguments)]
#[inline(always)]
fn emit_item<'s, B: TreeSink<'s>, O: BuildObserver>(
    builder: &mut B,
    source: &'s str,
    tokens: &[Token],
    i: usize,
    node_kind: SyntaxKind,
    leading_inside: bool,
    pending_leading: &[Token],
    observer: &mut O,
) -> usize {
    if leading_inside {
        builder.start_node(node_kind.into());
        emit_tokens(builder, source, pending_leading.iter().cloned());
    } else {
        emit_tokens(builder, source, pending_leading.iter().cloned());
        builder.start_node(node_kind.into());
    }
    let leading: &[Token] = if leading_inside { pending_leading } else { &[] };
    let i = match node_kind {
        SyntaxKind::TRANSACTION => {
            emit_transaction_body(builder, source, tokens, i, leading, observer)
        }
        SyntaxKind::ERROR_NODE => emit_through_terminator(builder, source, tokens, i),
        // Recognized directive (PR 2.1a / 2.3 single-line shapes):
        // header + optional indented META_ENTRY sub-lines.
        _ => emit_directive_body(builder, source, tokens, i, leading, observer),
    };
    builder.finish_node();
    i
}

/// Direct loader parse, for the drift guards (debug builds, and verify mode;
/// ADR-0013): builds the item at
/// `tokens[i]` into `flat` as the tree-less parse builds it, its leading
/// trivia `leading` inside its node, telling `observer` (a fresh recorder)
/// what the builder tells it. Returns the index past the item.
#[allow(clippy::too_many_arguments)]
pub(super) fn debug_build_flat_item<'s, O: BuildObserver>(
    flat: &mut FlatItem<'s>,
    source: &'s str,
    tokens: &[Token],
    i: usize,
    node_kind: SyntaxKind,
    node_start: usize,
    leading: &[Token],
    observer: &mut O,
) -> usize {
    for (kind, range) in leading.iter().chain(tokens.get(i..).unwrap_or_default()) {
        observer.token(*kind, range);
    }
    flat.begin(leading.first().map_or(tokens[i].1.start, |(_, r)| r.start));
    observer.item(node_kind, node_start);
    let next = emit_item(flat, source, tokens, i, node_kind, true, leading, observer);
    observer.item_end();
    next
}

/// Whether the line before the one `tokens` end at (the line they end on,
/// when the last is not a `NEWLINE`) starts inside a multi-line `STRING`:
/// whether a `STRING` holding a `\n` stands after the `NEWLINE` token before
/// that line. `convert::previous_line_is_a_gap` reads that string, and the
/// line it starts on, for an indented line right after, so a streamed chunk
/// must not end there (`build_structured_stripped_chunked`). A token the
/// window has already dropped is before the current item, which starts a
/// line, so it cannot hold the line's start.
///
/// Reads the last line's tokens, and the text of its strings only.
pub(super) fn last_line_starts_in_a_string(source: &str, tokens: &[Token]) -> bool {
    let line = match tokens.split_last() {
        Some(((SyntaxKind::NEWLINE, _), before)) => before,
        _ => tokens,
    };
    for (kind, range) in line.iter().rev() {
        match kind {
            SyntaxKind::NEWLINE => return false,
            SyntaxKind::STRING
                if source
                    .as_bytes()
                    .get(range.clone())
                    .is_some_and(|text| text.contains(&b'\n')) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Emit a sequence of `(kind, range)` tokens into the builder.
fn emit_tokens<'s, B: TreeSink<'s>>(
    builder: &mut B,
    source: &'s str,
    tokens: impl IntoIterator<Item = (SyntaxKind, Range<usize>)>,
) {
    for (kind, range) in tokens {
        builder.token(kind.into(), &source[range]);
    }
}

/// Consume `tokens[i..]` into `builder` up to and including the
/// next `NEWLINE` token (or EOF). Returns the new index `i`.
fn emit_through_terminator<'s, B: TreeSink<'s>>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
) -> usize {
    while i < tokens.len() {
        let (kind, ref range) = tokens[i];
        builder.token(kind.into(), &source[range.clone()]);
        i += 1;
        if kind == SyntaxKind::NEWLINE {
            break;
        }
    }
    i
}

/// Consume one indented sub-line of a directive or transaction
/// body, wrapping it in a `META_ENTRY` node iff it's metadata
/// (i.e., starts `WS META_KEY ...`).
///
/// Phase 2.2a structural wrapping: each metadata sub-line becomes
/// its own `META_ENTRY` node containing the indent `WHITESPACE`,
/// the `META_KEY`, the rest of the line's content tokens, and —
/// when present — the terminator `NEWLINE`. An UNTERMINATED final
/// metadata sub-line at EOF (per rule 5 of `cst::trivia`) is still
/// wrapped: its `META_ENTRY` simply ends at the last content token
/// with no `NEWLINE` child. Token kinds inside the `META_ENTRY`
/// stay flat — phase 3's typed-AST surface will expose `key()` and
/// `value()` accessors that walk these children. Indented
/// `;`-comments flow through as flat children, NOT wrapped in
/// `META_ENTRY`. POSTING lines are recognized earlier in
/// `emit_transaction_body` and never reach this helper.
fn emit_body_sub_line<'s, B: TreeSink<'s>, O: BuildObserver>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    i: usize,
    on_posting: bool,
    observer: &mut O,
) -> usize {
    if starts_meta_sub_line(tokens, i) {
        builder.start_node(SyntaxKind::META_ENTRY.into());
        let next = emit_through_terminator(builder, source, tokens, i);
        builder.finish_node();
        observer.meta(&tokens[i..next], on_posting);
        next
    } else {
        emit_through_terminator(builder, source, tokens, i)
    }
}

/// Returns true iff `tokens[i..]` starts an indented `WS META_KEY ...`
/// metadata sub-line.
///
/// **Single source of truth** for the `WS + META_KEY` recognition
/// pattern. Used by both `emit_body_sub_line` (decides whether to
/// open a `META_ENTRY` node around the sub-line) and
/// `is_indented_directive_continuation`'s `META_KEY` arm (decides
/// whether the directive body should keep consuming). Routing both
/// call sites through one helper prevents the predicate-pair drift
/// hazard where one widens (e.g. admits a different indent token)
/// without the other and the parser starts consuming sub-lines
/// without wrapping them, or wrapping sub-lines that the body loop
/// never reaches.
fn starts_meta_sub_line(tokens: &[(SyntaxKind, Range<usize>)], i: usize) -> bool {
    matches!(tokens.get(i), Some((SyntaxKind::WHITESPACE, _)))
        && matches!(tokens.get(i + 1), Some((SyntaxKind::META_KEY, _)))
}

/// Consume the header line through its terminator NEWLINE, then
/// keep consuming any indented metadata sub-lines OR indented
/// `;`/`%` comment lines that follow at the same logical block.
///
/// The Directive-Terminator Rule (see `cst::trivia`) declares that
/// a directive carrying metadata spans multiple lines: its last
/// content token is the last content token of its LAST sub-line,
/// not the header. Stopping at the header NEWLINE would orphan
/// metadata under `SOURCE_FILE` and silently violate the rule. PR
/// 2.1a wraps the full multi-line span; PR 2.2 will introduce a
/// `META_ENTRY` sub-node around each `WHITESPACE META_KEY ...
/// NEWLINE` run inside.
///
/// A continuation sub-line is recognized as `WHITESPACE` (the
/// indent) followed by either:
/// - `META_KEY` — the standard metadata sub-line, or
/// - any comment-class trivia token (per [`is_comment_token`]: `;`,
///   `%`, `#!`, `#+`) — an indented documentation comment between
///   metadata entries (a common Beancount idiom; keeping it inside
///   the directive prevents subsequent metadata from getting
///   orphaned to `SOURCE_FILE`).
///
/// Anything else — a blank line, a non-indented top-level token,
/// EOF — terminates the directive. Blank-line separated metadata
/// blocks are currently a known limitation: a `\n` between two
/// metadata entries closes the directive and orphans the second
/// entry. PR 2.2's grammar will likely subsume this when it
/// introduces `META_ENTRY` structure.
fn emit_directive_body<'s, B: TreeSink<'s>, O: BuildObserver>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
    leading: &[Token],
    observer: &mut O,
) -> usize {
    let header = i;
    i = emit_through_terminator(builder, source, tokens, i);
    observer.header(leading, &tokens[header..i]);
    // PROSPECTIVELY scan the upcoming indented-content block for
    // any `WS META_KEY`. If the block contains metadata, any
    // indented comments anywhere in it — including BEFORE the
    // first META_KEY (the "doc-comment-for-the-following-field"
    // idiom) — are continuations that belong inside the directive.
    // If the block contains NO metadata, an indented comment is
    // inter-directive trivia (rule 2) or file-trailing (rule 4)
    // and must not be absorbed. Per-line bookkeeping was tried in
    // v4 but couldn't see the META_KEY that came AFTER a leading
    // comment, so a comment-before-first-metadata silently closed
    // the directive and orphaned the metadata.
    let block_has_meta = upcoming_indented_block_has_meta(tokens, i);
    while is_indented_directive_continuation(tokens, i, block_has_meta) {
        i = emit_body_sub_line(builder, source, tokens, i, false, observer);
    }
    i
}

/// Consume the transaction header through its terminator NEWLINE,
/// then keep consuming ANY indented sub-line (postings, metadata,
/// indented comments — any line starting with `WHITESPACE`
/// followed by a non-`NEWLINE` token).
///
/// **Phase 2.2b attributes metadata by indent depth.** Beancount
/// distinguishes TRANSACTION-level metadata (at the transaction's
/// standard indent, typically two spaces, before any posting OR
/// interspersed between postings at that same indent) from
/// POSTING-attached metadata (at a DEEPER indent following a
/// posting line). The transaction-level case stays a direct child
/// of `TRANSACTION`; the posting-attached case becomes a child of
/// the preceding `POSTING` node.
///
/// State machine: walk the body lines while tracking the indent
/// width of the most-recently-opened `POSTING` (if any). For each
/// sub-line:
///
/// - **Posting line** (`WS [(FLAG | STAR | PENDING_KW | HASH |
///   single-char CURRENCY) WS] ACCOUNT ...`, full flag set per
///   [`starts_posting_sub_line`]):
///   close the open POSTING if any, then open a new POSTING and
///   consume the line. **Sibling POSTING indents are not required
///   to be uniform**: a transaction with postings at different
///   indent depths produces sibling POSTING nodes whose
///   `open_posting_indent` reflects each one's own header indent.
///   Subsequent metadata belongs to the most-recently-opened
///   POSTING, whatever either line's indent (by position, as in
///   beancount). Beancount's grammar uses uniform
///   indentation by convention, so this is a defensive (not
///   primary) shape; pinned by
///   `postings_at_increasing_indents_produce_siblings_and_meta_attributes_to_latest`.
/// - **Metadata sub-line** (`WS META_KEY ...`): if a POSTING is
///   open, emit the `META_ENTRY` INSIDE it, whatever the line's
///   indent; otherwise (before the first posting) at TRANSACTION
///   level. Beancount attributes metadata by POSITION: a `key: value`
///   line after a posting and before the next one is that posting's,
///   even indented less than the posting (`    Assets:A 1 USD` then
///   `\tkey: 1`, or ` key: 1`; bean-check 3.2.3, #3305).
/// - **Indented comment line** (`WS COMMENT` / `WS PERCENT_COMMENT`):
///   apply the same indent-attribution rule as metadata. If the
///   comment is strictly more indented than the open POSTING, it
///   stays INSIDE the POSTING (preserving the doc-comment-for-
///   following-posting-metadata idiom — a deeper-indented `; doc`
///   followed by deeper-indented `key: value` should both belong
///   to the same posting). So does a comment, at any indent, that
///   only comments lie between and a metadata line: that metadata is
///   the posting's (by position), and the comment stays with it.
///   Otherwise close any open POSTING and
///   emit the comment flat at TRANSACTION level (matches the
///   `posting_with_indented_comment_between_postings_terminates_posting`
///   test, where the comment is at the SAME indent as the postings
///   and is therefore transaction-level inter-posting trivia).
/// - **Any other indented content** (`WS STRING`, `WS NUMBER`,
///   unrecognized shape): close any open POSTING and emit the line
///   flat at TRANSACTION level. We don't know what to do with it
///   structurally; flat-passthrough preserves bytes.
///
/// Indent width is measured by [`indent_columns`]: a tab counts as two
/// columns, as the LSP's surface cleanup rewrites it, so formatting a file
/// never moves a comment or metadata line onto another node.
///
/// Compared with `emit_directive_body` (which only continues on
/// `WS META_KEY` and gated `WS COMMENT`), transactions have a
/// looser body shape. PR 2.2c will introduce `AMOUNT` /
/// `COST_SPEC` / `PRICE_ANNOTATION` sub-nodes INSIDE `POSTING`;
/// for now the POSTING's content tokens (account, amount,
/// currency, etc.) stay flat children of POSTING.
///
/// Termination: a blank line (NEWLINE alone, or WHITESPACE then
/// NEWLINE), any non-indented top-level token, or EOF. Any open
/// POSTING is closed before returning.
// Forced, as the chunked builder (`parse_structured_from_sink`) tipped
// the inliner into an out-of-line call per transaction (+2% on `check/simple`).
#[allow(clippy::inline_always)]
#[inline(always)]
fn emit_transaction_body<'s, B: TreeSink<'s>, O: BuildObserver>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
    leading: &[Token],
    observer: &mut O,
) -> usize {
    let header = i;
    i = emit_through_terminator(builder, source, tokens, i);
    observer.header(leading, &tokens[header..i]);

    let mut open_posting_indent: Option<usize> = None;

    while is_indented_transaction_body_line(tokens, i) {
        let sub_line_indent = indent_width(source, tokens, i);

        if starts_posting_sub_line(tokens, i) {
            if open_posting_indent.is_some() {
                builder.finish_node();
            }
            builder.start_node(SyntaxKind::POSTING.into());
            open_posting_indent = Some(sub_line_indent);
            let line = i;
            i = emit_posting_line(builder, source, tokens, i, observer);
            observer.posting(&tokens[line..i]);
        } else if starts_meta_sub_line(tokens, i) {
            // Beancount attributes metadata by POSITION: a `key: value`
            // line following a posting attaches to that posting, at any
            // indent, so an open POSTING stays open.
            let on_posting = open_posting_indent.is_some();
            i = emit_body_sub_line(builder, source, tokens, i, on_posting, observer);
        } else if starts_indented_comment(tokens, i) {
            // Comments use the STRICT (`>`) rule: deeper-indented
            // comments stay INSIDE the open POSTING; same-or-shallower
            // comments close the POSTING and emit flat at TRANSACTION
            // level, unless metadata follows them before anything else:
            // that metadata is the posting's by position, so the POSTING
            // stays open for it, and the comments with it.
            if open_posting_indent.is_none() || !upcoming_indented_block_has_meta(tokens, i) {
                close_open_posting_unless_attached(
                    builder,
                    &mut open_posting_indent,
                    sub_line_indent,
                );
            }
            let line = i;
            i = emit_through_terminator(builder, source, tokens, i);
            observer.body(&tokens[line..i]);
        } else {
            // Catch-all: any other indented content (e.g., `WS
            // STRING`, `WS NUMBER`, or unrecognized shapes that
            // future error-recovery work might surface). Close any
            // open POSTING and emit flat at TRANSACTION level. PR
            // 2.2c (AMOUNT / COST_SPEC / PRICE_ANNOTATION) lives
            // INSIDE a `POSTING` and reaches the parser through
            // `starts_posting_sub_line`, never this branch — but
            // if a future continuation form (e.g., multi-line
            // postings) gets added, this branch is where it would
            // need to be teased apart from genuine other content.
            if open_posting_indent.is_some() {
                builder.finish_node();
                open_posting_indent = None;
            }
            let line = i;
            i = emit_through_terminator(builder, source, tokens, i);
            observer.body(&tokens[line..i]);
        }
    }

    if open_posting_indent.is_some() {
        builder.finish_node();
    }

    i
}

/// Consume a posting sub-line through its terminator NEWLINE (or
/// EOF), wrapping the `AMOUNT`, `COST_SPEC`, and `PRICE_ANNOTATION`
/// sub-structures inside the already-open `POSTING` node.
///
/// Preconditions: the caller has opened a `POSTING` node and is
/// positioned at the first token of the posting line (`WS`).
/// `starts_posting_sub_line(tokens, i)` must hold.
///
/// Body shape (after the `WS [(flag) WS] ACCOUNT` prefix):
///
/// - `AMOUNT` is the units amount: `[(MINUS | PLUS)] NUMBER
///   [WS CURRENCY]`, or a bare `CURRENCY`. Mirrors the legacy AST
///   `parse_incomplete_amount`: NUMBER + optional CURRENCY, or
///   CURRENCY alone. Wrapping skips intervening `WHITESPACE`
///   between AMOUNT and CURRENCY so the sub-node owns both.
/// - `COST_SPEC` is a bracketed cost annotation, opened by
///   `L_BRACE` (per-unit), `L_BRACE_HASH` (per-unit + total), or
///   `L_DOUBLE_BRACE` (total-only), and closed by the matching
///   `R_BRACE` / `R_DOUBLE_BRACE`. Contents stay flat children;
///   phase 3 typed-AST will surface accessors. Per rule 5 of
///   `cst::trivia`, an unclosed brace at EOF still gets wrapped
///   (the `COST_SPEC` simply has no matching close-brace child).
/// - `PRICE_ANNOTATION` is opened by `AT` (per-unit price) or
///   `AT_AT` (total price). Its trailing amount is recursively
///   wrapped in `AMOUNT` so the structure mirrors the units-amount
///   case: `PRICE_ANNOTATION(AT [WS AMOUNT])`. The typed-AST
///   decodes per-unit-vs-total by the opener token kind, then
///   walks the `AMOUNT` child for the number/currency.
///
/// Canonical order on a well-formed posting line is `ACCOUNT
/// [AMOUNT] [COST_SPEC] [PRICE_ANNOTATION]`. The state machine
/// here is order-independent at the recognition level (each sub-
/// structure wraps when its opener token is encountered), so a
/// malformed posting with reordered or duplicated sub-structures
/// still round-trips byte-identically — duplicates each get their
/// own wrapper.
///
/// Trailing tokens (`WHITESPACE`, `COMMENT`, `PERCENT_COMMENT`,
/// `NEWLINE`) that follow the last recognized sub-structure stay
/// as flat children of `POSTING`.
fn emit_posting_line<'s, B: TreeSink<'s>, O: BuildObserver>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
    observer: &mut O,
) -> usize {
    // Emit the indent `WHITESPACE`.
    if let Some((SyntaxKind::WHITESPACE, range)) = tokens.get(i) {
        builder.token(SyntaxKind::WHITESPACE.into(), &source[range.clone()]);
        i += 1;
    }

    // Optional flag (`FLAG` / `STAR` / `PENDING_KW` / `HASH` /
    // single-char `CURRENCY`) + separating `WHITESPACE`. Mirrors
    // `starts_posting_sub_line`'s flag arm.
    let next = tokens.get(i).map(|(k, _)| *k);
    let is_flag = match next {
        Some(SyntaxKind::FLAG | SyntaxKind::STAR | SyntaxKind::PENDING_KW | SyntaxKind::HASH) => {
            true
        }
        Some(SyntaxKind::CURRENCY) => tokens[i].1.len() == 1,
        _ => false,
    };
    if is_flag {
        // Emit flag + WHITESPACE pair.
        if let Some((kind, range)) = tokens.get(i) {
            builder.token((*kind).into(), &source[range.clone()]);
            i += 1;
        }
        if let Some((SyntaxKind::WHITESPACE, range)) = tokens.get(i) {
            builder.token(SyntaxKind::WHITESPACE.into(), &source[range.clone()]);
            i += 1;
        }
    }

    // Emit the required ACCOUNT.
    if let Some((SyntaxKind::ACCOUNT, range)) = tokens.get(i) {
        builder.token(SyntaxKind::ACCOUNT.into(), &source[range.clone()]);
        i += 1;
    }

    // Scan post-ACCOUNT tokens, wrapping AMOUNT / COST_SPEC /
    // PRICE_ANNOTATION as openers appear. Anything else flows as
    // flat children of POSTING.
    while i < tokens.len() {
        let (kind, range) = (tokens[i].0, tokens[i].1.clone());
        if kind == SyntaxKind::NEWLINE {
            builder.token(kind.into(), &source[range]);
            i += 1;
            break;
        }
        if starts_amount(tokens, i) {
            i = emit_amount(builder, source, tokens, i);
            continue;
        }
        if matches!(
            kind,
            SyntaxKind::L_BRACE | SyntaxKind::L_BRACE_HASH | SyntaxKind::L_DOUBLE_BRACE,
        ) {
            let cost = i;
            i = emit_cost_spec(builder, source, tokens, i);
            observer.cost_spec(&tokens[cost..i]);
            continue;
        }
        if matches!(kind, SyntaxKind::AT | SyntaxKind::AT_AT) {
            i = emit_price_annotation(builder, source, tokens, i);
            continue;
        }
        // Flat passthrough (WHITESPACE, COMMENT, PERCENT_COMMENT,
        // anything else).
        builder.token(kind.into(), &source[range]);
        i += 1;
    }

    i
}

/// Returns true iff `tokens[i..]` starts an AMOUNT-shape token
/// run: an arithmetic-expression operand (`NUMBER`, `L_PAREN`, or
/// signed variants), or a bare `CURRENCY`. Used by
/// `emit_posting_line` to gate whether to open an `AMOUNT` wrapper.
fn starts_amount(tokens: &[(SyntaxKind, Range<usize>)], i: usize) -> bool {
    match tokens.get(i).map(|(k, _)| *k) {
        Some(SyntaxKind::NUMBER | SyntaxKind::CURRENCY | SyntaxKind::L_PAREN) => true,
        Some(SyntaxKind::MINUS | SyntaxKind::PLUS) => {
            // Look PAST whitespace: beancount allows a space between a unary
            // sign and its operand (`- 7.5 USD`, pinned by the lima fixture
            // `Arithmetic.NumberExprNegative`). Requiring the operand to be
            // adjacent left the sign outside the `AMOUNT` node as a flat
            // `POSTING` child, where nothing reads it — so `- 7.5 USD` booked
            // as **+7.5**, silently, and the user saw only a downstream
            // "does not balance". Found while fixing the same silent drop for
            // `-,123.00` (issue #1892 discussion).
            starts_amount_operand(tokens, skip_signs(tokens, i))
        }
        _ => false,
    }
}

/// The index past a run of unary signs at `tokens[i]` and the whitespace
/// around them. beancount's `number_expr` takes any number of them (`(MINUS |
/// PLUS) number_expr` nests), so `--1`, `- -1` and `2 * - 3` are numbers
/// there (#2802); a run that stopped at the first sign left the rest outside
/// the `AMOUNT` node, which then reported a valid amount as malformed.
fn skip_signs(tokens: &[(SyntaxKind, Range<usize>)], mut i: usize) -> usize {
    while matches!(
        tokens.get(i).map(|(k, _)| *k),
        Some(SyntaxKind::MINUS | SyntaxKind::PLUS | SyntaxKind::WHITESPACE)
    ) {
        i += 1;
    }
    i
}

/// Returns true iff `tokens[i]` is an arithmetic operator
/// (`PLUS` / `MINUS` / `STAR` / `SLASH`).
const fn is_arith_op(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::PLUS | SyntaxKind::MINUS | SyntaxKind::STAR | SyntaxKind::SLASH,
    )
}

/// Emit an `AMOUNT` node containing the units amount.
///
/// Recognizes Python beancount's `parse_expr` grammar shape:
/// `[sign] operand ([WS] op [WS] [sign] operand)* [WS CURRENCY]`,
/// where `operand` is `NUMBER` or a parenthesized sub-expression
/// `L_PAREN expr R_PAREN`. Also accepts a bare `CURRENCY`
/// (currency-only amount). Closes the PR 2.2c.1 deferred
/// divergence: `bean-check` accepts `10+5 USD`, `-10+5 USD`, and
/// `-(10+5) USD`; this helper now wraps them as a single `AMOUNT`
/// node containing the full expression tokens flat (sign + operands
/// + operators + currency).
///
/// Stops at the first token that doesn't fit the grammar (e.g.,
/// `L_BRACE` cost-spec opener, `AT` price opener, `NEWLINE`,
/// `COMMENT`, etc.). Returns the new index.
fn emit_amount<'s, B: TreeSink<'s>>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
) -> usize {
    builder.start_node(SyntaxKind::AMOUNT.into());

    // Currency-only amount: bare `CURRENCY` and nothing more.
    if matches!(tokens.get(i).map(|(k, _)| *k), Some(SyntaxKind::CURRENCY))
        && !starts_amount_operand(tokens, i + 1)
    {
        let range = tokens[i].1.clone();
        builder.token(SyntaxKind::CURRENCY.into(), &source[range]);
        i += 1;
        builder.finish_node();
        return i;
    }

    // Optional leading sign, plus any whitespace between it and its operand.
    //
    // The gap must be consumed INSIDE the node: leaving it outside closed the
    // `AMOUNT` right after the sign, so `- 7.5 USD` produced two sibling
    // amounts (`AMOUNT(MINUS)` and `AMOUNT(NUMBER CURRENCY)`) and the sign was
    // never read — the posting booked as **+7.5**. `starts_amount` has already
    // confirmed an operand follows, so this cannot swallow a trailing space.
    // Any number of signs may stack (`--1`, `- -1`), see `skip_signs`.
    if matches!(
        tokens.get(i).map(|(k, _)| *k),
        Some(SyntaxKind::MINUS | SyntaxKind::PLUS),
    ) {
        let operand = skip_signs(tokens, i);
        while i < operand {
            let (kind, range) = (tokens[i].0, tokens[i].1.clone());
            builder.token(kind.into(), &source[range]);
            i += 1;
        }
    }

    // First operand.
    i = emit_amount_operand(builder, source, tokens, i);

    // Tail: zero or more `[WS] op [WS] [sign] operand` runs. Each
    // iteration commits the WS / op / WS / sign tokens BEFORE
    // dispatching the operand emission. Lookahead-only: do NOT
    // consume any token until the full op-operand prefix is
    // confirmed, so a trailing single WHITESPACE before CURRENCY
    // (the canonical `100 USD` shape) isn't accidentally consumed
    // as a leading op-prefix.
    loop {
        let mut j = i;
        if matches!(tokens.get(j).map(|(k, _)| *k), Some(SyntaxKind::WHITESPACE)) {
            j += 1;
        }
        let Some((op_kind, _)) = tokens.get(j) else {
            break;
        };
        if !is_arith_op(*op_kind) {
            break;
        }
        let op_kind = *op_kind;
        j += 1;
        if matches!(tokens.get(j).map(|(k, _)| *k), Some(SyntaxKind::WHITESPACE)) {
            j += 1;
        }
        // Optional signs before the next operand, any number of them
        // (`2 * - 3`, `2 * --3`), see `skip_signs`.
        let operand_start = if matches!(
            tokens.get(j).map(|(k, _)| *k),
            Some(SyntaxKind::MINUS | SyntaxKind::PLUS),
        ) {
            skip_signs(tokens, j)
        } else {
            j
        };
        if !starts_amount_operand(tokens, operand_start) {
            break;
        }
        // Commit tokens [i..operand_start) (WS? op WS? signs) into AMOUNT.
        while i < operand_start {
            let (kind, range) = (tokens[i].0, tokens[i].1.clone());
            // Sanity: the only non-op tokens we should be committing
            // here are WHITESPACE. The op token itself was already
            // verified.
            debug_assert!(
                kind == SyntaxKind::WHITESPACE || kind == op_kind || is_arith_op(kind),
                "unexpected token kind {kind:?} during op-prefix commit",
            );
            builder.token(kind.into(), &source[range]);
            i += 1;
        }
        i = emit_amount_operand(builder, source, tokens, i);
    }

    // Optional trailing CURRENCY, either directly adjacent (`100USD`,
    // `(10+5)USD`) or separated by WHITESPACE (`100 USD`).
    if matches!(tokens.get(i).map(|(k, _)| *k), Some(SyntaxKind::WHITESPACE))
        && matches!(
            tokens.get(i + 1).map(|(k, _)| *k),
            Some(SyntaxKind::CURRENCY),
        )
    {
        let ws_range = tokens[i].1.clone();
        builder.token(SyntaxKind::WHITESPACE.into(), &source[ws_range]);
        i += 1;
        let cur_range = tokens[i].1.clone();
        builder.token(SyntaxKind::CURRENCY.into(), &source[cur_range]);
        i += 1;
    } else if matches!(tokens.get(i).map(|(k, _)| *k), Some(SyntaxKind::CURRENCY)) {
        let cur_range = tokens[i].1.clone();
        builder.token(SyntaxKind::CURRENCY.into(), &source[cur_range]);
        i += 1;
    }

    builder.finish_node();
    i
}

/// Returns true iff `tokens[i]` starts an arithmetic-expression
/// operand (a bare `NUMBER` or a parenthesized sub-expression
/// opener `L_PAREN`). Used by `emit_amount` to gate operand
/// emission inside the op-loop tail.
fn starts_amount_operand(tokens: &[(SyntaxKind, Range<usize>)], i: usize) -> bool {
    matches!(
        tokens.get(i).map(|(k, _)| *k),
        Some(SyntaxKind::NUMBER | SyntaxKind::L_PAREN),
    )
}

/// Emit one operand of an arithmetic expression: either a bare
/// `NUMBER` or a parenthesized `L_PAREN expr R_PAREN` sub-
/// expression. The sub-expression's content tokens stay flat
/// children of the surrounding `AMOUNT` node (no separate
/// `EXPR` / `PAREN_GROUP` wrapping for now). Per rule 5, an
/// unclosed paren at EOF or NEWLINE stops without emitting a
/// closing paren — round-trip preserves bytes.
fn emit_amount_operand<'s, B: TreeSink<'s>>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
) -> usize {
    match tokens.get(i).map(|(k, _)| *k) {
        Some(SyntaxKind::NUMBER) => {
            let range = tokens[i].1.clone();
            builder.token(SyntaxKind::NUMBER.into(), &source[range]);
            i += 1;
        }
        Some(SyntaxKind::L_PAREN) => {
            // Emit opener.
            let range = tokens[i].1.clone();
            builder.token(SyntaxKind::L_PAREN.into(), &source[range]);
            i += 1;
            // Consume balanced content until matching R_PAREN.
            // Track nesting depth so `((1+2))` works. Stop at
            // NEWLINE / EOF (rule 5 unterminated case).
            let mut depth = 1usize;
            while depth > 0 {
                let Some((kind, range)) = tokens.get(i) else {
                    break;
                };
                let (kind, range) = (*kind, range.clone());
                if kind == SyntaxKind::NEWLINE {
                    break;
                }
                builder.token(kind.into(), &source[range]);
                i += 1;
                match kind {
                    SyntaxKind::L_PAREN => depth += 1,
                    SyntaxKind::R_PAREN => depth -= 1,
                    _ => {}
                }
            }
        }
        _ => {}
    }
    i
}

/// Emit a `COST_SPEC` node spanning `L_BRACE` / `L_BRACE_HASH` /
/// `L_DOUBLE_BRACE` ... matching `R_BRACE` / `R_DOUBLE_BRACE`. Per
/// rule 5 (unterminated final directive), an unclosed brace at
/// EOF or hitting a NEWLINE still gets wrapped — the `COST_SPEC`
/// simply has no matching close-brace child. Contents stay flat
/// children of `COST_SPEC`.
fn emit_cost_spec<'s, B: TreeSink<'s>>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
) -> usize {
    builder.start_node(SyntaxKind::COST_SPEC.into());

    // Emit opening brace token.
    if let Some((kind, range)) = tokens.get(i) {
        builder.token((*kind).into(), &source[range.clone()]);
        i += 1;
    }

    // Emit content tokens up to and including the matching close
    // brace, or until NEWLINE / EOF (unclosed-brace case).
    while i < tokens.len() {
        let (kind, range) = (tokens[i].0, tokens[i].1.clone());
        if kind == SyntaxKind::NEWLINE {
            // Unclosed brace: stop BEFORE the NEWLINE so the
            // NEWLINE remains a sibling of COST_SPEC (the
            // posting-line terminator), not a child.
            break;
        }
        builder.token(kind.into(), &source[range]);
        i += 1;
        if matches!(kind, SyntaxKind::R_BRACE | SyntaxKind::R_DOUBLE_BRACE) {
            break;
        }
    }

    builder.finish_node();
    i
}

/// Emit a `PRICE_ANNOTATION` node opened by `AT` or `AT_AT`,
/// optionally followed by `WS` and a nested `AMOUNT`. The nested
/// `AMOUNT` mirrors the units-amount wrapping above; the typed-AST
/// decodes per-unit-vs-total by inspecting the opener token kind
/// (`AT` vs `AT_AT`) and walks the `AMOUNT` child for the number
/// and currency. Avoids absorbing a trailing-only `WHITESPACE`
/// before a comment or `NEWLINE` (only swallows WS that precedes
/// an actual amount start).
fn emit_price_annotation<'s, B: TreeSink<'s>>(
    builder: &mut B,
    source: &'s str,
    tokens: &[(SyntaxKind, Range<usize>)],
    mut i: usize,
) -> usize {
    builder.start_node(SyntaxKind::PRICE_ANNOTATION.into());

    // Emit the `AT` / `AT_AT` opener.
    if let Some((kind, range)) = tokens.get(i) {
        builder.token((*kind).into(), &source[range.clone()]);
        i += 1;
    }

    // Optional intervening WHITESPACE, but only if an amount
    // follows; trailing-only WS belongs as a sibling of
    // PRICE_ANNOTATION, not a child.
    let ws_then_amount = matches!(tokens.get(i).map(|(k, _)| *k), Some(SyntaxKind::WHITESPACE),)
        && starts_amount(tokens, i + 1);
    if ws_then_amount {
        let ws_range = tokens[i].1.clone();
        builder.token(SyntaxKind::WHITESPACE.into(), &source[ws_range]);
        i += 1;
    }
    if starts_amount(tokens, i) {
        i = emit_amount(builder, source, tokens, i);
    }

    builder.finish_node();
    i
}

/// Close any currently-open POSTING node unless the indented comment
/// sub-line at `sub_line_indent` attaches to it: a `; doc` / `% doc`
/// sub-line attaches only when STRICTLY more indented (`>`). A
/// same-indent or shallower comment closes the POSTING and emits as
/// transaction-level inter-posting trivia, which
/// `posting_with_indented_comment_between_postings_terminates_posting`
/// pins as the formatter's contract. (Metadata attaches by position, not
/// indent, and never calls this; `emit_transaction_body` keeps the
/// POSTING open for a comment that metadata follows.)
///
/// Called with `open_posting_indent = None` is a no-op (no POSTING to
/// close).
fn close_open_posting_unless_attached<'s, B: TreeSink<'s>>(
    builder: &mut B,
    open_posting_indent: &mut Option<usize>,
    sub_line_indent: usize,
) {
    let attach = open_posting_indent.is_some_and(|p_indent| sub_line_indent > p_indent);
    if !attach && open_posting_indent.is_some() {
        builder.finish_node();
        *open_posting_indent = None;
    }
}

/// Returns true iff `tokens[i..]` starts a posting sub-line:
/// `WHITESPACE` (the indent) followed by `ACCOUNT`, or by an
/// optional flag (`FLAG` / `STAR` / `PENDING_KW` / `HASH` /
/// single-char `CURRENCY`) plus another `WHITESPACE` then
/// `ACCOUNT`. Mirrors the legacy AST parser's `parse_posting` shape
/// (`parser.rs:866-880`): indent, optional flag, then a required
/// account. The flag set MUST stay in sync with `parse_flag` in the
/// legacy parser (`Token::Star | Pending | Flag(_) | Hash` plus
/// single-char `Currency`) and with `identify_directive`'s
/// transaction-trigger arm above; drift would silently leave
/// HASH-flagged or single-char-CURRENCY-flagged posting lines flat
/// under `TRANSACTION` instead of wrapped in `POSTING`. The single-
/// char `CURRENCY`-as-flag arm exists because the lexer's priority-3
/// Currency-vs-Flag tie-break makes letters like `T`/`V`/`F`/`X`
/// tokenize as `CURRENCY`, but they still function as posting flags
/// by Beancount convention.
fn starts_posting_sub_line(tokens: &[(SyntaxKind, Range<usize>)], i: usize) -> bool {
    if !matches!(tokens.get(i), Some((SyntaxKind::WHITESPACE, _))) {
        return false;
    }
    if matches!(tokens.get(i + 1), Some((SyntaxKind::ACCOUNT, _))) {
        return true;
    }
    let has_flag = match tokens.get(i + 1) {
        Some((
            SyntaxKind::FLAG | SyntaxKind::STAR | SyntaxKind::PENDING_KW | SyntaxKind::HASH,
            _,
        )) => true,
        Some((SyntaxKind::CURRENCY, range)) => range.len() == 1,
        _ => false,
    };
    if !has_flag {
        return false;
    }
    // The space after the flag is optional, as in beancount, where the flag
    // and the account are separate tokens either way: `  !Assets:A  1 USD` is
    // a flagged posting there (#2802), and was an unrecognized line here.
    match tokens.get(i + 2) {
        Some((SyntaxKind::ACCOUNT, _)) => true,
        Some((SyntaxKind::WHITESPACE, _)) => {
            matches!(tokens.get(i + 3), Some((SyntaxKind::ACCOUNT, _)))
        }
        _ => false,
    }
}

/// Width of the leading `WHITESPACE` token at `tokens[i]` ([`indent_columns`]),
/// or 0 if there is no leading whitespace. Used by
/// `emit_transaction_body` to decide whether a metadata or
/// comment sub-line's indent is deeper than the surrounding
/// POSTING's indent (the posting-attached-metadata /
/// posting-attached-comment rule).
fn indent_width(source: &str, tokens: &[(SyntaxKind, Range<usize>)], i: usize) -> usize {
    match tokens.get(i) {
        Some((SyntaxKind::WHITESPACE, range)) => source
            .get(range.clone())
            .map_or(range.len(), indent_columns),
        _ => 0,
    }
}

/// The width of an indent, counting a tab as two columns: its length once
/// each tab is written as two spaces, which is what the LSP's surface cleanup
/// (`textDocument/formatting` on a file with errors) writes for a leading tab.
///
/// The body walk compares a comment line's indent with its posting's to
/// decide where it hangs ([`emit_transaction_body`]; a metadata line hangs by
/// position, as in beancount, whatever its indent).
/// Counted in bytes, a tab was one column, so a `  ; note` line after a
/// tab-indented posting was "deeper" and hung on that posting, while after
/// formatting (two spaces each) it was not and became the next posting's
/// leading comment: formatting changed what the file means. With the
/// rewrite's own count, every indent compares the same before and after it.
/// Beancount itself attributes by position, not indent, so no width is more
/// correct than another; this one is the one formatting cannot change.
pub fn indent_columns(indent: &str) -> usize {
    indent.len() + indent.bytes().filter(|&b| b == b'\t').count()
}

/// Returns true iff `kind` is one of the four comment-class trivia
/// token kinds: `COMMENT` (`;`), `PERCENT_COMMENT` (`%`), `SHEBANG`
/// (`#!`), or `EMACS_DIRECTIVE` (`#+`). Mirrors the comment subset
/// of `SyntaxKind::is_trivia()` and is the single source of truth
/// for the three call sites that need to decide whether a token
/// "is a comment" for body-continuation / indent-attribution
/// purposes (`starts_indented_comment`,
/// `upcoming_indented_block_has_meta`,
/// `is_indented_directive_continuation`). A new comment-class
/// token would otherwise require three coordinated edits;
/// `is_comment_token_covers_all_comment_class_trivia` in this
/// module's tests asserts membership stays in sync with `is_trivia`.
///
/// **Known CST/AST divergence**: The legacy AST parser's
/// `parse_posting_metadata` / `parse_transaction_directive` paths
/// in `crates/rustledger-parser/src/parser.rs` only treat
/// `Token::Comment` and `Token::PercentComment` as in-body trivia
/// for transaction / directive bodies. `Token::Shebang` and
/// `Token::EmacsDirective` are processed only at top level
/// (`parse_directive` dispatch). The lexer makes those two tokens
/// only of a column-0 line (#2928: anywhere else, an indented line
/// included, a `#!` / `#+` is a `#` and the token after it, as in
/// beancount), so they never stand in an indented body line here, and
/// a deeper-indented `#+STARTUP: overview` between two postings is a
/// parse error, not comment trivia (a `%` there is a FLAG, #2802). A
/// deeper-indented `;` comment is still INSIDE the POSTING for the CST while it
/// TERMINATES the transaction for the AST. Phase-isolated
/// in practice: the loader, LSP, validator, query, booking, and
/// CLI all run through the AST path; the only current
/// `parse_structured` consumers are this crate's corpus baseline
/// test and `examples/dump_top_level_directives.rs`. Phase 5
/// deletes `parse_flat` and the AST; that reconciliation should
/// adopt the CST behavior (consistent with `is_trivia()`'s
/// classification of all four comment-class tokens) rather than
/// the AST behavior (an indented comment-class line silently
/// terminating the directive is the surprising outcome).
const fn is_comment_token(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::COMMENT
            | SyntaxKind::PERCENT_COMMENT
            | SyntaxKind::SHEBANG
            | SyntaxKind::EMACS_DIRECTIVE,
    )
}

/// Returns true iff `tokens[i..]` starts an indented comment line:
/// `WHITESPACE` (the indent) followed by a comment-class token (per
/// [`is_comment_token`]). Used by `emit_transaction_body` to apply
/// the same indent-attribution rule to comments that it applies to
/// metadata.
fn starts_indented_comment(tokens: &[(SyntaxKind, Range<usize>)], i: usize) -> bool {
    matches!(tokens.get(i), Some((SyntaxKind::WHITESPACE, _)))
        && matches!(tokens.get(i + 1), Some((k, _)) if is_comment_token(*k))
}

/// Returns true iff `tokens[i..]` starts an indented line with
/// actual content: `WHITESPACE` followed by ANY non-`NEWLINE`
/// token. A blank line (`NEWLINE` alone, or `WHITESPACE NEWLINE`)
/// or EOF terminates the transaction body.
///
/// **Deliberate divergence from rule 4 of `cst::trivia`:** unlike
/// the single-line-directive body, a TRANSACTION body absorbs an
/// indented trailing `;`-comment AT EOF (file-trailing-ish) into
/// the directive. Rationale: documentation comments interleaved
/// with postings are a Beancount idiom, and forcing the body to
/// "back-track" the last comment if it's trailing would require
/// look-ahead the per-line predicate can't do without extra state.
/// Pinned by `transaction_trailing_indented_comment_at_eof_stays_inside`.
fn is_indented_transaction_body_line(tokens: &[(SyntaxKind, Range<usize>)], i: usize) -> bool {
    if !matches!(tokens.get(i), Some((SyntaxKind::WHITESPACE, _))) {
        return false;
    }
    !matches!(tokens.get(i + 1), Some((SyntaxKind::NEWLINE, _)) | None)
}

/// Scan forward through any indented `WS META_KEY` sub-lines or
/// `WS <comment>` sub-lines (per [`is_comment_token`]) starting at
/// `tokens[i..]`, returning `true` iff at least one of them is a
/// metadata (`WS META_KEY`) sub-line. Stops at the first line that
/// is neither metadata nor an indented comment (blank line,
/// non-indented top-level content, EOF).
fn upcoming_indented_block_has_meta(tokens: &[(SyntaxKind, Range<usize>)], mut i: usize) -> bool {
    loop {
        let head = tokens.get(i).map(|(k, _)| *k);
        let next = tokens.get(i + 1).map(|(k, _)| *k);
        match (head, next) {
            (Some(SyntaxKind::WHITESPACE), Some(SyntaxKind::META_KEY)) => return true,
            (Some(SyntaxKind::WHITESPACE), Some(k)) if is_comment_token(k) => {
                // Skip past this indented-comment line.
                while i < tokens.len() && tokens[i].0 != SyntaxKind::NEWLINE {
                    i += 1;
                }
                if i >= tokens.len() {
                    return false;
                }
                i += 1; // past the NEWLINE
            }
            _ => return false,
        }
    }
}

/// Returns true iff `tokens[i..]` starts an indented line that
/// CONTINUES the current multi-line directive: `WHITESPACE` (the
/// indent) followed by content that visually "belongs to" the
/// metadata block.
///
/// Recognizes:
/// - `WS META_KEY` — always a continuation regardless of context.
/// - `WS <comment>` (per [`is_comment_token`]) — a continuation iff
///   the surrounding indented block contains ANY `WS META_KEY` (the
///   `block_has_meta` argument). This prevents absorbing indented
///   comments that follow a header-only directive (rule 2 / rule
///   4 cases) while still keeping documentation comments BEFORE
///   the first metadata entry inside the directive.
///
/// All other shapes (blank `\n`, non-indented content, EOF)
/// terminate the directive.
fn is_indented_directive_continuation(
    tokens: &[(SyntaxKind, Range<usize>)],
    i: usize,
    block_has_meta: bool,
) -> bool {
    // The META_KEY arm routes through `starts_meta_sub_line` so the
    // continuation predicate and the wrapping predicate
    // (`emit_body_sub_line`) cannot drift.
    if starts_meta_sub_line(tokens, i) {
        return true;
    }
    if !matches!(tokens.get(i), Some((SyntaxKind::WHITESPACE, _))) {
        return false;
    }
    match tokens.get(i + 1) {
        Some((k, _)) if is_comment_token(*k) => block_has_meta,
        _ => false,
    }
}

/// Given the token slice and the index of a non-trivia token,
/// decide whether it starts a recognized top-level directive of
/// any kind. Returns the directive `SyntaxKind` if yes, `None`
/// otherwise (random content that doesn't fit a known shape — the
/// caller wraps such content in an `ERROR_NODE` per PR 2.4).
///
/// Beancount directive line shapes recognized here:
///
/// - `DATE WHITESPACE <KEYWORD> ...`: OPEN / CLOSE / BALANCE / PAD
///   / EVENT / QUERY / NOTE / DOCUMENT / PRICE / COMMODITY (PR
///   2.1a) + CUSTOM (PR 2.3)
/// - `DATE WHITESPACE <txn-trigger> ...`: TRANSACTION (PR 2.1b),
///   where `<txn-trigger>` is one of `STAR` / `PENDING_KW` (`!`)
///   / `FLAG` / `HASH` / `TXN_KW` / `STRING` / `TAG` / `LINK` (no
///   flag: a syntax error, reported by the converter, #2905) / single-char `CURRENCY` (ticker
///   letters). Mirrors `parse_dated_directive` in the legacy AST
///   parser at parser.rs:1707-1715.
/// - `<KEYWORD> ...` (no leading date): PUSHTAG / POPTAG /
///   PUSHMETA / POPMETA (PR 2.1a) + OPTION / INCLUDE / PLUGIN
///   (PR 2.3)
///
/// `source` is the text the ranges index; it is read for one case only, a
/// one-letter flag that is an invalid token (see the arm below).
fn identify_directive(
    tokens: &[(SyntaxKind, Range<usize>)],
    i: usize,
    source: &str,
) -> Option<SyntaxKind> {
    let (head, _) = tokens.get(i)?;
    match *head {
        // Top-level keyword directives — no leading date.
        SyntaxKind::PUSHTAG_KW => Some(SyntaxKind::PUSHTAG_DIRECTIVE),
        SyntaxKind::POPTAG_KW => Some(SyntaxKind::POPTAG_DIRECTIVE),
        SyntaxKind::PUSHMETA_KW => Some(SyntaxKind::PUSHMETA_DIRECTIVE),
        SyntaxKind::POPMETA_KW => Some(SyntaxKind::POPMETA_DIRECTIVE),

        // Phase 2.3: edge directives (option / include / plugin).
        // These are top-level keyword directives — like
        // pushtag/poptag/pushmeta/popmeta above — so the same
        // single-line directive body shape applies. Their full
        // header is consumed by `emit_through_terminator`; trailing
        // indented metadata lines (a rare but legal Beancount idiom
        // for option / include / plugin) are absorbed by
        // `emit_directive_body`'s look-ahead, same as the other
        // top-level-keyword directives.
        SyntaxKind::OPTION_KW => Some(SyntaxKind::OPTION_DIRECTIVE),
        SyntaxKind::INCLUDE_KW => Some(SyntaxKind::INCLUDE_DIRECTIVE),
        SyntaxKind::PLUGIN_KW => Some(SyntaxKind::PLUGIN_DIRECTIVE),

        // Dated directives — peek past SAME-LINE whitespace for the
        // keyword. Only WHITESPACE separates content tokens within a
        // directive's header line; a NEWLINE means we crossed into
        // the next line and the DATE/keyword pair is NOT a single
        // directive. Skipping `is_trivia()` (which includes NEWLINE
        // and COMMENT) would wrongly identify malformed `DATE\nopen ...`
        // as OPEN_DIRECTIVE while `emit_through_terminator` only
        // captures the first line, leaving the keyword orphaned.
        SyntaxKind::DATE => {
            let mut j = i + 1;
            while j < tokens.len() && tokens[j].0 == SyntaxKind::WHITESPACE {
                j += 1;
            }
            let (next, _) = tokens.get(j)?;
            match *next {
                SyntaxKind::OPEN_KW => Some(SyntaxKind::OPEN_DIRECTIVE),
                SyntaxKind::CLOSE_KW => Some(SyntaxKind::CLOSE_DIRECTIVE),
                SyntaxKind::BALANCE_KW => Some(SyntaxKind::BALANCE_DIRECTIVE),
                SyntaxKind::PAD_KW => Some(SyntaxKind::PAD_DIRECTIVE),
                SyntaxKind::EVENT_KW => Some(SyntaxKind::EVENT_DIRECTIVE),
                SyntaxKind::QUERY_KW => Some(SyntaxKind::QUERY_DIRECTIVE),
                SyntaxKind::NOTE_KW => Some(SyntaxKind::NOTE_DIRECTIVE),
                SyntaxKind::DOCUMENT_KW => Some(SyntaxKind::DOCUMENT_DIRECTIVE),
                SyntaxKind::PRICE_KW => Some(SyntaxKind::PRICE_DIRECTIVE),
                SyntaxKind::COMMODITY_KW => Some(SyntaxKind::COMMODITY_DIRECTIVE),
                // Phase 2.3: CUSTOM is a dated directive with a
                // type-name STRING followed by an arbitrary value
                // list (STRING / ACCOUNT / amount / DATE / CURRENCY
                // / BOOL_TRUE / BOOL_FALSE). The header consumption
                // is identical to the other dated single-line
                // directives; only the value list is open-ended,
                // which is fine for the CST since the trailing
                // tokens stay flat.
                SyntaxKind::CUSTOM_KW => Some(SyntaxKind::CUSTOM_DIRECTIVE),
                // Transaction triggers after the DATE. Beancount
                // accepts:
                // - `*` (STAR) for completed transactions
                // - `!` (PENDING_KW) for incomplete/warning
                // - letter flags P/S/T/C/U/R/M/?/& (FLAG)
                // - `#` (HASH) promoted to a flag in this position
                //   (cf. `Token::is_txn_flag` and the AST parser's
                //   `parse_flag` accepting Hash)
                // - the explicit `txn` keyword (TXN_KW)
                // - a bare STRING, TAG or LINK, with no flag
                //   (`2024-01-15 "Coffee"`, `2024-01-15 #trip`).
                //   beancount refuses these (its `txn` is required) and
                //   the converter reports one error at that token
                //   (#2905); they are still a TRANSACTION here so their
                //   postings are not orphaned, each its own error.
                SyntaxKind::STAR
                | SyntaxKind::PENDING_KW
                | SyntaxKind::FLAG
                | SyntaxKind::HASH
                | SyntaxKind::TXN_KW
                | SyntaxKind::STRING
                | SyntaxKind::TAG
                | SyntaxKind::LINK => Some(SyntaxKind::TRANSACTION),
                // Single-character CURRENCY: NYSE/NASDAQ-style
                // ticker letters (T, V, F, X, ...) double as
                // transaction flags. The lexer prioritizes
                // CURRENCY over FLAG for single uppercase letters
                // (logos_lexer Currency priority 3); the AST parser
                // (`parse_flag` arm `Token::Currency(s) if s.len() == 1`)
                // mirrors this. We do the same to stay consistent
                // with the established lexer/parser contract.
                SyntaxKind::CURRENCY if tokens[j].1.len() == 1 => Some(SyntaxKind::TRANSACTION),
                // The same letter made an invalid token by the lexer, as
                // beancount reads a capital glued to a stray `\r` (#2966;
                // see `TokenIter::capital_rule_applies`, which leaves the
                // column-0 flag position a `CURRENCY`). After an indented
                // date it is still a transaction's flag position, as the
                // `CURRENCY` was: the transaction keeps its postings, which
                // stay quiet, and the token reports its own error beside the
                // indented directive's. Only after spaces or tabs, as the
                // `CURRENCY` flag stands on main: a capital glued to the date
                // (`2229-2-37B\r`) is no flag, and neither is one after a
                // stray `\r` (`2024-01-02\rP\r`), where the `\r` was an error
                // of its own on main and the line no transaction, which is
                // what beancount's error recovery reports after a line that
                // already failed.
                SyntaxKind::ERROR_TOKEN
                    if j > i + 1
                        && source
                            .get(tokens[i].1.end..tokens[j].1.start)
                            .is_some_and(|gap| gap.bytes().all(|b| matches!(b, b' ' | b'\t')))
                        && source.get(tokens[j].1.clone()).is_some_and(|t| {
                            t.len() == 1 && t.as_bytes()[0].is_ascii_uppercase()
                        }) =>
                {
                    Some(SyntaxKind::TRANSACTION)
                }
                // Anything else: unknown shape.
                _ => None,
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_round_trips(source: &str) {
        let tree = parse_flat(source);
        assert_eq!(tree.text().to_string(), source);
        let structured = parse_structured(source);
        assert_eq!(structured.text().to_string(), source);
    }

    /// `n` transactions, every line indented (no col-0 content), so the
    /// streaming window can never find a following top-level item and
    /// holds the rest of the file. `col0_every` (if non-zero) puts every
    /// `col0_every`-th transaction at column 0 instead, mixing both
    /// window shapes.
    fn indented_transactions(n: usize, col0_every: usize) -> String {
        use std::fmt::Write as _;
        let mut s = String::new();
        for k in 0..n {
            let indent = if col0_every != 0 && k % col0_every == 0 {
                ""
            } else {
                "  "
            };
            writeln!(
                s,
                "{indent}2024-01-{:02} * \"Payee {k}\" \"narration\"\n    \
                 Assets:Bank:Checking  -{k}.00 USD\n    Expenses:Food\n",
                k % 28 + 1
            )
            .expect("write to String");
        }
        s
    }

    fn tokens_moved_for(source: &str) -> usize {
        test_counters::TOKENS_MOVED.with(|c| c.set(0));
        let tree = parse_structured(source);
        assert_eq!(tree.text().to_string(), source);
        test_counters::TOKENS_MOVED.with(std::cell::Cell::get)
    }

    /// Regression guard for quadratic window compaction: with every item
    /// indented the window holds the rest of the file, and draining the
    /// consumed prefix on every item shifted the whole tail each time
    /// (40k indented transactions took 6.5 s vs 81 ms). The counter of
    /// tokens moved by compaction is deterministic, so this asserts the
    /// O(N) bound directly instead of timing anything.
    #[test]
    fn test_parse_structured_indented_items_compaction_is_linear() {
        for n in [500, 2000] {
            let source = indented_transactions(n, 0);
            let token_count = lossless_kind_tokens(&source).len();
            let moved = tokens_moved_for(&source);
            // Amortized halving moves at most `token_count` tokens in
            // total; the quadratic version moved ~token_count^2 / 2
            // (millions here).
            assert!(
                moved <= token_count,
                "n={n}: compaction moved {moved} tokens for {token_count} total (quadratic?)"
            );
        }
    }

    /// Same bound for ordinary col-0 input and a mix of both shapes.
    #[test]
    fn test_parse_structured_mixed_items_compaction_is_linear() {
        for col0_every in [1, 3, 50] {
            let source = indented_transactions(2000, col0_every);
            let token_count = lossless_kind_tokens(&source).len();
            let moved = tokens_moved_for(&source);
            assert!(
                moved <= token_count,
                "col0_every={col0_every}: compaction moved {moved} tokens for {token_count} total"
            );
        }
    }

    /// Correctness: indented items (alone and mixed with col-0 items, so
    /// compaction fires at varying offsets with live `item_starts`) still
    /// parse to one `TRANSACTION` per item, each with its two postings,
    /// and the AST conversion sees every transaction.
    #[test]
    fn test_parse_structured_indented_items_tree_shape() {
        for col0_every in [0, 1, 3, 7] {
            let n = 300;
            let source = indented_transactions(n, col0_every);
            let tree = parse_structured(&source);
            assert_eq!(tree.text().to_string(), source);
            let txns: Vec<_> = tree
                .children()
                .filter(|c| c.kind() == SyntaxKind::TRANSACTION)
                .collect();
            assert_eq!(
                tree.children().count(),
                n,
                "col0_every={col0_every}: unexpected non-transaction top-level nodes"
            );
            assert_eq!(txns.len(), n, "col0_every={col0_every}");
            for (k, txn) in txns.iter().enumerate() {
                let postings = txn
                    .children()
                    .filter(|c| c.kind() == SyntaxKind::POSTING)
                    .count();
                assert_eq!(postings, 2, "col0_every={col0_every}, txn {k}");
                assert!(
                    txn.text().to_string().contains(&format!("\"Payee {k}\"")),
                    "col0_every={col0_every}: txn {k} out of order"
                );
            }
            // The AST layer rejects each indented directive with exactly
            // one column-0 error (Python beancount compat) and nothing
            // else: no item was split, merged, or dropped by the window.
            let indented = (0..n)
                .filter(|k| col0_every == 0 || k % col0_every != 0)
                .count();
            let result = crate::cst::parse_via_cst(&source);
            assert_eq!(result.errors.len(), indented, "col0_every={col0_every}");
            assert!(
                result
                    .errors
                    .iter()
                    .all(|e| e.to_string().contains("must start at column 0")),
                "col0_every={col0_every}: {:?}",
                result.errors
            );
        }
    }

    /// Drift guard: `is_comment_token` and `is_trivia` must agree on
    /// what counts as comment-class trivia. Enforces two invariants:
    ///
    /// 1. `is_trivia() ⊆ is_comment_token ∪ non_comment_trivia`:
    ///    every trivia kind is either a comment or in the explicit
    ///    whitespace-class allow-list. Catches a new lexer-level
    ///    addition to `is_trivia()` that's silently forgotten in
    ///    `is_comment_token`.
    /// 2. `is_comment_token ⊆ is_trivia()`: every kind
    ///    `is_comment_token` says yes to is actually trivia. Catches
    ///    a future edit to `is_comment_token`'s match arm that
    ///    accidentally pulls in a non-trivia content token,
    ///    silently extending indent-attribution to real content
    ///    inside POSTING / directive bodies.
    ///
    /// On failure (1), if the new trivia kind is neither comment-
    /// class nor whitespace-class (e.g., some future
    /// `SECTION_HEADER` that should NOT be absorbed as a
    /// continuation), don't reflexively add it to either set —
    /// revisit whether the body-continuation predicates need a
    /// different abstraction (`is_body_continuation_trivia` or
    /// similar) and propagate the choice to the three call sites.
    #[test]
    fn is_comment_token_covers_all_comment_class_trivia() {
        let non_comment_trivia = [
            SyntaxKind::BOM,
            SyntaxKind::WHITESPACE,
            SyntaxKind::CR_BLANK,
            SyntaxKind::NEWLINE,
        ];

        let mut trivia_missed_from_comment: Vec<SyntaxKind> = Vec::new();
        let mut comment_not_trivia: Vec<SyntaxKind> = Vec::new();
        for d in 0u16..=u16::MAX {
            let Ok(kind) = SyntaxKind::try_from(d) else {
                continue;
            };
            // Invariant 1: trivia (minus whitespace allow-list) ⊆ comment.
            if kind.is_trivia() && !non_comment_trivia.contains(&kind) && !is_comment_token(kind) {
                trivia_missed_from_comment.push(kind);
            }
            // Invariant 2: comment ⊆ trivia.
            if is_comment_token(kind) && !kind.is_trivia() {
                comment_not_trivia.push(kind);
            }
        }
        assert!(
            trivia_missed_from_comment.is_empty(),
            "trivia kinds present in is_trivia() but missing from \
             is_comment_token: {trivia_missed_from_comment:?}. Three \
             options: (a) add them to is_comment_token if they are \
             comment-class; (b) extend the non_comment_trivia allow- \
             list in this test if they are whitespace-class; (c) if \
             they are neither, revisit whether the body-continuation \
             predicates need a different abstraction and propagate \
             the decision to the three call sites.",
        );
        assert!(
            comment_not_trivia.is_empty(),
            "is_comment_token claims these kinds are comments but \
             is_trivia() disagrees: {comment_not_trivia:?}. Either \
             add them to is_trivia() (if they really are trivia) or \
             remove them from is_comment_token (if they are content \
             tokens that should not be absorbed as comment \
             continuations).",
        );
    }

    #[test]
    fn empty_source() {
        assert_round_trips("");
    }

    #[test]
    fn whitespace_only() {
        assert_round_trips("   \t  ");
    }

    #[test]
    fn bom_round_trips() {
        assert_round_trips("\u{FEFF}2024-01-01 open Assets:Bank\n");
    }

    #[test]
    fn full_directive_round_trips() {
        assert_round_trips(
            "2024-01-01 open Assets:Bank USD\n\
             2024-01-15 * \"Coffee\"\n  \
               Assets:Bank  -5.00 USD\n  \
               Expenses:Food\n",
        );
    }

    #[test]
    fn line_comment_round_trips() {
        assert_round_trips("; preamble\n2024-01-01 open Assets:Bank\n");
    }

    #[test]
    fn no_trailing_newline_round_trips() {
        assert_round_trips("2024-01-01 open Assets:Bank");
    }

    #[test]
    fn root_kind_is_source_file() {
        let tree = parse_flat("");
        assert_eq!(tree.kind(), SyntaxKind::SOURCE_FILE);
        let structured = parse_structured("");
        assert_eq!(structured.kind(), SyntaxKind::SOURCE_FILE);
    }

    /// The chunk-boundary rule of the streamed parse (#3205): a chunk must
    /// not end after a line that starts inside a multi-line string. Judged
    /// on the last line's tokens, with or without its `NEWLINE`.
    #[test]
    fn test_last_line_starts_in_a_string_judges_only_the_last_line() {
        let starts_in_a_string = |source: &str| {
            let tokens = crate::cst::lossless_tokens::lossless_kind_tokens(source);
            last_line_starts_in_a_string(source, &tokens)
        };
        // The string's line break is inside the last line's tokens.
        assert!(starts_in_a_string(
            "2024-01-01 note Assets:A \"two\nlines\"\n"
        ));
        assert!(starts_in_a_string(
            "2024-01-01 note Assets:A \"two\nlines\""
        ));
        assert!(starts_in_a_string(
            "2024-01-01 open Assets:A\n2024-01-01 note Assets:A \"a\nb\" ; c\n"
        ));
        // A one-line string, and a multi-line string on an earlier line.
        assert!(!starts_in_a_string("2024-01-01 note Assets:A \"one\"\n"));
        assert!(!starts_in_a_string(
            "2024-01-01 note Assets:A \"a\nb\"\n2024-01-02 note Assets:A \"one\"\n"
        ));
        assert!(!starts_in_a_string(
            "2024-01-01 note Assets:A \"a\nb\"\n  key: 1\n"
        ));
        // Nothing at all.
        assert!(!last_line_starts_in_a_string("", &[]));
    }

    /// The transaction's metadata and each posting's, by key.
    fn meta_of(source: &str) -> (Vec<String>, Vec<Vec<String>>) {
        let result = crate::parse(source);
        assert!(result.errors.is_empty(), "{source:?}: {:?}", result.errors);
        let rustledger_core::Directive::Transaction(t) = &result.directives[0].value else {
            panic!("a transaction");
        };
        let keys = |m: &rustledger_core::Metadata| m.iter().map(|(k, _)| k.to_string()).collect();
        (
            keys(&t.meta),
            t.postings.iter().map(|p| keys(&p.value.meta)).collect(),
        )
    }

    /// A metadata line after a posting, before the next one, is that
    /// posting's whatever its indent: beancount attributes metadata by
    /// position (#3305 follow-up). Each expectation is bean-check 3.2.3's
    /// on the same transaction; before the first posting, it is the
    /// transaction's. The tree and the tree-less path agree
    /// (`crate::parse` takes the latter where it can, and the tree on the
    /// comment cases).
    #[test]
    fn test_parse_posting_metadata_attaches_by_position() {
        let t = |v: &[&str]| v.iter().map(|s| (*s).to_string()).collect::<Vec<_>>();
        for (source, txn, postings) in [
            // A tab-indented key after a four-space posting.
            (
                "2024-01-02 * \"x\"\n    Assets:A  1 USD\n\tkey: 1\n    Assets:B -1 USD\n",
                t(&[]),
                vec![t(&["key"]), t(&[])],
            ),
            // Two spaces, and one, under four.
            (
                "2024-01-02 * \"x\"\n    Assets:A  1 USD\n  key: 1\n    Assets:B -1 USD\n",
                t(&[]),
                vec![t(&["key"]), t(&[])],
            ),
            (
                "2024-01-02 * \"x\"\n    Assets:A  1 USD\n key: 1\n    Assets:B -1 USD\n",
                t(&[]),
                vec![t(&["key"]), t(&[])],
            ),
            // Before the first posting it is the transaction's; after a
            // shallower comment, still the posting's.
            (
                "2024-01-02 * \"x\"\n  key: 0\n    Assets:A  1 USD\n  ; c\n key: 1\n    Assets:B -1 USD\n",
                t(&["key"]),
                vec![t(&["key"]), t(&[])],
            ),
            // Deeper, and on the last posting at the posting's own indent.
            (
                "2024-01-02 * \"x\"\n    Assets:A  1 USD\n      key: 1\n    Assets:B -1 USD\n  key2: 2\n",
                t(&[]),
                vec![t(&["key"]), t(&["key2"])],
            ),
        ] {
            assert_eq!(meta_of(source), (txn, postings), "{source:?}");
        }
    }

    #[test]
    fn test_indent_columns_counts_a_tab_as_two() {
        assert_eq!(indent_columns(""), 0);
        assert_eq!(indent_columns("  "), 2);
        assert_eq!(indent_columns("\t"), 2);
        assert_eq!(indent_columns("\t "), 3);
        assert_eq!(indent_columns(" \t\t"), 5);
    }

    /// `source` with every leading tab written as two spaces, as the LSP's
    /// surface cleanup writes it (no line here starts inside a string).
    fn detab(source: &str) -> String {
        source
            .split('\n')
            .map(|line| {
                let body = line.trim_start_matches([' ', '\t']);
                let indent = &line[..line.len() - body.len()];
                format!("{}{body}", indent.replace('\t', "  "))
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn postings_of(source: &str) -> Vec<rustledger_core::Posting> {
        let result = crate::parse(source);
        assert!(result.errors.is_empty(), "{source:?}: {:?}", result.errors);
        result
            .directives
            .into_iter()
            .flat_map(|d| match d.value {
                rustledger_core::Directive::Transaction(t) => t.postings,
                _ => Vec::new(),
            })
            .map(|p| p.value)
            .collect()
    }

    /// A `  ; note` line after a tab-indented posting hung on that posting
    /// (one column of tab against two of spaces: deeper), so no posting had
    /// it as a comment; once the LSP's surface cleanup wrote the tab as two
    /// spaces it became the next posting's leading comment. A tab now counts
    /// as two columns, and the attachment is the same before and after.
    #[test]
    fn test_parse_comment_after_tab_indented_posting_leads_the_next_posting() {
        let source = "2024-01-01 *\n\tAssets:A  1 USD\n  ; note\n  Assets:B\n";
        let ps = postings_of(source);
        assert_eq!(ps[0].comments.leading(), &[] as &[String]);
        assert_eq!(ps[1].comments.leading(), &["; note".to_string()]);
        assert_eq!(ps, postings_of(&detab(source)));
    }

    /// Comment and metadata attachment, by tree-less and tree paths alike,
    /// is the same before and after each leading tab is written as two
    /// spaces, on mixed tab / space indents.
    #[test]
    fn test_parse_attachment_survives_tabs_written_as_spaces() {
        for source in [
            "2024-01-01 *\n\tAssets:A  1 USD\n  ; note\n  Assets:B\n",
            "2024-01-01 *\n\tAssets:A  1 USD\n   ; deeper\n  Assets:B\n",
            "2024-01-01 *\n  Assets:A  1 USD\n\t; note\n\tAssets:B\n",
            "2024-01-01 *\n\tAssets:A  1 USD ;\n  ; note\n  Assets:B\n",
            "2024-01-01 *\n  Assets:A  1 USD\n\tkey: 1\n  Assets:B\n",
            "2024-01-01 *\n  Assets:A  1 USD\n key: 1\n  Assets:B\n",
            "2024-01-01 *\n\t\tAssets:A  1 USD\n   key: 1\n  Assets:B\n",
            "2024-01-01 *\n \tAssets:A  1 USD\n\t key: 1\n  Assets:B\n",
        ] {
            let before = crate::parse(source);
            let after = crate::parse(&detab(source));
            assert!(before.errors.is_empty(), "{source:?}: {:?}", before.errors);
            let values = |r: &crate::ParseResult| -> Vec<_> {
                r.directives.iter().map(|d| d.value.clone()).collect()
            };
            assert_eq!(values(&before), values(&after), "{source:?}");
        }
    }
}
