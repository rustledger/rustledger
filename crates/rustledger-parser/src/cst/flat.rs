//! Tree-less loader parse (ADR-0012): one top-level item's tree as a flat
//! buffer instead of rowan green nodes.
//!
//! The tree builder (`cst::parser`) decides which tokens form which node of
//! an item and tells a [`TreeSink`] (`start_node`, `token`, `finish_node`).
//! [`TreeBuilder`](super::tree_builder::TreeBuilder) builds rowan's green
//! tree from those calls, interning every token and allocating every node.
//! [`FlatItem`] records the same calls as a preorder array of
//! `(kind, range, next)` entries, one per token and per node, into a buffer
//! reused for every item: no interning, no allocation once warm.
//!
//! The loader's tree-less parse (the `treeless` setting of the streamed
//! parse; the loader turns it off under `RLEDGER_TREELESS_PARSE=0`) builds each
//! item into a [`FlatItem`] first. A clean item of a shape the green
//! converters handle is converted straight from it ([`FlatNode`] implements
//! the converters' node view, `green::GreenView`); any other item is
//! replayed into the tree builder ([`FlatItem::replay`]), which builds
//! exactly the tree it would have built from the calls themselves, and
//! takes the tree path. So the grammar (which tokens form which node) stays
//! in the builder's emit functions, and the conversion in the green
//! converters: neither is copied.

use std::ops::Range;

use rowan::NodeOrToken;

use super::green::{GreenTok, GreenView};
use crate::SyntaxKind;

/// What builds a tree from the builder's calls: rowan's green tree
/// ([`TreeBuilder`](super::tree_builder::TreeBuilder)) or a [`FlatItem`].
/// `text` is a slice of the source `'s` the builder parses.
pub(super) trait TreeSink<'s> {
    fn token(&mut self, kind: rowan::SyntaxKind, text: &'s str);
    fn start_node(&mut self, kind: rowan::SyntaxKind);
    fn finish_node(&mut self);
}

// Forced: as a trait method the builder's `token` stopped being inlined into
// the emit functions, which cost the tree path about 1% (`check/metadata`).
#[allow(clippy::inline_always)]
impl<'s> TreeSink<'s> for super::tree_builder::TreeBuilder {
    #[inline(always)]
    fn token(&mut self, kind: rowan::SyntaxKind, text: &'s str) {
        Self::token(self, kind, text);
    }
    #[inline(always)]
    fn start_node(&mut self, kind: rowan::SyntaxKind) {
        Self::start_node(self, kind);
    }
    #[inline(always)]
    fn finish_node(&mut self) {
        Self::finish_node(self);
    }
}

/// One entry of a [`FlatItem`]: a token, or a node with its subtree after
/// it.
#[derive(Clone, Copy, Debug)]
struct Entry<'s> {
    /// The token's text; a node's whole text (set when it finishes).
    text: &'s str,
    kind: SyntaxKind,
    is_node: bool,
    /// Index of the entry after this one's subtree (a token: the next one).
    next: u32,
}

/// One top-level item's tree as a flat preorder array (module docs).
pub(super) struct FlatItem<'s> {
    source: &'s str,
    entries: Vec<Entry<'s>>,
    /// Indices of the open nodes, each with its start offset.
    open: Vec<(u32, usize)>,
    /// The end of the last token, where a node opened now starts.
    at: usize,
}

impl<'s> FlatItem<'s> {
    pub(super) const fn new(source: &'s str) -> Self {
        Self {
            source,
            entries: Vec::new(),
            open: Vec::new(),
            at: 0,
        }
    }

    /// Empties the buffer for an item starting at `start`.
    pub(super) fn begin(&mut self, start: usize) {
        debug_assert!(self.open.is_empty(), "the last item was finished");
        self.entries.clear();
        self.at = start;
    }

    /// Whether every index of `source`'s entries fits the buffer's `u32`s.
    pub(super) fn fits(source: &str) -> bool {
        u32::try_from(source.len()).is_ok()
    }

    /// The offset of `text`, a slice of the source.
    fn offset(&self, text: &str) -> usize {
        (text.as_ptr() as usize).wrapping_sub(self.source.as_ptr() as usize)
    }

    /// The item's node: the buffer's one top-level entry when it is a node
    /// (the item's leading trivia inside it), else `None`.
    pub(super) fn root(&self) -> Option<FlatNode<'_, 's>> {
        let first = self.entries.first()?;
        (first.is_node && first.next as usize == self.entries.len())
            .then_some(FlatNode { item: self, at: 0 })
    }

    /// Builds the recorded calls into `sink`, in order: the same tree the
    /// calls would have built.
    pub(super) fn replay<B: TreeSink<'s>>(&self, sink: &mut B) {
        let mut ends: Vec<u32> = Vec::new();
        for (i, e) in self.entries.iter().enumerate() {
            let i = i as u32;
            while ends.last() == Some(&i) {
                ends.pop();
                sink.finish_node();
            }
            if e.is_node {
                sink.start_node(e.kind.into());
                if e.next == i + 1 {
                    sink.finish_node();
                } else {
                    ends.push(e.next);
                }
            } else {
                sink.token(e.kind.into(), e.text);
            }
        }
        for _ in ends {
            sink.finish_node();
        }
    }
}

impl<'s> TreeSink<'s> for FlatItem<'s> {
    #[inline]
    fn token(&mut self, kind: rowan::SyntaxKind, text: &'s str) {
        let next = self.entries.len() as u32 + 1;
        self.entries.push(Entry {
            text,
            kind: <crate::BeancountLanguage as rowan::Language>::kind_from_raw(kind),
            is_node: false,
            next,
        });
        self.at = self.offset(text) + text.len();
    }

    #[inline]
    fn start_node(&mut self, kind: rowan::SyntaxKind) {
        self.open.push((self.entries.len() as u32, self.at));
        self.entries.push(Entry {
            text: "",
            kind: <crate::BeancountLanguage as rowan::Language>::kind_from_raw(kind),
            is_node: true,
            next: 0,
        });
    }

    #[inline]
    fn finish_node(&mut self) {
        let Some((i, start)) = self.open.pop() else {
            unreachable!("finish_node without a matching start_node");
        };
        let next = self.entries.len() as u32;
        let text = self.source.get(start..self.at).unwrap_or_default();
        let e = &mut self.entries[i as usize];
        e.text = text;
        e.next = next;
    }
}

/// A node of a [`FlatItem`], as the green converters read nodes.
#[derive(Clone, Copy)]
pub(super) struct FlatNode<'a, 's> {
    item: &'a FlatItem<'s>,
    at: u32,
}

impl<'s> FlatNode<'_, 's> {
    fn entry(self) -> Entry<'s> {
        self.item.entries[self.at as usize]
    }

    /// The node's byte range in the (stripped) source.
    pub(super) fn range(self) -> Range<usize> {
        let text = self.entry().text;
        let start = self.item.offset(text);
        start..start + text.len()
    }

    /// The first non-trivia token's range, in preorder
    /// (`convert::node_content_span`'s rule).
    pub(super) fn first_content(self) -> Option<Range<usize>> {
        let e = self.entry();
        self.item.entries[self.at as usize + 1..e.next as usize]
            .iter()
            .find(|c| !c.is_node && !super::convert::is_trivia_kind(c.kind))
            .map(|c| {
                let start = self.item.offset(c.text);
                start..start + c.text.len()
            })
    }
}

/// A token of a [`FlatItem`].
#[derive(Clone, Copy)]
pub(super) struct FlatTok<'s> {
    kind: SyntaxKind,
    text: &'s str,
}

impl super::convert::TokenView for FlatTok<'_> {
    fn kind(&self) -> SyntaxKind {
        self.kind
    }
    fn text(&self) -> &str {
        self.text
    }
}

impl<'s> GreenTok<'s> for FlatTok<'s> {
    #[inline]
    fn gkind(self) -> SyntaxKind {
        self.kind
    }
    #[inline]
    fn gtext(self) -> &'s str {
        self.text
    }
}

/// The children of a [`FlatNode`].
#[derive(Clone)]
pub(super) struct FlatChildren<'a, 's> {
    item: &'a FlatItem<'s>,
    at: u32,
    end: u32,
}

impl<'a, 's> Iterator for FlatChildren<'a, 's> {
    type Item = NodeOrToken<FlatNode<'a, 's>, FlatTok<'s>>;
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.at >= self.end {
            return None;
        }
        let i = self.at;
        let e = self.item.entries.get(i as usize)?;
        self.at = e.next;
        Some(if e.is_node {
            NodeOrToken::Node(FlatNode {
                item: self.item,
                at: i,
            })
        } else {
            NodeOrToken::Token(FlatTok {
                kind: e.kind,
                text: e.text,
            })
        })
    }
}

impl<'a, 's: 'a> GreenView<'s> for FlatNode<'a, 's> {
    type Tok = FlatTok<'s>;
    type Children = FlatChildren<'a, 's>;
    #[inline]
    fn gkind(self) -> SyntaxKind {
        self.item.entries[self.at as usize].kind
    }
    #[inline]
    fn glen(self) -> usize {
        self.item.entries[self.at as usize].text.len()
    }
    #[inline]
    fn gchildren(self) -> FlatChildren<'a, 's> {
        FlatChildren {
            item: self.item,
            at: self.at + 1,
            end: self.item.entries[self.at as usize].next,
        }
    }
}
