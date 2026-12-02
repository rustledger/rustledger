//! The green tree builder of the structured parse.
//!
//! What rowan's `GreenNodeBuilder` builds, the same tree with the same
//! sharing, for less: the blanks and line endings, nearly two tokens in
//! three of a ledger, come from a table instead of the token cache.
//!
//! `GreenNodeBuilder` interns every token: it hashes the kind and the text,
//! probes its cache, compares the text and clones the cached token. That is
//! the right deal for a token that can repeat in any spelling, and a poor one
//! for `" "`, `"  "` or `"\n"`, which a ledger repeats on every line in a
//! handful of spellings: on the 10,000-transaction metadata workload of
//! `scripts/gen-profile-workload.py` they are 430,000 of its 750,000
//! tokens, and the cache cost about 140 instructions a token. rowan's builder
//! has no way to hand it a token made elsewhere, so this module is the
//! builder: the same three operations, `token`, `start_node` and
//! `finish_node`, building with rowan's own `GreenToken::new` and
//! `GreenNode::new`.
//!
//! Every other token is interned as rowan does it, by kind and text, behind
//! a front of a few slots that each hold the last token of one shape (kind,
//! length, first and last byte): the keys, accounts and currencies a ledger
//! repeats on every entry come out of the front without hashing.
//!
//! **The same tree, shared the same way.** Every `(kind, text)` is one token,
//! from the table or from the cache, never both, as in rowan's cache. A node
//! is shared on rowan's rule too: one with at most three children, each of
//! them shared, is looked up by its kind and its children's identities and
//! reused when it was built before; a larger one, or one above a larger one,
//! is built every time. Nothing reads the sharing but memory, and memory
//! stays what it was. `test_tree_builder_shares_as_rowan_does` pins the rule
//! against `GreenNodeBuilder`.
//!
//! **The caches outlive a builder when the caller wants them to.** The table,
//! the token map with its front and the node map are a [`TreeCache`], which a
//! builder owns (inline, not behind a reference, which the token path would
//! read through on every token) and hands back when it finishes
//! ([`TreeBuilder::finish_keeping_cache`]). A parse builds with a cache of
//! its own; a caller that
//! parses many small texts (BQL `PRINT`, one entry at a time) keeps one
//! cache for all of them, so a token or node an earlier text interned is
//! found instead of built, and the cache is not allocated and grown from
//! empty for every text. A cache only decides which equal elements are
//! shared: every element it holds is kept alive by it, so an identity in the
//! node map is never reused by another element, and a tree comes out the
//! same, shared within itself the same way, whatever the cache held before
//! (`test_tree_cache_carried_over_builds_the_same_trees`).

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::{BuildHasherDefault, Hash, Hasher};

use rowan::{GreenNode, GreenNodeData, GreenToken, GreenTokenData, NodeOrToken, SyntaxKind};

type Element = NodeOrToken<GreenNode, GreenToken>;

const WHITESPACE: SyntaxKind = SyntaxKind(crate::SyntaxKind::WHITESPACE as u16);
const NEWLINE: SyntaxKind = SyntaxKind(crate::SyntaxKind::NEWLINE as u16);

/// The longest run of spaces the table holds; a longer one, or one with a
/// tab, takes the cache.
const MAX_SPACES: usize = 16;
const SPACES: &str = "                ";

/// rowan's node sharing rule: at most this many children.
const MAX_SHARED_CHILDREN: usize = 3;

/// A tree builder with rowan's `GreenNodeBuilder` interface (see the module
/// docs), interning into the [`TreeCache`] it owns.
pub(super) struct TreeBuilder {
    parents: Vec<(SyntaxKind, usize)>,
    /// The current branch's children, each with whether it is shared (rowan:
    /// has a non-zero hash), which decides whether its parent can be.
    children: Vec<(bool, Element)>,
    cache: TreeCache,
}

/// The tokens and nodes a [`TreeBuilder`] interns, kept for as long as its
/// owner wants: one parse, or many (see the module docs).
pub(super) struct TreeCache {
    /// `" "` to `"                "`, by length.
    spaces: [Option<GreenToken>; MAX_SPACES + 1],
    lf: Option<GreenToken>,
    crlf: Option<GreenToken>,
    /// Every other token, by the hash of its kind and text.
    tokens: HashMap<u64, Bucket, BuildHasherDefault<Prehashed>>,
    /// The map's front (`front_slot`).
    front: Box<[Option<GreenToken>; FRONT]>,
    nodes: HashMap<NodeKey, GreenNode, rustc_hash::FxBuildHasher>,
}

/// The tokens of one hash: nearly always one.
enum Bucket {
    One(GreenToken),
    Many(Vec<GreenToken>),
}

impl Bucket {
    fn first(&self) -> GreenToken {
        match self {
            Self::One(t) => t.clone(),
            Self::Many(ts) => ts[0].clone(),
        }
    }
}

/// Slots in the cache's front: one token per shape (kind, length, first and
/// last byte), the last one cached of that shape.
const FRONT: usize = 256;

fn front_slot(kind: SyntaxKind, text: &str) -> usize {
    let bytes = text.as_bytes();
    let (first, last) = match bytes {
        [] => (0, 0),
        [first, .., last] => (*first, *last),
        [only] => (*only, *only),
    };
    (usize::from(kind.0)
        .wrapping_mul(31)
        .wrapping_add(bytes.len().wrapping_mul(7))
        .wrapping_add(usize::from(first))
        .wrapping_add(usize::from(last).wrapping_mul(3)))
        % FRONT
}

/// A shared node's kind and children, by identity.
#[derive(PartialEq, Eq, Hash)]
struct NodeKey {
    kind: SyntaxKind,
    len: usize,
    children: [usize; MAX_SHARED_CHILDREN],
}

/// The hasher of a map whose keys are already hashes.
#[derive(Default)]
struct Prehashed(u64);

impl Hasher for Prehashed {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        // Only `u64` keys are hashed here; fold anything else in anyway.
        for &b in bytes {
            self.0 = self.0.rotate_left(8) ^ u64::from(b);
        }
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = n;
    }
}

fn element_id(element: &Element) -> usize {
    match element {
        NodeOrToken::Node(node) => std::ptr::from_ref::<GreenNodeData>(node) as usize,
        NodeOrToken::Token(token) => std::ptr::from_ref::<GreenTokenData>(token) as usize,
    }
}

impl Default for TreeCache {
    fn default() -> Self {
        Self {
            spaces: Default::default(),
            lf: None,
            crlf: None,
            tokens: HashMap::default(),
            front: Box::new([const { None }; FRONT]),
            nodes: HashMap::default(),
        }
    }
}

impl TreeBuilder {
    /// A builder with a fresh cache.
    pub(super) fn new() -> Self {
        Self::with_cache(TreeCache::default())
    }

    /// A builder interning into `cache`, which earlier builders may have
    /// filled; [`Self::finish_keeping_cache`] hands it back.
    pub(super) const fn with_cache(cache: TreeCache) -> Self {
        Self {
            parents: Vec::new(),
            children: Vec::new(),
            cache,
        }
    }

    /// Adds a token to the current branch.
    // Forced: with the emit functions generic over `flat::TreeSink` (and
    // built twice, for the tree and the flat item), the inliner stopped
    // inlining this into them, which cost the tree path about 1.5% on
    // `format/metadata`.
    #[allow(clippy::inline_always)]
    #[inline(always)]
    pub(super) fn token(&mut self, kind: SyntaxKind, text: &str) {
        let token = self
            .trivia(kind, text)
            .unwrap_or_else(|| self.cached(kind, text));
        self.children.push((true, NodeOrToken::Token(token)));
    }

    /// A blank of spaces or a line ending, from the table.
    #[inline]
    fn trivia(&mut self, kind: SyntaxKind, text: &str) -> Option<GreenToken> {
        let cache = &mut self.cache;
        let slot = if kind == WHITESPACE {
            if text.len() > MAX_SPACES || !SPACES.starts_with(text) {
                return None;
            }
            &mut cache.spaces[text.len()]
        } else if kind == NEWLINE {
            match text {
                "\n" => &mut cache.lf,
                "\r\n" => &mut cache.crlf,
                _ => return None,
            }
        } else {
            return None;
        };
        Some(
            slot.get_or_insert_with(|| GreenToken::new(kind, text))
                .clone(),
        )
    }

    /// Any other token, from the cache: the slot of the last token of its
    /// shape first (`FRONT`), which a ledger's repeated keys, accounts and
    /// currencies hit, then the map, which holds every token.
    fn cached(&mut self, kind: SyntaxKind, text: &str) -> GreenToken {
        let cache = &mut self.cache;
        let same = |t: &GreenToken| t.kind() == kind && t.text() == text;
        let slot = front_slot(kind, text);
        if let Some(t) = &cache.front[slot]
            && same(t)
        {
            return t.clone();
        }
        let mut h = rustc_hash::FxHasher::default();
        kind.hash(&mut h);
        text.hash(&mut h);
        let token = match cache.tokens.entry(h.finish()) {
            Entry::Occupied(mut entry) => {
                let bucket = entry.get_mut();
                match bucket {
                    Bucket::One(t) if same(t) => t.clone(),
                    Bucket::Many(ts) if let Some(t) = ts.iter().find(|t| same(t)) => t.clone(),
                    Bucket::One(first) => {
                        let token = GreenToken::new(kind, text);
                        *bucket = Bucket::Many(vec![first.clone(), token.clone()]);
                        token
                    }
                    Bucket::Many(ts) => {
                        let token = GreenToken::new(kind, text);
                        ts.push(token.clone());
                        token
                    }
                }
            }
            Entry::Vacant(entry) => entry
                .insert(Bucket::One(GreenToken::new(kind, text)))
                .first(),
        };
        cache.front[slot] = Some(token.clone());
        token
    }

    /// Starts a node and makes it the current branch.
    #[inline]
    pub(super) fn start_node(&mut self, kind: SyntaxKind) {
        self.parents.push((kind, self.children.len()));
    }

    /// Finishes the current branch and makes its parent current again.
    pub(super) fn finish_node(&mut self) {
        let Some((kind, first)) = self.parents.pop() else {
            // The parser's calls are paired statically, as rowan requires.
            unreachable!("finish_node without a matching start_node");
        };
        let children = &self.children[first..];
        let shared = children.len() <= MAX_SHARED_CHILDREN && children.iter().all(|(s, _)| *s);
        let node = if shared {
            let mut key = NodeKey {
                kind,
                len: children.len(),
                children: [0; MAX_SHARED_CHILDREN],
            };
            for (slot, (_, child)) in key.children.iter_mut().zip(children) {
                *slot = element_id(child);
            }
            if let Some(node) = self.cache.nodes.get(&key) {
                let node = node.clone();
                self.children.truncate(first);
                node
            } else {
                let node = GreenNode::new(kind, self.children.drain(first..).map(|(_, c)| c));
                self.cache.nodes.insert(key, node.clone());
                node
            }
        } else {
            GreenNode::new(kind, self.children.drain(first..).map(|(_, c)| c))
        };
        self.children.push((shared, NodeOrToken::Node(node)));
    }

    /// Streamed parse (ADR-0011): takes the root's finished children out of the
    /// builder, with their total length, leaving the root open and empty.
    /// Only between top-level items, where the root is the one open node.
    pub(super) fn take_top_level(&mut self) -> (Vec<Element>, usize) {
        debug_assert_eq!(self.parents.len(), 1, "only between top-level items");
        let mut len = 0usize;
        let kids: Vec<Element> = self
            .children
            .drain(..)
            .map(|(_, element)| {
                len += match &element {
                    NodeOrToken::Node(n) => usize::from(n.text_len()),
                    NodeOrToken::Token(t) => usize::from(t.text_len()),
                };
                element
            })
            .collect();
        (kids, len)
    }

    /// Streamed parse (ADR-0011): forgets the interned tokens and nodes once
    /// the cache holds more than `max` tokens, so a streamed parse does not
    /// keep every distinct token of the file alive. Sharing decides memory
    /// only, never output (see the module docs).
    pub(super) fn trim_cache(&mut self, max: usize) {
        if self.cache.tokens.len() > max {
            self.cache.tokens.clear();
            self.cache.nodes.clear();
            for slot in &mut *self.cache.front {
                *slot = None;
            }
        }
    }

    /// The finished tree: the one node left.
    pub(super) fn finish(self) -> GreenNode {
        self.finish_keeping_cache().0
    }

    /// The finished tree, and the cache, for a later builder.
    pub(super) fn finish_keeping_cache(mut self) -> (GreenNode, TreeCache) {
        assert!(
            self.parents.is_empty() && self.children.len() == 1,
            "unbalanced start_node / finish_node"
        );
        match self.children.pop() {
            Some((_, NodeOrToken::Node(node))) => (node, self.cache),
            _ => unreachable!("the root is a node"),
        }
    }
}

#[cfg(test)]
mod tests {
    use rowan::{GreenNodeBuilder, NodeOrToken};

    use super::{TreeBuilder, TreeCache};
    use crate::cst::parser::parse_structured;

    /// The builder operations that build `node`, in order.
    enum Op {
        Start(rowan::SyntaxKind),
        Token(rowan::SyntaxKind, String),
        Finish,
    }

    fn ops(node: &rowan::GreenNodeData, out: &mut Vec<Op>) {
        out.push(Op::Start(node.kind()));
        for child in node.children() {
            match child {
                NodeOrToken::Node(n) => ops(n, out),
                NodeOrToken::Token(t) => out.push(Op::Token(t.kind(), t.text().to_string())),
            }
        }
        out.push(Op::Finish);
    }

    /// Each element of the tree in preorder, as the index of the first
    /// element that is the same allocation: equal sequences mean the same
    /// tree shared the same way.
    fn sharing(root: &rowan::GreenNodeData) -> Vec<usize> {
        fn walk(
            el: NodeOrToken<&rowan::GreenNodeData, &rowan::GreenTokenData>,
            seen: &mut Vec<usize>,
            out: &mut Vec<usize>,
        ) {
            let id = match el {
                NodeOrToken::Node(n) => std::ptr::from_ref(n) as usize,
                NodeOrToken::Token(t) => std::ptr::from_ref(t) as usize,
            };
            let first = seen.iter().position(|&s| s == id).unwrap_or_else(|| {
                seen.push(id);
                seen.len() - 1
            });
            out.push(first);
            if let NodeOrToken::Node(n) = el {
                for child in n.children() {
                    walk(child, seen, out);
                }
            }
        }
        let mut out = Vec::new();
        walk(NodeOrToken::Node(root), &mut Vec::new(), &mut out);
        out
    }

    /// The tree builder builds the tree `GreenNodeBuilder` builds from the
    /// same operations, with the same tokens and nodes shared: blanks of
    /// every length and with a tab, both line endings, repeated amounts
    /// (three-child nodes), repeated keys and values, and nodes above the
    /// three-child limit.
    #[test]
    fn test_tree_builder_shares_as_rowan_does() {
        let sources = [
            "",
            "2020-01-01 open Assets:A USD\n",
            "2020-01-01 * \"p\" \"n\"\n  Assets:A  1.00 USD\n  Assets:B  -1.00 USD\n\
             2020-01-02 * \"p\" \"n\"\n  Assets:A  1.00 USD\n  Assets:B  -1.00 USD\n",
            "2020-01-01 * \"p\"\n  id: \"x\"\n  n: 1\n  Assets:A                 5 USD {2 EUR} @ 3 EUR\n\
             \tk: TRUE\n    k: TRUE\n  Assets:B\r\n\r\n; c\n2020-01-02 balance Assets:A 5 USD\n",
            "2020-01-01 *\n Aa:B 1 USD{,{*",
            "                                        \n  x\n",
        ];
        for source in sources {
            let tree = parse_structured(source);
            let mut script = Vec::new();
            ops(tree.green(), &mut script);
            let mut ours = TreeBuilder::new();
            let mut theirs = GreenNodeBuilder::new();
            for op in &script {
                match op {
                    Op::Start(kind) => {
                        ours.start_node(*kind);
                        theirs.start_node(*kind);
                    }
                    Op::Token(kind, text) => {
                        ours.token(*kind, text);
                        theirs.token(*kind, text);
                    }
                    Op::Finish => {
                        ours.finish_node();
                        theirs.finish_node();
                    }
                }
            }
            let (ours, theirs) = (ours.finish(), theirs.finish());
            assert_eq!(ours, theirs, "different trees for {source:?}");
            assert_eq!(
                sharing(&ours),
                sharing(&theirs),
                "shared differently for {source:?}"
            );
        }
    }

    /// A cache carried over from earlier parses builds the trees a fresh
    /// cache builds: equal, and shared within themselves the same way. The
    /// texts repeat tokens, three-child nodes (amounts) and blanks across
    /// one another, in both orders, so later parses find what earlier ones
    /// interned; each text is also parsed twice in a row. A token taken from
    /// the cache for the wrong text shows as a tree whose text is not the
    /// source.
    #[test]
    fn test_tree_cache_carried_over_builds_the_same_trees() {
        use crate::cst::parser::{build_structured_stripped, parse_structured_stripped};
        let texts = [
            "",
            "2020-01-01 open Assets:A USD\n",
            "2020-01-01 * \"p\" \"n\"\n  Assets:A  1.00 USD\n  Assets:B  -1.00 USD\n",
            "2020-01-02 * \"p\" \"n\"\n  Assets:A  1.00 USD\n  Assets:B  -1.00 USD\n",
            "2020-01-01 * \"p\"\n  id: \"x\"\n  n: 1\n  Assets:A                 5 USD {2 EUR} @ 3 EUR\n\
             \tk: TRUE\n    k: TRUE\n  Assets:B\r\n\r\n; c\n2020-01-02 balance Assets:A 5 USD\n",
            "2020-01-01 *\n Aa:B 1 USD{,{*",
            "                                        \n  x\n",
            "2020-01-03 price HOOL 1.00 USD\n2020-01-03 price HOOL 1.00 USD\n",
        ];
        for order in [texts.to_vec(), texts.iter().rev().copied().collect()] {
            let mut cache: Option<TreeCache> = None;
            for text in order.iter().flat_map(|t| [*t, *t]) {
                let fresh = parse_structured_stripped(text);
                let carried = build_structured_stripped(text, &mut (), Some(&mut cache));
                assert_eq!(carried.text().to_string(), text, "the tree is the text");
                assert_eq!(
                    fresh.green(),
                    carried.green(),
                    "different trees for {text:?}"
                );
                assert_eq!(
                    sharing(fresh.green()),
                    sharing(carried.green()),
                    "shared differently for {text:?}"
                );
            }
        }
    }
}
