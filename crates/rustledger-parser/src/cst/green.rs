//! Green-tree conversion path (PR 1 of the lossless-CST-tax removal — see the
//! profiling sizing spike: the CST→AST conversion is ~74% of the load, and
//! ~33% of that is red-node (`SyntaxNode` cursor) traversal that allocates +
//! refcounts a `NodeData` per node touch).
//!
//! This module walks the **immutable green tree** top-down, threading the
//! absolute byte offset, instead of materializing red nodes. It is built in
//! parallel with [`super::convert`] and gated by a differential oracle that
//! pins its output byte-identical to the red path.
//!
//! Status: full transaction conversion (header + postings + cost/price), wired
//! into `parse_via_cst_opts` with a **red fallback** — green returns `Some` only
//! when it exactly replicates red, bailing on transaction metadata, direct-child
//! comments, deprecated `|`, unparsable amounts, and posting flag/metadata/
//! arithmetic (those layer on next). Measured −16% load on a 10k-txn workload.
//! A `price` or `balance` directive of the plain shape takes the same route
//! (`convert_price`, `convert_balance`), with the same red fallback for every
//! other shape.
//! Pinned by field-level oracles + the `parse_green_eq_red_corpus` differential
//! test + the `fuzz_green_eq_red` fuzz target.

use super::ast::AstNode as _; // brings `Directive::can_cast` into scope
use super::convert::{
    DescendantsWalkResult, HeaderEnd, TopLevelWalkResult, body_tag_joins_transaction,
    classify_recovery_error, cost_spec_from_tokens, decode_string_token, has_stray_bom,
    is_comment_kind, is_section_marker, is_trivia_kind, meta_value_from_tokens, parse_date_token,
    parse_decimal_token, tags_after_posting_error, token_has_stray_bom,
};
use rowan::{Language, NodeOrToken};
use rustledger_core::cost::CostSpec;
use rustledger_core::directive::{PriceAnnotation, PriceKind};
use rustledger_core::{
    Account, Amount, Currency, IncompleteAmount, InternedStr, Link, MetaValue, MetadataBuilder,
    NaiveDate, Posting, Span, Spanned, Tag,
};

/// A token as the converters below read it: rowan's green token, or a token
/// of the tree-less parse's flat item (`cst::flat`).
pub(super) trait GreenTok<'a>: Copy + super::convert::TokenView {
    fn gkind(self) -> crate::SyntaxKind;
    fn gtext(self) -> &'a str;
}

/// A node as the converters below read it: rowan's green node, or a node of
/// the tree-less parse's flat item (`cst::flat`). The converters are written
/// once, against this view, so the tree path and the tree-less path run the
/// same conversion (AGENTS.md, Canonical-Function Discipline).
pub(super) trait GreenView<'a>: Copy {
    type Tok: GreenTok<'a>;
    type Children: Iterator<Item = NodeOrToken<Self, Self::Tok>> + Clone;
    fn gkind(self) -> crate::SyntaxKind;
    fn glen(self) -> usize;
    fn gchildren(self) -> Self::Children;
}

impl<'a> GreenTok<'a> for &'a rowan::GreenTokenData {
    #[inline]
    fn gkind(self) -> crate::SyntaxKind {
        crate::BeancountLanguage::kind_from_raw(self.kind())
    }
    #[inline]
    fn gtext(self) -> &'a str {
        self.text()
    }
}

impl<'a> GreenView<'a> for &'a rowan::GreenNodeData {
    type Tok = &'a rowan::GreenTokenData;
    type Children = rowan::Children<'a>;
    #[inline]
    fn gkind(self) -> crate::SyntaxKind {
        crate::BeancountLanguage::kind_from_raw(self.kind())
    }
    #[inline]
    fn glen(self) -> usize {
        u32::from(self.text_len()) as usize
    }
    #[inline]
    fn gchildren(self) -> rowan::Children<'a> {
        self.children()
    }
}

/// Every top-level (child-of-root) **node** paired with its source [`Span`],
/// computed by threading the absolute byte offset through the green tree — no
/// red-node allocation. Equivalent to `root.children().map(node_span)` on the
/// red tree; the differential test pins that equivalence. Offset drift (esp.
/// across a leading BOM and multi-byte text) is the #1 correctness hazard, so
/// this validates it before any body conversion rides on it.
// Span-validation helper exercised only by the differential tests (the wired
// path threads offsets inline); targeted allow so the rest of the module is
// still checked for dead code.
#[allow(dead_code)]
pub(super) fn top_level_node_spans(
    root: &crate::SyntaxNode,
    bom_offset: u32,
) -> Vec<(crate::SyntaxKind, Span)> {
    let green = root.green();
    let mut out = Vec::new();
    let mut offset = bom_offset as usize;
    for child in green.children() {
        let len = match &child {
            NodeOrToken::Node(n) => u32::from(n.text_len()) as usize,
            NodeOrToken::Token(t) => u32::from(t.text_len()) as usize,
        };
        if let NodeOrToken::Node(n) = child {
            let kind = crate::BeancountLanguage::kind_from_raw(n.kind());
            out.push((kind, Span::new(offset, offset + len)));
        }
        offset += len;
    }
    out
}

/// Flag char for a header flag-token kind. Mirrors `TransactionFlag::cast` +
/// `flag_char_from_transaction` in [`super::convert`]: STAR/TXN→`*`,
/// PENDING→`!`, HASH→`#`, FLAG/single-char-CURRENCY → first char.
pub(super) fn flag_char(kind: crate::SyntaxKind, text: &str) -> Option<char> {
    use crate::SyntaxKind as K;
    match kind {
        K::STAR | K::TXN_KW => Some('*'),
        K::PENDING_KW => Some('!'),
        K::HASH => Some('#'),
        K::FLAG => text.chars().next(),
        K::CURRENCY if text.len() == 1 => text.chars().next(),
        _ => None,
    }
}

/// Convert a `TRANSACTION` green node's **header** (date / flag / payee+
/// narration / tags / links) and span, in a single fused pass over its direct
/// children — no red-node allocation. Metadata, postings, and trailing comments
/// are left empty here (next increment); the oracle compares only the header
/// fields for now. `base` is the node's absolute start offset (BOM-inclusive).
///
/// Returns `None` if the date is absent/invalid (matching red, which drops the
/// directive). Error emission for an invalid date lands with the next increment.
pub(super) fn convert_transaction_header<'a, N: GreenView<'a>>(
    node: N,
    base: usize,
) -> Option<(rustledger_core::directive::Transaction, Span)> {
    use crate::SyntaxKind as K;
    let span = Span::new(base, base + node.glen());

    let mut date: Option<NaiveDate> = None;
    let mut date_seen = false;
    let mut flag = '*';
    let mut seen_flag = false;
    let mut seen_str_tag_link = false;
    // The header token kinds, for the shared payee/narration rule
    // (`txn_header::header_strings`, which reads kinds only), and the text of
    // each header string.
    let mut header_kinds: Vec<K> = Vec::new();
    let mut strings: Vec<&str> = Vec::new();
    let mut tags = rustledger_core::TagSet::new();
    let mut links = rustledger_core::LinkSet::new();
    // Leading trivia before the header stays in the header region (#2628).
    let mut header = HeaderEnd::default();
    // Body tags join only before the first posting (#2575); mirrors red
    // `convert_transaction` via the shared `body_tag_joins_transaction`.
    let mut posting_seen = false;

    for child in node.gchildren() {
        let t = match child {
            NodeOrToken::Token(t) => t,
            // POSTING / META_ENTRY child nodes — handled in the next increment.
            NodeOrToken::Node(n) => {
                posting_seen |= n.gkind() == K::POSTING;
                continue;
            }
        };
        let kind = t.gkind();
        let text = t.gtext();
        if header.in_header(kind) {
            header_kinds.push(kind);
            match kind {
                // Leading trivia and the header's terminating newline.
                K::NEWLINE => {}
                // Latch on the FIRST date token (like red's `node.date()`): if it
                // fails to parse, `date` stays None and the directive bails to red
                // — don't scan ahead to a later valid-looking date in junk input.
                K::DATE if !date_seen => {
                    date_seen = true;
                    date = parse_date_token(text);
                }
                K::STRING => {
                    seen_str_tag_link = true;
                    strings.push(text);
                }
                K::TAG => {
                    seen_str_tag_link = true;
                    tags.insert(Tag::new(text.trim_start_matches('#')));
                }
                K::LINK => {
                    seen_str_tag_link = true;
                    links.insert(Link::new(text.trim_start_matches('^')));
                }
                // Flag region: the first flag-kind token before any STRING/TAG/LINK.
                k if !seen_flag && !seen_str_tag_link => {
                    if let Some(c) = flag_char(k, text) {
                        flag = c;
                        seen_flag = true;
                    }
                }
                _ => {}
            }
        } else {
            if !body_tag_joins_transaction(posting_seen) {
                continue;
            }
            // Body-level flat TAG/LINK tokens (before the first posting) join
            // the set, deduped against what the header already contributed.
            match kind {
                K::TAG => {
                    tags.insert(Tag::new(text.trim_start_matches('#')));
                }
                K::LINK => {
                    links.insert(Link::new(text.trim_start_matches('^')));
                }
                _ => {}
            }
        }
    }
    let date = date?;

    // The shared slot rule (#2932), as red `convert_transaction` uses it.
    let slots = super::txn_header::header_strings(header_kinds);
    let nth = |i: usize| {
        strings
            .get(i)
            .and_then(|s| decode_string_token(s))
            .unwrap_or_default()
    };
    let payee_str = slots.payee().map(nth);
    let narration_str = slots.directive_narration().map(nth).unwrap_or_default();

    let txn = rustledger_core::directive::Transaction {
        date,
        flag,
        payee: payee_str.map(InternedStr::from),
        narration: InternedStr::from(narration_str),
        extras: rustledger_core::TransactionExtras::from_parts(tags, links, Default::default()),
        meta: Default::default(),
        postings: Vec::new(),
    };
    Some((txn, span))
}

/// Convert a non-arithmetic `AMOUNT` green node into an `IncompleteAmount`.
/// Returns `None` for arithmetic-expression amounts (`5 + 3 USD`) — those are a
/// later increment; the simple oracle corpus excludes them.
fn simple_amount<'a, N: GreenView<'a>>(
    node: N,
    strings: &mut ParseStrings,
) -> Option<IncompleteAmount> {
    use crate::SyntaxKind as K;
    let mut sign_minus = false;
    let mut signs = 0usize;
    let mut number: Option<rust_decimal::Decimal> = None;
    let mut number_seen = false;
    let mut currency: Option<Currency> = None;
    let mut complex = false;
    for child in node.gchildren() {
        let NodeOrToken::Token(t) = child else {
            complex = true;
            continue;
        };
        match t.gkind() {
            // A second sign (`--1`, `- -1`) is an expression: bail to red,
            // whose evaluator reads `--1` as 1 (mirrors `Amount::is_arithmetic`,
            // #2802).
            K::MINUS | K::PLUS if !number_seen && signs > 0 => complex = true,
            K::MINUS if !number_seen => {
                signs += 1;
                sign_minus = true;
            }
            K::PLUS if !number_seen => signs += 1,
            K::NUMBER if !number_seen => {
                number_seen = true;
                number = parse_decimal_token(t.gtext());
                // An unparsable NUMBER (e.g. >28 digits) makes red emit a
                // diagnostic; bail to red so the error isn't dropped.
                if number.is_none() {
                    complex = true;
                }
            }
            K::CURRENCY if currency.is_none() => currency = Some(strings.currency(t.gtext())),
            K::WHITESPACE => {}
            // Operator, second number, or extra currency => arithmetic/complex.
            K::NUMBER
            | K::PLUS
            | K::MINUS
            | K::STAR
            | K::SLASH
            | K::L_PAREN
            | K::R_PAREN
            | K::CURRENCY => complex = true,
            _ => {}
        }
    }
    if complex {
        return None;
    }
    // `negate_python`, not a bare `-n`: negating a zero must yield a POSITIVE
    // zero, so a literal `-0.00` loads as `0.00` exactly as beancount parses
    // it (`Decimal('0.00')`, unsigned). The red path applies the same rule in
    // `convert_amount_to_incomplete`; the two MUST agree, and this is the one
    // postings actually take.
    let number = number.map(|n| {
        if sign_minus {
            rustledger_core::negate_python(n)
        } else {
            n
        }
    });
    match (number, currency) {
        (Some(n), Some(c)) => Some(IncompleteAmount::Complete(Amount::new(n, c))),
        (Some(n), None) => Some(IncompleteAmount::NumberOnly(n)),
        (None, Some(c)) => Some(IncompleteAmount::CurrencyOnly(c)),
        (None, None) => None,
    }
}

/// Convert a `COST_SPEC` green node into a `CostSpec`. Delegates to the
/// shared token-level [`cost_spec_from_tokens`] — the SAME implementation the
/// red walker uses, so the dual number semantics (#1713), the compound-`#`
/// rules (#1700/#1704), and the positional `{*}` merge flag cannot drift
/// between the walkers again. Red emits no diagnostic for unparsable cost
/// numbers, so this needs no bail and always returns a `CostSpec`.
fn convert_cost_spec<'a, N: GreenView<'a>>(node: N, strings: &mut ParseStrings) -> CostSpec {
    cost_spec_from_tokens(
        node.gchildren().filter_map(NodeOrToken::into_token),
        |text| strings.currency(text),
    )
}

/// Convert a `PRICE_ANNOTATION` green node into a `PriceAnnotation`: `@@`→Total,
/// `@`→Unit, with the (non-arithmetic) amount. Returns `None` when the amount is
/// present but arithmetic/malformed, signaling the caller to bail (later
/// increment evaluates those).
fn convert_price_annotation<'a, N: GreenView<'a>>(
    node: N,
    strings: &mut ParseStrings,
) -> Option<PriceAnnotation> {
    use crate::SyntaxKind as K;
    let mut is_total = false;
    let mut amount_present = false;
    let mut amount: Option<IncompleteAmount> = None;
    for child in node.gchildren() {
        match &child {
            NodeOrToken::Token(t) => {
                if t.gkind() == K::AT_AT {
                    is_total = true;
                }
            }
            NodeOrToken::Node(n) => {
                if n.gkind() == K::AMOUNT && !amount_present {
                    amount_present = true;
                    amount = simple_amount(*n, strings);
                }
            }
        }
    }
    if amount_present && amount.is_none() {
        return None; // arithmetic / malformed price amount — bail
    }
    Some(PriceAnnotation {
        kind: if is_total {
            PriceKind::Total
        } else {
            PriceKind::Unit
        },
        amount,
    })
}

/// Derive the typed [`MetaValue`] of a `META_ENTRY` green node. Delegates to
/// the shared token-level [`meta_value_from_tokens`] — the same implementation
/// the red walker uses (priority ladder, minus detection, first-of-kind
/// latches), so the two cannot drift.
fn meta_value<'a, N: GreenView<'a>>(entry: N) -> MetaValue {
    meta_value_from_tokens(entry.gchildren().filter_map(NodeOrToken::into_token))
}

/// Key + typed value for a single `META_ENTRY` green node (key = first
/// `META_KEY` token with the trailing `:` stripped), or `None` if it has no key.
/// Folded directly into the posting/transaction conversion loops so the parent's
/// children are walked only once — no separate metadata pass over them.
fn meta_entry_kv<'a, N: GreenView<'a>>(
    entry: N,
    keys: &mut MetaKeys,
) -> Option<(InternedStr, MetaValue)> {
    use crate::SyntaxKind as K;
    let key = entry.gchildren().find_map(|c| match c {
        NodeOrToken::Token(t) if t.gkind() == K::META_KEY => {
            Some(keys.key(t.gtext().strip_suffix(':').unwrap_or(t.gtext())))
        }
        _ => None,
    })?;
    Some((key, meta_value(entry)))
}

/// How many `META_ENTRY` nodes `rest` holds, for a conversion that has just
/// met its first one: the map is then sized once, at no cost to a node with no
/// metadata. Pushed one at a time, a transaction's six entries were five
/// allocations (`Metadata` grows a slot at a time while small, then doubles)
/// and a trim to size when the map became the directive's (`MetaMap::from`).
fn meta_entry_count<'a, N: GreenView<'a>>(rest: N::Children) -> usize {
    rest.filter(|child| {
        matches!(child, NodeOrToken::Node(n)
            if n.gkind() == crate::SyntaxKind::META_ENTRY)
    })
    .count()
}

/// The metadata keys of one parse, shared: a ledger writes the same few keys
/// on every entry (`id`, `source`, `category`, ...), and each was its own
/// allocation, which the loader's re-interning walk then freed for the
/// interned copy (`StringInterner::intern_in_place`). The key of the last
/// entry of each shape (length, first and last byte) is kept in a slot and
/// handed out again for an equal key, so the slots are bounded and a ledger
/// of unique keys pays one comparison per key.
pub(super) struct MetaKeys {
    slots: [Option<InternedStr>; Self::SLOTS],
}

impl MetaKeys {
    const SLOTS: usize = 64;

    pub(super) const fn new() -> Self {
        Self {
            slots: [const { None }; Self::SLOTS],
        }
    }

    pub(super) fn key(&mut self, text: &str) -> InternedStr {
        let bytes = text.as_bytes();
        let shape = bytes.len().wrapping_mul(31)
            + usize::from(bytes.first().copied().unwrap_or(0)).wrapping_mul(7)
            + usize::from(bytes.last().copied().unwrap_or(0));
        let slot = &mut self.slots[shape % Self::SLOTS];
        match slot {
            Some(key) if key.as_str() == text => key.clone(),
            _ => slot.insert(InternedStr::from(text)).clone(),
        }
    }
}

/// The strings one parse shares: metadata keys ([`MetaKeys`], green
/// converter only) and the account and currency names of every entry, from
/// the green converter and the red one alike.
///
/// A ledger names the same few accounts and commodities on every entry, and
/// each mention was its own `Arc<str>` allocation, which the loader's
/// re-interning walk (`reintern_directives`) then hashed into its interner and
/// freed for the interned copy: on hledger's 100,000-transaction benchmark
/// journal, 667,000 allocations for about 1,000 accounts and 27 commodities.
/// Handed out from one table here, equal names already share one allocation
/// when the loader sees them, and its walk takes its pointer fast path.
///
/// A proper map rather than [`MetaKeys`]' bounded slots: a ledger's accounts
/// number in the thousands. The table lives for one parse only; the parser
/// keeps no state between calls.
pub(super) struct ParseStrings {
    pub(super) keys: MetaKeys,
    /// The name last handed out for each shape ([`Self::shape`]), checked
    /// before [`Self::names`]: empty until the first name.
    recent: Box<[Option<InternedStr>]>,
    /// Every name handed out so far.
    names: rustledger_core::StringInterner,
    /// The table every region of a parallel parse shares
    /// ([`SharedNames`]), asked for a name this one has not met yet; `None`
    /// in a parse of one region.
    #[cfg(all(feature = "parallel", not(target_family = "wasm")))]
    shared: Option<std::sync::Arc<SharedNames>>,
}

impl ParseStrings {
    /// Sized for a small ledger's accounts and commodities; a larger one
    /// grows the table a few times, once per doubling, and no more.
    const NAMES: usize = 256;
    /// `log2` of the number of [`Self::recent`] slots.
    const RECENT_BITS: u32 = 12;

    pub(super) fn new() -> Self {
        Self {
            keys: MetaKeys::new(),
            recent: Box::default(),
            names: rustledger_core::StringInterner::with_capacity(Self::NAMES),
            #[cfg(all(feature = "parallel", not(target_family = "wasm")))]
            shared: None,
        }
    }

    /// A table for one region of a parallel parse: a name this region
    /// meets for the first time comes from `shared`, so every region hands
    /// out the same allocation for it.
    #[cfg(all(feature = "parallel", not(target_family = "wasm")))]
    pub(super) fn sharing(shared: std::sync::Arc<SharedNames>) -> Self {
        Self {
            shared: Some(shared),
            ..Self::new()
        }
    }

    /// The parse's shared [`Account`] named `text`.
    pub(super) fn account(&mut self, text: &str) -> Account {
        Account::from(self.name(text))
    }

    /// The parse's shared [`Currency`] named `text`.
    pub(super) fn currency(&mut self, text: &str) -> Currency {
        Currency::from(self.name(text))
    }

    /// The parse's shared copy of an `open`'s booking method.
    pub(super) fn booking(&mut self, text: &str) -> InternedStr {
        self.name(text)
    }

    /// The parse's shared copy of `text`.
    ///
    /// The name last handed out with `text`'s shape is compared first: a
    /// ledger names a few hundred accounts over and over, and comparing with
    /// one candidate is cheaper than hashing the whole name to probe the
    /// table, which cost about as much as the allocation it saved. A
    /// different name of the same shape takes the slot over, so the answer is
    /// the table's either way.
    fn name(&mut self, text: &str) -> InternedStr {
        if self.recent.is_empty() {
            self.recent = vec![None; 1 << Self::RECENT_BITS].into_boxed_slice();
        }
        let at = Self::shape(text.as_bytes());
        if let Some(Some(name)) = self.recent.get(at)
            && name.as_str() == text
        {
            return name.clone();
        }
        let name = self.lookup(text);
        if let Some(slot) = self.recent.get_mut(at) {
            *slot = Some(name.clone());
        }
        name
    }

    /// `text` from [`Self::names`], which takes it from the shared table
    /// first when there is one.
    #[cfg(all(feature = "parallel", not(target_family = "wasm")))]
    fn lookup(&mut self, text: &str) -> InternedStr {
        match &self.shared {
            Some(shared) => self.names.get(text).unwrap_or_else(|| {
                let mut name = shared.intern(text);
                self.names.intern_in_place(&mut name);
                name
            }),
            None => self.names.intern(text),
        }
    }

    /// `text` from [`Self::names`].
    #[cfg(not(all(feature = "parallel", not(target_family = "wasm"))))]
    fn lookup(&mut self, text: &str) -> InternedStr {
        self.names.intern(text)
    }

    /// A slot of [`Self::recent`] for `bytes`, from its length and its last
    /// eight bytes, which is where the names of one ledger differ (the leaf
    /// of an account; the whole of a commodity).
    fn shape(bytes: &[u8]) -> usize {
        // One load for a name of eight bytes or more, a byte at a time below.
        let tail = match bytes.len().checked_sub(8) {
            Some(start) => bytes[start..].try_into().map_or(0, u64::from_le_bytes),
            None => bytes
                .iter()
                .fold(0u64, |tail, &byte| tail << 8 | u64::from(byte)),
        };
        let x = tail ^ (bytes.len() as u64).rotate_left(56);
        // Fibonacci hashing: the top bits of the product mix every input bit.
        (x.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - Self::RECENT_BITS)) as usize
    }
}

/// The account and currency names of one parallel parse, shared by the
/// [`ParseStrings`] of all its regions (`convert::parallel`).
///
/// Each region converts on its own thread with its own table, so without this
/// a name used in several regions came out as one allocation per region, and
/// the loader's re-interning walk (`reintern_directives`) then had to find
/// and merge them: on a 1M-transaction journal (272 regions of about 1,000
/// accounts each) that took 140 ms of its 215 ms, against none when the same
/// file parsed as one region. A region asks this table only for a name it has
/// not met yet, a thousand times or so per region, so its locks are taken
/// rarely; the per-region table and its `recent` slots still answer every
/// other mention without one.
///
/// Which region's allocation a name ends up in depends on the threads'
/// timing; its text never does, so the result is the same either way.
#[cfg(all(feature = "parallel", not(target_family = "wasm")))]
pub(super) struct SharedNames {
    /// Independently locked parts of the table, by hash of the name, so
    /// regions meeting different names at once do not wait on each other.
    shards: Box<[parking_lot::Mutex<rustledger_core::StringInterner>]>,
}

#[cfg(all(feature = "parallel", not(target_family = "wasm")))]
impl SharedNames {
    /// More than the threads a parse runs on (`PARALLEL_PARSE_THREADS`).
    const SHARDS: usize = 16;

    pub(super) fn new() -> Self {
        Self {
            shards: (0..Self::SHARDS)
                .map(|_| {
                    parking_lot::Mutex::new(rustledger_core::StringInterner::with_capacity(64))
                })
                .collect(),
        }
    }

    /// The parse's one copy of `text`.
    fn intern(&self, text: &str) -> InternedStr {
        use std::hash::BuildHasher;
        let hash = rustc_hash::FxBuildHasher.hash_one(text);
        // The top bits: the low ones also pick the bucket inside the shard.
        let shard = (hash >> 60) as usize % Self::SHARDS;
        self.shards[shard].lock().intern(text)
    }
}

/// Posting flag char. Mirrors `PostingFlag::cast` + `flag_char_from_posting`:
/// STAR→`*`, PENDING→`!`, HASH→`#`, FLAG/single-char-CURRENCY → first char.
/// Note: unlike a transaction flag this does NOT accept `txn`.
fn posting_flag_char(kind: crate::SyntaxKind, text: &str) -> Option<char> {
    use crate::SyntaxKind as K;
    match kind {
        K::STAR => Some('*'),
        K::PENDING_KW => Some('!'),
        K::HASH => Some('#'),
        K::FLAG => text.chars().next(),
        K::CURRENCY if text.len() == 1 => text.chars().next(),
        _ => None,
    }
}

/// Green-side mirror of [`super::convert::orphaned_amount_prefix`]: is there a
/// non-trivia token between the account and the amount?
///
/// The two walk the same shape over different representations (green nodes have
/// no absolute ranges), so they answer the same question and are pinned
/// together by `fuzz_green_eq_red`.
fn green_has_orphaned_amount_prefix<'a, N: GreenView<'a>>(node: N) -> bool {
    use crate::SyntaxKind as K;
    let mut seen_account = false;
    for child in node.gchildren() {
        match &child {
            NodeOrToken::Node(n) => {
                if n.gkind() == K::AMOUNT {
                    return false;
                }
            }
            NodeOrToken::Token(t) => {
                let kind = t.gkind();
                if kind == K::ACCOUNT {
                    seen_account = true;
                    continue;
                }
                if !seen_account || kind == K::WHITESPACE || is_comment_kind(kind) {
                    continue;
                }
                if kind == K::NEWLINE {
                    return false;
                }
                // Same narrow set as red — see `orphaned_amount_prefix`.
                if matches!(kind, K::MINUS | K::PLUS | K::COMMA) {
                    return true;
                }
            }
        }
    }
    false
}

/// Convert a `POSTING` green node (flag + account + non-arithmetic units + cost
/// spec + price annotation + per-posting metadata + span + same-line trailing
/// comments). Returns `None` for postings with a trailing-sibling amount or an
/// arithmetic amount — those fall back to red. `base` is the node's absolute
/// start offset. Span policy matches red `posting_span`: ends at the first
/// NEWLINE's start.
pub(super) fn convert_simple_posting<'a, N: GreenView<'a>>(
    node: N,
    base: usize,
    strings: &mut ParseStrings,
) -> Option<Spanned<Posting>> {
    use crate::SyntaxKind as K;
    let mut flag: Option<char> = None;
    let mut flag_decided = false;
    let mut account: Option<Account> = None;
    let mut units: Option<IncompleteAmount> = None;
    let mut cost: Option<CostSpec> = None;
    let mut price: Option<PriceAnnotation> = None;
    let mut meta = MetadataBuilder::new();
    // Sized at the first metadata line (`meta_entry_count`).
    let mut meta_sized = false;
    let mut trailing_comments: Vec<String> = Vec::new();
    let mut newline_off: Option<usize> = None;
    let mut amount_seen = false;
    let mut offset = base;
    let mut children = node.gchildren();
    while let Some(child) = children.next() {
        let len = match &child {
            NodeOrToken::Node(n) => n.glen(),
            NodeOrToken::Token(t) => t.gtext().len(),
        };
        match &child {
            NodeOrToken::Token(t) => {
                let kind = t.gkind();
                if kind == K::ACCOUNT && account.is_none() {
                    flag_decided = true; // account reached; flag decision is settled
                    account = Some(strings.account(t.gtext()));
                } else if kind == K::NEWLINE && newline_off.is_none() {
                    newline_off = Some(offset);
                } else if newline_off.is_none() && is_comment_kind(kind) {
                    trailing_comments.push(t.gtext().to_string());
                } else if !flag_decided && account.is_none() && kind != K::WHITESPACE {
                    // First non-whitespace token before the account is the flag iff
                    // it's a flag kind (else `None`), matching red's `Posting::flag`.
                    flag_decided = true;
                    flag = posting_flag_char(kind, t.gtext());
                }
            }
            NodeOrToken::Node(n) => match n.gkind() {
                K::AMOUNT if !amount_seen => {
                    amount_seen = true;
                    // `?` bails on an arithmetic/malformed amount (later increment).
                    units = Some(simple_amount(*n, strings)?);
                }
                K::COST_SPEC if cost.is_none() => cost = Some(convert_cost_spec(*n, strings)),
                // `?` bails if the price amount is arithmetic/malformed.
                K::PRICE_ANNOTATION if price.is_none() => {
                    price = Some(convert_price_annotation(*n, strings)?);
                }
                K::META_ENTRY => {
                    if !meta_sized {
                        meta_sized = true;
                        meta = MetadataBuilder::with_capacity(
                            1 + meta_entry_count::<N>(children.clone()),
                        );
                    }
                    if let Some((k, v)) = meta_entry_kv(*n, &mut strings.keys) {
                        meta.push(k, v);
                    }
                }
                // second amount — arithmetic/multi-amount falls back to red.
                K::AMOUNT => return None,
                _ => {}
            },
        }
        offset += len;
    }
    let account = account?;
    // A token stranded between the account and the amount means the posting is
    // malformed (e.g. `-,123.00 USD`, whose sign the conversion would drop in
    // silence). Bail so red handles it and owns the diagnostic — keeping ONE
    // definition of "well formed" across the two paths.
    if green_has_orphaned_amount_prefix(node) {
        return None;
    }
    let end = newline_off.unwrap_or(base + node.glen());
    Some(Spanned::new(
        Posting {
            account,
            units,
            cost: cost.map(Box::new),
            price: price.map(Box::new),
            flag,
            // A repeated key keeps its first value, as in beancount (#2893),
            // and a written `filename:` / `lineno:` gives way to the real
            // location (`convert::drop_posting_location_keys`).
            meta: {
                let mut meta = meta.build_keeping_first();
                super::convert::drop_posting_location_keys(&mut meta);
                meta.into()
            },
            comments: rustledger_core::PostingComments::from_parts(Vec::new(), trailing_comments),
            booking: Default::default(),
            solved: rustledger_core::SolvedNumbers::NONE,
        },
        Span::new(base, end),
    ))
}

/// Assemble a full `TRANSACTION` directive from its green node, or return `None`
/// to fall back to red. Returns `Some` **only** when the transaction is fully
/// and identically convertible on green: a valid date, all simple postings, and
/// no direct-child comments or deprecated `|` — those need red's attach +
/// diagnostic logic the green path doesn't yet replicate. Header fields,
/// postings, and transaction-level metadata are all converted here. Bailing to
/// red keeps the hybrid's output exactly equal to red. `base` is the node start.
pub(super) fn convert_transaction<'a, N: GreenView<'a>>(
    node: N,
    base: usize,
    strings: &mut ParseStrings,
) -> Option<Spanned<rustledger_core::Directive>> {
    use crate::SyntaxKind as K;
    let (mut txn, span) = convert_transaction_header(node, base)?;
    // Sized from the node rather than grown. `Spanned<Posting>` is 184 bytes,
    // and `Vec`'s first allocation is 4 elements for a type this size, so a
    // two-posting transaction — most of them — took 736 bytes to hold 368,
    // and a three-posting one reallocated and copied the first two. (It was
    // 304 bytes and 1216-for-608 when this was written; boxing
    // `Posting::cost` and `::price` shrank it, which shrinks the win here
    // without removing it.)
    //
    // Counting first is a second walk of the same green children, which are a
    // slice: no allocation, no parsing, once per transaction. It pays for
    // itself several times over. Measured on the 10,000-transaction `simple`
    // workload from `scripts/gen-profile-workload.py`, release + mimalloc,
    // parse cache disabled: 81.0 -> 71.2 ms, peak RSS 41.0 -> 35.3 MB, minor
    // faults 8,706 -> 7,149. `investment` and `fifo` move by the same order
    // (-13% and -16%).
    let posting_count = node
        .gchildren()
        .filter(|child| match child {
            NodeOrToken::Node(n) => n.gkind() == crate::SyntaxKind::POSTING,
            NodeOrToken::Token(_) => false,
        })
        .count();
    let mut postings = Vec::with_capacity(posting_count);
    let mut meta = MetadataBuilder::new();
    // Sized at the first metadata line (`meta_entry_count`).
    let mut meta_sized = false;
    let mut offset = base;
    let mut children = node.gchildren();
    while let Some(child) = children.next() {
        let len = match &child {
            NodeOrToken::Node(n) => n.glen(),
            NodeOrToken::Token(t) => t.gtext().len(),
        };
        match &child {
            NodeOrToken::Token(t) => {
                let kind = t.gkind();
                // Direct-child comments (header-trailing / inter-posting /
                // txn-trailing) and the deprecated `|` need red's attach +
                // diagnostic logic — bail.
                if is_comment_kind(kind) || kind == K::PIPE {
                    return None;
                }
            }
            // One pass: postings and transaction-level metadata (posting
            // metadata lives inside the POSTING nodes, handled per-posting).
            NodeOrToken::Node(n) => match n.gkind() {
                K::POSTING => postings.push(convert_simple_posting(*n, offset, strings)?),
                K::META_ENTRY => {
                    if !meta_sized {
                        meta_sized = true;
                        meta = MetadataBuilder::with_capacity(
                            1 + meta_entry_count::<N>(children.clone()),
                        );
                    }
                    if let Some((k, v)) = meta_entry_kv(*n, &mut strings.keys) {
                        meta.push(k, v);
                    }
                }
                _ => {}
            },
        }
        offset += len;
    }
    txn.postings = postings;
    // A repeated key keeps its first value, as in beancount (#2893).
    txn.meta = meta.build_keeping_first().into();
    Some(Spanned::new(
        rustledger_core::Directive::Transaction(txn),
        span,
    ))
}

/// The fields of a `price` or `balance` green node of the plain shape
/// `DATE keyword SUBJECT NUMBER CURRENCY` (spaces between, an optional final
/// newline), or `None` for any other shape. `keyword` is `PRICE_KW` or
/// `BALANCE_KW`; `subject` is the token kind after it (the base `CURRENCY` of
/// a price, the `ACCOUNT` of a balance). Returns the date, the subject's text,
/// the number and the currency's text.
///
/// Red converts both directives on the red tree (`convert_price`,
/// `convert_balance`), with six walks of the node's red children each
/// (`reject_tags_and_links`, the `~` check, `directive_arithmetic_value`,
/// `directive_value_beyond_precision`, `malformed_directive_value`,
/// `node_has_minus_before_number`) plus the typed accessors, every walk
/// allocating a `NodeData` per child it touches. On a ledger with one price
/// per transaction that was a quarter of `rledger check`. On the plain shape
/// every one of those walks finds nothing, so this reads the same tokens once.
///
/// Anything else is `None`, so red keeps every diagnostic and every value
/// rule: a sign or any other operator (red evaluates the expression), a second
/// number, a comma, a `~` (a tolerance, or a price's error), a tag or link, a
/// comment, metadata (a child node), an unparsable date or number, or any
/// token out of place. The `parse_green_eq_red_corpus` test and the
/// `fuzz_green_eq_red` target compare the hybrid against the pure-red path.
fn plain_value_directive<'a, N: GreenView<'a>>(
    node: N,
    keyword: crate::SyntaxKind,
    subject: crate::SyntaxKind,
) -> Option<(NaiveDate, &'a str, rust_decimal::Decimal, &'a str)> {
    use crate::SyntaxKind as K;
    let mut date: Option<NaiveDate> = None;
    let mut subject_text: Option<&str> = None;
    let mut number: Option<rust_decimal::Decimal> = None;
    let mut currency: Option<&str> = None;
    // Which token comes next: 0 date, 1 keyword, 2 subject, 3 number,
    // 4 currency, 5 the end of the line, 6 nothing more.
    let mut next = 0u8;
    for child in node.gchildren() {
        // A child node is a metadata line.
        let NodeOrToken::Token(t) = child else {
            return None;
        };
        let text = t.gtext();
        match (next, t.gkind()) {
            (0..=5, K::WHITESPACE) => continue,
            // An invalid date is red's to report.
            (0, K::DATE) => date = Some(parse_date_token(text)?),
            (1, k) if k == keyword => {}
            (2, k) if k == subject => subject_text = Some(text),
            // A number beyond `Decimal`'s precision does not parse: red
            // reports it (`directive_value_beyond_precision`).
            (3, K::NUMBER) => number = Some(parse_decimal_token(text)?),
            (4, K::CURRENCY) => currency = Some(text),
            (5, K::NEWLINE) => {}
            _ => return None,
        }
        next += 1;
    }
    if next < 5 {
        return None;
    }
    Some((date?, subject_text?, number?, currency?))
}

/// Convert a `PRICE_DIRECTIVE` green node of the plain shape
/// `DATE price CURRENCY NUMBER CURRENCY` into a `Price`, or return `None` to
/// fall back to red `convert_price` (see [`plain_value_directive`]). `base`
/// is the node start, as for [`convert_transaction`].
pub(super) fn convert_price<'a, N: GreenView<'a>>(
    node: N,
    base: usize,
    strings: &mut ParseStrings,
) -> Option<Spanned<rustledger_core::Directive>> {
    use crate::SyntaxKind as K;
    let (date, currency, number, quote) = plain_value_directive(node, K::PRICE_KW, K::CURRENCY)?;
    let price = rustledger_core::directive::Price {
        date,
        currency: strings.currency(currency),
        amount: Amount::new(number, strings.currency(quote)),
        meta: Default::default(),
    };
    let span = Span::new(base, base + node.glen());
    Some(Spanned::new(rustledger_core::Directive::Price(price), span))
}

/// Convert a `BALANCE_DIRECTIVE` green node of the plain shape
/// `DATE balance ACCOUNT NUMBER CURRENCY` (no tolerance) into a `Balance`, or
/// return `None` to fall back to red `convert_balance` (see
/// [`plain_value_directive`]). `base` is the node start.
pub(super) fn convert_balance<'a, N: GreenView<'a>>(
    node: N,
    base: usize,
    strings: &mut ParseStrings,
) -> Option<Spanned<rustledger_core::Directive>> {
    use crate::SyntaxKind as K;
    let (date, account, number, currency) = plain_value_directive(node, K::BALANCE_KW, K::ACCOUNT)?;
    let balance = rustledger_core::directive::Balance::new(
        date,
        strings.account(account),
        Amount::new(number, strings.currency(currency)),
    );
    let span = Span::new(base, base + node.glen());
    Some(Spanned::new(
        rustledger_core::Directive::Balance(balance),
        span,
    ))
}

/// Green-tree re-implementation of `walk_descendants_once` — the #1 allocation
/// site in the conversion (red `descendants_with_tokens()` heap-allocates +
/// refcounts a `NodeData` per node touched, over EVERY token in the file).
///
/// Recursively walks the green tree threading three pieces of state that red got
/// for free from the red cursor: the absolute byte `offset`, an `in_error_node`
/// flag (replacing red's per-token `parent_ancestors()` `ERROR_NODE` probe — the
/// green tree has no parent pointers), and the linear `preceded_by_ws` column-0
/// comment state. Produces a byte-identical [`DescendantsWalkResult`]. Tree
/// depth is grammar-bounded (~6 levels; arithmetic and error recovery don't nest
/// structurally), so the recursion can't blow the stack on adversarial input.
pub(super) fn walk_descendants(
    root: &crate::SyntaxNode,
    stripped: &str,
    bom_offset: u32,
    collect_occurrences: bool,
) -> DescendantsWalkResult {
    let mut w = DescendantsWalker {
        offset: bom_offset as usize,
        bom_offset: bom_offset as usize,
        stripped,
        preceded_by_ws: false,
        collect_occurrences,
        result: DescendantsWalkResult {
            inline_errors: Vec::new(),
            top_level_comments: Vec::new(),
            currency_occurrences: Vec::new(),
            account_occurrences: Vec::new(),
            cost_brace_errors: Vec::new(),
            link_meta_errors: Vec::new(),
            custom_pushmeta_errors: Vec::new(),
        },
    };
    w.walk(root.green(), false, None);
    w.result
}

/// The index, among `node`'s children, of a `TRANSACTION` header's or a
/// `POSTING`'s flag token when that flag is a one-letter `CURRENCY` (`T`,
/// `P`, ...); `None` for any other node, or when the flag is absent or of
/// another kind.
///
/// Green mirror of red's `convert::is_flag_token`, which asks
/// [`super::ast::Transaction::flag`] / [`super::ast::Posting::flag`] and so
/// cannot read the flag differently from them. This copy follows those two
/// accessors step for step:
///
/// - Transaction: the header is the direct-child tokens after the leading
///   trivia, up to the first `NEWLINE`; the flag is the first flag-kind token
///   before the first `STRING` / `TAG` / `LINK`.
/// - Posting: the flag is the first direct-child token that is not
///   whitespace, if it comes before the `ACCOUNT`.
///
/// Child nodes are skipped (but still counted), as the accessors skip them.
/// If either accessor changes, change this with it; the
/// `parse_green_eq_red_corpus` test and the `fuzz_green_eq_red` target compare
/// the two walkers' `currency_occurrences`.
fn flag_child_index(node: &rowan::GreenNodeData, kind: crate::SyntaxKind) -> Option<usize> {
    use crate::SyntaxKind as K;
    let is_flag_kind = |k: K, text: &str| {
        matches!(k, K::STAR | K::PENDING_KW | K::FLAG | K::HASH)
            || (k == K::TXN_KW && kind == K::TRANSACTION)
            || (k == K::CURRENCY && text.len() == 1)
    };
    let mut tokens = node
        .children()
        .enumerate()
        .filter_map(|(i, child)| match child {
            NodeOrToken::Token(t) => Some((
                i,
                crate::BeancountLanguage::kind_from_raw(t.kind()),
                t.text(),
            )),
            NodeOrToken::Node(_) => None,
        });
    let (index, flag_kind) = match kind {
        K::TRANSACTION => {
            let (i, k, _) = tokens
                .skip_while(|(_, k, _)| {
                    matches!(
                        k,
                        K::WHITESPACE
                            | K::CR_BLANK
                            | K::NEWLINE
                            | K::COMMENT
                            | K::PERCENT_COMMENT
                            | K::SHEBANG
                            | K::EMACS_DIRECTIVE
                    )
                })
                .take_while(|(_, k, _)| !matches!(k, K::NEWLINE | K::STRING | K::TAG | K::LINK))
                .find(|(_, k, text)| is_flag_kind(*k, text))?;
            (i, k)
        }
        K::POSTING => {
            let (i, k, text) = tokens.find(|(_, k, _)| *k != K::WHITESPACE)?;
            if !is_flag_kind(k, text) {
                return None;
            }
            (i, k)
        }
        _ => return None,
    };
    (flag_kind == K::CURRENCY).then_some(index)
}

struct DescendantsWalker<'a> {
    offset: usize,
    /// `offset` starts at `bom_offset`, so subtracting this back out gives an
    /// offset into `stripped` — which is what indexes `stripped` and what the
    /// red passes hand to `first_cost_spec_defect` (the CST is built from
    /// `stripped`, so red's `text_range()` is already stripped-relative).
    bom_offset: usize,
    /// Needed only to render a cost-spec defect message from the offending
    /// source text, as `extract_unclosed_cost_brace_errors` does.
    stripped: &'a str,
    preceded_by_ws: bool,
    collect_occurrences: bool,
    result: DescendantsWalkResult,
}

impl DescendantsWalker<'_> {
    /// `flag_child` is the index, among `node`'s children, of its flag token
    /// (see [`flag_child_index`]), kept out of `currency_occurrences`.
    fn walk(
        &mut self,
        node: &rowan::GreenNodeData,
        in_error_node: bool,
        flag_child: Option<usize>,
    ) {
        use crate::SyntaxKind as K;
        for (index, child) in node.children().enumerate() {
            match child {
                NodeOrToken::Node(n) => {
                    let kind = crate::BeancountLanguage::kind_from_raw(n.kind());
                    // Directive nodes reset the column-0 comment state (mirrors the
                    // red walk's `Node` arm).
                    if super::ast::Directive::can_cast(kind) {
                        self.preceded_by_ws = false;
                    }
                    // Before recursing: `self.offset` is `n`'s start byte, which is
                    // what the per-node shape rules need. They only read `n`'s
                    // IMMEDIATE children, so they cannot disturb the walk.
                    //
                    // NOT gated on `collect_occurrences`. That flag drops the
                    // rename/references indices the LSP alone reads, and
                    // `parse_without_occurrences` promises a result identical to
                    // `parse`'s in every other respect — errors included. Gating
                    // these here would silently strip diagnostics from the loader
                    // and CLI, which take that path.
                    if kind == K::PAD {
                        // A streamed chunk's stand-in for the text before it.
                        self.offset += usize::from(n.text_len());
                        continue;
                    }
                    self.node_shape_errors(n, kind);
                    let flag_child = if self.collect_occurrences {
                        flag_child_index(n, kind)
                    } else {
                        None
                    };
                    self.walk(n, in_error_node || kind == K::ERROR_NODE, flag_child);
                }
                NodeOrToken::Token(t) => {
                    let start = self.offset;
                    let len = u32::from(t.text_len()) as usize;
                    self.offset += len;
                    let kind = crate::BeancountLanguage::kind_from_raw(t.kind());
                    self.token(
                        kind,
                        t.text(),
                        start,
                        len,
                        in_error_node,
                        flag_child == Some(index),
                    );
                }
            }
        }
    }

    /// The three per-node shape rules that used to be three SEPARATE
    /// whole-tree red `descendants()` walks in `convert.rs`
    /// (`extract_unclosed_cost_brace_errors`,
    /// `extract_link_metadata_value_errors`,
    /// `extract_custom_pushmeta_taglink_errors`).
    ///
    /// Each of those allocated a red `Box<NodeData>` per node visited, with no
    /// recycling. Each carried a `stripped.contains(..)` byte-scan guard, so
    /// they were free on a ledger with no `{`, `^` or `#` — but a `#` appears
    /// in any tagged ledger and a `{` in any investment one, so real files paid
    /// all three. Measured by ablation (cachegrind, 10k txns): 7.46% of ALL
    /// instructions on the `tagged` workload shape and 2.15% on `investment`,
    /// against 0.57% on `simple` — which is why an earlier profiling pass that
    /// only looked at `simple` concluded these were not a hotspot.
    ///
    /// Folded in here they cost one `match` per node on a walk that already
    /// visits every node, and the guards are gone: no `{` in the source means
    /// the parser built no `COST_SPEC` node, so the rule finds nothing anyway.
    ///
    /// `self.offset` MUST be `node`'s start byte when this is called.
    fn node_shape_errors(&mut self, node: &rowan::GreenNodeData, kind: crate::SyntaxKind) {
        use crate::SyntaxKind as K;
        match kind {
            K::META_ENTRY => self.link_metadata_value_errors(node),
            K::CUSTOM_DIRECTIVE => self.taglink_value_errors(node, true, "custom"),
            K::PUSHMETA_DIRECTIVE => self.taglink_value_errors(node, false, "pushmeta"),
            K::COST_SPEC => self.cost_spec_errors(node),
            _ => {}
        }
    }

    /// `node`'s immediate child tokens as `(kind, text, start, end)`, in
    /// absolute (BOM-adjusted) byte offsets.
    ///
    /// The running offset advances over child NODES as well as tokens —
    /// skipping their `text_len` would silently shift every span after the
    /// first nested node.
    fn child_tokens(
        node: &rowan::GreenNodeData,
        start: usize,
    ) -> impl Iterator<Item = (crate::SyntaxKind, &str, usize, usize)> {
        let mut offset = start;
        node.children().filter_map(move |child| match child {
            NodeOrToken::Node(n) => {
                offset += usize::from(n.text_len());
                None
            }
            NodeOrToken::Token(t) => {
                let tok_start = offset;
                offset += usize::from(t.text_len());
                Some((
                    crate::BeancountLanguage::kind_from_raw(t.kind()),
                    t.text(),
                    tok_start,
                    offset,
                ))
            }
        })
    }

    /// A link is not a valid metadata VALUE; beancount takes a tag here but
    /// not a link. Mirrors `extract_link_metadata_value_errors`.
    fn link_metadata_value_errors(&mut self, node: &rowan::GreenNodeData) {
        for (kind, text, start, end) in Self::child_tokens(node, self.offset) {
            if kind != crate::SyntaxKind::LINK {
                continue;
            }
            self.result.link_meta_errors.push(crate::ParseError::new(
                crate::ParseErrorKind::SyntaxError(format!(
                    "a link ({text}) is not a valid metadata value; beancount \
                     accepts a tag here but not a link",
                )),
                Span::new(start, end),
            ));
        }
    }

    /// Tags and links are not valid `custom` or `pushmeta` values (#1958), by
    /// two DIFFERENT rules: `pushmeta` follows the metadata rule and rejects
    /// only a link, `custom` rejects both. Mirrors
    /// `extract_custom_pushmeta_taglink_errors` — see its rustdoc for why the
    /// check cannot live in the shared `value_tokens_to_meta`.
    fn taglink_value_errors(&mut self, node: &rowan::GreenNodeData, reject_tag: bool, what: &str) {
        use crate::SyntaxKind as K;
        for (kind, text, start, end) in Self::child_tokens(node, self.offset) {
            let bad = match kind {
                K::LINK => true,
                K::TAG => reject_tag,
                _ => false,
            };
            if !bad {
                continue;
            }
            let noun = if kind == K::TAG { "tag" } else { "link" };
            self.result
                .custom_pushmeta_errors
                .push(crate::ParseError::new(
                    crate::ParseErrorKind::SyntaxError(format!(
                        "a {noun} ({text}) is not a valid {what} value",
                    )),
                    Span::new(start, end),
                ));
        }
    }

    /// An opener with no closer, then the component-list shape rules.
    /// Mirrors `extract_unclosed_cost_brace_errors`, including its ordering:
    /// an unclosed spec reports ONLY the truncation, because a shape defect on
    /// top of it would just be noise about the same truncation.
    fn cost_spec_errors(&mut self, node: &rowan::GreenNodeData) {
        use crate::SyntaxKind as K;
        let mut has_opener = false;
        let mut has_closer = false;
        for (kind, _, _, _) in Self::child_tokens(node, self.offset) {
            match kind {
                K::L_BRACE | K::L_DOUBLE_BRACE | K::L_BRACE_HASH => has_opener = true,
                K::R_BRACE | K::R_DOUBLE_BRACE => has_closer = true,
                _ => {}
            }
        }
        if has_opener && !has_closer {
            let end = self.offset + usize::from(node.text_len());
            self.result.cost_brace_errors.push(crate::ParseError::new(
                crate::ParseErrorKind::SyntaxError(
                    "unclosed cost specification: missing '}'".to_string(),
                ),
                Span::new(self.offset, end),
            ));
            return;
        }

        // `first_cost_spec_defect` is generic over the range payload and is
        // THE shared rule — the red pass calls the same function, so the two
        // paths cannot drift on what counts as a defect.
        //
        // Ranges here are stripped-relative (BOM subtracted back out): they
        // index `stripped` below, exactly as red's `text_range()` does.
        let bom = self.bom_offset;
        let tokens = Self::child_tokens(node, self.offset)
            .map(|(kind, _, start, end)| (kind, (start - bom)..(end - bom)));
        if let Some((defect, range)) = super::cost_spec_shape::first_cost_spec_defect(tokens) {
            // `get` rather than indexing: a non-char-boundary range must not
            // panic the parser.
            let message = match self.stripped.get(range.clone()) {
                Some(text) => super::cost_spec_shape::cost_defect_message(defect, text),
                None => format!(
                    "malformed cost specification at bytes {}..{} ({defect:?})",
                    range.start, range.end
                ),
            };
            self.result.cost_brace_errors.push(crate::ParseError::new(
                crate::ParseErrorKind::SyntaxError(message),
                Span::new(range.start + bom, range.end + bom),
            ));
        } else if let Some((_, _, start, end)) =
            Self::child_tokens(node, self.offset).find(|(kind, text, _, _)| {
                *kind == K::NUMBER && super::convert::number_beyond_precision(text)
            })
        {
            // `cost_spec_from_tokens` has no value for it: the cost is unknown.
            self.result
                .cost_brace_errors
                .push(super::convert::beyond_precision_error(
                    "cost",
                    Span::new(start, end),
                ));
        }
    }

    fn token(
        &mut self,
        kind: crate::SyntaxKind,
        text: &str,
        start: usize,
        len: usize,
        in_error_node: bool,
        is_flag: bool,
    ) {
        use crate::SyntaxKind as K;
        // ---- column-0 comment state machine ----
        match kind {
            K::NEWLINE => self.preceded_by_ws = false,
            K::WHITESPACE => self.preceded_by_ws = true,
            k if is_comment_kind(k) => {
                if !self.preceded_by_ws {
                    self.result.top_level_comments.push(Spanned::new(
                        text.to_string(),
                        Span::new(start, start + len),
                    ));
                }
            }
            _ => self.preceded_by_ws = false,
        }

        // ---- inline errors + occurrence collection ----
        if kind == K::BOM {
            // The file's leading BOM is stripped before the tree is built, so
            // a `BOM` token here is a second one, text beancount reads as an
            // invalid token (`KindTokenIter::new_stripped`).
            self.result.inline_errors.push(
                crate::ParseError::new(
                    crate::ParseErrorKind::BomInDirectiveBody,
                    Span::new(start, start + len),
                )
                .with_hint(crate::diagnostics::BOM_REMOVAL_HINT),
            );
            return;
        }
        let has_bom = token_has_stray_bom(kind, text);
        let is_error_token = kind == K::ERROR_TOKEN;
        // The ERROR_NODE check is only consulted for tokens whose emission depends
        // on it; gate the rest out fast (most tokens are plain whitespace/idents).
        let needs = (self.collect_occurrences && matches!(kind, K::CURRENCY | K::ACCOUNT))
            || has_bom
            || is_error_token;
        if !needs {
            return;
        }
        let span = Span::new(start, start + len);
        if self.collect_occurrences && kind == K::CURRENCY && !in_error_node && !is_flag {
            self.result
                .currency_occurrences
                .push(Spanned::new(Currency::new(text), span));
        }
        if self.collect_occurrences && kind == K::ACCOUNT && !in_error_node {
            self.result
                .account_occurrences
                .push(Spanned::new(Account::new(text), span));
        }
        // Inline errors: a stray BOM byte (-> BomInDirectiveBody) or ERROR_TOKEN
        // (-> SyntaxError) in a recognized directive; skip inside ERROR_NODE.
        if (!has_bom && !is_error_token) || in_error_node {
            return;
        }
        if has_bom {
            self.result.inline_errors.push(
                crate::ParseError::new(crate::ParseErrorKind::BomInDirectiveBody, span)
                    .with_hint(crate::diagnostics::BOM_REMOVAL_HINT),
            );
        } else {
            self.result.inline_errors.push(crate::ParseError::new(
                crate::ParseErrorKind::SyntaxError("unexpected input".to_string()),
                span,
            ));
        }
    }
}

/// Length of a green child (node or token) in bytes.
fn child_len(child: NodeOrToken<&rowan::GreenNodeData, &rowan::GreenTokenData>) -> usize {
    match child {
        NodeOrToken::Node(n) => u32::from(n.text_len()) as usize,
        NodeOrToken::Token(t) => u32::from(t.text_len()) as usize,
    }
}

/// Green-tree re-implementation of `walk_top_level_once`: per-top-level-directive
/// validation (indentation, custom-value, transaction-body, error-node, and
/// org-section-marker comments). Iterates the green root's direct children
/// threading the stripped-frame byte offset — no per-child red-node allocation —
/// and dispatches the same five checks, producing a byte-identical
/// [`TopLevelWalkResult`]. `offset` is stripped-frame; spans add `bom_offset`.
pub(super) fn walk_top_level(
    root: &crate::SyntaxNode,
    stripped: &str,
    bom_offset: u32,
    checks: Option<&super::line_checks::LineChecks>,
) -> TopLevelWalkResult {
    use super::line_checks::{BODY, HEADER, must_check};
    use crate::SyntaxKind as K;
    let mut errors = Vec::new();
    let mut section_marker_comments = Vec::new();
    let green = root.green();
    // The drift guards run each skipped check too (debug builds, and verify
    // mode).
    let check_all = rustledger_core::fast_paths::checking();
    let mut offset = 0usize;
    for child in green.children() {
        let len = child_len(child);
        if let NodeOrToken::Node(n) = &child {
            let kind = crate::BeancountLanguage::kind_from_raw(n.kind());
            if super::ast::Directive::can_cast(kind) {
                tl_indented_check(n, offset, bom_offset, stripped, &mut errors);
            }
            match kind {
                K::CUSTOM_DIRECTIVE => {
                    tl_custom_check(n, offset, bom_offset, &mut errors);
                    tl_value_expression_check(n, "custom", offset, bom_offset, &mut errors);
                }
                // Each runs where the tree builder's recorder found a line it
                // reports on; debug builds run it everywhere and assert so.
                K::TRANSACTION => {
                    let header = must_check(checks, offset, HEADER);
                    if header || check_all {
                        let before = errors.len();
                        tl_transaction_header_check(n, offset, bom_offset, stripped, &mut errors);
                        rustledger_core::verify_assert!(
                            rustledger_core::fast_paths::FastPath::LineChecks,
                            header || errors.len() == before,
                            "the line-check recorder missed a header defect: {:?}",
                            &errors[before..]
                        );
                    }
                    let body = must_check(checks, offset, BODY);
                    if body || check_all {
                        let before = errors.len();
                        tl_transaction_body_check(n, offset, bom_offset, &mut errors);
                        rustledger_core::verify_assert!(
                            rustledger_core::fast_paths::FastPath::LineChecks,
                            body || errors.len() == before,
                            "the line-check recorder missed a body line: {:?}",
                            &errors[before..]
                        );
                    }
                }
                K::ERROR_NODE => {
                    tl_error_node_check(n, offset, bom_offset, stripped, &mut errors);
                    tl_section_marker_check(
                        n,
                        offset,
                        bom_offset,
                        stripped,
                        &mut section_marker_comments,
                    );
                }
                _ => {}
            }
        }
        offset += len;
    }
    TopLevelWalkResult {
        errors,
        section_marker_comments,
    }
}

/// `indented_directive_check` on green: a directive's first non-trivia token
/// starting past its line's column 0 is a "must start at column 0" error.
fn tl_indented_check(
    node: &rowan::GreenNodeData,
    base: usize,
    bom_offset: u32,
    stripped: &str,
    out: &mut Vec<crate::ParseError>,
) {
    let mut offset = base;
    let mut content: Option<(usize, usize)> = None;
    for child in node.children() {
        let len = child_len(child);
        if let NodeOrToken::Token(t) = &child
            && !is_trivia_kind(crate::BeancountLanguage::kind_from_raw(t.kind()))
        {
            content = Some((offset, offset + len));
            break;
        }
        offset += len;
    }
    let Some((content_start, content_end)) = content else {
        return;
    };
    // Line start: last '\n' before content_start (byte scan — boundary-agnostic).
    let line_start = stripped
        .as_bytes()
        .get(..content_start)
        .and_then(|bytes| bytes.iter().rposition(|&b| b == b'\n'))
        .map_or(0, |nl| nl + 1);
    if content_start > line_start
        && !super::convert::starts_after_cr_blank(stripped, line_start, content_start)
    {
        let span = Span::new(
            line_start + bom_offset as usize,
            content_end + bom_offset as usize,
        );
        out.push(crate::ParseError::new(
            crate::ParseErrorKind::SyntaxError(
                "top-level directive must start at column 0".to_string(),
            ),
            span,
        ));
    }
}

/// `custom_value_check` on green: after the header (date / `custom` / type
/// string), a bare CURRENCY (not paired as `NUMBER CURRENCY` or
/// `(expr) CURRENCY`) is invalid.
fn tl_custom_check(
    node: &rowan::GreenNodeData,
    base: usize,
    bom_offset: u32,
    out: &mut Vec<crate::ParseError>,
) {
    use crate::SyntaxKind as K;
    // Non-trivia direct tokens with their stripped offsets.
    let mut toks: Vec<(crate::SyntaxKind, usize, usize)> = Vec::new();
    let mut offset = base;
    for child in node.children() {
        let len = child_len(child);
        if let NodeOrToken::Token(t) = &child {
            let kind = crate::BeancountLanguage::kind_from_raw(t.kind());
            if !is_trivia_kind(kind) {
                toks.push((kind, offset, len));
            }
        }
        offset += len;
    }
    let mut seen_type_string = false;
    for i in 0..toks.len() {
        let (kind, start, len) = toks[i];
        if !seen_type_string {
            if kind == K::STRING {
                seen_type_string = true;
            }
            continue;
        }
        if kind == K::CURRENCY && !(i > 0 && matches!(toks[i - 1].0, K::NUMBER | K::R_PAREN)) {
            let span = Span::new(
                start + bom_offset as usize,
                start + len + bom_offset as usize,
            );
            out.push(crate::ParseError::new(
                crate::ParseErrorKind::SyntaxError(
                    "bare currency literal is not a valid custom directive value".to_string(),
                ),
                span,
            ));
        }
    }
}

/// `value_expression_check` on green: an arithmetic expression in a `custom`
/// value that does not evaluate is an error (#2806). Found by
/// the same [`super::convert::unevaluable_value_expressions`] walk as red.
fn tl_value_expression_check(
    node: &rowan::GreenNodeData,
    what: &str,
    base: usize,
    bom_offset: u32,
    out: &mut Vec<crate::ParseError>,
) {
    // Value-walk tokens with their stripped offsets.
    let mut toks: Vec<&rowan::GreenTokenData> = Vec::new();
    let mut spans: Vec<(usize, usize)> = Vec::new();
    let mut offset = base;
    for child in node.children() {
        let len = child_len(child);
        if let NodeOrToken::Token(t) = child {
            let kind = crate::BeancountLanguage::kind_from_raw(t.kind());
            if !super::convert::is_value_walk_trivia(kind) {
                toks.push(t);
                spans.push((offset, offset + len));
            }
        }
        offset += len;
    }
    // In source order, as red's `value_expression_check` reports them.
    let mut found = Vec::new();
    let beyond = super::convert::values_beyond_precision(&toks);
    for range in super::convert::unevaluable_value_expressions(&toks) {
        if beyond.iter().any(|i| range.contains(i)) {
            continue;
        }
        let start = spans[range.start].0 + bom_offset as usize;
        let end = spans[range.end - 1].1 + bom_offset as usize;
        found.push(super::convert::unevaluable_value_error(
            what,
            Span::new(start, end),
        ));
    }
    for i in beyond {
        let (start, end) = spans[i];
        found.push(super::convert::beyond_precision_error(
            &format!("{what} value"),
            Span::new(start + bom_offset as usize, end + bom_offset as usize),
        ));
    }
    found.sort_by_key(|e| e.span.start());
    out.extend(found);
}

/// The `unexpected input` diagnostic for one catch-all transaction-body line.
///
/// Shared by the newline-terminated and EOF-terminated paths in
/// [`tl_transaction_body_check`] so the two cannot drift.
fn unexpected_body_input(line_start: usize, end: usize, bom_offset: u32) -> crate::ParseError {
    crate::ParseError::new(
        crate::ParseErrorKind::SyntaxError("unexpected input".to_string()),
        Span::new(line_start + bom_offset as usize, end + bom_offset as usize),
    )
}

/// `transaction_body_check` on green: a body line with catch-all tokens (outside
/// `POSTING` / `META_ENTRY` nodes) is "unexpected input".
/// `transaction_header_check` on green (#2008 cases 3, 4, 6, 7).
///
/// The rule lives in [`super::txn_header`]; this only enumerates the header
/// token run, mirroring `Transaction::header_tokens`: skip leading trivia,
/// then take tokens up to (not past) the terminating `NEWLINE`. A direct
/// child NODE ends the header too — `POSTING` / `META_ENTRY` are body, and a
/// header that reaches one without a `NEWLINE` has no more header left.
fn tl_transaction_header_check(
    node: &rowan::GreenNodeData,
    base: usize,
    bom_offset: u32,
    stripped: &str,
    out: &mut Vec<crate::ParseError>,
) {
    use crate::SyntaxKind as K;
    // The node's direct tokens up to its first child node; which of them are
    // the header is `txn_header_tokens`, the rule the tree builder's
    // recorder reads the same line by (`cst::line_checks`). BOM stays OUT
    // of its leading skip set, exactly as in `Transaction::header_tokens`:
    // a mid-file BOM is a corruption to surface, not trivia.
    let mut offset = base;
    let direct = node.children().map_while(|child| {
        let start = offset;
        offset += child_len(child);
        match child {
            NodeOrToken::Token(t) => Some((
                crate::BeancountLanguage::kind_from_raw(t.kind()),
                start..offset,
            )),
            NodeOrToken::Node(_) => None,
        }
    });
    let direct: Vec<(K, std::ops::Range<usize>)> = direct.collect();
    let tokens = super::line_checks::txn_header_tokens(&direct);
    if let Some((defect, range)) = super::txn_header::first_header_defect_in(tokens, stripped) {
        out.push(super::convert::header_defect_error(
            defect, &range, stripped, bom_offset,
        ));
    }
}

fn tl_transaction_body_check(
    node: &rowan::GreenNodeData,
    base: usize,
    bom_offset: u32,
    out: &mut Vec<crate::ParseError>,
) {
    use crate::SyntaxKind as K;
    let mut past_header = false;
    let mut saw_header_content = false;
    let mut line_start: Option<usize> = None;
    let mut line_has_content = false;
    // #2575, mirroring red `transaction_body_check`: reported on the tag
    // line, not the header line beancount uses, on purpose
    // (`tags_after_posting_error`).
    let mut posting_seen = false;
    let mut line_tags = String::new();
    let mut offset = base;
    for child in node.children() {
        let len = child_len(child);
        match &child {
            NodeOrToken::Token(t) => {
                let kind = crate::BeancountLanguage::kind_from_raw(t.kind());
                let (start, end) = (offset, offset + len);
                if past_header {
                    if line_start.is_none() {
                        line_start = Some(start);
                    }
                    if kind == K::NEWLINE {
                        if let Some(ls) = line_start {
                            if line_has_content {
                                out.push(unexpected_body_input(ls, end, bom_offset));
                            } else if !line_tags.is_empty() {
                                out.push(tags_after_posting_error(&line_tags, ls, end, bom_offset));
                            }
                        }
                        line_start = None;
                        line_has_content = false;
                        line_tags.clear();
                    } else if matches!(kind, K::TAG | K::LINK) {
                        if !body_tag_joins_transaction(posting_seen) {
                            if !line_tags.is_empty() {
                                line_tags.push(' ');
                            }
                            line_tags.push_str(t.text());
                        }
                    } else if !is_trivia_kind(kind) && !is_comment_kind(kind) {
                        line_has_content = true;
                    }
                } else if kind == K::NEWLINE {
                    if saw_header_content {
                        past_header = true;
                    }
                } else if !is_trivia_kind(kind) {
                    saw_header_content = true;
                }
            }
            NodeOrToken::Node(n) => {
                // POSTING / META_ENTRY: not catch-all. Reset line state.
                posting_seen |= crate::BeancountLanguage::kind_from_raw(n.kind()) == K::POSTING;
                line_start = None;
                line_has_content = false;
                line_tags.clear();
                past_header = true;
            }
        }
        offset += len;
    }
    // EOF terminates the final body line just as a newline would. Without this,
    // a transaction whose last body line is junk AND whose file has no trailing
    // newline reported one fewer error than the same file with one (#1884).
    if past_header && let Some(ls) = line_start {
        if line_has_content {
            out.push(unexpected_body_input(ls, offset, bom_offset));
        } else if !line_tags.is_empty() {
            out.push(tags_after_posting_error(&line_tags, ls, offset, bom_offset));
        }
    }
}

/// Emit the recovery diagnostics for one `ERROR_NODE` line.
///
/// Split out of [`tl_error_node_check`] so the newline-terminated and the
/// EOF-terminated line go through the SAME code. Inlining it at both call
/// sites is how the two would drift.
fn emit_error_node_line(
    first_non_trivia: Option<crate::SyntaxKind>,
    is_section: bool,
    line_start: Option<usize>,
    end: usize,
    invalid: &[std::ops::Range<usize>],
    bom_offset: u32,
    stripped: &str,
    out: &mut Vec<crate::ParseError>,
) {
    let is_comment = matches!(first_non_trivia, Some(k) if is_comment_kind(k));
    if is_section || is_comment || first_non_trivia.is_none() {
        return;
    }
    let Some(ls) = line_start else { return };
    let span = Span::new(ls + bom_offset as usize, end + bom_offset as usize);
    let stray_bom = has_stray_bom(invalid, stripped);
    let primary = classify_recovery_error(stripped, ls..end, invalid, stray_bom, span);
    let primary_is_bom = matches!(primary.kind, crate::ParseErrorKind::BomInDirectiveBody);
    out.push(primary);
    if !primary_is_bom && stray_bom {
        out.push(
            crate::ParseError::new(crate::ParseErrorKind::BomInDirectiveBody, span)
                .with_hint(crate::diagnostics::BOM_REMOVAL_HINT),
        );
    }
    super::convert::report_invalid_tokens_of_error_line(
        ls,
        invalid,
        stripped,
        bom_offset,
        !primary_is_bom && stray_bom,
        out,
    );
}

/// `error_node_check` on green: each `ERROR_NODE` line that is neither a section
/// marker nor a column-0 comment emits a classified recovery error (+ a
/// secondary BOM diagnostic when the line also contains a BOM byte).
///
/// A line is terminated by a NEWLINE **or by the end of input** — the trailing
/// newline is optional, and beancount treats EOF as a terminator (its lexer
/// does, so `bean-check` reports the same error with or without it). Without
/// the EOF flush below, a malformed LAST line produced no diagnostic at all and
/// `rledger check` exited 0 on a ledger it had not understood (#1884): two
/// files differing by one `0a` byte gave opposite verdicts.
fn tl_error_node_check(
    node: &rowan::GreenNodeData,
    base: usize,
    bom_offset: u32,
    stripped: &str,
    out: &mut Vec<crate::ParseError>,
) {
    use crate::SyntaxKind as K;
    let mut line_start: Option<usize> = None;
    let mut first_non_trivia: Option<crate::SyntaxKind> = None;
    let mut section = false;
    let mut offset = base;
    let mut invalid: Vec<std::ops::Range<usize>> = Vec::new();
    for child in node.children() {
        let len = child_len(child);
        if let NodeOrToken::Token(t) = &child {
            let kind = crate::BeancountLanguage::kind_from_raw(t.kind());
            let (start, end) = (offset, offset + len);
            if line_start.is_none() {
                line_start = Some(start);
            }
            if kind == K::NEWLINE {
                emit_error_node_line(
                    first_non_trivia,
                    section,
                    line_start,
                    end,
                    &invalid,
                    bom_offset,
                    stripped,
                    out,
                );
                line_start = None;
                invalid.clear();
                first_non_trivia = None;
                section = false;
            } else if first_non_trivia.is_none() && !is_trivia_kind(kind) {
                first_non_trivia = Some(kind);
                section = is_section_marker(kind, stripped, start);
            }
            if kind == K::ERROR_TOKEN {
                invalid.push(start..end);
            }
        }
        offset += len;
    }
    // EOF terminates the final line just as a newline would.
    emit_error_node_line(
        first_non_trivia,
        section,
        line_start,
        offset,
        &invalid,
        bom_offset,
        stripped,
        out,
    );
}

/// `section_marker_check` on green: emit an empty-string comment for each
/// column-0 `*` (org-mode section) line, per `is_section_marker`, inside an `ERROR_NODE`.
///
/// EOF terminates the final line, same as [`tl_error_node_check`] — a file
/// ending `* Section` with no trailing newline used to yield no comment at all.
/// Cosmetic next to the error case, but the same defect, and leaving one of the
/// three line-walkers newline-only is how the rule gets forgotten.
fn tl_section_marker_check(
    node: &rowan::GreenNodeData,
    base: usize,
    bom_offset: u32,
    stripped: &str,
    out: &mut Vec<Spanned<String>>,
) {
    use crate::SyntaxKind as K;
    let mut line_start: Option<usize> = None;
    let mut first_non_trivia: Option<crate::SyntaxKind> = None;
    let mut section = false;
    let mut offset = base;
    let emit =
        |section: bool, line_start: Option<usize>, end: usize, out: &mut Vec<Spanned<String>>| {
            if section && let Some(ls) = line_start {
                out.push(Spanned::new(
                    String::new(),
                    Span::new(ls + bom_offset as usize, end + bom_offset as usize),
                ));
            }
        };
    for child in node.children() {
        let len = child_len(child);
        if let NodeOrToken::Token(t) = &child {
            let kind = crate::BeancountLanguage::kind_from_raw(t.kind());
            let (start, end) = (offset, offset + len);
            if line_start.is_none() {
                line_start = Some(start);
            }
            if kind == K::NEWLINE {
                emit(section, line_start, end, out);
                line_start = None;
                first_non_trivia = None;
                section = false;
            } else if first_non_trivia.is_none() && !is_trivia_kind(kind) {
                first_non_trivia = Some(kind);
                section = is_section_marker(kind, stripped, start);
            }
        }
        offset += len;
    }
    emit(section, line_start, offset, out);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SyntaxKind, parse_structured};
    use rustledger_core::Directive;

    fn red_spans(root: &crate::SyntaxNode, bom: u32) -> Vec<(SyntaxKind, Span)> {
        root.children()
            .map(|n| {
                let r = n.text_range();
                let s = (u32::from(r.start()) + bom) as usize;
                let e = (u32::from(r.end()) + bom) as usize;
                (n.kind(), Span::new(s, e))
            })
            .collect()
    }

    #[test]
    fn green_node_spans_match_red() {
        let cases = [
            "",
            "2020-01-01 open Assets:Cash USD\n",
            "2020-01-01 * \"p\" \"m\"\n  Assets:Cash 5.00 USD\n  Income:X\n",
            "; leading comment\n\n2020-01-01 open A\n2020-01-02 close A\n",
            "option \"title\" \"x\"\n2020-01-01 commodity USD\n",
            "2020-01-01 price AAPL 5 USD\n2020-01-01 balance A 0 USD\n",
            "\u{feff}2020-01-01 open A\n",
            "2020-01-01 * \"é\" \"münts\"\n  A 1 EUR\n  B\n",
            "garbage !! line\n2020-01-01 open A\n",
            "2020-01-01 txn \"x\"\n  A 10 AAPL {2.00 USD}\n  B -20.00 USD\n",
        ];
        for src in cases {
            let (stripped, has_bom) = crate::bom::strip_leading(src);
            let bom = if has_bom { 3 } else { 0 };
            let root = parse_structured(stripped);
            assert_eq!(
                top_level_node_spans(&root, bom),
                red_spans(&root, bom),
                "green vs red node spans diverged for: {src:?}"
            );
        }
    }

    /// `convert_price` takes the plain shape, builds exactly the directive red
    /// builds, and bails on everything else; so the corpus test below compares
    /// a real green conversion, not red against itself.
    #[test]
    fn test_convert_price_plain_shape_matches_red_and_bails_otherwise() {
        let green_cases = [
            "2020-01-01 price CA 0.70 USD\n",
            "2020-01-01 price CA 0.70 USD",
            "2020-01-01   price\tHOOL  1,000.50   USD  \n",
            "2020-01-01 price CA 0.70 USD\r\n",
        ];
        let red_cases = [
            "2020-01-01 price CA -0.70 USD\n",
            "2020-01-01 price CA +1 USD\n",
            "2020-01-01 price CA 1 + 2 USD\n",
            "2020-01-01 price CA 1 2 USD\n",
            "2020-01-01 price HOOL 1,23,4.50 USD\n",
            "2020-01-01 price CA 1 ~ 0.1 USD\n",
            "2020-01-01 price CA 1 USD #t\n",
            "2020-01-01 price CA 1 USD ^l\n",
            "2020-01-01 price CA 1 USD ; comment\n",
            "2020-01-01 price CA 1 USD\n  source: \"x\"\n",
            "2020-01-01 price CA 1 USD EUR\n",
            "2020-01-01 price CA 1\n",
            "2020-01-01 price CA USD\n",
            "2020-13-45 price CA 1 USD\n",
            "2020-01-01 price CA 12345678901234567890123456789012345 USD\n",
        ];
        let price_node = |root: &crate::SyntaxNode| {
            root.children()
                .find(|n| n.kind() == SyntaxKind::PRICE_DIRECTIVE)
                .expect("a PRICE_DIRECTIVE node")
        };
        for src in green_cases {
            let root = parse_structured(src);
            let node = price_node(&root);
            let start = u32::from(node.text_range().start()) as usize;
            let green = convert_price(node.green(), start, &mut ParseStrings::new())
                .unwrap_or_else(|| panic!("green bailed on {src:?}"));
            let red = crate::cst::parse_red_only(src).directives;
            assert_eq!(format!("{:?}", [green]), format!("{red:?}"), "{src:?}");
        }
        for src in red_cases {
            let root = parse_structured(src);
            let node = price_node(&root);
            assert!(
                convert_price(node.green(), 0, &mut ParseStrings::new()).is_none(),
                "green must bail on {src:?}"
            );
        }
    }

    /// `convert_balance`, as `convert_price` above: the plain shape matches
    /// red, every other shape bails.
    #[test]
    fn test_convert_balance_plain_shape_matches_red_and_bails_otherwise() {
        let green_cases = [
            "2020-01-01 balance Assets:Cash 10.00 USD\n",
            "2020-01-01 balance Assets:Cash 10.00 USD",
            "2020-01-01  balance\tAssets:Bank:Chk   1,000.50  USD \n",
            "2020-01-01 balance Assets:Cash 0 USD\r\n",
        ];
        let red_cases = [
            "2020-01-01 balance Assets:Cash -10.00 USD\n",
            "2020-01-01 balance Assets:Cash 0.25 + 0.75 USD\n",
            "2020-01-01 balance Assets:Cash 10.00 ~ 0.01 USD\n",
            "2020-01-01 balance Assets:Cash 10.00 USD ~ 0.01 USD\n",
            "2020-01-01 balance Assets:Cash 1 2 USD\n",
            "2020-01-01 balance Assets:Cash 1,23,4.50 USD\n",
            "2020-01-01 balance Assets:Cash 1 USD #t\n",
            "2020-01-01 balance Assets:Cash 1 USD ; comment\n",
            "2020-01-01 balance Assets:Cash 1 USD\n  source: \"x\"\n",
            "2020-01-01 balance Assets:Cash 1\n",
            "2020-01-01 balance Assets:Cash USD\n",
            "2020-13-45 balance Assets:Cash 1 USD\n",
            "2020-01-01 balance Assets:Cash 12345678901234567890123456789012345 USD\n",
        ];
        let balance_node = |root: &crate::SyntaxNode| {
            root.children()
                .find(|n| n.kind() == SyntaxKind::BALANCE_DIRECTIVE)
                .expect("a BALANCE_DIRECTIVE node")
        };
        for src in green_cases {
            let root = parse_structured(src);
            let node = balance_node(&root);
            let start = u32::from(node.text_range().start()) as usize;
            let green = convert_balance(node.green(), start, &mut ParseStrings::new())
                .unwrap_or_else(|| panic!("green bailed on {src:?}"));
            let red = crate::cst::parse_red_only(src).directives;
            assert_eq!(format!("{:?}", [green]), format!("{red:?}"), "{src:?}");
        }
        for src in red_cases {
            let root = parse_structured(src);
            let node = balance_node(&root);
            assert!(
                convert_balance(node.green(), 0, &mut ParseStrings::new()).is_none(),
                "green must bail on {src:?}"
            );
        }
    }

    /// Field-level oracle: green transaction-header fields must equal the red
    /// path's. (No BOM in these cases, so absolute offset == stripped offset.)
    #[test]
    fn green_txn_header_matches_red() {
        let cases = [
            "2020-01-01 * \"payee\" \"narr\"\n  A 1 USD\n  B\n",
            "2020-01-01 ! \"only narration\"\n  A 1 USD\n  B\n",
            "2020-01-01 txn \"n\"\n  A 1 USD\n  B\n",
            "2020-01-01 # \"flagged\"\n  A 1 USD\n  B\n",
            "2020-01-01 *\n  A 1 USD\n  B\n",
            "2020-01-01 * \"p\" \"n\" #tag1 #tag2 ^link-a\n  A 1 USD\n  B\n",
            "2020-01-01 * \"esc \\\"q\\\" tab\\there\"\n  A 1 USD\n  B\n",
            "2020-01-01 * \"é payee\" \"münts\"\n  A 1 EUR\n  B\n",
            // #2575: body tags join before the first posting, not after it.
            "2020-01-01 * \"p\" #h\n  #pre ^lpre\n  A 1 USD\n  #post ^lpost\n  B\n",
        ];
        for src in cases {
            // green: find the first TRANSACTION node + its offset, convert header.
            let root = parse_structured(src);
            let green = root.green();
            let mut offset = 0usize;
            let mut txn_node = None;
            for child in green.children() {
                let len = match &child {
                    NodeOrToken::Node(n) => u32::from(n.text_len()) as usize,
                    NodeOrToken::Token(t) => u32::from(t.text_len()) as usize,
                };
                if let NodeOrToken::Node(n) = child
                    && crate::BeancountLanguage::kind_from_raw(n.kind()) == SyntaxKind::TRANSACTION
                {
                    txn_node = Some((n, offset));
                    break;
                }
                offset += len;
            }
            let (txn_green, base) = txn_node.expect("transaction node");
            let (g, g_span) = convert_transaction_header(txn_green, base).expect("green header");

            // red: full parse, pull the first transaction directive.
            let red = crate::parse(src);
            let red_sp = &red.directives[0];
            let Directive::Transaction(r) = &red_sp.value else {
                panic!("expected transaction for {src:?}");
            };
            assert_eq!(g.date, r.date, "date {src:?}");
            assert_eq!(g.flag, r.flag, "flag {src:?}");
            assert_eq!(g.payee, r.payee, "payee {src:?}");
            assert_eq!(g.narration, r.narration, "narration {src:?}");
            assert_eq!(g.tags(), r.tags(), "tags {src:?}");
            assert_eq!(g.links(), r.links(), "links {src:?}");
            assert_eq!(g_span, red_sp.span, "span {src:?}");
        }
    }

    /// #2932: an invalid token among the header strings moves no string to a
    /// different field, on the green header walk itself (not a red fallback),
    /// and green agrees with `parse_red_only`.
    #[test]
    fn test_convert_transaction_header_invalid_token_moves_no_string() {
        let cases: [(&str, Option<&str>, &str); 13] = [
            ("* \u{11}\"x\"", None, ""),
            ("* \"p\" \u{11}\"y\"", Some("p"), ""),
            ("* \"p\" \u{11}", Some("p"), ""),
            ("* \u{11} \"p\" \"n\"", Some("p"), "n"),
            ("* \u{11} \"n\"", None, "n"),
            ("txn \"p\" \u{11}", Some("p"), ""),
            ("* \"p\" \u{11} #t ^l", Some("p"), ""),
            ("* \"n\" #t \u{11}", None, "n"),
            ("* \u{11} \"n\" \u{11}", None, "n"),
            ("* \"p\" 123", None, "p"),
            ("* 123 \"n\" \u{11}", None, "n"),
            ("* 2024-01-03 \"n\" \u{11}", None, "n"),
            ("txn USD \"n\" Assets:A", None, "n"),
        ];
        for (header, payee, narration) in cases {
            let src = format!("2020-01-01 {header}\n  A 1 USD\n  B\n");
            let root = parse_structured(&src);
            let green = root.green();
            let mut offset = 0usize;
            let mut txn_node = None;
            for child in green.children() {
                let len = match &child {
                    NodeOrToken::Node(n) => u32::from(n.text_len()) as usize,
                    NodeOrToken::Token(t) => u32::from(t.text_len()) as usize,
                };
                if let NodeOrToken::Node(n) = child
                    && crate::BeancountLanguage::kind_from_raw(n.kind()) == SyntaxKind::TRANSACTION
                {
                    txn_node = Some((n, offset));
                    break;
                }
                offset += len;
            }
            let (txn_green, base) = txn_node.expect("transaction node");
            let (g, _) = convert_transaction_header(txn_green, base).expect("green header");
            assert_eq!(
                g.payee.as_ref().map(InternedStr::as_str),
                payee,
                "green payee {header:?}"
            );
            assert_eq!(
                g.narration.as_str(),
                narration,
                "green narration {header:?}"
            );

            let red = crate::cst::parse_red_only(&src);
            let Directive::Transaction(r) = &red.directives[0].value else {
                panic!("expected transaction for {header:?}");
            };
            assert_eq!(g.payee, r.payee, "payee {header:?}");
            assert_eq!(g.narration, r.narration, "narration {header:?}");
            assert_eq!(g.tags(), r.tags(), "tags {header:?}");
            assert_eq!(g.links(), r.links(), "links {header:?}");
        }
    }

    /// A transaction after a blank line converts on green (#2628).
    ///
    /// The blank line attaches inside the transaction node, so the node opens
    /// with a NEWLINE. The green header walk took that as the end of the
    /// header, skipped the date, and bailed to red for every such transaction,
    /// i.e. most transactions of a normally formatted ledger. Bailing kept the
    /// output right, so only this test can see it.
    #[test]
    fn green_converts_a_transaction_after_leading_trivia() {
        for prefix in ["\n", "\n\n", "  \n"] {
            let src = format!(
                "2020-01-01 open Assets:A\n{prefix}2020-01-02 * \"p\" \"n\" #t\n  Assets:A 1 USD\n  Assets:B\n"
            );
            let root = parse_structured(&src);
            let green = root.green();
            let mut offset = 0usize;
            let mut txn = None;
            for child in green.children() {
                let len = match &child {
                    NodeOrToken::Node(n) => u32::from(n.text_len()) as usize,
                    NodeOrToken::Token(t) => u32::from(t.text_len()) as usize,
                };
                if let NodeOrToken::Node(n) = child
                    && crate::BeancountLanguage::kind_from_raw(n.kind()) == SyntaxKind::TRANSACTION
                {
                    txn = Some(convert_transaction(n, offset, &mut ParseStrings::new()));
                    break;
                }
                offset += len;
            }
            let g = txn
                .expect("transaction node")
                .unwrap_or_else(|| panic!("green bailed on {src:?}"));
            let red = crate::cst::parse_red_only(&src);
            // Values only: the whole parse fixes spans up afterwards, which the
            // corpus test below covers.
            assert_eq!(
                format!("{:?}", g.value),
                format!(
                    "{:?}",
                    red.directives.last().expect("red transaction").value
                ),
                "{src:?}"
            );
        }
    }

    /// Field oracle: green simple-posting conversion must equal the red path's,
    /// for simple postings (account + non-arithmetic units + trailing comment +
    /// elided units). No BOM in these cases.
    #[test]
    fn green_simple_posting_matches_red() {
        let cases = [
            "2020-01-01 * \"p\"\n  Assets:Cash 5.00 USD\n  Income:X\n",
            "2020-01-01 * \"p\"\n  Assets:A -10 EUR\n  Assets:B 10 EUR\n",
            "2020-01-01 * \"p\"\n  A 5 USD  ; note here\n  B\n",
            "2020-01-01 * \"p\"\n  A 1234.5678 USD\n  B 0 USD\n",
            // cost specs
            "2020-01-01 * \"p\"\n  Assets:Stock 10 AAPL {2.00 USD}\n  Assets:Cash -20.00 USD\n",
            "2020-01-01 * \"p\"\n  Assets:Stock 10 AAPL {{20.00 USD}}\n  Assets:Cash -20.00 USD\n",
            "2020-01-01 * \"p\"\n  A 10 AAPL {2.00 USD, 2021-06-01}\n  B -20.00 USD\n",
            "2020-01-01 * \"p\"\n  A 10 AAPL {2.00 USD, \"lot-1\"}\n  B -20.00 USD\n",
            "2020-01-01 * \"p\"\n  A -5 AAPL {1.50 # 8.00 USD}\n  B 8.00 USD\n  Income:G\n",
            // prices (@ unit, @@ total) + cost+price together
            "2020-01-01 * \"p\"\n  A 10 AAPL @ 3.00 USD\n  B -30.00 USD\n",
            "2020-01-01 * \"p\"\n  A 10 AAPL @@ 25.00 USD\n  B -25.00 USD\n",
            "2020-01-01 * \"p\"\n  A -5 AAPL {2.00 USD} @ 3.00 USD\n  B 15.00 USD\n  Income:G\n",
        ];
        for src in cases {
            let red = crate::parse(src);
            let Directive::Transaction(rtxn) = &red.directives[0].value else {
                panic!("txn {src:?}");
            };
            let root = parse_structured(src);
            let green = root.green();
            // locate the TRANSACTION node + base
            let mut off = 0usize;
            let mut txn = None;
            for child in green.children() {
                let len = match &child {
                    NodeOrToken::Node(n) => u32::from(n.text_len()) as usize,
                    NodeOrToken::Token(t) => u32::from(t.text_len()) as usize,
                };
                if let NodeOrToken::Node(n) = child
                    && crate::BeancountLanguage::kind_from_raw(n.kind()) == SyntaxKind::TRANSACTION
                {
                    txn = Some((n, off));
                    break;
                }
                off += len;
            }
            let (txn_node, txn_base) = txn.expect("txn node");
            // walk its POSTING children, comparing each to red.
            let mut poff = txn_base;
            let mut gi = 0usize;
            for child in txn_node.children() {
                let len = match &child {
                    NodeOrToken::Node(n) => u32::from(n.text_len()) as usize,
                    NodeOrToken::Token(t) => u32::from(t.text_len()) as usize,
                };
                if let NodeOrToken::Node(n) = child
                    && crate::BeancountLanguage::kind_from_raw(n.kind()) == SyntaxKind::POSTING
                {
                    let gp = convert_simple_posting(n, poff, &mut ParseStrings::new())
                        .expect("simple posting");
                    let rp = &rtxn.postings[gi];
                    assert_eq!(gp.value, rp.value, "posting {gi} value {src:?}");
                    assert_eq!(gp.span, rp.span, "posting {gi} span {src:?}");
                    gi += 1;
                }
                poff += len;
            }
            assert_eq!(gi, rtxn.postings.len(), "posting count {src:?}");
        }
    }

    /// End-to-end differential: the green-wired `parse` must equal the pure-red
    /// `parse_red_only` on every input — exercising the green path (simple txns)
    /// AND every red-fallback trigger (flag / metadata / comment / arithmetic /
    /// multi-amount / pipe / invalid date), plus non-transaction directives,
    /// BOM, multi-byte, and error recovery. (The fuzz target generalizes this.)
    #[test]
    fn parse_green_eq_red_corpus() {
        let corpus = [
            "",
            "2020-01-01 * \"p\" \"n\"\n  A 1 USD\n  B\n",
            "2020-01-01 ! \"x\" #t ^l\n  A 10 AAPL {2 USD} @ 3 USD\n  B -20 USD\n  Income:G\n",
            "2020-01-01 * \"p\"\n  ! A 1 USD\n  B\n", // posting flag -> red fallback
            "2020-01-01 * \"p\"\n  A 1 USD\n    note: \"m\"\n  B\n", // posting meta -> fallback
            "2020-01-01 * \"p\"\n  meta: \"x\"\n  A 1 USD\n  B\n", // txn meta -> fallback
            "2020-01-01 * \"p\"\n  ; a comment\n  A 1 USD\n  B\n", // body comment -> fallback
            "2020-01-01 * \"p\"\n  A 5 USD + 3 USD\n  B\n", // arithmetic -> fallback
            "2020-01-01 * \"p\"\n  A 5 USD 3 USD\n  B\n", // multi-amount -> fallback
            "2020-01-01 * \"p\" | \"n\"\n  A 1 USD\n  B\n", // deprecated pipe -> fallback
            "2020-13-99 * \"bad date\"\n  A 1 USD\n  B\n", // invalid date -> fallback
            // Regression (fuzz_green_eq_red crash-a45e3089): an invalid FIRST date
            // followed by a valid-looking later date token. Green must latch the
            // first date (-> None -> bail to red, which drops the directive), NOT
            // scan ahead to the second date and keep a directive red discards.
            "2020-99-99 * \"x\" 2021-01-01\n  A 1 USD\n  B\n",
            "3333/33/3 X\n", // the minimized fuzz shape (slash date, month 33)
            // Regression (fuzz_green_eq_red cost-merge): a malformed cost `{,{*`
            // — opener, a non-`*` token (red's is_merge decides not-merge and
            // stops), then a SECOND opener + `*`. Green must mirror red and not
            // re-arm on the later `{`, which used to flip `merge` to true.
            "2020-01-01 *\n Aa:B 1 USD{,{*",
            // Regression (fuzz_green_eq_red cost-number): `{N # <X> T}` where the
            // first post-`#` token is a NUMBER that does NOT parse (here
            // `\u{06f6}`, an Arabic-Indic digit the lexer tokenizes as NUMBER but
            // rust_decimal rejects). Both sides now RETRY past it to the later
            // parseable `0` (red's `cost_compound_numbers` is_none() guards;
            // green mirrors it since #1713) and agree on `Compound{7, 0}` —
            // this entry pins that they keep agreeing.
            "7046/7/1D\n\tA:F{7#\u{06f6}>0",
            "\u{feff}2020-01-01 * \"p\"\n  A 1 USD\n  B\n", // BOM
            "2020-01-01 * \"é\" \"münts\"\n  Aaa 1 EUR\n  B\n", // multi-byte
            "garbage\n2020-01-01 open A\n2020-01-01 * \"p\"\n  A 1 USD\n  B\n", // error recovery
            "2020-01-01 open A\n2020-01-02 close A\noption \"x\" \"y\"\n", // non-txn
            // posting flags (now green, were red fallback)
            "2020-01-01 * \"p\"\n  ! Assets:A 1 USD\n  * Assets:B -1 USD\n",
            "2020-01-01 * \"p\"\n  A Assets:Letter 1 USD\n  Assets:B -1 USD\n",
            "2020-01-01 * \"p\"\n  # Assets:A 1 USD\n  Assets:B -1 USD\n",
            // per-posting metadata — every MetaValue type
            "2020-01-01 * \"p\"\n  Assets:A 1 USD\n    str: \"hello\"\n    int: 42\n    neg: -7\n    dec: 3.14\n    amt: 5.00 USD\n    dt: 2021-06-01\n    acct: Assets:Other\n    cur: EUR\n    yes: TRUE\n    no: FALSE\n    tg: #atag\n    lk: ^alink\n    empty:\n  Assets:B -1 USD\n",
            // transaction-level metadata (now green, was red fallback)
            "2020-01-01 * \"p\"\n  meta1: \"x\"\n  count: 3\n  Assets:A 1 USD\n  Assets:B -1 USD\n",
            // flag + cost + price + posting-meta together
            "2020-01-01 * \"p\"\n  ! Assets:S 10 AAPL {2 USD} @ 3 USD\n    lot: \"q1\"\n  Assets:C 15 USD\n  Income:G\n",
            // walk_descendants distinctive paths:
            "; column-0 comment\n  ; indented comment\n2020-01-01 open Assets:A USD\n",
            "2020-01-01 * \"p\"\n  Assets:Cash 5 USD\n  Income:Salary -5 EUR\n", // occurrences
            "!!garbage Assets:InError 5 BAD!!\n2020-01-01 open Assets:Real USD\n", // error-node suppresses occ
            "* Org Section Heading\n** Sub\n2020-01-01 open A\n", // org-mode section markers
            "2020-01-01 open A\n2020-01-01 open B\n2020-01-01 open C\n", // many account occurrences
            // walk_top_level distinctive checks:
            "  2020-01-01 open Assets:A USD\n", // indented directive -> col-0 error
            "\t2020-01-01 close Assets:A\n",    // tab-indented directive
            "2020-01-01 custom \"budget\" USD\n", // bare currency in custom -> error
            "2020-01-01 custom \"b\" 10 USD \"ok\" NZD\n", // amount ok, trailing bare cur -> error
            "2020-01-01 custom \"b\" (1+2) USD 10/4 EUR\n", // expression amounts, no error (#2806)
            // #2806: an expression that does not evaluate is reported once, over
            // the expression and its currency, in custom and pushmeta values.
            "2020-01-01 custom \"b\" 10/0 USD \"ok\" 79228162514264337593543950335 * 10\n",
            "pushmeta kk: 1/0\n2020-01-01 open A\npopmeta kk:\n",
            "2020-01-01 custom \"b\" 10 + USD\n", // malformed: the header check reports it
            "2020-01-01 custom \"b\" (1+2 USD\n",
            "2020-01-01 custom \"b\" 10 *\n",
            "2020-01-01 custom \"b\" 10 + TRUE \"after\"\n", // the operand is rejected too
            "2020-01-01 custom \"b\" 10 + 2024-02-01 10 + Assets:A 10 + \"s\"\n",
            "pushmeta kk: 1 + TRUE\n2020-01-01 open A\npopmeta kk:\n",
            "2020-01-01 * \"p\"\n  unexpected junk here\n  A 1 USD\n  B\n", // txn body catch-all
            "2020-01-01 * \"p\" #tag1\n  #pretag ^prelink\n  A 1 USD\n  B\n", // body tags before the first posting are valid (no error)
            // #2575: a tag/link line after the first posting is an error and
            // its tags are dropped; at any indent, one error per line, and at
            // EOF with no trailing newline.
            "2020-01-01 * \"p\" #tag1\n  A 1 USD\n  #bodytag\n  B\n",
            "2020-01-01 * \"p\"\n  #pre\n  A 1 USD\n    #deep ^lnk\n    key: \"v\"\n  B\n  ^last #t2\n",
            "2020-01-01 * \"p\"\n  A 1 USD\n  B\n  #eof",
            "2020-01-01 * \"p\"\n  A 1 USD\n  #t junk\n  B\n", // junk on the line: unexpected input wins
            "@@@ totally invalid line @@@\n2020-01-01 open A\n", // error-node classified recovery error
            "* Section\n**  Indented Sub\n; c0 comment\n2020-01-01 open A\n", // section markers + comment
            // transaction-header check (#2008). Both walkers must agree on
            // the defect AND its span, so a multi-byte case is included: the
            // green walker sums green child lengths while the red walker
            // reads rowan text ranges, and a char-vs-byte slip would show up
            // here as a differing span (or a panic in the message slice).
            "2020-01-01 * #tag \"after tag\" ^lnk\n  A 1 USD\n  B\n", // string after tag
            "2020-01-01 * \"a\" \"b\" \"c\"\n  A 1 USD\n  B\n",       // too many strings
            "2020-01-01 * \"a\" \"b\" \"c\" \"d\"\n  A 1 USD\n  B\n", // four strings
            "2020-01-01 * \"Dinner\" A:*:B\n  A 1 USD\n  B\n",        // junk in header
            "2020-01-01 * \"é\" \"münts\" \"ü\"\n  A 1 EUR\n  B\n",   // multi-byte + too many
            "2020-01-01 * \"é payee\" X:*:Y\n  A 1 EUR\n  B\n",       // multi-byte + junk
            // Valid shapes that must stay clean on BOTH paths.
            "2012-12-17 P \"Payee\" \"Narration\"\n  A 1 USD\n  B\n", // 1-char CURRENCY flag
            // One-letter CURRENCY flags stay out of `currency_occurrences` on
            // both paths: header and posting flags, a flag after leading
            // trivia, `txn` / `*` before a later one-letter token, and a stray
            // one-letter currency after the narration (not a flag).
            "2024-01-01 commodity T\n2024-01-16 T \"x\"\n  P A 1 T\n  B\n",
            "2020-01-01 open A\n\n; c\n2020-01-02 T \"x\"\n  A 1 T\n  B\n",
            "2020-01-01 txn T \"x\"\n  A 1 USD\n  B\n",
            "2020-01-01 * \"x\" T\n  * A 1 USD\n  B\n",
            "2020-01-01 T\n  T A 1 T\n  B\n",
            "2020-01-01 * \"p\" \"n\" ; trailing comment\n  A 1 USD\n  B\n",
            // #2628: leading trivia (a blank line, a comment line) sits inside
            // the transaction node once a directive precedes it. The header
            // ends at the newline after its content, not at the first one.
            "2020-01-01 open A\n\n2020-01-02 * \"p\" \"n\" #t\n  A 1 USD\n  B\n",
            "2020-01-01 open A\n\n2020-01-02 * \"p\" ; header comment\n  A 1 USD\n  B\n",
            "2020-01-01 open A\n; lead\n2020-01-02 * \"p\" ; header comment\n  A 1 USD\n  B\n",
            "2020-01-01 open A\n\n2020-01-02 * \"p\" | \"n\"\n  A 1 USD\n  B\n",
            "2020-01-01 open A\n\n2020-01-02 * \"p\"\n  meta: \"x\"\n  A 1 USD\n  B\n",
            // #2672: `\b` / `\f` decode on both paths.
            "2020-01-01 * \"p\\bq\" \"x\\fy\"\n  A 1 USD\n  B\n",
            // #2774: stray `\r` before the line ending is trivia, on a header
            // (with its tags), a posting, metadata and at EOF.
            "2020-01-01 * \"p\" #t\r\r\n  m: \"x\"\r\r\n  A 1 USD \r\r\n  B\r\n2020-01-02 open A\r",
            // `green::convert_price`: the plain shape (green), at EOF, after
            // leading trivia, with CRLF, and every shape that bails to red.
            "2020-01-01 price CA 0.70 USD\n2020-01-02 price CB 1,000.5 USD",
            "2020-01-01 open A\n\n; c\n2020-01-02 price CA 0.70 USD\r\n",
            "\u{feff}2020-01-01 price HOOL 600 USD\n", // BOM shifts the span
            "2020-01-01 price CA -0.70 USD\n",         // sign: red evaluates
            "2020-01-01 price CA -0.00 USD\n",
            "2020-01-01 price CA +1 USD\n",
            "2020-01-01 price CA 1 + 2 USD\n", // arithmetic
            "2020-01-01 price CA (1 + 2) / 3 USD\n",
            "2020-01-01 price CA 1 2 USD\n",         // two numbers
            "2020-01-01 price HOOL 1,23,4.50 USD\n", // split number
            "2020-01-01 price CA 1 ~ 0.1 USD\n",     // no tolerance on a price
            "2020-01-01 price CA 1 USD #t ^l\n",     // tags and links
            "2020-01-01 price CA 1 USD ; comment\n",
            "2020-01-01 price CA 1 USD\n  source: \"x\"\n", // metadata
            "2020-01-01 price CA 1 USD EUR\n",              // extra currency
            "2020-01-01 price CA 1\n",                      // no quote currency
            "2020-01-01 price CA USD\n",                    // no number
            "2020-01-01 price CA\n",
            "2020-13-45 price CA 1 USD\n", // invalid date
            "2020-01-01 price CA 12345678901234567890123456789012345 USD\n", // beyond precision
            "2020-01-01 price CA 1 USD junk\n",
            // `green::convert_balance`: the plain shape and the bail shapes.
            "2020-01-01 balance Assets:A 1.00 USD\n2020-01-02 balance Assets:B 0 EUR",
            "2020-01-01 open A\n\n; c\n2020-01-02 balance Assets:A 1,000.5 USD\r\n",
            "\u{feff}2020-01-01 balance Assets:A 1 USD\n",
            "2020-01-01 balance Assets:A -1.00 USD\n",
            "2020-01-01 balance Assets:A -0.00 USD\n",
            "2020-01-01 balance Assets:A 0.25 + 0.75 USD\n",
            "2020-01-01 balance Assets:A 1.00 ~ 0.01 USD\n",
            "2020-01-01 balance Assets:A 1.00 USD ~ 0.01 USD\n",
            "2020-01-01 balance Assets:A 1.00 USD ~ 0.01 EUR\n",
            "2020-01-01 balance Assets:A 1 2 USD\n",
            "2020-01-01 balance Assets:A 1 USD #t ^l\n",
            "2020-01-01 balance Assets:A 1 USD ; c\n",
            "2020-01-01 balance Assets:A 1 USD\n  source: \"x\"\n",
            "2020-01-01 balance Assets:A 1\n",
            "2020-01-01 balance Assets:A USD\n",
            "2020-01-01 balance 1 USD\n",
            "2020-13-45 balance Assets:A 1 USD\n",
            "2020-01-01 balance Assets:A 12345678901234567890123456789012345 USD\n",
        ];
        for src in corpus {
            let g = crate::parse(src);
            let r = crate::cst::parse_red_only(src);
            let dbg = |p: &crate::ParseResult| {
                (
                    format!("{:?}", p.directives),
                    format!("{:?}", p.errors),
                    format!("{:?}", p.comments),
                    format!("{:?}", p.options),
                    // The green walk_descendants produces these too.
                    format!("{:?}", p.account_occurrences),
                    format!("{:?}", p.currency_occurrences),
                    // Remaining observables: the green conversion doesn't
                    // produce these today (shared top-level walk), so they
                    // hold trivially — pinned so a future green expansion
                    // that touches them can't diverge unnoticed. Mirrors
                    // the fuzz_green_eq_red target's field list.
                    p.includes.clone(),
                    p.plugins.clone(),
                    format!("{:?}", p.warnings),
                    p.has_leading_bom,
                    p.alignment(),
                )
            };
            assert_eq!(
                dbg(&g),
                dbg(&r),
                "green-wired parse diverged from red for: {src:?}"
            );
        }
    }
}

#[cfg(test)]
mod negative_zero_tests {
    use crate::parse;
    use rustledger_core::Directive;

    /// A literal `-0.00` must load as an UNSIGNED zero, as beancount parses it.
    ///
    /// beancount gives `Decimal('0.00')` (checked against 3.2.3 via
    /// `load_string`) and bean-query prints `0.00`. The green path applied the
    /// sign with a bare `-n`, which flips `rust_decimal`'s sign bit even on
    /// zero, so the posting archived a signed zero and rendered `-0.00`
    /// everywhere downstream — including `SUM`, where it turned an exactly
    /// balanced CNY column into `-0.00`.
    ///
    /// This is the GREEN path specifically. The red path's equivalent
    /// (`convert_amount_to_incomplete`) was fixed in the same change, but
    /// postings take this one, and fixing only the red one left the output
    /// unchanged — which is how the dual-path rule earns its keep.
    ///
    /// Asserts on `to_string()`: `==` cannot see a sign on zero, so
    /// `assert_eq!(number, dec!(0.00))` would pass against the bug.
    #[test]
    fn a_literal_negative_zero_loads_unsigned() {
        let parsed = parse(
            "2024-01-01 open Assets:A\n\
             2024-01-01 open Expenses:T\n\
             2024-01-02 * \"t\"\n\
             \x20 Assets:A    0.00 CNY\n\
             \x20 Expenses:T -0.00 CNY\n",
        );

        let mut rendered = Vec::new();
        for spanned in &parsed.directives {
            if let Directive::Transaction(txn) = &spanned.value {
                for posting in &txn.postings {
                    if let Some(amount) = posting.amount() {
                        rendered.push(amount.number.to_string());
                    }
                }
            }
        }

        assert_eq!(
            rendered,
            vec!["0.00".to_string(), "0.00".to_string()],
            "a `-0.00` literal must not archive a signed zero",
        );
    }

    /// The sign is still applied to non-zero amounts — the guard above must
    /// not have turned negation off.
    #[test]
    fn a_literal_negative_amount_keeps_its_sign() {
        let parsed = parse(
            "2024-01-01 open Assets:A\n\
             2024-01-02 * \"t\"\n\
             \x20 Assets:A -12.34 CNY\n",
        );

        let number = parsed
            .directives
            .iter()
            .find_map(|s| match &s.value {
                Directive::Transaction(t) => t.postings.first()?.amount().map(|a| a.number),
                _ => None,
            })
            .expect("one posting");
        assert_eq!(number.to_string(), "-12.34");
    }
}

#[cfg(test)]
mod child_tokens_offsets {
    use super::DescendantsWalker;
    use crate::SyntaxKind as K;
    use rowan::{GreenNodeBuilder, Language as _};

    /// `child_tokens` must advance its running offset over child NODES, not
    /// just child tokens.
    ///
    /// Pinned on a hand-built green node because the real grammar cannot
    /// currently produce one: `COST_SPEC`, `META_ENTRY`, `CUSTOM_DIRECTIVE`
    /// and `PUSHMETA_DIRECTIVE` all have token-only children today — even a
    /// parenthesized arithmetic cost component stays flat. So no source
    /// fixture can reach this, and dropping the `n.text_len()` accumulation
    /// passes the entire suite while silently shifting every span after the
    /// first nested node. A grammar change that starts nesting here would
    /// otherwise land the corruption with no test to catch it.
    #[test]
    fn a_child_node_advances_the_offset_for_later_tokens() {
        let mut b = GreenNodeBuilder::new();
        b.start_node(crate::BeancountLanguage::kind_to_raw(K::COST_SPEC));
        b.token(crate::BeancountLanguage::kind_to_raw(K::L_BRACE), "{");
        // A nested node holding 7 bytes — the case the real grammar doesn't
        // build today.
        b.start_node(crate::BeancountLanguage::kind_to_raw(K::AMOUNT));
        b.token(crate::BeancountLanguage::kind_to_raw(K::NUMBER), "100");
        b.token(crate::BeancountLanguage::kind_to_raw(K::WHITESPACE), " ");
        b.token(crate::BeancountLanguage::kind_to_raw(K::CURRENCY), "USD");
        b.finish_node();
        b.token(crate::BeancountLanguage::kind_to_raw(K::R_BRACE), "}");
        b.finish_node();
        let node = b.finish();

        let got: Vec<_> = DescendantsWalker::child_tokens(&node, 0)
            .map(|(kind, text, start, end)| (kind, text.to_string(), start, end))
            .collect();

        assert_eq!(
            got,
            vec![
                (K::L_BRACE, "{".to_string(), 0, 1),
                // 1 + 7 nested bytes = 8, NOT 1.
                (K::R_BRACE, "}".to_string(), 8, 9),
            ],
            "the child AMOUNT node's 7 bytes must be counted",
        );
    }
}

#[cfg(test)]
mod meta_keys_tests {
    use super::MetaKeys;

    /// An equal key is the same allocation; a different key of the same
    /// shape (length, first and last byte) is its own text, and takes the
    /// slot over without disturbing a key of another shape.
    #[test]
    fn test_meta_keys_shares_equal_keys_only() {
        let mut keys = MetaKeys::new();
        let id = keys.key("id");
        let source = keys.key("source");
        assert!(keys.key("id").ptr_eq(&id));
        // Same shape as `source`: six bytes, `s` ... `e`.
        let sxxxxe = keys.key("sxxxxe");
        assert_eq!(sxxxxe.as_str(), "sxxxxe");
        assert_eq!(keys.key("source").as_str(), "source");
        assert!(!keys.key("source").ptr_eq(&sxxxxe));
        assert!(keys.key("id").ptr_eq(&id));
        assert_eq!(source.as_str(), "source");
        assert_eq!(keys.key("").as_str(), "");
    }

    /// The parse hands every transaction and posting the same `Arc` for one
    /// key, and the values stay their own.
    #[test]
    fn test_parse_shares_metadata_keys_across_entries() {
        let src = "2020-01-01 * \"a\"\n  id: \"1\"\n  A:B  1 USD\n    id: \"p1\"\n  A:C\n\
                   2020-01-02 * \"b\"\n  id: \"2\"\n  A:B  1 USD\n  A:C\n";
        let result = crate::parse(src);
        let keys: Vec<_> = result
            .directives
            .iter()
            .flat_map(|d| match &d.value {
                rustledger_core::Directive::Transaction(t) => t
                    .meta
                    .iter()
                    .chain(t.postings.iter().flat_map(|p| p.value.meta.iter()))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .collect();
        assert_eq!(keys.len(), 3);
        assert!(
            keys.iter()
                .all(|(k, _)| k.ptr_eq(&keys[0].0) && k.as_str() == "id")
        );
        let values: Vec<String> = keys.iter().map(|(_, v)| format!("{v:?}")).collect();
        assert_eq!(values.len(), 3);
        assert!(
            values[0].contains("\"1\"")
                && values[1].contains("\"p1\"")
                && values[2].contains("\"2\""),
            "{values:?}"
        );
    }
}

#[cfg(test)]
mod parse_strings_tests {
    use rustledger_core::{Directive, IncompleteAmount};

    /// The address of a name's allocation.
    fn address(s: &str) -> *const u8 {
        s.as_ptr()
    }

    /// Within one parse, every mention of an account in a posting and of a
    /// currency in units, cost and price is the same allocation, and a
    /// different name is its own text.
    #[test]
    fn test_parse_shares_accounts_and_currencies_within_a_parse() {
        let src = "2020-01-01 * \"a\"\n  Assets:A  1 STOCK {2 USD} @ 3 USD\n  Assets:B  -6 USD\n\
                   2020-01-02 * \"b\"\n  Assets:A  -1 STOCK {2 USD} @@ 3 USD\n  Assets:B  1 USD\n";
        let result = crate::parse(src);
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let mut accounts: Vec<(String, *const u8)> = Vec::new();
        let mut currencies: Vec<(String, *const u8)> = Vec::new();
        for d in &result.directives {
            let Directive::Transaction(t) = &d.value else {
                panic!("only transactions here");
            };
            for p in &t.postings {
                accounts.push((p.account.to_string(), address(p.account.as_str())));
                if let Some(IncompleteAmount::Complete(a)) = &p.units {
                    currencies.push((a.currency.to_string(), address(a.currency.as_str())));
                }
                if let Some(c) = p.cost.as_ref().and_then(|c| c.currency.as_ref()) {
                    currencies.push((c.to_string(), address(c.as_str())));
                }
                if let Some(IncompleteAmount::Complete(a)) =
                    p.price.as_ref().and_then(|p| p.amount.as_ref())
                {
                    currencies.push((a.currency.to_string(), address(a.currency.as_str())));
                }
            }
        }
        assert_eq!(accounts.len(), 4);
        assert_eq!(currencies.len(), 8);
        for names in [&accounts, &currencies] {
            for (text, ptr) in names {
                let first = names.iter().find(|(t, _)| t == text).map(|(_, p)| *p);
                assert_eq!(
                    first,
                    Some(*ptr),
                    "{text} shares the first one's allocation"
                );
            }
        }
        assert_ne!(accounts[0].1, accounts[1].1);
        assert_ne!(currencies[0].1, currencies[1].1);
    }

    /// The table is one parse's: a second parse of the same text hands out
    /// allocations of its own, so the parser keeps no state between calls.
    #[test]
    fn test_parse_strings_are_not_shared_across_parses() {
        let src = "2020-01-01 * \"a\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
        let account = |r: &crate::ParseResult| match &r.directives[0].value {
            Directive::Transaction(t) => t.postings[0].account.clone(),
            _ => panic!("a transaction"),
        };
        let (a, b) = (crate::parse(src), crate::parse(src));
        assert_eq!(account(&a), account(&b));
        assert_ne!(address(account(&a).as_str()), address(account(&b).as_str()));
    }
}
