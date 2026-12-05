//! Cross-file `InternedStr` deduplication.
//!
//! Each parsed file has its own per-file [`StringInterner`], so the
//! same string (account name, currency code, tag, link, payee,
//! narration) appearing in two included files lands in two different
//! `Arc<str>` allocations. The [`InternedStr`] `PartialEq` fast path
//! (`Arc::ptr_eq`) then fails on cross-file equality and falls back
//! to byte comparison.
//!
//! This module provides the merge step: walk a slice of directives
//! through a single shared [`StringInterner`] so identical strings
//! share one `Arc`. After this pass, equality checks across the entire
//! directive list hit the pointer-equality fast path.
//!
//! Coverage: every `InternedStr` and `Vec<InternedStr>` field reachable
//! from a `Directive` is re-interned — including `Transaction.payee`,
//! `Transaction.tags`, `Transaction.links`, and `Document.tags` /
//! `Document.links`. (Earlier versions of this pass only covered
//! posting-level `account` / `currency` fields; Copilot review on PR #1081
//! expanded the walk.)
//!
//! `Transaction.narration` is the one exception, shared through a bounded
//! cache (`NarrationMemo`) rather than the interner: an equal narration
//! met again soon (a recurring "Groceries") shares one allocation, but two
//! far apart may keep two. Narrations are mostly distinct, so interning them
//! all filled the interner with strings met once (on a 1M-transaction
//! journal, three quarters of this walk's time); the cost of the exception is
//! memory only, never a value: `InternedStr` equality falls back to comparing
//! text when the pointers differ.
//!
//! The dedup walk is feature-independent (no `cache` / `rkyv`
//! dependency) so it can run on every load path, not just cache hits.
//! [`Loader::load`](crate::Loader::load) invokes it automatically (for a
//! ledger of one file, without the account and currency names its parse
//! already shares: `reintern_directives_of_one_parse`); the
//! cache-hit path in `rustledger`'s `check` command and the WASM
//! parsed-ledger constructor call it explicitly.

use rustledger_core::intern::{InternedStr, StringInterner};
use rustledger_core::{Directive, IncompleteAmount, MetaMap, MetaValue};
use rustledger_parser::Spanned;

/// Re-intern all strings in directives to deduplicate memory.
///
/// Walks through all directives and re-interns account names and
/// currencies using a shared [`StringInterner`], so identical strings
/// share a single `Arc<str>` allocation. Returns the number of strings
/// that were deduplicated (i.e., strings that were found to already
/// exist in the interner).
///
/// Narrations are the exception (module docs): they share an allocation, and
/// count as deduplicated, when an equal one was met recently enough to be in
/// `NarrationMemo`.
pub fn reintern_directives(directives: &mut [Spanned<Directive>]) -> usize {
    reintern_spanned(directives, Names::Intern)
}

/// [`reintern_directives`] for directives that all came out of ONE parse (a
/// load of a single file), which already hands out one allocation per
/// distinct account and currency name (`ParseStrings` in
/// `rustledger-parser`; across the regions of a parallel parse through
/// `SharedNames`). Those names are left as they are, the walk's no-op on
/// them (`Names::TrustParse`); every other string is walked as usual.
///
/// Values are the same either way: interning only chooses which of equal
/// allocations a string points at. `parse_shares_names_drift_guard` pins the
/// parser property this relies on, in every parse mode the loader uses.
pub fn reintern_directives_of_one_parse(directives: &mut [Spanned<Directive>]) {
    reintern_spanned(directives, Names::TrustParse);
}

/// The walk of [`reintern_directives`], with `names` saying what it does with
/// account and currency names.
fn reintern_spanned(directives: &mut [Spanned<Directive>], names: Names) -> usize {
    let mut interner = StringInterner::with_capacity(1024);
    let mut memos = Memos::default();
    memos.names.mode = names;
    let mut dedup_count = 0;
    for spanned in directives.iter_mut() {
        dedup_count += reintern_directive(&mut spanned.value, &mut interner, &mut memos);
    }
    dedup_count
}

/// What the walk does with the account and currency names it reaches through
/// [`NameMemo`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Names {
    /// Share them through the interner: names from several parses.
    #[default]
    Intern,
    /// Leave them: they came out of one parse, which shares them already
    /// ([`reintern_directives_of_one_parse`]).
    TrustParse,
    /// Leave them, recording each name met on an allocation other than the
    /// first one met with its text (`NameMemo::unshared`): the drift guard's
    /// check that [`Self::TrustParse`] leaves nothing to share.
    #[cfg(test)]
    Check,
}

/// Re-intern strings in a slice of plain directives (without `Spanned` wrapper).
///
/// Used by WASM caching where `Spanned<Directive>` is not present.
pub fn reintern_plain_directives(directives: &mut [Directive]) -> usize {
    let mut interner = StringInterner::with_capacity(1024);
    let mut memos = Memos::default();
    let mut dedup_count = 0;
    for directive in directives.iter_mut() {
        dedup_count += reintern_directive(directive, &mut interner, &mut memos);
    }
    dedup_count
}

/// Helper used by [`reintern_directive`]. Returns `true` when the
/// string was already present (i.e., this call contributed a dedup
/// hit).
///
/// [`StringInterner::intern_in_place`], so a string seen for the first
/// time is interned as the allocation it already has, rather than copied
/// into a new one while the original is freed.
fn do_intern(s: &mut InternedStr, interner: &mut StringInterner) -> bool {
    !interner.intern_in_place(s)
}

/// Re-intern every entry of a slice of domain-typed identifiers
/// (e.g., [`rustledger_core::Currency`], [`rustledger_core::Account`],
/// [`rustledger_core::Tag`], [`rustledger_core::Link`]), tallying the
/// dedup hits into `dedup_count`. Calls `get_inner` to reach the
/// underlying `InternedStr`. Hoisted to module scope rather than
/// nested inside [`reintern_directive`] so clippy's
/// `items_after_statements` lint stays happy.
fn intern_typed_vec<T>(
    v: &mut [T],
    interner: &mut StringInterner,
    dedup_count: &mut usize,
    get_inner: fn(&mut T) -> &mut InternedStr,
) {
    for s in v.iter_mut() {
        if do_intern(get_inner(s), interner) {
            *dedup_count += 1;
        }
    }
}

/// [`intern_typed_vec`] for a tag or link set. Goes through
/// [`rustledger_core::SortedSet::for_each_mut`], the set's only mutable
/// access, which keeps it sorted (re-pointing an `Arc` at an equal string
/// cannot reorder it anyway).
fn intern_typed_set<T: Ord>(
    set: &mut rustledger_core::SortedSet<T>,
    interner: &mut StringInterner,
    dedup_count: &mut usize,
    get_inner: fn(&mut T) -> &mut InternedStr,
) {
    set.for_each_mut(|s| {
        if do_intern(get_inner(s), interner) {
            *dedup_count += 1;
        }
    });
}

/// Re-intern the keys and the typed identifier payloads in a [`MetaMap`]. Visits only
/// an attached map, so an empty one stays unallocated.
///
/// `MetaValue::{Account, Currency, Tag, Link}` payloads went unwalked
/// before this pass — meaning cross-file (and especially plugin-emitted)
/// metadata values held distinct `Arc<str>` allocations even when they
/// referenced identical strings. The Amount variant's currency field is
/// also walked. Other variants (`String`, `Number`, `Date`, `Bool`,
/// `None`) carry no interned data.
fn intern_meta(
    meta: &mut MetaMap,
    interner: &mut StringInterner,
    memo: &mut KeyMemo,
    dedup_count: &mut usize,
) {
    let Some(meta) = meta.as_map_mut() else {
        return;
    };
    // Keys repeat on every directive (`uuid`, `source`, ...); after this
    // walk equal keys share one `Arc` (#2835).
    let mut position = 0;
    meta.for_each_key_mut(|key| {
        if memo.intern(position, key, interner) {
            *dedup_count += 1;
        }
        position += 1;
    });
    for value in meta.values_mut() {
        match value {
            MetaValue::Account(a) => {
                if do_intern(a.as_interned_mut(), interner) {
                    *dedup_count += 1;
                }
            }
            MetaValue::Currency(c) => {
                if do_intern(c.as_interned_mut(), interner) {
                    *dedup_count += 1;
                }
            }
            MetaValue::Tag(t) => {
                if do_intern(t.as_interned_mut(), interner) {
                    *dedup_count += 1;
                }
            }
            MetaValue::Link(l) => {
                if do_intern(l.as_interned_mut(), interner) {
                    *dedup_count += 1;
                }
            }
            MetaValue::Amount(a) => {
                if do_intern(a.currency.as_interned_mut(), interner) {
                    *dedup_count += 1;
                }
            }
            MetaValue::String(_)
            | MetaValue::Number(_)
            | MetaValue::Int(_)
            | MetaValue::Date(_)
            | MetaValue::Bool(_)
            | MetaValue::None => {}
        }
    }
}

/// The canonical key last interned at each position of a metadata map, so the
/// next map's key there is first compared with it, ahead of the interner.
///
/// An importer writes the same keys in the same order on every entry (`id`,
/// `source`, `imported`, ...), so the key at a position is nearly always the
/// one the previous map had there. Comparing with that key is one length check
/// and a short `memcmp` (one pointer compare when the parse already shares the
/// key), where the interner hashes the key and probes its table: that probe
/// was most of the walk's cost on a metadata-heavy ledger.
///
/// Only a front for [`StringInterner`]: every key held here came out of it,
/// so a key equal to one is already interned, and re-pointing it here is what
/// [`StringInterner::intern_in_place`] would do. A miss, or a position past
/// [`KEY_MEMO_POSITIONS`], goes to the interner as before.
#[derive(Default)]
struct KeyMemo {
    by_position: Vec<InternedStr>,
}

/// Positions [`KeyMemo`] remembers. An entry with more keys interns the rest
/// directly.
const KEY_MEMO_POSITIONS: usize = 16;

impl KeyMemo {
    /// Intern `key`, the map's `position`th, returning whether its string was
    /// already interned (a dedup hit), as [`do_intern`] does.
    fn intern(
        &mut self,
        position: usize,
        key: &mut InternedStr,
        interner: &mut StringInterner,
    ) -> bool {
        if let Some(known) = self.by_position.get(position) {
            if known.ptr_eq(key) {
                return true;
            }
            if known.as_str() == key.as_str() {
                *key = known.clone();
                return true;
            }
        }
        let hit = do_intern(key, interner);
        if position < self.by_position.len() {
            self.by_position[position] = key.clone();
        } else if position == self.by_position.len() && position < KEY_MEMO_POSITIONS {
            self.by_position.push(key.clone());
        }
        hit
    }
}

/// One [`KeyMemo`] for a directive's own metadata and one for its postings',
/// which carry different keys and would otherwise displace each other, the
/// `NameMemo` for account and currency names, and the `NarrationMemo`.
#[derive(Default)]
struct Memos {
    entry: KeyMemo,
    posting: KeyMemo,
    names: NameMemo,
    narrations: NarrationMemo,
}

/// The narrations last met, one per slot of a fixed table by hash of their
/// text, so an equal narration met again shares the allocation of the first.
///
/// Instead of the interner, which keeps every distinct string: narrations are
/// nearly all distinct ("transaction 99999"), so interning them grew a table
/// of a million strings met once, and probing and growing it cost 230 ms of
/// the walk's 300 ms on a 1M-transaction journal, to save nothing. This table
/// stays at 4,096 entries ([`Self::SLOT_BITS`]): a narration that recurs (a
/// payee's usual "Groceries") stays in its slot and is shared, and a
/// distinct one only takes a slot over. Two equal narrations with a
/// colliding one met between them keep two allocations, which costs memory,
/// not a value (`InternedStr` equality compares text when the pointers
/// differ).
#[derive(Default)]
struct NarrationMemo {
    /// Empty until the first narration.
    slots: Box<[Option<InternedStr>]>,
}

impl NarrationMemo {
    /// `log2` of the number of slots.
    const SLOT_BITS: u32 = 12;

    /// Share `narration` with the equal one in its slot, returning whether
    /// there was one (a dedup hit); otherwise it takes the slot.
    fn intern(&mut self, narration: &mut InternedStr) -> bool {
        use std::hash::BuildHasher;
        if self.slots.is_empty() {
            self.slots = vec![None; 1 << Self::SLOT_BITS].into_boxed_slice();
        }
        let hash = rustc_hash::FxBuildHasher.hash_one(narration.as_str());
        // The top bits, which FxHash mixes best.
        let at = (hash >> (64 - Self::SLOT_BITS)) as usize;
        let Some(slot) = self.slots.get_mut(at) else {
            return false;
        };
        match slot {
            Some(known) if known.as_str() == narration.as_str() => {
                if !known.ptr_eq(narration) {
                    *narration = known.clone();
                }
                true
            }
            _ => {
                *slot = Some(narration.clone());
                false
            }
        }
    }
}

/// The account and currency names this walk has already met, by the address
/// of the allocation they came in, each with its interned copy, so a name the
/// parse already shares is recognized by its pointer instead of by hashing its
/// text into the interner.
///
/// The parser hands out one allocation per distinct name within a file
/// (`ParseStrings` in `rustledger-parser`), so after the first mention of an
/// account every later one is the same `Arc`. Hashing that `Arc`'s address is
/// one multiply; hashing its text and comparing it with the interner's copy
/// was most of this walk's cost on a ledger of short entries. The incoming
/// allocation is not always the interned one: an `open`'s account, converted
/// apart from the transactions, or another file's copy, may have been
/// interned first. So each address maps to the interned copy, and a name met
/// again is re-pointed at it as [`do_intern`] would.
///
/// Only a front for [`StringInterner`], as [`KeyMemo`] is: every copy held
/// here came out of it, so a name at a known address is already interned
/// (a dedup hit), and leaving it on that copy is what [`do_intern`] does. The
/// incoming allocation is held too, so its address cannot be freed and reused
/// for another string while the walk runs.
#[derive(Default)]
struct NameMemo {
    /// Incoming address -> (the incoming name, kept alive; its interned copy).
    seen: rustc_hash::FxHashMap<usize, (InternedStr, InternedStr)>,
    /// The last entry of [`Self::seen`] met at each slot of an address
    /// ([`NameMemo::slot`]), as (address, interned copy), checked before the
    /// map: an address compare instead of a hash probe for the names met
    /// over and over. Empty until the first name. Filled from the map only,
    /// so its addresses are ones the map keeps alive.
    recent: Box<[Option<(usize, InternedStr)>]>,
    /// What [`Self::intern`] does with a name.
    mode: Names,
    /// [`Names::Check`]: the address of the first name met with each text.
    #[cfg(test)]
    first: rustc_hash::FxHashMap<String, usize>,
    /// [`Names::Check`]: each name met on an allocation other than
    /// [`Self::first`]'s, which the walk would have re-pointed.
    #[cfg(test)]
    unshared: Vec<String>,
}

impl NameMemo {
    /// `log2` of the number of [`Self::recent`] slots.
    const RECENT_BITS: u32 = 12;

    /// Intern `name`, returning whether its string was already interned (a
    /// dedup hit), as [`do_intern`] does. Under [`Names::TrustParse`] the name
    /// is left as it is and counts as no hit. Inline, so that mode costs the
    /// walk a test rather than a call per name.
    #[inline]
    fn intern(&mut self, name: &mut InternedStr, interner: &mut StringInterner) -> bool {
        match self.mode {
            Names::Intern => self.intern_shared(name, interner),
            Names::TrustParse => false,
            #[cfg(test)]
            Names::Check => {
                let first = *self
                    .first
                    .entry(name.as_str().to_owned())
                    .or_insert_with(|| address(name));
                if first != address(name) {
                    self.unshared.push(name.as_str().to_owned());
                }
                false
            }
        }
    }

    /// [`Self::intern`] under [`Names::Intern`].
    fn intern_shared(&mut self, name: &mut InternedStr, interner: &mut StringInterner) -> bool {
        if self.recent.is_empty() {
            self.recent = vec![None; 1 << Self::RECENT_BITS].into_boxed_slice();
        }
        let at = address(name);
        let slot = Self::slot(at);
        if let Some(Some((known, interned))) = self.recent.get(slot)
            && *known == at
        {
            if !interned.ptr_eq(name) {
                *name = interned.clone();
            }
            return true;
        }
        let hit = if let Some((_, interned)) = self.seen.get(&at) {
            if !interned.ptr_eq(name) {
                *name = interned.clone();
            }
            true
        } else {
            let incoming = name.clone();
            let hit = do_intern(name, interner);
            self.seen.insert(at, (incoming, name.clone()));
            hit
        };
        if let Some(entry) = self.recent.get_mut(slot) {
            *entry = Some((at, name.clone()));
        }
        hit
    }

    /// A slot of [`Self::recent`] for an address.
    const fn slot(address: usize) -> usize {
        // Fibonacci hashing: the top bits of the product mix every input bit,
        // the low ones of an address being alignment.
        ((address as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - Self::RECENT_BITS)) as usize
    }
}

/// The address of `s`'s allocation, which identifies it among the strings a
/// [`StringInterner`] holds.
fn address(s: &InternedStr) -> usize {
    s.as_str().as_ptr() as usize
}

/// Re-intern all `InternedStr` fields in a single directive,
/// deduplicating identical strings to share a single `Arc<str>`
/// allocation. Returns the count of strings that were already present
/// in the interner (i.e., this directive's contribution to the
/// dedup-hit total).
fn reintern_directive(
    directive: &mut Directive,
    interner: &mut StringInterner,
    memos: &mut Memos,
) -> usize {
    let mut dedup_count = 0;

    match directive {
        Directive::Transaction(txn) => {
            // Transaction-level InternedStr fields. The pre-Copilot
            // version of this walk skipped these — cross-file payees /
            // narrations / tags / links never hit `Arc::ptr_eq`.
            if let Some(ref mut payee) = txn.payee
                && do_intern(payee, interner)
            {
                dedup_count += 1;
            }
            if memos.narrations.intern(&mut txn.narration) {
                dedup_count += 1;
            }
            // Guarded: `tags_mut` / `links_mut` allocate the transaction's
            // extras box, which most transactions do without.
            if !txn.tags().is_empty() {
                intern_typed_set(
                    txn.tags_mut(),
                    interner,
                    &mut dedup_count,
                    rustledger_core::Tag::as_interned_mut,
                );
            }
            if !txn.links().is_empty() {
                intern_typed_set(
                    txn.links_mut(),
                    interner,
                    &mut dedup_count,
                    rustledger_core::Link::as_interned_mut,
                );
            }
            intern_meta(&mut txn.meta, interner, &mut memos.entry, &mut dedup_count);

            for posting in &mut txn.postings {
                if memos
                    .names
                    .intern(posting.account.as_interned_mut(), interner)
                {
                    dedup_count += 1;
                }
                intern_meta(
                    &mut posting.meta,
                    interner,
                    &mut memos.posting,
                    &mut dedup_count,
                );
                // Units
                if let Some(ref mut units) = posting.units {
                    match units {
                        IncompleteAmount::Complete(amt) => {
                            if memos.names.intern(amt.currency.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        IncompleteAmount::CurrencyOnly(cur) => {
                            if memos.names.intern(cur.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        IncompleteAmount::NumberOnly(_) => {}
                    }
                }
                // Cost spec
                if let Some(ref mut cost) = posting.cost
                    && let Some(ref mut cur) = cost.currency
                    && memos.names.intern(cur.as_interned_mut(), interner)
                {
                    dedup_count += 1;
                }
                // Price annotation: walk whichever amount shape it
                // carries; `kind` (Unit vs Total) doesn't carry an
                // interned string.
                if let Some(price) = &mut posting.price {
                    match &mut price.amount {
                        Some(IncompleteAmount::Complete(amt)) => {
                            if memos.names.intern(amt.currency.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        Some(IncompleteAmount::CurrencyOnly(cur)) => {
                            if memos.names.intern(cur.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        Some(IncompleteAmount::NumberOnly(_)) | None => {}
                    }
                }
            }
        }
        Directive::Balance(bal) => {
            if memos.names.intern(bal.account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            if memos
                .names
                .intern(bal.amount.currency.as_interned_mut(), interner)
            {
                dedup_count += 1;
            }
            intern_meta(&mut bal.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Open(open) => {
            if memos.names.intern(open.account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            intern_typed_vec(
                &mut open.currencies,
                interner,
                &mut dedup_count,
                rustledger_core::Currency::as_interned_mut,
            );
            intern_meta(&mut open.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Close(close) => {
            if memos
                .names
                .intern(close.account.as_interned_mut(), interner)
            {
                dedup_count += 1;
            }
            intern_meta(
                &mut close.meta,
                interner,
                &mut memos.entry,
                &mut dedup_count,
            );
        }
        Directive::Commodity(comm) => {
            if memos
                .names
                .intern(comm.currency.as_interned_mut(), interner)
            {
                dedup_count += 1;
            }
            intern_meta(&mut comm.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Pad(pad) => {
            if memos.names.intern(pad.account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            if memos
                .names
                .intern(pad.source_account.as_interned_mut(), interner)
            {
                dedup_count += 1;
            }
            intern_meta(&mut pad.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Note(note) => {
            if memos.names.intern(note.account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            intern_typed_set(
                &mut note.tags,
                interner,
                &mut dedup_count,
                rustledger_core::Tag::as_interned_mut,
            );
            intern_typed_set(
                &mut note.links,
                interner,
                &mut dedup_count,
                rustledger_core::Link::as_interned_mut,
            );
            intern_meta(&mut note.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Document(doc) => {
            if memos.names.intern(doc.account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            // Pre-Copilot this skipped tags/links. They're now covered.
            intern_typed_set(
                &mut doc.tags,
                interner,
                &mut dedup_count,
                rustledger_core::Tag::as_interned_mut,
            );
            intern_typed_set(
                &mut doc.links,
                interner,
                &mut dedup_count,
                rustledger_core::Link::as_interned_mut,
            );
            intern_meta(&mut doc.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Price(price) => {
            if memos
                .names
                .intern(price.currency.as_interned_mut(), interner)
            {
                dedup_count += 1;
            }
            if memos
                .names
                .intern(price.amount.currency.as_interned_mut(), interner)
            {
                dedup_count += 1;
            }
            intern_meta(
                &mut price.meta,
                interner,
                &mut memos.entry,
                &mut dedup_count,
            );
        }
        Directive::Event(e) => {
            intern_meta(&mut e.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Query(q) => {
            intern_meta(&mut q.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Custom(c) => {
            intern_meta(&mut c.meta, interner, &mut memos.entry, &mut dedup_count);
        }
    }

    dedup_count
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `KeyMemo::intern` answers as the interner alone does, key for key:
    /// the same dedup flags, the same contents, and every equal key on one
    /// allocation, whether the key at a position repeats, changes, or comes
    /// past the remembered positions.
    #[test]
    fn test_key_memo_intern_matches_the_interner() {
        let maps: &[&[&str]] = &[
            &["id", "source", "imported"],
            &["id", "source", "imported"],
            &["source", "id"],
            &["id", "batch", "imported", "x"],
            &["id", "source", "imported", "x"],
        ];
        let long: Vec<String> = (0..KEY_MEMO_POSITIONS + 3)
            .map(|i| format!("k{i}"))
            .collect();
        let long: Vec<&str> = long.iter().map(String::as_str).collect();

        let mut memo = KeyMemo::default();
        let mut with_memo = StringInterner::new();
        let mut plain = StringInterner::new();
        let mut seen: Vec<InternedStr> = Vec::new();
        let all = maps
            .iter()
            .copied()
            .chain([long.as_slice(), long.as_slice()]);
        for map in all {
            for (position, text) in map.iter().enumerate() {
                // A fresh allocation per key, as a parse makes.
                let mut key = InternedStr::new(*text);
                let mut reference = InternedStr::new(*text);
                assert_eq!(
                    memo.intern(position, &mut key, &mut with_memo),
                    do_intern(&mut reference, &mut plain),
                    "dedup flag of {text:?} at {position}",
                );
                assert_eq!(key.as_str(), *text);
                if let Some(first) = seen.iter().find(|s| s.as_str() == *text) {
                    assert!(
                        key.ptr_eq(first),
                        "{text:?} shares the first one's allocation"
                    );
                } else {
                    seen.push(key);
                }
            }
        }
        assert_eq!(with_memo.len(), plain.len());
    }

    /// `NameMemo::intern` answers as the interner alone does, name for name:
    /// the same dedup flags and contents, and every equal name on one
    /// allocation, whether a name comes in as the parse's shared copy, as a
    /// fresh copy (another file's), or as both in turn.
    #[test]
    fn test_name_memo_intern_matches_the_interner() {
        let shared: Vec<InternedStr> = ["Assets:A", "USD", "Assets:B", "EUR"]
            .into_iter()
            .map(InternedStr::new)
            .collect();
        let mut memo = NameMemo::default();
        let mut with_memo = StringInterner::new();
        let mut plain = StringInterner::new();
        let mut seen: Vec<InternedStr> = Vec::new();
        for round in 0..3 {
            for (i, name) in shared.iter().enumerate() {
                // A fresh copy of every name first (an `open`'s, interned
                // before the parse's shared copy is met), then the parse's
                // shared copy on even names and a fresh one on odd names.
                let mut input = if i % 2 == 0 && round > 0 {
                    name.clone()
                } else {
                    InternedStr::new(name.as_str())
                };
                let mut reference = InternedStr::new(name.as_str());
                assert_eq!(
                    memo.intern(&mut input, &mut with_memo),
                    do_intern(&mut reference, &mut plain),
                    "dedup flag of {name} in round {round}",
                );
                assert_eq!(input.as_str(), name.as_str());
                if let Some(first) = seen.iter().find(|s| s.as_str() == name.as_str()) {
                    assert!(
                        input.ptr_eq(first),
                        "{name} shares the first one's allocation"
                    );
                } else {
                    seen.push(input);
                }
            }
        }
        assert_eq!(with_memo.len(), plain.len());
        // The shared copies were met twice: the second time by address, and
        // re-pointed at the copy interned first.
        for name in shared.iter().step_by(2) {
            let (_, interned) = &memo.seen[&address(name)];
            assert!(!interned.ptr_eq(name));
            assert!(seen.iter().any(|s| s.ptr_eq(interned)));
        }
    }

    /// Two files' copies of a name, each shared within its own parse, end on
    /// one allocation, and the count is that of the walk without the memo:
    /// every mention after the first is a hit.
    #[test]
    fn test_reintern_directives_shares_names_across_parses() {
        let src = "2020-01-01 * \"a\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
        let mut directives = rustledger_parser::parse(src).directives;
        directives.extend(rustledger_parser::parse(src).directives);
        // Narrations: 1 hit; accounts: 2; currencies: 3.
        assert_eq!(reintern_directives(&mut directives), 6);
        let names: Vec<(InternedStr, InternedStr)> = directives
            .iter()
            .flat_map(|d| match &d.value {
                Directive::Transaction(t) => t
                    .postings
                    .iter()
                    .map(|p| match &p.units {
                        Some(IncompleteAmount::Complete(a)) => (
                            p.account.as_interned().clone(),
                            a.currency.as_interned().clone(),
                        ),
                        _ => panic!("complete units"),
                    })
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .collect();
        assert_eq!(names.len(), 4);
        assert!(names[0].0.ptr_eq(&names[2].0) && names[1].0.ptr_eq(&names[3].0));
        assert!(names.iter().all(|(_, c)| c.ptr_eq(&names[0].1)));
    }

    /// A recurring narration shares one allocation across entries and files,
    /// and each mention after the first counts as a hit; distinct ones keep
    /// their own (`NarrationMemo`).
    #[test]
    fn test_reintern_directives_shares_recurring_narrations() {
        let src = "2020-01-01 * \"Groceries\"\n  A:B  1 USD\n  A:C\n\
                   2020-01-02 * \"Rent\"\n  A:B  1 USD\n  A:C\n\
                   2020-01-03 * \"Groceries\"\n  A:B  1 USD\n  A:C\n";
        let mut directives = rustledger_parser::parse(src).directives;
        directives.extend(rustledger_parser::parse(src).directives);
        let narrations = |ds: &[Spanned<Directive>]| -> Vec<InternedStr> {
            ds.iter()
                .filter_map(|d| match &d.value {
                    Directive::Transaction(t) => Some(t.narration.clone()),
                    _ => None,
                })
                .collect()
        };
        assert!(!narrations(&directives)[0].ptr_eq(&narrations(&directives)[2]));
        // Narrations: 4 hits (three more Groceries, one more Rent);
        // accounts: 10; currencies: 5.
        assert_eq!(reintern_directives(&mut directives), 19);
        let n = narrations(&directives);
        for k in [2, 3, 5] {
            assert!(n[0].ptr_eq(&n[k]), "Groceries {k}");
        }
        assert!(n[1].ptr_eq(&n[4]), "Rent");
        assert!(!n[0].ptr_eq(&n[1]));
    }

    /// The walk shares a key across entries, with entry and posting keys at
    /// the same positions.
    #[test]
    fn test_reintern_directives_shares_metadata_keys() {
        let src = "2020-01-01 * \"a\"\n  id: \"1\"\n  source: \"s\"\n  A:B  1 USD\n    category: \"c\"\n  A:C\n\
                   2020-01-02 * \"b\"\n  id: \"2\"\n  source: \"s\"\n  A:B  1 USD\n    category: \"d\"\n  A:C\n";
        let mut directives = rustledger_parser::parse(src).directives;
        reintern_directives(&mut directives);
        let mut keys: Vec<InternedStr> = Vec::new();
        for d in &directives {
            if let Directive::Transaction(t) = &d.value {
                keys.extend(t.meta.iter().map(|(k, _)| k.clone()));
                for p in &t.postings {
                    keys.extend(p.meta.iter().map(|(k, _)| k.clone()));
                }
            }
        }
        let texts: Vec<&str> = keys.iter().map(InternedStr::as_str).collect();
        assert_eq!(
            texts,
            ["id", "source", "category", "id", "source", "category"]
        );
        for (a, b) in keys.iter().zip(&keys[3..]) {
            assert!(a.ptr_eq(b), "{a} shares one allocation");
        }
    }

    /// The names of `directives` that one parse failed to share: each account
    /// or currency name the walk reaches through [`NameMemo`] that sits on an
    /// allocation other than the first one met with its text. Empty is what
    /// [`reintern_directives_of_one_parse`] relies on.
    fn unshared_names(directives: &mut [Spanned<Directive>]) -> Vec<String> {
        let mut interner = StringInterner::new();
        let mut memos = Memos::default();
        memos.names.mode = Names::Check;
        for spanned in directives.iter_mut() {
            reintern_directive(&mut spanned.value, &mut interner, &mut memos);
        }
        memos.names.unshared
    }

    /// Every account and currency field the walk reaches through `NameMemo`,
    /// each named more than once, on the parse's fast path and on entries it
    /// converts from the tree (a transaction with a tag, a link, metadata,
    /// a cost, a price, a currency-only amount, a flagged posting).
    const EVERY_NAME_FIELD: &str = r#"
2020-01-01 open Assets:Cash USD,EUR
2020-01-01 open Assets:Stock "FIFO"
2020-01-01 open Expenses:Food
2020-01-01 open Equity:Open
2020-01-01 commodity USD
2020-01-01 commodity ABC
2020-01-02 price ABC 10 USD
2020-01-02 price EUR 1.1 USD
2020-01-03 * "Shop" "Food"
  Expenses:Food   5 USD
  Assets:Cash
2020-01-04 * "Shop" "Food" #tag ^link
  key: "value"
  Expenses:Food   5 USD
    posting-key: Assets:Cash
  ! Assets:Cash  -5 USD
2020-01-05 * "Buy"
  Assets:Stock    2 ABC {10 USD} @ 11 USD
  Assets:Cash   -20 USD
2020-01-06 * "Sell"
  Assets:Stock   -1 ABC {} @@ 12 USD
  Assets:Cash
2020-01-07 * "Elided number"
  Expenses:Food   USD
  Assets:Cash    -1 USD
2020-01-08 pad Assets:Cash Equity:Open
2020-01-09 balance Assets:Cash 100 USD
2020-01-10 note Assets:Cash "a note"
2020-01-11 document Assets:Cash "/tmp/x.pdf"
2020-01-12 close Expenses:Food
2020-01-13 * "Shop"
  Expenses:Food   5 EUR
  Assets:Cash    -5 EUR
"#;

    /// Drift guard for [`reintern_directives_of_one_parse`]: in every parse
    /// mode the loader uses (`parse_source`: the whole tree; streamed, with
    /// and without the tree-less fast path; parallel regions, a region per
    /// item, on a pool of four), one parse leaves no account or currency name
    /// for the walk to share. Over `EVERY_NAME_FIELD` and every tracked
    /// ledger of the repository's fixtures, error-recovery ones included.
    /// Should the parser stop sharing a name, this fails instead of the load
    /// quietly keeping one allocation per mention.
    #[test]
    fn parse_shares_names_drift_guard() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut sources = vec![("EVERY_NAME_FIELD".to_owned(), EVERY_NAME_FIELD.to_owned())];
        let mut dirs = vec![root.join("tests"), root.join("crates")];
        while let Some(dir) = dirs.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    if path.file_name().is_some_and(|n| n != "target") {
                        dirs.push(path);
                    }
                } else if path.extension().is_some_and(|e| e == "beancount")
                    && let Ok(text) = std::fs::read_to_string(&path)
                {
                    sources.push((path.display().to_string(), text));
                }
            }
        }
        assert!(
            sources.len() > 100,
            "found the fixtures ({})",
            sources.len()
        );

        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .expect("a pool of four threads");
        let mut failures = Vec::new();
        for (name, text) in &sources {
            let parses = [
                (
                    "whole tree",
                    rustledger_parser::parse_without_occurrences(text),
                ),
                (
                    "streamed",
                    rustledger_parser::parse_streamed_without_occurrences(
                        text,
                        rustledger_parser::StreamedBuild::Tree,
                    ),
                ),
                (
                    "streamed, tree-less",
                    rustledger_parser::parse_streamed_without_occurrences(
                        text,
                        rustledger_parser::StreamedBuild::Treeless,
                    ),
                ),
                (
                    "streamed, direct",
                    rustledger_parser::parse_streamed_without_occurrences(
                        text,
                        rustledger_parser::StreamedBuild::Direct,
                    ),
                ),
                (
                    "parallel regions",
                    pool.install(|| {
                        rustledger_parser::parse_streamed_parallel_with(
                            text,
                            0,
                            0,
                            1,
                            4,
                            rustledger_parser::StreamedBuild::Tree,
                        )
                    }),
                ),
                (
                    "parallel regions, tree-less",
                    pool.install(|| {
                        rustledger_parser::parse_streamed_parallel_with(
                            text,
                            0,
                            0,
                            1,
                            4,
                            rustledger_parser::StreamedBuild::Treeless,
                        )
                    }),
                ),
                (
                    "parallel regions, direct",
                    pool.install(|| {
                        rustledger_parser::parse_streamed_parallel_with(
                            text,
                            0,
                            0,
                            1,
                            4,
                            rustledger_parser::StreamedBuild::Direct,
                        )
                    }),
                ),
            ];
            for (mode, mut parsed) in parses {
                let unshared = unshared_names(&mut parsed.directives);
                if !unshared.is_empty() {
                    failures.push(format!("{name} ({mode}): {unshared:?}"));
                }
            }
        }
        assert!(
            failures.is_empty(),
            "names one parse left unshared:\n{}",
            failures.join("\n")
        );
    }

    /// The guard can fail: names from two parses are on two allocations, and
    /// `unshared_names` reports them.
    #[test]
    fn test_unshared_names_reports_names_of_two_parses() {
        let src = "2020-01-01 * \"a\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
        let mut one = rustledger_parser::parse(src).directives;
        assert_eq!(unshared_names(&mut one), Vec::<String>::new());
        let mut two = rustledger_parser::parse(src).directives;
        two.extend(rustledger_parser::parse(src).directives);
        assert_eq!(
            unshared_names(&mut two),
            ["Assets:A", "USD", "Assets:B", "USD"]
        );
    }

    /// The account and currency name of each posting of `directives`.
    fn posting_names(directives: &[Spanned<Directive>]) -> Vec<(InternedStr, InternedStr)> {
        directives
            .iter()
            .flat_map(|d| match &d.value {
                Directive::Transaction(t) => t
                    .postings
                    .iter()
                    .map(|p| match &p.units {
                        Some(IncompleteAmount::Complete(a)) => (
                            p.account.as_interned().clone(),
                            a.currency.as_interned().clone(),
                        ),
                        _ => panic!("complete units"),
                    })
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .collect()
    }

    /// `reintern_directives_of_one_parse` leaves account and currency names
    /// where the parse put them (here two parses' copies, which it is never
    /// given, so that leaving them shows), and still shares every other
    /// string: the payee here. `reintern_directives` shares both.
    #[test]
    fn test_reintern_directives_of_one_parse_leaves_only_names() {
        let src = "2020-01-01 * \"Payee\" \"a\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n";
        let two_parses = || {
            let mut d = rustledger_parser::parse(src).directives;
            d.extend(rustledger_parser::parse(src).directives);
            d
        };
        let payees = |ds: &[Spanned<Directive>]| -> Vec<InternedStr> {
            ds.iter()
                .filter_map(|d| match &d.value {
                    Directive::Transaction(t) => t.payee.clone(),
                    _ => None,
                })
                .collect()
        };

        let mut trusted = two_parses();
        reintern_directives_of_one_parse(&mut trusted);
        let names = posting_names(&trusted);
        assert!(!names[0].0.ptr_eq(&names[2].0), "account left as parsed");
        assert!(!names[0].1.ptr_eq(&names[2].1), "currency left as parsed");
        let p = payees(&trusted);
        assert!(p[0].ptr_eq(&p[1]), "payee shared");

        let mut interned = two_parses();
        reintern_directives(&mut interned);
        let names = posting_names(&interned);
        assert!(names[0].0.ptr_eq(&names[2].0) && names[0].1.ptr_eq(&names[2].1));
        let p = payees(&interned);
        assert!(p[0].ptr_eq(&p[1]));
    }

    /// `Loader::load` takes the one-parse walk for a ledger of one file and
    /// the full walk for one of several (whose names come from several
    /// parses); either way every name ends up on one allocation per text.
    #[test]
    fn test_load_shares_names_with_one_file_and_with_several() {
        use crate::{Loader, VirtualFileSystem};
        let load = |vfs: VirtualFileSystem| {
            Loader::new()
                .with_filesystem(Box::new(vfs))
                .load(std::path::Path::new("main.beancount"))
                .expect("loads")
        };

        let mut one = VirtualFileSystem::new();
        one.add_file("main.beancount", EVERY_NAME_FIELD);
        let mut loaded = load(one);
        assert_eq!(loaded.source_map.files().len(), 1, "the one-parse walk");
        assert_eq!(unshared_names(&mut loaded.directives), Vec::<String>::new());

        let mut several = VirtualFileSystem::new();
        several.add_file(
            "main.beancount",
            format!("include \"other.beancount\"\n{EVERY_NAME_FIELD}"),
        );
        several.add_file(
            "other.beancount",
            EVERY_NAME_FIELD.replace("2020-", "2021-"),
        );
        let mut loaded = load(several);
        assert_eq!(loaded.source_map.files().len(), 2, "the full walk");
        assert_eq!(unshared_names(&mut loaded.directives), Vec::<String>::new());
    }
}
