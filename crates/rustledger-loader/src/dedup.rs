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
//! `Transaction.narration`, `Transaction.tags`, `Transaction.links`,
//! and `Document.tags` / `Document.links`. (Earlier versions of this
//! pass only covered posting-level `account` / `currency` fields;
//! Copilot review on PR #1081 expanded the walk.)
//!
//! The dedup walk is feature-independent (no `cache` / `rkyv`
//! dependency) so it can run on every load path, not just cache hits.
//! [`Loader::load`](crate::Loader::load) invokes it automatically; the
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
pub fn reintern_directives(directives: &mut [Spanned<Directive>]) -> usize {
    let mut interner = StringInterner::with_capacity(1024);
    let mut memos = KeyMemos::default();
    let mut dedup_count = 0;
    for spanned in directives.iter_mut() {
        dedup_count += reintern_directive(&mut spanned.value, &mut interner, &mut memos);
    }
    dedup_count
}

/// Re-intern strings in a slice of plain directives (without `Spanned` wrapper).
///
/// Used by WASM caching where `Spanned<Directive>` is not present.
pub fn reintern_plain_directives(directives: &mut [Directive]) -> usize {
    let mut interner = StringInterner::with_capacity(1024);
    let mut memos = KeyMemos::default();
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
/// which carry different keys and would otherwise displace each other.
#[derive(Default)]
struct KeyMemos {
    entry: KeyMemo,
    posting: KeyMemo,
}

/// Re-intern all `InternedStr` fields in a single directive,
/// deduplicating identical strings to share a single `Arc<str>`
/// allocation. Returns the count of strings that were already present
/// in the interner (i.e., this directive's contribution to the
/// dedup-hit total).
fn reintern_directive(
    directive: &mut Directive,
    interner: &mut StringInterner,
    memos: &mut KeyMemos,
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
            if do_intern(&mut txn.narration, interner) {
                dedup_count += 1;
            }
            intern_typed_set(
                &mut txn.tags,
                interner,
                &mut dedup_count,
                rustledger_core::Tag::as_interned_mut,
            );
            intern_typed_set(
                &mut txn.links,
                interner,
                &mut dedup_count,
                rustledger_core::Link::as_interned_mut,
            );
            intern_meta(&mut txn.meta, interner, &mut memos.entry, &mut dedup_count);

            for posting in &mut txn.postings {
                if do_intern(posting.account.as_interned_mut(), interner) {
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
                            if do_intern(amt.currency.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        IncompleteAmount::CurrencyOnly(cur) => {
                            if do_intern(cur.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        IncompleteAmount::NumberOnly(_) => {}
                    }
                }
                // Cost spec
                if let Some(ref mut cost) = posting.cost
                    && let Some(ref mut cur) = cost.currency
                    && do_intern(cur.as_interned_mut(), interner)
                {
                    dedup_count += 1;
                }
                // Price annotation: walk whichever amount shape it
                // carries; `kind` (Unit vs Total) doesn't carry an
                // interned string.
                if let Some(price) = &mut posting.price {
                    match &mut price.amount {
                        Some(IncompleteAmount::Complete(amt)) => {
                            if do_intern(amt.currency.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        Some(IncompleteAmount::CurrencyOnly(cur)) => {
                            if do_intern(cur.as_interned_mut(), interner) {
                                dedup_count += 1;
                            }
                        }
                        Some(IncompleteAmount::NumberOnly(_)) | None => {}
                    }
                }
            }
        }
        Directive::Balance(bal) => {
            if do_intern(bal.account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            if do_intern(bal.amount.currency.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            intern_meta(&mut bal.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Open(open) => {
            if do_intern(open.account.as_interned_mut(), interner) {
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
            if do_intern(close.account.as_interned_mut(), interner) {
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
            if do_intern(comm.currency.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            intern_meta(&mut comm.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Pad(pad) => {
            if do_intern(pad.account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            if do_intern(pad.source_account.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            intern_meta(&mut pad.meta, interner, &mut memos.entry, &mut dedup_count);
        }
        Directive::Note(note) => {
            if do_intern(note.account.as_interned_mut(), interner) {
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
            if do_intern(doc.account.as_interned_mut(), interner) {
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
            if do_intern(price.currency.as_interned_mut(), interner) {
                dedup_count += 1;
            }
            if do_intern(price.amount.currency.as_interned_mut(), interner) {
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
}
