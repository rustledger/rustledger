//! Pins the memory footprint of the directive payloads.
//!
//! The loader keeps several `Vec<Spanned<Directive>>` alive at once (the
//! parse result, the booked stream, the plugin round-trip), so every byte
//! on these types is multiplied by millions of directives and megabytes
//! of peak RSS. That is the whole argument for keeping rare data
//! (metadata maps, comment lists, cost specs, tag/link sets) behind
//! `Option<Box<..>>` instead of inline (`MetaMap`/`CommentList`,
//! `Posting::cost`, `SortedSet`, `PostingComments`, `TransactionExtras`),
//! and spans at two `u32` offsets.
//!
//! These are upper bounds, not exact sizes: a future shrink passes, a
//! regression (a new inline field on a hot type) fails. The companion
//! `spans_stay_narrow` bounds keep `Spanned<T>` honest the same way.

use rustledger_core::directive::*;
use rustledger_core::span::*;
use rustledger_core::{LinkSet, TagSet};
use std::mem::size_of;

#[test]
fn directive_payloads_stay_compact() {
    assert!(
        size_of::<Posting>() <= 96,
        "Posting grew to {} bytes; per-txn posting heaps pay this twice per \
         transaction. Box rare fields instead (see `MetaMap`/`CommentList` \
         for the pattern)",
        size_of::<Posting>()
    );
    assert!(
        size_of::<Spanned<Posting>>() <= 112,
        "Spanned<Posting> grew to {} bytes",
        size_of::<Spanned<Posting>>()
    );
    assert!(
        size_of::<Transaction>() <= 80,
        "Transaction grew to {} bytes",
        size_of::<Transaction>()
    );
    assert!(
        size_of::<Directive>() <= 80,
        "Directive grew to {} bytes; its size is the MAX variant, so one \
         fat variant inflates every directive in the ledger",
        size_of::<Directive>()
    );
    assert!(
        size_of::<Spanned<Directive>>() <= 96,
        "Spanned<Directive> grew to {} bytes; the loader copies millions of \
         these",
        size_of::<Spanned<Directive>>()
    );
}

#[test]
fn variant_payloads_stay_compact() {
    // Directive is 80 only because `Transaction` (80, the widest) has a
    // niche for the tag and every other variant fits in 72 beside it: one
    // more 80-byte variant and Directive is 88 again. Balance boxes its rare
    // `~ tolerance` and Open interns its booking method to stay at 72;
    // Note/Document sit at 72 too (tags + links + comment). None of them may
    // carry an inline map or list.
    assert!(
        size_of::<Balance>() <= 72,
        "Balance grew to {} bytes",
        size_of::<Balance>()
    );
    assert!(
        size_of::<Open>() <= 72,
        "Open grew to {} bytes",
        size_of::<Open>()
    );
    assert!(
        size_of::<Note>() <= 72,
        "Note grew to {} bytes",
        size_of::<Note>()
    );
    assert!(
        size_of::<Document>() <= 72,
        "Document grew to {} bytes",
        size_of::<Document>()
    );
    for (name, size) in [
        ("Close", size_of::<Close>()),
        ("Commodity", size_of::<Commodity>()),
        ("Pad", size_of::<Pad>()),
        ("Event", size_of::<Event>()),
        ("Query", size_of::<Query>()),
        ("Price", size_of::<Price>()),
        ("Custom", size_of::<Custom>()),
    ] {
        assert!(
            size <= 72,
            "{name} grew to {size} bytes; at 80 it costs Directive its niche"
        );
    }
}

#[test]
fn rare_collections_stay_boxed() {
    assert!(
        size_of::<MetaMap>() <= 8,
        "MetaMap grew to {} bytes; it must stay a niche-optimized \
         Option<Box<..>>",
        size_of::<MetaMap>()
    );
    assert!(
        size_of::<CommentList>() <= 8,
        "CommentList grew to {} bytes; it must stay a niche-optimized \
         Option<Box<..>>",
        size_of::<CommentList>()
    );
    assert!(
        size_of::<TagSet>() <= 8,
        "TagSet grew to {} bytes; SortedSet must stay an unallocated-when-\
         empty Option<Box<Vec<T>>>",
        size_of::<TagSet>()
    );
    assert!(
        size_of::<PostingComments>() <= 8,
        "PostingComments grew to {} bytes; both comment lists share one \
         niche-optimized Option<Box<..>>",
        size_of::<PostingComments>()
    );
    assert!(
        size_of::<TransactionExtras>() <= 8,
        "TransactionExtras grew to {} bytes; tags, links and trailing \
         comments share one niche-optimized Option<Box<..>>",
        size_of::<TransactionExtras>()
    );
    assert!(
        size_of::<LinkSet>() <= 8,
        "LinkSet grew to {} bytes",
        size_of::<LinkSet>()
    );
}

#[test]
fn spans_stay_narrow() {
    assert_eq!(size_of::<Span>(), 8, "Span is two u32 offsets");
    assert!(
        size_of::<Spanned<()>>() <= 12,
        "Spanned<()> grew to {} bytes",
        size_of::<Spanned<()>>()
    );
}
