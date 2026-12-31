//! Directive types representing all beancount directives.
//!
//! Beancount has 12 directive types that can appear in a ledger file:
//!
//! - [`Transaction`] - The most common directive, recording transfers between accounts
//! - [`Balance`] - Assert that an account has a specific balance
//! - [`Open`] - Open an account for use
//! - [`Close`] - Close an account
//! - [`Commodity`] - Declare a commodity/currency
//! - [`Pad`] - Automatically pad an account to match a balance assertion
//! - [`Event`] - Record a life event
//! - [`Query`] - Store a named BQL query
//! - [`Note`] - Add a note to an account
//! - [`Document`] - Link a document to an account
//! - [`Price`] - Record a price for a commodity
//! - [`Custom`] - Custom directive type

use crate::NaiveDate;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::fmt;

use crate::intern::InternedStr;
#[cfg(feature = "rkyv")]
use crate::intern::{AsDecimal, AsInternedStr, AsNaiveDate, AsOptionInternedStr};
use crate::{Amount, CostSpec, IncompleteAmount};

/// Metadata value types.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub enum MetaValue {
    /// String value
    String(String),
    /// Account reference
    Account(crate::Account),
    /// Currency code
    Currency(crate::Currency),
    /// Tag reference
    Tag(crate::Tag),
    /// Link reference
    Link(crate::Link),
    /// Date value
    Date(#[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))] NaiveDate),
    /// Numeric value
    Number(#[cfg_attr(feature = "rkyv", rkyv(with = AsDecimal))] Decimal),
    /// Boolean value
    Bool(bool),
    /// Amount value
    Amount(Amount),
    /// Null/None value
    None,
    /// Integer value. The parser never produces it: beancount loads every
    /// metadata number, `key: 42` as well as `key: 42.0`, as a `Decimal`, so
    /// both are [`MetaValue::Number`] (#3591). It is for values that are
    /// integers in beancount too, such as the `lineno` BQL synthesizes, and
    /// for plugins and API callers that build one.
    ///
    /// MUST remain the LAST variant: rkyv encodes enum discriminants by
    /// declaration order, so appending keeps the existing variants' discriminants
    /// stable. `CACHE_VERSION` (rustledger-loader) was bumped when this was added.
    Int(i64),
}

impl fmt::Display for MetaValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::String(s) => write!(f, "\"{}\"", crate::format::escape_string(s)),
            Self::Account(a) => write!(f, "{a}"),
            Self::Currency(c) => write!(f, "{c}"),
            Self::Tag(t) => write!(f, "#{t}"),
            Self::Link(l) => write!(f, "^{l}"),
            Self::Date(d) => write!(f, "{d}"),
            Self::Number(n) => write!(f, "{n}"),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Amount(a) => write!(f, "{a}"),
            Self::None => write!(f, "None"),
            Self::Int(i) => write!(f, "{i}"),
        }
    }
}

pub use crate::metadata::Metadata;

/// [`Metadata`] stored only while non-empty: 8 bytes on the directive,
/// no allocation for the overwhelming majority of postings that carry
/// none.
///
/// A plain `Metadata` field costs 24 bytes inline and this crate's
/// directive structs are copied by the million (the loader keeps several
/// `Vec<Spanned<Directive>>` at once), so 16 bytes of empty map per entry
/// is the difference between a ~192-byte and a ~160-byte directive.
/// rkyv mirrors the in-memory layout, so that padding was also written to
/// and validated from the parse cache. Same reasoning as
/// [`Posting::cost`], with the same reading rule: the map is behind
/// [`Deref`](std::ops::Deref), so `meta.get(..)` and
/// `for (k, v) in meta.iter()` work on the field directly. There is no
/// `DerefMut`: writes go through [`Self::insert`] or
/// [`Self::get_or_create_mut`] (allocating on first write), removals and
/// visits through [`Self::remove`], [`Self::retain`] or
/// [`Self::as_map_mut`] (never allocating). Code that wants the map by
/// value goes through [`Self::into_inner`].
///
/// `None` and `Some(empty)` mean the same thing and compare equal;
/// [`From<Metadata>`](From) normalizes an empty map to `None`.
#[derive(Debug, Clone, Default)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct MetaMap(Option<Box<Metadata>>);

impl MetaMap {
    /// The map, borrowed. Empty when nothing is attached (no allocation).
    #[must_use]
    pub fn as_map(&self) -> &Metadata {
        self
    }

    /// The map, by value. Empty when nothing is attached.
    #[must_use]
    pub fn into_inner(self) -> Metadata {
        self.0.map(|m| *m).unwrap_or_default()
    }

    /// Whether nothing is attached (no box, or an empty one).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.as_deref().is_none_or(Metadata::is_empty)
    }

    /// The map, borrowed mutably only if one is attached. Never
    /// allocates, so it is the shape for visits, removals and `retain`
    /// over an attachment that may be empty.
    pub fn as_map_mut(&mut self) -> Option<&mut Metadata> {
        self.0.as_deref_mut()
    }

    /// The map, borrowed mutably, allocating an empty one first if none
    /// is attached. Use only on paths that are about to add entries;
    /// visiting or removing goes through [`Self::as_map_mut`] so that an
    /// empty attachment stays unallocated.
    pub fn get_or_create_mut(&mut self) -> &mut Metadata {
        self.0.get_or_insert_with(Default::default)
    }

    /// Insert one entry, allocating the map on first write.
    pub fn insert(&mut self, key: impl Into<InternedStr>, value: MetaValue) -> Option<MetaValue> {
        self.get_or_create_mut().insert(key, value)
    }

    /// Remove one entry. Never allocates; frees the map when the last
    /// entry goes (so booking's transient interpolation marks leave no
    /// empty box behind).
    pub fn remove(&mut self, key: &str) -> Option<MetaValue> {
        let removed = self.0.as_deref_mut()?.remove(key);
        self.drop_if_empty();
        removed
    }

    /// Keep only the entries `keep` accepts. Never allocates; frees the
    /// map when nothing is kept.
    pub fn retain(&mut self, keep: impl FnMut(&InternedStr, &mut MetaValue) -> bool) {
        if let Some(m) = self.0.as_deref_mut() {
            m.retain(keep);
            self.drop_if_empty();
        }
    }

    fn drop_if_empty(&mut self) {
        if self.0.as_deref().is_some_and(Metadata::is_empty) {
            self.0 = None;
        }
    }
}

/// The map every unattached [`MetaMap`] derefs to. A `const`
/// initializer, so reading an empty attachment has no lazy-init check.
static EMPTY_METADATA: Metadata = Metadata::new();

impl std::ops::Deref for MetaMap {
    type Target = Metadata;

    fn deref(&self) -> &Metadata {
        self.0.as_deref().unwrap_or(&EMPTY_METADATA)
    }
}

// Deliberately no `DerefMut`: an implicit get-or-create on every `&mut`
// access allocated an empty box for each posting or transaction a pass
// merely visited. Mutation goes through `insert`/`remove`/`retain`,
// `as_map_mut` (never allocates) or `get_or_create_mut` (adds data).

impl From<Metadata> for MetaMap {
    /// Normalizes an empty map to `None`, and trims a non-empty one to its
    /// entries: a map built up by `insert` (a `Vec` grows to four slots on
    /// the first push) would otherwise keep the spare slots for the life
    /// of the ledger.
    fn from(mut map: Metadata) -> Self {
        if map.is_empty() {
            Self(None)
        } else {
            map.shrink_to_fit();
            Self(Some(Box::new(map)))
        }
    }
}

impl<K: Into<InternedStr>> FromIterator<(K, MetaValue)> for MetaMap {
    fn from_iter<I: IntoIterator<Item = (K, MetaValue)>>(iter: I) -> Self {
        Self::from(iter.into_iter().collect::<Metadata>())
    }
}

impl<'a> IntoIterator for &'a MetaMap {
    type Item = (&'a InternedStr, &'a MetaValue);
    type IntoIter = crate::metadata::Iter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_map().iter()
    }
}

impl PartialEq for MetaMap {
    fn eq(&self, other: &Self) -> bool {
        // `None` and `Some(empty)` are the same attachment; the map's own
        // `PartialEq` is order-independent.
        **self == **other
    }
}

impl Eq for MetaMap {}

impl Serialize for MetaMap {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // Always a map, exactly as a bare `Metadata` field serialized.
        self.as_map().serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for MetaMap {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Metadata::deserialize(deserializer).map(Self::from)
    }
}

/// Comment strings on a posting or transaction, boxed while non-empty.
/// See [`MetaMap`] for why the inline size matters.
///
/// 8 bytes on the directive and no allocation when there are no comments,
/// which is the common case.
///
/// Derefs to `[String]`, so `comments.iter()`, `comments.len()` and
/// `comments[i]` work on the field directly; [`Self::push`] covers the
/// parser's build-up, and [`From<Vec<String>>`] covers the bulk paths.
#[derive(Debug, Clone, Default)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
// `Box<Vec<_>>` is deliberate: the `Option` niches through the box to 8
// bytes, where `Option<Box<[_]>>` is a 16-byte fat pointer and a plain
// `Vec<_>` is 24. The box IS the storage decision this type exists for.
#[allow(
    clippy::box_collection,
    reason = "Option<Box<Vec<_>>> niches to 8 bytes"
)]
pub struct CommentList(Option<Box<Vec<String>>>);

impl CommentList {
    /// No comments (no allocation).
    #[must_use]
    pub const fn new() -> Self {
        Self(None)
    }

    /// Append one comment. Allocates on the first one only.
    pub fn push(&mut self, comment: String) {
        self.0.get_or_insert_with(Default::default).push(comment);
    }

    /// Remove every comment (the field is empty again).
    pub fn clear(&mut self) {
        self.0 = None;
    }

    /// Whether there are no comments.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The comments, by value.
    #[must_use]
    pub fn into_inner(self) -> Vec<String> {
        self.0.map(|c| *c).unwrap_or_default()
    }

    /// The comments, borrowed mutably only if any are attached (no
    /// allocation).
    pub fn as_comments_mut(&mut self) -> Option<&mut [String]> {
        self.0.as_deref_mut().map(Vec::as_mut_slice)
    }
}

impl std::ops::Deref for CommentList {
    type Target = [String];

    fn deref(&self) -> &[String] {
        self.0.as_deref().map_or(&[], Vec::as_slice)
    }
}

impl From<Vec<String>> for CommentList {
    fn from(comments: Vec<String>) -> Self {
        if comments.is_empty() {
            Self(None)
        } else {
            Self(Some(Box::new(comments)))
        }
    }
}

impl FromIterator<String> for CommentList {
    fn from_iter<I: IntoIterator<Item = String>>(iter: I) -> Self {
        Self::from(iter.into_iter().collect::<Vec<String>>())
    }
}

impl<'a> IntoIterator for &'a CommentList {
    type Item = &'a String;
    type IntoIter = std::slice::Iter<'a, String>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl PartialEq for CommentList {
    fn eq(&self, other: &Self) -> bool {
        // `None` and `Some(empty)` are the same attachment.
        **self == **other
    }
}

impl Eq for CommentList {}

impl Serialize for CommentList {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.as_ref().serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for CommentList {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<String>::deserialize(deserializer).map(Self::from)
    }
}

/// The comments on a posting: the comment lines written before it, and the
/// comment on its own line, after it.
///
/// One 8-byte box for both, absent when the posting has no comment, which
/// is nearly every posting.
///
/// The two lists used to be two [`CommentList`] fields on [`Posting`], 8
/// bytes each. They are always read and written together (the parser, the
/// formatter, plugin and FFI conversions), so one box costs nothing and
/// takes 8 bytes off every posting. Which list a comment is in is kept, so
/// the formatter writes each where it was.
///
/// `None` and a box holding two empty lists mean the same thing and compare
/// equal.
#[derive(Clone, Default)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct PostingComments(Option<Box<PostingCommentLists>>);

/// The storage behind [`PostingComments`].
#[derive(Debug, Clone, Default)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
struct PostingCommentLists {
    leading: Vec<String>,
    trailing: Vec<String>,
}

impl PostingComments {
    /// No comments (no allocation).
    #[must_use]
    pub const fn new() -> Self {
        Self(None)
    }

    /// Both lists: the comment lines before the posting, and the comment(s)
    /// on its own line. Allocates only when either is non-empty.
    #[must_use]
    pub fn from_parts(leading: Vec<String>, trailing: Vec<String>) -> Self {
        if leading.is_empty() && trailing.is_empty() {
            Self(None)
        } else {
            Self(Some(Box::new(PostingCommentLists { leading, trailing })))
        }
    }

    /// Both lists, by value: `(leading, trailing)`.
    #[must_use]
    pub fn into_parts(self) -> (Vec<String>, Vec<String>) {
        self.0.map(|b| (b.leading, b.trailing)).unwrap_or_default()
    }

    /// The comment lines written before the posting, one per line.
    #[must_use]
    pub fn leading(&self) -> &[String] {
        self.0.as_deref().map_or(&[], |c| c.leading.as_slice())
    }

    /// The comment(s) on the posting's own line, after it.
    #[must_use]
    pub fn trailing(&self) -> &[String] {
        self.0.as_deref().map_or(&[], |c| c.trailing.as_slice())
    }

    /// The leading comments, mutably. Allocates the box if there is none.
    pub fn leading_mut(&mut self) -> &mut Vec<String> {
        &mut self.0.get_or_insert_with(Default::default).leading
    }

    /// The trailing comments, mutably. Allocates the box if there is none.
    pub fn trailing_mut(&mut self) -> &mut Vec<String> {
        &mut self.0.get_or_insert_with(Default::default).trailing
    }

    /// Whether the posting has no comment at all.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0
            .as_deref()
            .is_none_or(|c| c.leading.is_empty() && c.trailing.is_empty())
    }

    /// Every comment, leading then trailing, mutably (no allocation).
    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut String> {
        self.0
            .as_deref_mut()
            .into_iter()
            .flat_map(|c| c.leading.iter_mut().chain(c.trailing.iter_mut()))
    }
}

// By content, like `PartialEq`: an allocated-but-empty box and no box must
// print the same, or `Debug`-based comparisons (the format round-trip
// property tests compare `{:?}` of directives) see a difference that is
// only where the bytes live.
impl fmt::Debug for PostingComments {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PostingComments")
            .field("leading", &self.leading())
            .field("trailing", &self.trailing())
            .finish()
    }
}

impl PartialEq for PostingComments {
    fn eq(&self, other: &Self) -> bool {
        // `None` and a box of two empty lists are the same comments.
        self.leading() == other.leading() && self.trailing() == other.trailing()
    }
}

impl Eq for PostingComments {}

/// The parts of a [`Transaction`] that are rarely written: its tags, its
/// links and the comment lines after its last posting.
///
/// One 8-byte box for the three, absent when the transaction has none of
/// them.
///
/// Measured on the example ledger (`bean-example`), about 8% of
/// transactions carry a tag and none a link or a trailing comment; the
/// benchmark journals carry none of the three. As three fields they took 24
/// bytes of every transaction, and the transaction is the widest
/// [`Directive`] variant, so they set the size of every directive in the
/// ledger, prices and opens included. Boxed, the transaction is no wider
/// than a `balance` or an `open`.
///
/// Read through [`Transaction::tags`], [`Transaction::links`] and
/// [`Transaction::trailing_comments`]; the `_mut` methods allocate the box on
/// first write, and the `set_` methods allocate only for a non-empty value.
/// `None` and a box holding three empty values mean the same thing and
/// compare equal.
#[derive(Clone, Default)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct TransactionExtras(Option<Box<TransactionExtraFields>>);

/// The storage behind [`TransactionExtras`].
#[derive(Debug, Clone, Default)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
struct TransactionExtraFields {
    tags: crate::TagSet,
    links: crate::LinkSet,
    trailing_comments: CommentList,
}

static NO_TAGS: crate::TagSet = crate::TagSet::new();
static NO_LINKS: crate::LinkSet = crate::LinkSet::new();
static NO_COMMENTS: CommentList = CommentList::new();

impl TransactionExtras {
    /// No tags, links or trailing comments (no allocation).
    #[must_use]
    pub const fn new() -> Self {
        Self(None)
    }

    /// All three at once. Allocates only when one is non-empty.
    #[must_use]
    pub fn from_parts(
        tags: crate::TagSet,
        links: crate::LinkSet,
        trailing_comments: CommentList,
    ) -> Self {
        if tags.is_empty() && links.is_empty() && trailing_comments.is_empty() {
            Self(None)
        } else {
            Self(Some(Box::new(TransactionExtraFields {
                tags,
                links,
                trailing_comments,
            })))
        }
    }

    /// All three, by value: `(tags, links, trailing_comments)`.
    #[must_use]
    pub fn into_parts(self) -> (crate::TagSet, crate::LinkSet, CommentList) {
        self.0
            .map(|b| (b.tags, b.links, b.trailing_comments))
            .unwrap_or_default()
    }

    /// The tags (empty when there are none; no allocation).
    #[must_use]
    pub fn tags(&self) -> &crate::TagSet {
        self.0.as_deref().map_or(&NO_TAGS, |e| &e.tags)
    }

    /// The links (empty when there are none; no allocation).
    #[must_use]
    pub fn links(&self) -> &crate::LinkSet {
        self.0.as_deref().map_or(&NO_LINKS, |e| &e.links)
    }

    /// The comment lines after the last posting.
    #[must_use]
    pub fn trailing_comments(&self) -> &CommentList {
        self.0
            .as_deref()
            .map_or(&NO_COMMENTS, |e| &e.trailing_comments)
    }

    /// Whether there are no tags, links or trailing comments.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.as_deref().is_none_or(|e| {
            e.tags.is_empty() && e.links.is_empty() && e.trailing_comments.is_empty()
        })
    }

    /// The three, mutably, if the box is allocated (no allocation).
    pub(crate) fn parts_mut(
        &mut self,
    ) -> Option<(&mut crate::TagSet, &mut crate::LinkSet, &mut CommentList)> {
        self.0
            .as_deref_mut()
            .map(|e| (&mut e.tags, &mut e.links, &mut e.trailing_comments))
    }

    fn fields_mut(&mut self) -> &mut TransactionExtraFields {
        self.0.get_or_insert_with(Default::default)
    }
}

// By content, like `PartialEq` (see `PostingComments`' `Debug`).
impl fmt::Debug for TransactionExtras {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TransactionExtras")
            .field("tags", self.tags())
            .field("links", self.links())
            .field("trailing_comments", self.trailing_comments())
            .finish()
    }
}

impl PartialEq for TransactionExtras {
    fn eq(&self, other: &Self) -> bool {
        self.tags() == other.tags()
            && self.links() == other.links()
            && self.trailing_comments() == other.trailing_comments()
    }
}

impl Eq for TransactionExtras {}

/// The posting metadata key that marks a posting booking interpolated.
///
/// An interpolated posting is one whose units, cost or price number was
/// solved from the transaction's residual rather than written. beancount's
/// `interpolate.AUTOMATIC_META`, set to `True` by its booking.
///
/// rledger sets it only while plugins run (see the booking engine's
/// `with_interpolated_marks`), so plugins can ask which postings were
/// interpolated (#2653); the loader removes it again before validation,
/// so no other surface (queries, printing, `meta.hash`) sees it. What it
/// says outlives it in [`Posting::solved`], which the balance check
/// reads (#3414). A ledger
/// cannot write it: a metadata key starts with a lowercase letter.
pub const AUTOMATIC_META: &str = "__automatic__";

/// The spellings of a boolean accepted in metadata (`render_commas: TRUE`).
///
/// Not the vocabulary of `option` values: beancount reads those with two of
/// its own (`1`/`true`/`yes` through the options' converter, `true`/`on`/`1`
/// for `infer_tolerance_from_cost`), which the loader's option parser mirrors
/// (#2925). This one is unchanged by that.
///
/// `None` means "not recognizably boolean": metadata leaves the default in
/// place.
#[must_use]
pub fn parse_bool_word(word: &str) -> Option<bool> {
    if word.eq_ignore_ascii_case("true") || word == "1" {
        Some(true)
    } else if word.eq_ignore_ascii_case("false") || word == "0" {
        Some(false)
    } else {
        None
    }
}

/// Read a boolean-valued metadata entry.
///
/// `TRUE` is an uppercase bare word, so depending on context the parser may
/// classify it as a boolean, a currency, or a string rather than one canonical
/// variant. Accepting all three keeps `render_commas: TRUE` working however it
/// lexes, instead of silently ignoring the declaration — the failure mode that
/// makes a display option look broken. The VALUE vocabulary is
/// [`parse_bool_word`]'s.
#[must_use]
pub fn meta_value_as_bool(value: &MetaValue) -> Option<bool> {
    match value {
        MetaValue::Bool(b) => Some(*b),
        MetaValue::String(s) => parse_bool_word(s),
        MetaValue::Currency(c) => parse_bool_word(c),
        _ => None,
    }
}

/// Try to interpret a [`MetaValue`] as a non-negative integer ≤ `u32::MAX`.
///
/// Used by the `precision` metadata feature on `commodity` directives (issue
/// #991). Shared between the loader (which silently skips invalid values and
/// falls back to inferred precision) and the validator (which surfaces the
/// problem as an `InvalidPrecisionMetadata` warning), so both paths agree on
/// what counts as valid.
///
/// # Errors
///
/// Returns a human-readable explanation when the value is not a number,
/// is negative, has a fractional part, or is out of `u32` range.
#[must_use = "ignoring the result silently drops invalid `precision:` metadata; the loader expects to skip invalid values, the validator expects to surface them"]
pub fn parse_precision_meta(value: &MetaValue) -> Result<u32, String> {
    use rust_decimal::prelude::ToPrimitive;
    match value {
        // The parser gives `precision: 2` as `Number` (#3591); an `Int` comes
        // from a plugin or an API caller that builds one.
        MetaValue::Int(i) => u32::try_from(*i).map_err(|_| {
            if *i < 0 {
                format!("expected a non-negative integer, got {i}")
            } else {
                format!(
                    "value {i} exceeds the maximum supported precision ({})",
                    u32::MAX
                )
            }
        }),
        // `precision: 2`, and `precision: 2.0` too: accepted when integral.
        MetaValue::Number(n) => {
            if n.is_sign_negative() {
                return Err(format!("expected a non-negative integer, got {n}"));
            }
            if !n.fract().is_zero() {
                return Err(format!("expected an integer, got {n}"));
            }
            n.to_u32().ok_or_else(|| {
                format!(
                    "value {n} exceeds the maximum supported precision ({})",
                    u32::MAX
                )
            })
        }
        _ => Err(format!(
            "expected a non-negative integer, got {} value",
            meta_value_kind(value)
        )),
    }
}

const fn meta_value_kind(v: &MetaValue) -> &'static str {
    match v {
        MetaValue::String(_) => "string",
        MetaValue::Account(_) => "account",
        MetaValue::Currency(_) => "currency",
        MetaValue::Tag(_) => "tag",
        MetaValue::Link(_) => "link",
        MetaValue::Date(_) => "date",
        MetaValue::Number(_) => "number",
        MetaValue::Bool(_) => "bool",
        MetaValue::Amount(_) => "amount",
        MetaValue::None => "none",
        MetaValue::Int(_) => "int",
    }
}

/// A posting within a transaction.
///
/// Postings represent the individual legs of a transaction. Each posting
/// specifies an account and optionally an amount, cost, and price.
///
/// When the units are `None`, the entire amount will be inferred by the
/// interpolation algorithm to balance the transaction. When units is
/// `Some(IncompleteAmount)`, it may still have missing components that
/// need to be filled in.
// `PartialEq` is written by hand, below: it leaves out `booking`. So are
// `Serialize` / `Deserialize` (`PostingRepr`), which keep the wire shape of
// the two comment lists `comments` holds.
#[derive(Debug, Clone, Eq)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Posting {
    /// The account for this posting
    pub account: crate::Account,
    /// The units (may be incomplete or None for auto-calculated postings)
    pub units: Option<IncompleteAmount>,
    /// Cost specification for the position.
    ///
    /// Boxed because it is absent on the overwhelming majority of postings
    /// and `CostSpec` is the largest field by far. Inline, `Posting` was 280
    /// bytes and a plain two-posting expense carried ~190 bytes of `None`.
    /// rkyv mirrors the in-memory layout, so that padding was also written to
    /// and validated from the parse cache — the archive ran 5.2x the size of
    /// the ledger it came from. Use `as_deref()` to read through it.
    pub cost: Option<Box<CostSpec>>,
    /// Price annotation (`@` or `@@`). Boxed for the same reason as
    /// [`Self::cost`].
    pub price: Option<Box<PriceAnnotation>>,
    /// Whether this posting has the "!" flag
    pub flag: Option<char>,
    /// Posting metadata. Boxed-while-nonempty for the same reason as
    /// [`Self::cost`].
    pub meta: MetaMap,
    /// The comment lines before this posting and the comment(s) on its own
    /// line, in one box ([`PostingComments`]). Serialized as the two lists
    /// `comments` and `trailing_comments`, each left out when empty, as when
    /// they were two fields.
    pub comments: PostingComments,
    /// What booking decided this posting does to its account's inventory
    /// (#2390). Not part of the posting's data: never serialized, never
    /// hashed, and left out of equality. See [`BookingDecision`].
    #[cfg_attr(feature = "rkyv", rkyv(with = rkyv::with::Skip))]
    pub booking: BookingDecision,
    /// Which numbers of this posting booking solved from the transaction's
    /// residual rather than read as written: its units, cost or price
    /// number. Any at all ([`Self::is_interpolated`]) is beancount's
    /// [`AUTOMATIC_META`] mark, which its balance check reads to leave the
    /// posting's own precision out of the transaction's tolerance
    /// (`interpolate.infer_tolerances`, #3414); which one, the exact balance
    /// tier reads to allow the solved number its own rounding (#3421, #3423).
    ///
    /// Kept here rather than in [`Self::meta`] so that no surface reading
    /// metadata (queries, printing, `meta.hash`) sees it, and so booking can
    /// set it on every posting it interpolates without allocating. Like
    /// [`Self::booking`], not part of the posting's data: never serialized,
    /// never hashed, and left out of equality. A posting rebuilt from a wire
    /// format has it [`SolvedNumbers::NONE`]; the loader restores it from the
    /// [`AUTOMATIC_META`] mark the plugins saw, which does not say which
    /// number was solved ([`SolvedNumbers::UNRECORDED`],
    /// `rustledger_booking::clear_interpolated_marks`).
    #[cfg_attr(feature = "rkyv", rkyv(with = rkyv::with::Skip))]
    pub solved: SolvedNumbers,
}

/// Equality of everything a posting SAYS, which leaves out
/// [`Posting::booking`] and [`Posting::solved`]: a posting booking has
/// decided or solved is the same posting as before. Destructured, so a field
/// added later has to be placed on one side of that line or the other.
impl PartialEq for Posting {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            account,
            units,
            cost,
            price,
            flag,
            meta,
            comments,
            booking: _,
            solved: _,
        } = self;
        *account == other.account
            && *units == other.units
            && *cost == other.cost
            && *price == other.price
            && *flag == other.flag
            && *meta == other.meta
            && *comments == other.comments
    }
}

#[allow(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde's `skip_serializing_if` passes a reference to the field"
)]
const fn no_comments(comments: &&[String]) -> bool {
    comments.is_empty()
}

/// `Posting` as serde writes it: the two comment lists as two keys, each
/// left out when empty, as when they were two fields.
#[derive(Serialize)]
#[serde(rename = "Posting")]
struct PostingRef<'a> {
    account: &'a crate::Account,
    units: &'a Option<IncompleteAmount>,
    cost: &'a Option<Box<CostSpec>>,
    price: &'a Option<Box<PriceAnnotation>>,
    flag: &'a Option<char>,
    meta: &'a MetaMap,
    #[serde(skip_serializing_if = "no_comments")]
    comments: &'a [String],
    #[serde(skip_serializing_if = "no_comments")]
    trailing_comments: &'a [String],
}

/// `Posting` as serde reads it; see [`PostingRef`].
#[derive(Deserialize)]
#[serde(rename = "Posting")]
struct PostingRepr {
    account: crate::Account,
    units: Option<IncompleteAmount>,
    cost: Option<Box<CostSpec>>,
    price: Option<Box<PriceAnnotation>>,
    flag: Option<char>,
    meta: MetaMap,
    #[serde(default)]
    comments: Vec<String>,
    #[serde(default)]
    trailing_comments: Vec<String>,
}

impl Serialize for Posting {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        PostingRef {
            account: &self.account,
            units: &self.units,
            cost: &self.cost,
            price: &self.price,
            flag: &self.flag,
            meta: &self.meta,
            comments: self.comments.leading(),
            trailing_comments: self.comments.trailing(),
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Posting {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let r = PostingRepr::deserialize(deserializer)?;
        Ok(Self {
            account: r.account,
            units: r.units,
            cost: r.cost,
            price: r.price,
            flag: r.flag,
            meta: r.meta,
            comments: PostingComments::from_parts(r.comments, r.trailing_comments),
            booking: BookingDecision::Undecided,
            solved: SolvedNumbers::NONE,
        })
    }
}

/// What booking decided a posting does to its account's inventory (#2390).
///
/// For each posting with a cost spec, booking (`BookingEngine::book` in
/// `rustledger-booking`) decides whether it REDUCES lots the account holds or
/// AUGMENTS the inventory with a new lot, and rewrites the posting to say
/// which lot, with what units and at what cost: a reduction takes the matched
/// lot's cost (one posting per lot when it matches several), an augmentation
/// gets its acquisition date. This records the decision beside that rewrite,
/// so the posting carries the whole of it.
///
/// It used to be thrown away. Every consumer that realizes the booked ledger
/// (`BookingEngine::apply`, the validator's inventory pass, the query's
/// replay) asked the question again, of the BOOKED posting — which booking
/// had rewritten, so any part of the rule that reads a field booking changes
/// could answer differently. It did, three times (#2368, #2378, #2384). Those
/// consumers now read the answer instead, through [`Posting::reduces`].
///
/// Not part of the posting's data. It is never serialized (serde, the parse
/// cache, the plugin and FFI wire formats), never hashed (`meta.hash`), and
/// ignored by `Posting`'s equality. A posting built by hand or rebuilt from
/// any of those formats is [`Self::Undecided`], and a consumer then derives
/// the decision as it always did.
///
/// A decision holds against the inventory booking read, which is the
/// inventory a consumer realizing the same booked stream reaches. Whoever
/// changes the stream under it — a plugin that adds, removes or rewrites a
/// cost-bearing transaction — must forget the decisions
/// ([`Transaction::forget_booking`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum BookingDecision {
    /// No decision recorded: booking never saw this posting, or the
    /// decision was forgotten. Consumers derive it from the inventory.
    #[default]
    Undecided,
    /// Booking added the posting to the inventory as a new position.
    Augment,
    /// Booking reduced lots the account held. The posting's cost names the
    /// lot (or, for `{*}` and `AVERAGE`, the pool it is taken from).
    Reduce,
}

/// Which numbers of a posting booking solved ([`Posting::solved`]).
///
/// A set of [`Self::UNITS`], [`Self::PRICE`] and [`Self::COST`], each solved
/// from the transaction's residual, or [`Self::UNRECORDED`] when a number was
/// solved but which one is not known.
///
/// Booking records which number it solved because the balance check's exact
/// tier allows a solved number its own rounding, `½ ulp × |factor|`, where
/// the factor is what turns that number into the posting's weight: a solved
/// units number times its price, a solved price times its units (#3423).
/// Booking solves at most one number of a posting: a posting with two
/// unknown numbers is refused.
///
/// A currency booking only resolves (`42.50` taking its account's currency,
/// `@ 1.20` its cost's) is not a solved number, as beancount does not mark
/// such a posting `__automatic__` either.
///
/// Like [`BookingDecision`], not part of the posting's data.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct SolvedNumbers(u8);

impl SolvedNumbers {
    /// Nothing solved: every number of the posting is as written.
    pub const NONE: Self = Self(0);
    /// The units number.
    pub const UNITS: Self = Self(1);
    /// The price annotation's number (`@` per unit or `@@` total).
    pub const PRICE: Self = Self(1 << 1);
    /// The cost spec's number (`{}`, `{USD}` or `{2024-01-01}` on an
    /// augmentation, solved as a total from the residual).
    pub const COST: Self = Self(1 << 2);
    /// A number was solved, but which is not recorded: the posting's flag was
    /// restored from the [`AUTOMATIC_META`] mark a plugin's wire format
    /// carried back, or a plugin marked the posting itself. The mark says no
    /// more than that.
    pub const UNRECORDED: Self = Self(1 << 3);

    /// Whether no number was solved.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Whether every number of `other` is in `self`.
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    /// The numbers of both.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Add the numbers of `other`.
    pub const fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }
}

impl std::fmt::Debug for SolvedNumbers {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let names = [
            (Self::UNITS, "UNITS"),
            (Self::PRICE, "PRICE"),
            (Self::COST, "COST"),
            (Self::UNRECORDED, "UNRECORDED"),
        ];
        let mut set = f.debug_set();
        for (flag, name) in names {
            if self.contains(flag) {
                set.entry(&format_args!("{name}"));
            }
        }
        set.finish()
    }
}

impl Posting {
    /// Whether booking interpolated this posting: solved any of its numbers
    /// ([`Self::solved`]). beancount's [`AUTOMATIC_META`] mark.
    #[must_use]
    pub const fn is_interpolated(&self) -> bool {
        !self.solved.is_empty()
    }

    /// Whether this posting, of `units`, REDUCES the account's inventory:
    /// booking's recorded decision ([`Self::booking`]) when there is one,
    /// otherwise derived from `inventory` (`None` when the account holds
    /// nothing yet) with [`crate::Inventory::is_booking_reduction`].
    ///
    /// The one place a realizing consumer asks, so the record and the
    /// fallback cannot be read two ways.
    #[must_use]
    pub fn reduces(
        &self,
        units: &Amount,
        inventory: Option<&crate::Inventory>,
        method: crate::BookingMethod,
    ) -> bool {
        match self.booking {
            BookingDecision::Reduce => true,
            BookingDecision::Augment => false,
            BookingDecision::Undecided => inventory
                .is_some_and(|inv| inv.is_booking_reduction(units, self.cost.as_deref(), method)),
        }
    }
}

impl Posting {
    /// Create a new posting with the given account and complete units.
    #[must_use]
    pub fn new(account: impl Into<crate::Account>, units: Amount) -> Self {
        Self {
            account: account.into(),
            units: Some(IncompleteAmount::Complete(units)),
            cost: None,
            price: None,
            flag: None,
            meta: Default::default(),
            comments: Default::default(),
            booking: BookingDecision::Undecided,
            solved: SolvedNumbers::NONE,
        }
    }

    /// Create a new posting with an incomplete amount.
    #[must_use]
    pub fn with_incomplete(account: impl Into<crate::Account>, units: IncompleteAmount) -> Self {
        Self {
            account: account.into(),
            units: Some(units),
            cost: None,
            price: None,
            flag: None,
            meta: Default::default(),
            comments: Default::default(),
            booking: BookingDecision::Undecided,
            solved: SolvedNumbers::NONE,
        }
    }

    /// Create a posting without any amount (to be fully interpolated).
    #[must_use]
    pub fn auto(account: impl Into<crate::Account>) -> Self {
        Self {
            account: account.into(),
            units: None,
            cost: None,
            price: None,
            flag: None,
            meta: Default::default(),
            comments: Default::default(),
            booking: BookingDecision::Undecided,
            solved: SolvedNumbers::NONE,
        }
    }

    /// Get the complete amount if available.
    #[must_use]
    pub fn amount(&self) -> Option<&Amount> {
        self.units.as_ref().and_then(|u| u.as_amount())
    }

    /// Add a cost specification.
    ///
    /// Consuming builder — takes `self` by value and returns `Posting`.
    /// To apply this to a `Spanned<Posting>` while preserving its source
    /// location, use [`crate::Spanned::map`]:
    ///
    /// ```no_run
    /// # use rustledger_core::{Posting, Amount, CostSpec, CostNumber, Spanned};
    /// # use rust_decimal_macros::dec;
    /// # let cost = CostSpec { number: Some(CostNumber::PerUnit { value: dec!(150) }),
    /// #     currency: Some("USD".into()), date: None, label: None, merge: false };
    /// let spanned: Spanned<Posting> = Spanned::synthesized(
    ///     Posting::new("Assets:Stock", Amount::new(dec!(10), "AAPL"))
    /// );
    /// let with_cost: Spanned<Posting> = spanned.map(|p| p.with_cost(cost));
    /// ```
    #[must_use]
    pub fn with_cost(mut self, cost: CostSpec) -> Self {
        self.cost = Some(Box::new(cost));
        self
    }

    /// Add a price annotation.
    ///
    /// See [`Self::with_cost`] for the `Spanned<Posting>` pattern.
    #[must_use]
    pub fn with_price(mut self, price: PriceAnnotation) -> Self {
        self.price = Some(Box::new(price));
        self
    }

    /// Add a flag.
    ///
    /// See [`Self::with_cost`] for the `Spanned<Posting>` pattern.
    #[must_use]
    pub const fn with_flag(mut self, flag: char) -> Self {
        self.flag = Some(flag);
        self
    }

    /// Check if this posting has an amount.
    #[must_use]
    pub const fn has_units(&self) -> bool {
        self.units.is_some()
    }
}

impl fmt::Display for Posting {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "  ")?;
        if let Some(flag) = self.flag {
            write!(f, "{flag} ")?;
        }
        write!(f, "{}", self.account)?;
        if let Some(units) = &self.units {
            write!(f, "  {units}")?;
        }
        if let Some(cost) = &self.cost {
            write!(f, " {cost}")?;
        }
        if let Some(price) = &self.price {
            write!(f, " {price}")?;
        }
        // Posting-level metadata
        for (key, value) in &self.meta {
            write!(f, "\n    {key}: {value}")?;
        }
        Ok(())
    }
}

/// Whether a price annotation is per-unit (`@`) or total (`@@`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub enum PriceKind {
    /// Per-unit price (`@`).
    Unit,
    /// Total price for the posting (`@@`).
    Total,
}

impl fmt::Display for PriceKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Unit => "@",
            Self::Total => "@@",
        })
    }
}

/// Price annotation for a posting (`@` or `@@`).
///
/// Factored along its two orthogonal axes (#1167):
/// - `kind`: per-unit (`@`) vs total (`@@`)
/// - `amount`: present (possibly with missing number or currency that
///   interpolation will fill) vs absent (the bare `@`/`@@` sigil
///   without any amount)
///
/// Pre-#1167 these axes were flattened into a 6-variant enum
/// (`Unit/Total/UnitIncomplete/TotalIncomplete/UnitEmpty/TotalEmpty`),
/// which forced every consumer to write six match arms even when only
/// one axis mattered.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct PriceAnnotation {
    /// Per-unit (`@`) or total (`@@`).
    pub kind: PriceKind,
    /// The price amount, or `None` for the bare-sigil form.
    /// `IncompleteAmount::Complete` indicates the parser saw a full
    /// number+currency; the other variants indicate one of those
    /// pieces was elided and will be filled by interpolation.
    pub amount: Option<IncompleteAmount>,
}

impl PriceAnnotation {
    /// Per-unit (`@`) price with a complete amount.
    #[must_use]
    pub const fn unit(amount: Amount) -> Self {
        Self {
            kind: PriceKind::Unit,
            amount: Some(IncompleteAmount::Complete(amount)),
        }
    }

    /// Total (`@@`) price with a complete amount.
    #[must_use]
    pub const fn total(amount: Amount) -> Self {
        Self {
            kind: PriceKind::Total,
            amount: Some(IncompleteAmount::Complete(amount)),
        }
    }

    /// Per-unit (`@`) price with an incomplete amount.
    #[must_use]
    pub const fn unit_incomplete(amount: IncompleteAmount) -> Self {
        Self {
            kind: PriceKind::Unit,
            amount: Some(amount),
        }
    }

    /// Total (`@@`) price with an incomplete amount.
    #[must_use]
    pub const fn total_incomplete(amount: IncompleteAmount) -> Self {
        Self {
            kind: PriceKind::Total,
            amount: Some(amount),
        }
    }

    /// Bare per-unit sigil (`@`) with no amount.
    #[must_use]
    pub const fn unit_empty() -> Self {
        Self {
            kind: PriceKind::Unit,
            amount: None,
        }
    }

    /// Bare total sigil (`@@`) with no amount.
    #[must_use]
    pub const fn total_empty() -> Self {
        Self {
            kind: PriceKind::Total,
            amount: None,
        }
    }

    /// Get the complete amount if available.
    #[must_use]
    pub fn amount(&self) -> Option<&Amount> {
        self.amount.as_ref().and_then(IncompleteAmount::as_amount)
    }

    /// Check if this is a per-unit price (`@` vs `@@`).
    #[must_use]
    pub const fn is_unit(&self) -> bool {
        matches!(self.kind, PriceKind::Unit)
    }
}

impl fmt::Display for PriceAnnotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.amount {
            Some(amt) => write!(f, "{} {amt}", self.kind),
            None => write!(f, "{}", self.kind),
        }
    }
}

/// Directive ordering priority for sorting.
///
/// When directives have the same date, they are sorted by type priority
/// to ensure proper processing order.
///
/// Beancount's `entry_sortkey` is `(date, SORT_ORDER, lineno)` with
/// `SORT_ORDER = {Open: -2, Balance: -1, Document: 1, Close: 2}` and every
/// other type `0`. These ranks follow it, with one difference: `pad` keeps a
/// rank of its own, between `balance` and the transactions (see
/// [`Self::Pad`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DirectivePriority {
    /// Open accounts first so they exist before use
    Open = 0,
    /// Balance assertions are checked at the START of the day, so they
    /// precede a same-date pad -- which is what makes such a pad UNUSED
    /// rather than applied (#2150).
    ///
    /// beancount's `entry_sortkey` gives Balance `-1` and Pad the default
    /// `0`. Ours had Pad first, with a comment asserting "padding before
    /// balance assertions"; the effect was that a `pad` and the `balance`
    /// it targets on the same date synthesized a padding transaction
    /// beancount does not, leaving the account richer by the difference
    /// while our own validator reported the pad as unused in the same run.
    Balance = 1,
    /// Padding, after the same-date balance that would have consumed it.
    ///
    /// Beancount ranks a pad with the transactions (`0`). Pad placement
    /// (where the synthesized padding transaction lands, #2188) is built on
    /// this rank, so it is a separate decision from the other types'.
    Pad = 2,
    /// Main entries: transactions, and every other entry beancount ranks
    /// with them (`commodity`, `note`, `query`, `price`, `event`, `custom`),
    /// which keep the order they were written in.
    ///
    /// Those types had ranks of their own: `commodity` before the date's
    /// balances, `note`, `query` and `price` after its transactions (and
    /// `event` and `custom` until #2576), so same-date entries grouped by
    /// type rather than keeping their place among the transactions written
    /// around them. Beancount ranks all of them `0` and `lineno` breaks the
    /// tie. None of them books, so nothing but the order they are shown in
    /// follows from the rank, and the author's order is the one fact there is
    /// about which comes first (#2629).
    Transaction = 3,
    /// Attachments after transactions
    Document = 4,
    /// Accounts closed after all activity
    Close = 5,
}

/// All directive types in beancount.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub enum Directive {
    /// Transaction directive - records transfers between accounts
    Transaction(Transaction),
    /// Balance assertion - asserts an account balance at a point in time
    Balance(Balance),
    /// Open account - opens an account for use
    Open(Open),
    /// Close account - closes an account
    Close(Close),
    /// Commodity declaration - declares a currency/commodity
    Commodity(Commodity),
    /// Pad directive - auto-pad an account to match a balance
    Pad(Pad),
    /// Event directive - records a life event
    Event(Event),
    /// Query directive - stores a named BQL query
    Query(Query),
    /// Note directive - adds a note to an account
    Note(Note),
    /// Document directive - links a document to an account
    Document(Document),
    /// Price directive - records a commodity price
    Price(Price),
    /// Custom directive - custom user-defined directive
    Custom(Custom),
}

impl Directive {
    /// Get the date of this directive.
    #[must_use]
    pub const fn date(&self) -> NaiveDate {
        match self {
            Self::Transaction(t) => t.date,
            Self::Balance(b) => b.date,
            Self::Open(o) => o.date,
            Self::Close(c) => c.date,
            Self::Commodity(c) => c.date,
            Self::Pad(p) => p.date,
            Self::Event(e) => e.date,
            Self::Query(q) => q.date,
            Self::Note(n) => n.date,
            Self::Document(d) => d.date,
            Self::Price(p) => p.date,
            Self::Custom(c) => c.date,
        }
    }

    /// Get the metadata of this directive.
    #[must_use]
    pub fn meta(&self) -> &Metadata {
        match self {
            Self::Transaction(t) => &t.meta,
            Self::Balance(b) => &b.meta,
            Self::Open(o) => &o.meta,
            Self::Close(c) => &c.meta,
            Self::Commodity(c) => &c.meta,
            Self::Pad(p) => &p.meta,
            Self::Event(e) => &e.meta,
            Self::Query(q) => &q.meta,
            Self::Note(n) => &n.meta,
            Self::Document(d) => &d.meta,
            Self::Price(p) => &p.meta,
            Self::Custom(c) => &c.meta,
        }
    }

    /// Check if this is a transaction.
    #[must_use]
    pub const fn is_transaction(&self) -> bool {
        matches!(self, Self::Transaction(_))
    }

    /// Get as a transaction, if this is one.
    #[must_use]
    pub const fn as_transaction(&self) -> Option<&Transaction> {
        match self {
            Self::Transaction(t) => Some(t),
            _ => None,
        }
    }

    /// Get the directive type name.
    #[must_use]
    pub const fn type_name(&self) -> &'static str {
        match self {
            Self::Transaction(_) => "transaction",
            Self::Balance(_) => "balance",
            Self::Open(_) => "open",
            Self::Close(_) => "close",
            Self::Commodity(_) => "commodity",
            Self::Pad(_) => "pad",
            Self::Event(_) => "event",
            Self::Query(_) => "query",
            Self::Note(_) => "note",
            Self::Document(_) => "document",
            Self::Price(_) => "price",
            Self::Custom(_) => "custom",
        }
    }

    /// Get the sorting priority for this directive.
    ///
    /// Used to determine order when directives have the same date.
    #[must_use]
    pub const fn priority(&self) -> DirectivePriority {
        match self {
            Self::Open(_) => DirectivePriority::Open,
            Self::Pad(_) => DirectivePriority::Pad,
            Self::Balance(_) => DirectivePriority::Balance,
            // Every type beancount ranks `0` shares the transaction rank, so
            // it keeps the order it was written in among transactions
            // (#2576, #2629).
            Self::Transaction(_)
            | Self::Commodity(_)
            | Self::Note(_)
            | Self::Query(_)
            | Self::Price(_)
            | Self::Event(_)
            | Self::Custom(_) => DirectivePriority::Transaction,
            Self::Document(_) => DirectivePriority::Document,
            Self::Close(_) => DirectivePriority::Close,
        }
    }
}

/// Sort directives by date, then type priority.
///
/// This is a stable sort, so directives sharing a date and type keep the
/// order they were parsed in, which is the order they are booked in.
///
/// **Within one file that matches Python's `(date, type_priority, lineno)`.
/// Across `include`s it deliberately does not**, and the difference is
/// observable in reported gains rather than merely cosmetic.
///
/// Python compares `lineno` values taken from different files, so a directive
/// on line 1 of a file included second sorts ahead of one on line 5 of a file
/// included first. This sort keeps include order: everything from the first
/// included file, in its own order, then the second.
///
/// Two same-date lots therefore enter the inventory in different orders under
/// the two rules, and a FIFO sale whose lot-date comparison ties falls through
/// to that order. Measured against beancount 3.2.3 on the fixture in
/// `tests/fixtures/cross-file-order/` — one buy at 10.00 on line 5 of the
/// first included file, one at 20.00 on line 1 of the second — selling one
/// unit reports a 2x difference in realized gain, with no error either side.
///
/// Include order is kept on purpose. Ordering two directives by comparing a
/// line number from one file against a line number from a different file is
/// not a fact about the ledger: adding a comment to one file silently changes
/// which lot a sale in another file consumes. Include order at least reflects
/// how the author assembled the ledger. Beancount's own rule is not purely
/// `lineno` driven either — directives sharing a line number across files
/// fall back to include order through its stable sort.
///
/// Pinned by `cross_file_same_date_directives_keep_include_order` and recorded
/// in `docs/reference/compatibility.md` (#2149).
pub fn sort_directives(directives: &mut [Directive]) {
    directives.sort_by_cached_key(booking_sort_key);
}

/// The canonical booking-order sort key: `(date, priority)`.
///
/// Deliberately WITHOUT a reduction tiebreak. Same-date directives book in
/// parse order (the sorts through this key are stable), and Python likewise
/// has no notion of augmentations going first — its `entry_sortkey` is
/// `(date, type_priority, lineno)`.
///
/// That equivalence holds within a file and NOT across `include`s; see
/// [`sort_directives`] for what differs and why include order is kept.
///
/// This key used to carry a third component, `has_cost_reduction`, which
/// floated cost augmentations ahead of the reductions matching against them
/// so that lots would exist when matched (#841). That was a workaround for a
/// missing behavior rather than an ordering problem, and the behavior has
/// since landed: a cost-bearing posting is a REDUCTION only when the account
/// already holds the opposite sign in that currency
/// ([`crate::Inventory::is_booking_reduction`], #1560, mirroring Python's
/// `balance.is_reduced_by`). Otherwise it is an augmentation and simply opens
/// a negative lot for a later posting to close. #841's ledger passes on that
/// path alone, with no reordering — and reordering actively broke ledgers
/// Python accepts (#2093), because moving a same-date augmentation ahead of a
/// reduction changes which lots an ambiguous match can see.
///
/// This is the SINGLE source of the booking order. [`sort_directives`] sorts a
/// slice in place by it, and both `book()` (rustledger-booking) and
/// `run_booking()` (rustledger-loader) key an index permutation through it
/// (they preserve the input order for reassembly, so they cannot sort the slice
/// directly). Change a booking-order tiebreak here only.
#[must_use]
pub const fn booking_sort_key(d: &Directive) -> (NaiveDate, DirectivePriority) {
    (d.date(), d.priority())
}

/// Beancount's `entry_sortkey`, `(date, SORT_ORDER, lineno)`.
///
/// `lineno` is the directive's line in its source, whichever file that is,
/// and for one a plugin made, the line the plugin gave it (0 when it gave
/// none), as beancount numbers them. Beancount's sort is stable, so entries
/// tied on this key keep the order they were parsed in (see
/// `rustledger_booking::SourcePosition`).
///
/// `SORT_ORDER` is `{Open: -2, Balance: -1, Document: 1, Close: 2}` and `0`
/// for every other type, the `pad` included. [`booking_sort_key`] differs
/// only there, giving a `pad` a rank of its own ahead of the same date's
/// transactions ([`DirectivePriority::Pad`]); where an order must be
/// beancount's own rather than the booking order, as for the order
/// beancount's `realization.postings_by_account` first meets each account,
/// this is the key.
#[must_use]
pub const fn beancount_entry_sort_key(d: &Directive, lineno: usize) -> (NaiveDate, i8, usize) {
    let order = match d {
        Directive::Open(_) => -2,
        Directive::Balance(_) => -1,
        Directive::Document(_) => 1,
        Directive::Close(_) => 2,
        _ => 0,
    };
    (d.date(), order, lineno)
}

/// A transaction directive.
///
/// Transactions are the most common directive type. They record transfers
/// between accounts and must balance (sum of all postings equals zero).
// `Serialize` / `Deserialize` are written by hand (`TransactionRef`), to keep
// `tags`, `links` and `trailing_comments` the keys they were as fields.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Transaction {
    /// Transaction date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Transaction flag (* or !)
    pub flag: char,
    /// Payee (optional)
    #[cfg_attr(feature = "rkyv", rkyv(with = AsOptionInternedStr))]
    pub payee: Option<InternedStr>,
    /// Narration (description)
    #[cfg_attr(feature = "rkyv", rkyv(with = AsInternedStr))]
    pub narration: InternedStr,
    /// Tags, links and the comments after the last posting, boxed together
    /// because they are rarely written ([`TransactionExtras`]). Read them
    /// through [`Self::tags`], [`Self::links`] and
    /// [`Self::trailing_comments`].
    pub extras: TransactionExtras,
    /// Transaction metadata. Boxed-while-nonempty like [`Posting::meta`].
    pub meta: MetaMap,
    /// Postings (account entries), each wrapped with its source span and
    /// file ID. Parser-emitted postings carry the byte range of the
    /// posting line (from leading indent through trailing same-line
    /// comment, not including following metadata lines); programmatically
    /// constructed postings use [`crate::Spanned::synthesized`] which
    /// pairs [`crate::Span::ZERO`] with [`crate::SYNTHESIZED_FILE_ID`].
    pub postings: Vec<crate::Spanned<Posting>>,
}

#[allow(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde's `skip_serializing_if` passes a reference to the field"
)]
const fn no_comment_list(comments: &&CommentList) -> bool {
    comments.is_empty()
}

/// `Transaction` as serde writes it, with the fields [`TransactionExtras`]
/// holds as keys of their own, as when they were fields.
#[derive(Serialize)]
#[serde(rename = "Transaction")]
struct TransactionRef<'a> {
    date: &'a NaiveDate,
    flag: char,
    payee: &'a Option<InternedStr>,
    narration: &'a InternedStr,
    tags: &'a crate::TagSet,
    links: &'a crate::LinkSet,
    meta: &'a MetaMap,
    postings: &'a [crate::Spanned<Posting>],
    #[serde(skip_serializing_if = "no_comment_list")]
    trailing_comments: &'a CommentList,
}

/// `Transaction` as serde reads it; see [`TransactionRef`].
#[derive(Deserialize)]
#[serde(rename = "Transaction")]
struct TransactionRepr {
    date: NaiveDate,
    flag: char,
    payee: Option<InternedStr>,
    narration: InternedStr,
    tags: crate::TagSet,
    links: crate::LinkSet,
    meta: MetaMap,
    postings: Vec<crate::Spanned<Posting>>,
    #[serde(default)]
    trailing_comments: CommentList,
}

impl Serialize for Transaction {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        TransactionRef {
            date: &self.date,
            flag: self.flag,
            payee: &self.payee,
            narration: &self.narration,
            tags: self.tags(),
            links: self.links(),
            meta: &self.meta,
            postings: &self.postings,
            trailing_comments: self.trailing_comments(),
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Transaction {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let r = TransactionRepr::deserialize(deserializer)?;
        Ok(Self {
            date: r.date,
            flag: r.flag,
            payee: r.payee,
            narration: r.narration,
            extras: TransactionExtras::from_parts(r.tags, r.links, r.trailing_comments),
            meta: r.meta,
            postings: r.postings,
        })
    }
}

impl Transaction {
    /// Create a new transaction.
    #[must_use]
    pub fn new(date: NaiveDate, narration: impl Into<InternedStr>) -> Self {
        Self {
            date,
            flag: '*',
            payee: None,
            narration: narration.into(),
            extras: TransactionExtras::new(),
            meta: Default::default(),
            postings: Vec::new(),
        }
    }

    /// The payee and narration joined by `" | "`, over only the non-empty
    /// ones: `"Payee | Narration"`, `"Payee"` when the narration is empty,
    /// `"Narration"` when there is no payee (or it is empty), `""` when
    /// both are empty.
    ///
    /// Beancount's `' | '.join(filter(None, [payee, narration]))`, which
    /// bean-query's `description` column uses. The ONE implementation:
    /// BQL's `description` on every table and `rledger report journal`'s
    /// header line call it rather than re-deriving the join (the copies
    /// they had each printed `"Payee | "` for an empty narration).
    ///
    /// Borrows when at most one part is non-empty.
    ///
    /// ```
    /// # use rustledger_core::{NaiveDate, Transaction};
    /// let date = NaiveDate::constant(2024, 1, 2);
    /// let txn = Transaction::new(date, "").with_payee("Market");
    /// assert_eq!(txn.description(), "Market");
    /// let txn = Transaction::new(date, "Bread").with_payee("Market");
    /// assert_eq!(txn.description(), "Market | Bread");
    /// ```
    #[must_use]
    pub fn description(&self) -> std::borrow::Cow<'_, str> {
        let payee = self.payee.as_ref().map_or("", InternedStr::as_str);
        let narration = self.narration.as_str();
        match (payee.is_empty(), narration.is_empty()) {
            (false, false) => std::borrow::Cow::Owned(format!("{payee} | {narration}")),
            (false, true) => std::borrow::Cow::Borrowed(payee),
            (true, _) => std::borrow::Cow::Borrowed(narration),
        }
    }

    /// The tags (empty when there are none).
    #[must_use]
    pub fn tags(&self) -> &crate::TagSet {
        self.extras.tags()
    }

    /// The links (empty when there are none).
    #[must_use]
    pub fn links(&self) -> &crate::LinkSet {
        self.extras.links()
    }

    /// The comment lines after the last posting.
    #[must_use]
    pub fn trailing_comments(&self) -> &CommentList {
        self.extras.trailing_comments()
    }

    /// The tags, mutably. Allocates [`Self::extras`]' box if there is none;
    /// prefer [`Self::set_tags`] to replace them.
    pub fn tags_mut(&mut self) -> &mut crate::TagSet {
        &mut self.extras.fields_mut().tags
    }

    /// The links, mutably. Allocates [`Self::extras`]' box if there is
    /// none; prefer [`Self::set_links`] to replace them.
    pub fn links_mut(&mut self) -> &mut crate::LinkSet {
        &mut self.extras.fields_mut().links
    }

    /// The trailing comments, mutably. Allocates [`Self::extras`]' box if
    /// there is none.
    pub fn trailing_comments_mut(&mut self) -> &mut CommentList {
        &mut self.extras.fields_mut().trailing_comments
    }

    /// Replace the tags. Allocates nothing for an empty set on a
    /// transaction without extras.
    pub fn set_tags(&mut self, tags: crate::TagSet) {
        if tags.is_empty() && self.extras.0.is_none() {
            return;
        }
        self.extras.fields_mut().tags = tags;
    }

    /// Replace the links. Allocates nothing for an empty set on a
    /// transaction without extras.
    pub fn set_links(&mut self, links: crate::LinkSet) {
        if links.is_empty() && self.extras.0.is_none() {
            return;
        }
        self.extras.fields_mut().links = links;
    }

    /// Replace the trailing comments. Allocates nothing for an empty list
    /// on a transaction without extras.
    pub fn set_trailing_comments(&mut self, comments: CommentList) {
        if comments.is_empty() && self.extras.0.is_none() {
            return;
        }
        self.extras.fields_mut().trailing_comments = comments;
    }

    /// Forget booking's decision on every posting
    /// ([`Posting::booking`]), so a consumer derives each one from the
    /// inventory it reaches instead.
    ///
    /// For a transaction whose decisions no longer describe the state it
    /// will be realized against, as when a plugin changed the stream around
    /// it (#2390).
    pub fn forget_booking(&mut self) {
        for posting in &mut self.postings {
            posting.booking = BookingDecision::Undecided;
        }
    }

    /// Whether any posting carries a decision booking recorded.
    #[must_use]
    pub fn has_booking_decisions(&self) -> bool {
        self.postings
            .iter()
            .any(|p| p.booking != BookingDecision::Undecided)
    }

    /// Set the flag.
    #[must_use]
    pub const fn with_flag(mut self, flag: char) -> Self {
        self.flag = flag;
        self
    }

    /// Set the payee.
    #[must_use]
    pub fn with_payee(mut self, payee: impl Into<InternedStr>) -> Self {
        self.payee = Some(payee.into());
        self
    }

    /// Add a tag.
    #[must_use]
    pub fn with_tag(mut self, tag: impl Into<crate::Tag>) -> Self {
        self.tags_mut().insert(tag.into());
        self
    }

    /// Add a link.
    #[must_use]
    pub fn with_link(mut self, link: impl Into<crate::Link>) -> Self {
        self.links_mut().insert(link.into());
        self
    }

    /// Add a posting that already carries source location metadata.
    /// Use this when constructing transactions from source (e.g.
    /// a parser implementation) or when round-tripping through a
    /// plugin that preserves spans.
    #[must_use]
    pub fn with_posting(mut self, posting: crate::Spanned<Posting>) -> Self {
        self.postings.push(posting);
        self
    }

    /// Add a programmatically-built posting (no source representation),
    /// wrapping it with [`crate::Spanned::synthesized`]. Use this from
    /// test fixtures, CLI commands, and importers that build directives
    /// in memory rather than parsing them. The name is intentionally
    /// longer than [`Self::with_posting`] so that synthesis is visible
    /// at the call site — silently dropping a real span is the foot-gun
    /// this rename prevents.
    #[must_use]
    pub fn with_synthesized_posting(mut self, posting: Posting) -> Self {
        self.postings.push(crate::Spanned::synthesized(posting));
        self
    }

    /// Check if this transaction is marked as complete (*).
    #[must_use]
    pub const fn is_complete(&self) -> bool {
        self.flag == '*'
    }

    /// Check if this transaction is marked as incomplete/pending (!).
    #[must_use]
    pub const fn is_incomplete(&self) -> bool {
        self.flag == '!'
    }

    /// Check if this transaction is marked as pending (!).
    /// Alias for `is_incomplete`.
    #[must_use]
    pub const fn is_pending(&self) -> bool {
        self.flag == '!'
    }

    /// Check if this is a summarization transaction (S).
    #[must_use]
    pub const fn is_summarization(&self) -> bool {
        self.flag == 'S'
    }

    /// Check if this is a transfer transaction (T).
    #[must_use]
    pub const fn is_transfer(&self) -> bool {
        self.flag == 'T'
    }

    /// Check if this is a currency conversion transaction (C).
    #[must_use]
    pub const fn is_conversion(&self) -> bool {
        self.flag == 'C'
    }

    /// Check if this is an unrealized gains transaction (U).
    #[must_use]
    pub const fn is_unrealized(&self) -> bool {
        self.flag == 'U'
    }

    /// Check if this is a return/dividend transaction (R).
    #[must_use]
    pub const fn is_return(&self) -> bool {
        self.flag == 'R'
    }

    /// Check if this is a merge transaction (M).
    #[must_use]
    pub const fn is_merge(&self) -> bool {
        self.flag == 'M'
    }

    /// Check if this transaction is bookmarked (#).
    #[must_use]
    pub const fn is_bookmarked(&self) -> bool {
        self.flag == '#'
    }

    /// Check if this transaction needs investigation (?).
    #[must_use]
    pub const fn needs_investigation(&self) -> bool {
        self.flag == '?'
    }

    /// Check if the given character is a valid transaction flag.
    #[must_use]
    pub const fn is_valid_flag(flag: char) -> bool {
        matches!(
            flag,
            '*' | '!' | 'P' | 'S' | 'T' | 'C' | 'U' | 'R' | 'M' | '#' | '?' | '%' | '&'
        )
    }
}

impl fmt::Display for Transaction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {} ", self.date, self.flag)?;
        if let Some(payee) = &self.payee {
            write!(f, "\"{}\" ", crate::format::escape_string(payee))?;
        }
        write!(f, "\"{}\"", crate::format::escape_string(&self.narration))?;
        for tag in self.tags() {
            write!(f, " #{tag}")?;
        }
        for link in self.links() {
            write!(f, " ^{link}")?;
        }
        // Transaction-level metadata
        for (key, value) in &self.meta {
            write!(f, "\n  {key}: {value}")?;
        }
        for posting in &self.postings {
            write!(f, "\n{posting}")?;
        }
        Ok(())
    }
}

/// A balance assertion directive.
///
/// Asserts that an account has a specific balance at the beginning of a date.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Balance {
    /// Assertion date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Account to check
    pub account: crate::Account,
    /// Expected amount
    pub amount: Amount,
    /// Tolerance (if explicitly specified), read through
    /// [`Balance::tolerance`].
    ///
    /// Boxed because an explicit `~ tolerance` is rare and an inline
    /// `Option<Decimal>` (20 bytes) made `Balance` 80 bytes, which with
    /// `Open` and `Transaction` at 80 too left `Directive` no niche for its
    /// tag (88 bytes). Boxed, `Balance` is 72 and `Directive` 80. The
    /// archived form is still the inline 16-byte decimal.
    #[cfg_attr(feature = "rkyv", rkyv(with = rkyv::with::Map<AsDecimal>))]
    pub(crate) tolerance: Option<Box<Decimal>>,
    /// Metadata
    pub meta: MetaMap,
}

impl Balance {
    /// Create a new balance assertion.
    #[must_use]
    pub fn new(date: NaiveDate, account: impl Into<crate::Account>, amount: Amount) -> Self {
        Self {
            date,
            account: account.into(),
            amount,
            tolerance: None,
            meta: Default::default(),
        }
    }

    /// Set explicit tolerance.
    #[must_use]
    pub fn with_tolerance(mut self, tolerance: Decimal) -> Self {
        self.set_tolerance(Some(tolerance));
        self
    }

    /// The explicit tolerance (`~ TOLERANCE`), if one was written.
    #[must_use]
    pub fn tolerance(&self) -> Option<Decimal> {
        self.tolerance.as_deref().copied()
    }

    /// Set or clear the explicit tolerance.
    pub fn set_tolerance(&mut self, tolerance: Option<Decimal>) {
        self.tolerance = tolerance.map(Box::new);
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Balance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // beancount's form, `NUMBER ~ TOLERANCE CURRENCY`: one currency, after
        // the tolerance (#2802).
        match self.tolerance() {
            Some(tol) => write!(
                f,
                "{} balance {} {} ~ {tol} {}",
                self.date, self.account, self.amount.number, self.amount.currency
            ),
            None => write!(f, "{} balance {} {}", self.date, self.account, self.amount),
        }
    }
}

/// An open account directive.
///
/// Opens an account for use. Accounts must be opened before they can be used.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Open {
    /// Date account was opened
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Account name (e.g., "Assets:Bank:Checking")
    pub account: crate::Account,
    /// Allowed currencies (empty = any currency allowed)
    pub currencies: Vec<crate::Currency>,
    /// Booking method for this account, as written (an unknown method is
    /// kept, for its diagnostic). Interned: the few methods recur across
    /// accounts, and `Option<InternedStr>` (16 bytes, against
    /// `Option<String>`'s 24) keeps `Open` at 72 bytes, so `Directive` has
    /// a niche for its tag (80 bytes, not 88).
    #[cfg_attr(feature = "rkyv", rkyv(with = AsOptionInternedStr))]
    pub booking: Option<InternedStr>,
    /// Metadata
    pub meta: MetaMap,
}

impl Open {
    /// Create a new open directive.
    #[must_use]
    pub fn new(date: NaiveDate, account: impl Into<crate::Account>) -> Self {
        Self {
            date,
            account: account.into(),
            currencies: Vec::new(),
            booking: None,
            meta: Default::default(),
        }
    }

    /// Set allowed currencies.
    #[must_use]
    pub fn with_currencies(mut self, currencies: Vec<crate::Currency>) -> Self {
        self.currencies = currencies;
        self
    }

    /// Set booking method.
    #[must_use]
    pub fn with_booking(mut self, booking: impl Into<InternedStr>) -> Self {
        self.booking = Some(booking.into());
        self
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Open {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} open {}", self.date, self.account)?;
        if !self.currencies.is_empty() {
            let currencies: Vec<&str> = self
                .currencies
                .iter()
                .map(crate::Currency::as_str)
                .collect();
            write!(f, " {}", currencies.join(","))?;
        }
        if let Some(booking) = &self.booking {
            write!(f, " \"{}\"", crate::format::escape_string(booking))?;
        }
        Ok(())
    }
}

/// A close account directive.
///
/// Closes an account. The account should have zero balance when closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Close {
    /// Date account was closed
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Account name
    pub account: crate::Account,
    /// Metadata
    pub meta: MetaMap,
}

impl Close {
    /// Create a new close directive.
    #[must_use]
    pub fn new(date: NaiveDate, account: impl Into<crate::Account>) -> Self {
        Self {
            date,
            account: account.into(),
            meta: Default::default(),
        }
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Close {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} close {}", self.date, self.account)
    }
}

/// A commodity declaration directive.
///
/// Declares a commodity/currency that can be used in the ledger.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Commodity {
    /// Declaration date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Currency/commodity code (e.g., "USD", "AAPL")
    pub currency: crate::Currency,
    /// Metadata
    pub meta: MetaMap,
}

impl Commodity {
    /// Create a new commodity declaration.
    #[must_use]
    pub fn new(date: NaiveDate, currency: impl Into<crate::Currency>) -> Self {
        Self {
            date,
            currency: currency.into(),
            meta: Default::default(),
        }
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Commodity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} commodity {}", self.date, self.currency)
    }
}

/// A pad directive.
///
/// Automatically inserts a transaction to pad an account to match
/// a subsequent balance assertion.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Pad {
    /// Pad date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Account to pad
    pub account: crate::Account,
    /// Source account for padding (e.g., Equity:Opening-Balances)
    pub source_account: crate::Account,
    /// Metadata
    pub meta: MetaMap,
}

impl Pad {
    /// Create a new pad directive.
    #[must_use]
    pub fn new(
        date: NaiveDate,
        account: impl Into<crate::Account>,
        source_account: impl Into<crate::Account>,
    ) -> Self {
        Self {
            date,
            account: account.into(),
            source_account: source_account.into(),
            meta: Default::default(),
        }
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Pad {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} pad {} {}",
            self.date, self.account, self.source_account
        )
    }
}

/// An event directive.
///
/// Records a life event (e.g., location changes, employment changes).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Event {
    /// Event date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Event type (e.g., "location", "employer")
    pub event_type: String,
    /// Event value
    pub value: String,
    /// Metadata
    pub meta: MetaMap,
}

impl Event {
    /// Create a new event directive.
    #[must_use]
    pub fn new(date: NaiveDate, event_type: impl Into<String>, value: impl Into<String>) -> Self {
        Self {
            date,
            event_type: event_type.into(),
            value: value.into(),
            meta: Default::default(),
        }
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Event {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} event \"{}\" \"{}\"",
            self.date,
            crate::format::escape_string(&self.event_type),
            crate::format::escape_string(&self.value)
        )
    }
}

/// A query directive.
///
/// Stores a named BQL query that can be referenced later.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Query {
    /// Query date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Query name
    pub name: String,
    /// BQL query string
    pub query: String,
    /// Metadata
    pub meta: MetaMap,
}

impl Query {
    /// Create a new query directive.
    #[must_use]
    pub fn new(date: NaiveDate, name: impl Into<String>, query: impl Into<String>) -> Self {
        Self {
            date,
            name: name.into(),
            query: query.into(),
            meta: Default::default(),
        }
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Query {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} query \"{}\" \"{}\"",
            self.date,
            crate::format::escape_string(&self.name),
            crate::format::escape_string(&self.query)
        )
    }
}

/// A note directive.
///
/// Adds a note/comment to an account on a specific date.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Note {
    /// Note date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Account
    pub account: crate::Account,
    /// Note text
    pub comment: String,
    /// Tags, from `#tag` on the note header.
    ///
    /// beancount v3 accepts these on a `note`, and so did our parser -- it
    /// just had nowhere to put them, so they were dropped after parsing
    /// (#2160). `Document` has carried them all along; this mirrors it.
    pub tags: crate::TagSet,
    /// Links, from `^link` on the note header. See `tags`.
    pub links: crate::LinkSet,
    /// Metadata
    pub meta: MetaMap,
}

impl Note {
    /// Create a new note directive.
    #[must_use]
    pub fn new(
        date: NaiveDate,
        account: impl Into<crate::Account>,
        comment: impl Into<String>,
    ) -> Self {
        Self {
            date,
            account: account.into(),
            comment: comment.into(),
            tags: crate::TagSet::new(),
            links: crate::LinkSet::new(),
            meta: Default::default(),
        }
    }

    /// Set tags (sorted and deduplicated, see [`crate::SortedSet`]).
    #[must_use]
    pub fn with_tags(mut self, tags: impl IntoIterator<Item = crate::Tag>) -> Self {
        self.tags = tags.into_iter().collect();
        self
    }

    /// Set links (sorted and deduplicated, see [`crate::SortedSet`]).
    #[must_use]
    pub fn with_links(mut self, links: impl IntoIterator<Item = crate::Link>) -> Self {
        self.links = links.into_iter().collect();
        self
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Note {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} note {} \"{}\"",
            self.date,
            self.account,
            crate::format::escape_string(&self.comment)
        )
    }
}

/// A document directive.
///
/// Links an external document file to an account.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Document {
    /// Document date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Account
    pub account: crate::Account,
    /// File path to the document
    pub path: String,
    /// Tags
    pub tags: crate::TagSet,
    /// Links
    pub links: crate::LinkSet,
    /// Metadata
    pub meta: MetaMap,
}

impl Document {
    /// Create a new document directive.
    #[must_use]
    pub fn new(
        date: NaiveDate,
        account: impl Into<crate::Account>,
        path: impl Into<String>,
    ) -> Self {
        Self {
            date,
            account: account.into(),
            path: path.into(),
            tags: crate::TagSet::new(),
            links: crate::LinkSet::new(),
            meta: Default::default(),
        }
    }

    /// Add a tag.
    #[must_use]
    pub fn with_tag(mut self, tag: impl Into<crate::Tag>) -> Self {
        self.tags.insert(tag.into());
        self
    }

    /// Add a link.
    #[must_use]
    pub fn with_link(mut self, link: impl Into<crate::Link>) -> Self {
        self.links.insert(link.into());
        self
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Document {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} document {} \"{}\"",
            self.date,
            self.account,
            crate::format::escape_string(&self.path)
        )
    }
}

/// A price directive.
///
/// Records the price of a commodity in another currency.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Price {
    /// Price date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Currency being priced
    pub currency: crate::Currency,
    /// Price amount (in another currency)
    pub amount: Amount,
    /// Metadata
    pub meta: MetaMap,
}

impl Price {
    /// Create a new price directive.
    #[must_use]
    pub fn new(date: NaiveDate, currency: impl Into<crate::Currency>, amount: Amount) -> Self {
        Self {
            date,
            currency: currency.into(),
            amount,
            meta: Default::default(),
        }
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Price {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} price {} {}", self.date, self.currency, self.amount)
    }
}

/// A custom directive.
///
/// User-defined directive type for extensions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Custom {
    /// Custom directive date
    #[cfg_attr(feature = "rkyv", rkyv(with = AsNaiveDate))]
    pub date: NaiveDate,
    /// Custom type name (e.g., "budget", "autopay")
    pub custom_type: String,
    /// Values/arguments for this custom directive
    pub values: Vec<MetaValue>,
    /// Metadata
    pub meta: MetaMap,
}

impl Custom {
    /// Create a new custom directive.
    #[must_use]
    pub fn new(date: NaiveDate, custom_type: impl Into<String>) -> Self {
        Self {
            date,
            custom_type: custom_type.into(),
            values: Vec::new(),
            meta: Default::default(),
        }
    }

    /// Add a value.
    #[must_use]
    pub fn with_value(mut self, value: MetaValue) -> Self {
        self.values.push(value);
        self
    }

    /// Set metadata.
    #[must_use]
    pub fn with_meta(mut self, meta: impl Into<MetaMap>) -> Self {
        self.meta = meta.into();
        self
    }
}

impl fmt::Display for Custom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} custom \"{}\"",
            self.date,
            crate::format::escape_string(&self.custom_type)
        )?;
        let mut values = String::new();
        crate::format::push_custom_values(&mut values, &self.values, ToString::to_string);
        f.write_str(&values)
    }
}

impl fmt::Display for Directive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Transaction(t) => write!(f, "{t}"),
            Self::Balance(b) => write!(f, "{b}"),
            Self::Open(o) => write!(f, "{o}"),
            Self::Close(c) => write!(f, "{c}"),
            Self::Commodity(c) => write!(f, "{c}"),
            Self::Pad(p) => write!(f, "{p}"),
            Self::Event(e) => write!(f, "{e}"),
            Self::Query(q) => write!(f, "{q}"),
            Self::Note(n) => write!(f, "{n}"),
            Self::Document(d) => write!(f, "{d}"),
            Self::Price(p) => write!(f, "{p}"),
            Self::Custom(c) => write!(f, "{c}"),
        }
    }
}

#[cfg(test)]
mod bool_vocabulary_tests {
    use super::*;

    /// The spellings `x: V` metadata accepts as a boolean.
    ///
    /// Pinned on its own since option values stopped sharing it (#2925): the
    /// loader reads those with beancount's vocabularies, and this set must not
    /// move with them.
    #[test]
    fn test_parse_bool_word_metadata_spellings() {
        for word in ["TRUE", "true", "True", "1"] {
            assert_eq!(parse_bool_word(word), Some(true), "{word}");
        }
        for word in ["FALSE", "false", "False", "0"] {
            assert_eq!(parse_bool_word(word), Some(false), "{word}");
        }
        for word in ["YES", "NO", "T", "F", "on", "", "2", "maybe"] {
            assert_eq!(
                parse_bool_word(word),
                None,
                "{word} is not a metadata boolean; metadata leaves the default"
            );
        }
    }

    /// An uppercase bare word's token classification depends on context, so
    /// the same declaration can arrive as three different `MetaValue`s.
    #[test]
    fn a_bare_word_is_read_however_it_lexed() {
        assert_eq!(meta_value_as_bool(&MetaValue::Bool(true)), Some(true));
        assert_eq!(
            meta_value_as_bool(&MetaValue::String("TRUE".into())),
            Some(true)
        );
        assert_eq!(
            meta_value_as_bool(&MetaValue::Currency("TRUE".into())),
            Some(true)
        );
        assert_eq!(
            meta_value_as_bool(&MetaValue::Currency("FALSE".into())),
            Some(false)
        );
        assert_eq!(meta_value_as_bool(&MetaValue::Currency("USD".into())), None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `description` is beancount's
    /// `' | '.join(filter(None, [payee, narration]))`: an empty part is
    /// dropped along with its separator, so a payee with an empty narration
    /// is `"Market"`, not `"Market | "` (what BQL printed before).
    #[test]
    fn test_transaction_description_joins_only_non_empty_parts() {
        let date = NaiveDate::constant(2024, 1, 2);
        let txn = |payee: Option<&str>, narration: &str| {
            let txn = Transaction::new(date, narration);
            match payee {
                Some(payee) => txn.with_payee(payee),
                None => txn,
            }
        };
        let cases = [
            (Some("Payee"), "Narration", "Payee | Narration"),
            (Some("Market"), "", "Market"),
            (None, "Only narration", "Only narration"),
            (Some(""), "Narration", "Narration"),
            (None, "", ""),
            (Some(""), "", ""),
        ];
        for (payee, narration, expected) in cases {
            assert_eq!(
                txn(payee, narration).description(),
                expected,
                "payee {payee:?}, narration {narration:?}",
            );
        }
    }

    // The format round-trip property tests compare `{:?}` of directives. A
    // derived `Debug` printed whether the box was allocated, so an empty box
    // (left behind by a `*_mut()` that wrote nothing) and no box differed,
    // and LSP formatting of a broken ledger was reported as changing its
    // meaning (CI on #3298).
    #[test]
    fn test_transaction_extras_debug_ignores_an_empty_allocation() {
        let none = TransactionExtras::new();
        let mut empty_box = TransactionExtras::new();
        let _ = empty_box.fields_mut();
        assert!(empty_box.parts_mut().is_some(), "the box is allocated");
        assert_eq!(none, empty_box);
        assert_eq!(format!("{none:?}"), format!("{empty_box:?}"));
    }

    #[test]
    fn test_posting_comments_debug_ignores_an_empty_allocation() {
        let none = PostingComments::default();
        let mut empty_box = PostingComments::default();
        let _ = empty_box.leading_mut();
        assert_eq!(none, empty_box);
        assert_eq!(format!("{none:?}"), format!("{empty_box:?}"));
    }

    // #2365: until this test, the only coverage of the code below lived in
    // `rustledger-booking`, which `cargo mutants --package rustledger-core`
    // never runs, so the mutation gate reported it untested.

    #[test]
    fn posting_amount_is_present_only_for_a_complete_amount() {
        let full = Posting::new("Assets:Cash", Amount::new(Decimal::from(5), "USD"));
        assert_eq!(full.amount(), Some(&Amount::new(Decimal::from(5), "USD")));
        assert_eq!(
            Posting::auto("Assets:Cash").amount(),
            None,
            "an elided amount has none"
        );
    }

    #[test]
    fn test_posting_comments_keep_each_list() {
        let c = PostingComments::from_parts(vec!["; a".into()], vec!["; b".into()]);
        assert_eq!(c.leading(), ["; a".to_string()]);
        assert_eq!(c.trailing(), ["; b".to_string()]);
        assert_eq!(
            c.clone().into_parts(),
            (vec!["; a".to_string()], vec!["; b".to_string()])
        );
        assert!(!c.is_empty());
        // Only the trailing list.
        let t = PostingComments::from_parts(Vec::new(), vec!["; b".into()]);
        assert!(t.leading().is_empty());
        assert_ne!(t, c);
    }

    // The v0.25 mutation audit of the #3296 / #3303 accessors: each of the
    // two lists (and each of the three extras) on its own, so a check that
    // reads `||` for `&&` drops it or calls it empty.
    #[test]
    fn test_posting_comments_one_list_alone_is_kept_and_not_empty() {
        let a = || vec!["; a".to_string()];
        for (leading, trailing) in [(a(), Vec::new()), (Vec::new(), a())] {
            let c = PostingComments::from_parts(leading.clone(), trailing.clone());
            assert_eq!(c.leading(), leading.as_slice());
            assert_eq!(c.trailing(), trailing.as_slice());
            assert!(!c.is_empty(), "{c:?}");
        }
    }

    #[test]
    fn test_posting_comments_iter_mut_visits_leading_then_trailing() {
        let mut c = PostingComments::from_parts(vec!["a".into(), "b".into()], vec!["c".into()]);
        let seen: Vec<String> = c
            .iter_mut()
            .map(|s| {
                let old = s.clone();
                s.push('!');
                old
            })
            .collect();
        assert_eq!(seen, ["a", "b", "c"]);
        assert_eq!(c.leading(), ["a!", "b!"]);
        assert_eq!(c.trailing(), ["c!"]);
        assert_eq!(PostingComments::new().iter_mut().count(), 0);
    }

    #[test]
    fn test_posting_comments_debug_prints_both_lists() {
        let c = PostingComments::from_parts(vec!["; a".into()], vec!["; b".into()]);
        assert_eq!(
            format!("{c:?}"),
            r#"PostingComments { leading: ["; a"], trailing: ["; b"] }"#
        );
    }

    /// A transaction's extras with `tags`, `links` and `comments` (each
    /// empty when `false`).
    fn extras(tags: bool, links: bool, comments: bool) -> TransactionExtras {
        let t = Transaction::new(NaiveDate::constant(2024, 1, 2), "x");
        let t = if tags { t.with_tag("trip") } else { t };
        let t = if links { t.with_link("l1") } else { t };
        let mut t = t;
        if comments {
            t.trailing_comments_mut().push("; end".to_string());
        }
        let (tags, links, comments) = t.extras.into_parts();
        TransactionExtras::from_parts(tags, links, comments)
    }

    #[test]
    fn test_transaction_extras_one_part_alone_is_kept_and_not_empty() {
        for (tags, links, comments) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            let e = extras(tags, links, comments);
            assert!(!e.is_empty(), "{tags} {links} {comments}");
            assert_eq!(e.tags().len(), usize::from(tags));
            assert_eq!(e.links().len(), usize::from(links));
            assert_eq!(e.trailing_comments().len(), usize::from(comments));
        }
        assert!(extras(false, false, false).is_empty());
    }

    #[test]
    fn test_transaction_extras_differing_in_one_part_are_unequal() {
        let all = extras(true, true, true);
        assert_eq!(all, extras(true, true, true));
        for other in [
            extras(false, true, true),
            extras(true, false, true),
            extras(true, true, false),
        ] {
            assert_ne!(all, other);
        }
    }

    #[test]
    fn test_transaction_extras_debug_prints_the_three() {
        assert_eq!(
            format!("{:?}", extras(true, true, true)),
            concat!(
                r#"TransactionExtras { tags: SortedSet(Some([Tag(InternedStr("trip"))])), "#,
                r#"links: SortedSet(Some([Link(InternedStr("l1"))])), "#,
                r#"trailing_comments: CommentList(Some(["; end"])) }"#
            )
        );
    }

    #[test]
    fn test_transaction_extras_parts_mut_writes_through() {
        let mut e = extras(true, false, false);
        let (tags, links, comments) = e.parts_mut().expect("allocated");
        *tags = crate::TagSet::new();
        links.extend(extras(false, true, false).links().iter().cloned());
        comments.push("; c".to_string());
        assert!(e.tags().is_empty());
        assert_eq!(e.links(), &["l1"]);
        assert_eq!(e.trailing_comments().len(), 1);
        assert!(TransactionExtras::new().parts_mut().is_none());
    }

    #[test]
    fn test_transaction_set_extras_on_a_bare_transaction_and_clear_them() {
        let new = || Transaction::new(NaiveDate::constant(2024, 1, 2), "x");
        let tagged = new().with_tag("trip").with_link("l1");

        let mut t = new();
        t.set_tags(tagged.tags().clone());
        assert_eq!(t.tags(), &["trip"]);

        let mut t = new();
        t.set_links(tagged.links().clone());
        assert_eq!(t.links(), &["l1"]);

        let mut t = new();
        t.set_trailing_comments(vec!["; end".to_string()].into());
        assert_eq!(t.trailing_comments().len(), 1);

        // An empty value replaces a non-empty one once the box exists.
        let mut t = tagged;
        t.set_trailing_comments(vec!["; end".to_string()].into());
        t.set_tags(crate::TagSet::new());
        t.set_links(crate::LinkSet::new());
        t.set_trailing_comments(CommentList::new());
        assert!(t.extras.is_empty(), "{:?}", t.extras);
    }

    #[test]
    fn test_balance_display_with_and_without_tolerance() {
        let bal = Balance::new(
            NaiveDate::constant(2024, 1, 2),
            "Assets:A",
            Amount::new(Decimal::new(100, 2), "USD"),
        );
        assert_eq!(bal.to_string(), "2024-01-02 balance Assets:A 1.00 USD");
        assert_eq!(
            bal.with_tolerance(Decimal::new(1, 2)).to_string(),
            "2024-01-02 balance Assets:A 1.00 ~ 0.01 USD"
        );
    }

    #[test]
    fn test_posting_comments_empty_does_not_allocate_and_equals_an_empty_box() {
        let none = PostingComments::new();
        assert!(none.0.is_none());
        assert!(
            PostingComments::from_parts(Vec::new(), Vec::new())
                .0
                .is_none()
        );
        // A box left empty (`leading_mut` then nothing) is the same comments.
        let mut boxed = PostingComments::new();
        boxed.leading_mut();
        assert!(boxed.0.is_some());
        assert!(boxed.is_empty());
        assert_eq!(boxed, none);
    }

    #[test]
    fn test_posting_serde_keeps_the_two_comment_keys() {
        let mut p = Posting::new("Assets:Cash", Amount::new(Decimal::from(5), "USD"));
        let plain = serde_json::to_value(&p).unwrap();
        assert!(plain.get("comments").is_none(), "{plain}");
        assert!(plain.get("trailing_comments").is_none(), "{plain}");
        p.comments = PostingComments::from_parts(vec!["; a".into()], vec!["; b".into()]);
        let json = serde_json::to_value(&p).unwrap();
        assert_eq!(json["comments"], serde_json::json!(["; a"]));
        assert_eq!(json["trailing_comments"], serde_json::json!(["; b"]));
        let back: Posting = serde_json::from_value(json).unwrap();
        assert_eq!(back, p);
        assert_eq!(back.comments.leading(), ["; a".to_string()]);
    }

    #[test]
    fn test_transaction_extras_accessors_and_setters() {
        let mut t = Transaction::new(NaiveDate::constant(2024, 1, 2), "x");
        assert!(t.extras.0.is_none());
        assert!(t.tags().is_empty() && t.links().is_empty());
        assert!(t.trailing_comments().is_empty());
        // Setting an empty value allocates nothing.
        t.set_tags(crate::TagSet::new());
        t.set_links(crate::LinkSet::new());
        t.set_trailing_comments(CommentList::new());
        assert!(t.extras.0.is_none());
        let t = t.with_tag("trip").with_link("l1");
        assert_eq!(t.tags(), &["trip"]);
        assert_eq!(t.links(), &["l1"]);
        let (tags, links, comments) = t.extras.into_parts();
        assert_eq!((tags.len(), links.len(), comments.len()), (1, 1, 0));
    }

    #[test]
    fn test_transaction_extras_empty_box_equals_none() {
        let a = Transaction::new(NaiveDate::constant(2024, 1, 2), "x");
        let mut b = a.clone();
        b.tags_mut();
        assert!(b.extras.0.is_some());
        assert_eq!(a, b);
        assert!(b.extras.is_empty());
    }

    #[test]
    fn test_transaction_serde_keeps_tags_links_and_trailing_comments_keys() {
        let mut t = Transaction::new(NaiveDate::constant(2024, 1, 2), "x")
            .with_tag("trip")
            .with_link("l1");
        let json = serde_json::to_value(&t).unwrap();
        assert_eq!(json["tags"], serde_json::json!(["trip"]));
        assert_eq!(json["links"], serde_json::json!(["l1"]));
        assert!(json.get("trailing_comments").is_none(), "{json}");
        assert!(json.get("extras").is_none(), "{json}");
        t.set_trailing_comments(vec!["; end".to_string()].into());
        let json = serde_json::to_value(&t).unwrap();
        assert_eq!(json["trailing_comments"], serde_json::json!(["; end"]));
        let back: Transaction = serde_json::from_value(json).unwrap();
        assert_eq!(back, t);
        // A transaction without any of the three reads back without a box.
        let plain = Transaction::new(NaiveDate::constant(2024, 1, 2), "x");
        let back: Transaction =
            serde_json::from_value(serde_json::to_value(&plain).unwrap()).unwrap();
        assert!(back.extras.0.is_none());
    }

    /// Boxing `Balance::tolerance` and interning `Open::booking` moved
    /// memory, not the serde shape: the keys and values are what the inline
    /// `Option<Decimal>` and `Option<String>` wrote.
    #[test]
    fn test_balance_and_open_serde_shape_is_unchanged() {
        let date = NaiveDate::constant(2024, 1, 2);
        let keys = |json: &serde_json::Value| {
            let mut keys: Vec<String> = json.as_object().unwrap().keys().cloned().collect();
            keys.sort();
            keys
        };

        let bal = Balance::new(date, "Assets:A", Amount::new(Decimal::ONE, "USD"));
        let json = serde_json::to_value(&bal).unwrap();
        assert_eq!(
            keys(&json),
            ["account", "amount", "date", "meta", "tolerance"]
        );
        assert_eq!(json["tolerance"], serde_json::Value::Null);
        let tol = Decimal::new(1, 2);
        let with_tol = bal.with_tolerance(tol);
        let json = serde_json::to_value(&with_tol).unwrap();
        assert_eq!(json["tolerance"], serde_json::to_value(tol).unwrap());
        let back: Balance = serde_json::from_value(json).unwrap();
        assert_eq!(back, with_tol);
        assert_eq!(back.tolerance(), Some(tol));

        let open = Open::new(date, "Assets:A");
        let json = serde_json::to_value(&open).unwrap();
        assert_eq!(
            keys(&json),
            ["account", "booking", "currencies", "date", "meta"]
        );
        assert_eq!(json["booking"], serde_json::Value::Null);
        let fifo = open.with_booking("FIFO");
        let json = serde_json::to_value(&fifo).unwrap();
        assert_eq!(json["booking"], serde_json::json!("FIFO"));
        let back: Open = serde_json::from_value(json).unwrap();
        assert_eq!(back, fifo);
    }

    #[test]
    fn test_meta_map_reads_and_removals_do_not_allocate() {
        let mut meta = MetaMap::default();
        assert!(meta.is_empty());
        assert!(meta.get("k").is_none());
        assert_eq!(meta.remove("k"), None);
        meta.retain(|_, _| false);
        assert!(meta.as_map_mut().is_none(), "a read or removal allocated");
    }

    #[test]
    fn test_meta_map_insert_allocates_and_last_removal_frees() {
        let mut meta = MetaMap::default();
        assert_eq!(meta.insert("k", MetaValue::Bool(true)), None);
        assert!(!meta.is_empty());
        assert_eq!(meta.get("k"), Some(&MetaValue::Bool(true)));
        assert_eq!(meta.remove("k"), Some(MetaValue::Bool(true)));
        assert!(meta.as_map_mut().is_none(), "the empty box was kept");
        assert_eq!(meta, MetaMap::default());

        meta.insert("a", MetaValue::Int(1));
        meta.insert("b", MetaValue::Int(2));
        meta.retain(|k, _| k == "a");
        assert_eq!(meta.len(), 1);
        meta.retain(|_, _| false);
        assert!(meta.as_map_mut().is_none());
    }

    #[test]
    fn test_meta_map_is_empty_with_an_empty_box() {
        // `get_or_create_mut` without an insert leaves `Some(empty)`,
        // which is still "nothing attached".
        let mut meta = MetaMap::default();
        meta.get_or_create_mut();
        assert!(meta.as_map_mut().is_some());
        assert!(meta.is_empty());
        assert_eq!(meta, MetaMap::default());
    }
    use rust_decimal_macros::dec;

    fn date(year: i32, month: u32, day: u32) -> NaiveDate {
        crate::naive_date(year, month, day).unwrap()
    }

    /// Layout/distinctness snapshot for [`MetaValue`] — the rkyv companion to
    /// `CostNumber`'s `cost_number_archived_bytes_snapshot`.
    ///
    /// The cache archives the whole `Directive` graph, including metadata, but the
    /// only frozen-byte tripwire pinned `CostNumber`. A `MetaValue` variant
    /// reorder or discriminant collision changes the on-disk bytes while
    /// `CostNumber` stays identical, so a stale cache would deserialize old bytes
    /// into the new layout. This pins that every variant archives non-empty and
    /// PAIRWISE-DISTINCT — including same-payload pairs like `Number(42)`/`Int(42)`
    /// and `String("USD")`/`Currency("USD")` whose only difference is the
    /// discriminant. A collision or reorder trips here; the exact frozen bytes
    /// that also catch a *uniform* encoding shift live in `rustledger-loader::cache`.
    #[cfg(feature = "rkyv")]
    #[test]
    fn meta_value_archived_bytes_snapshot() {
        // Under a string-table scope, as every archive holding an `InternedStr`
        // is written: an `Account` or `Currency` archives as its table index.
        let archive = |mv: &MetaValue| {
            crate::intern::serialize_with_string_table(|| {
                rkyv::to_bytes::<rkyv::rancor::Error>(mv).unwrap().to_vec()
            })
        };

        // Same-payload pairs are deliberate so pairwise distinctness exercises the
        // discriminant, not the payload.
        let cases: &[(&str, MetaValue)] = &[
            ("String", MetaValue::String("USD".to_string())),
            (
                "Account",
                MetaValue::Account(crate::Account::from("Assets:Bank")),
            ),
            (
                "Currency",
                MetaValue::Currency(crate::Currency::from("USD")),
            ),
            ("Tag", MetaValue::Tag(crate::Tag::from("t"))),
            ("Link", MetaValue::Link(crate::Link::from("t"))),
            ("Date", MetaValue::Date(date(2024, 1, 15))),
            ("Number", MetaValue::Number(dec!(42))),
            ("Bool", MetaValue::Bool(true)),
            ("Amount", MetaValue::Amount(Amount::new(dec!(10), "USD"))),
            ("None", MetaValue::None),
            ("Int", MetaValue::Int(42)),
        ];

        let archived: Vec<(&str, Vec<u8>)> =
            cases.iter().map(|(n, mv)| (*n, archive(mv))).collect();

        for (name, bytes) in &archived {
            assert!(
                !bytes.is_empty(),
                "MetaValue::{name} archived to empty bytes"
            );
        }
        for (i, (na, a)) in archived.iter().enumerate() {
            for (nb, b) in archived.iter().skip(i + 1) {
                assert_ne!(
                    a, b,
                    "MetaValue::{na} and MetaValue::{nb} archive identically — a \
                     discriminant collision (variant reorder?) the cache can't tell apart"
                );
            }
        }
    }

    #[test]
    fn test_transaction() {
        let txn = Transaction::new(date(2024, 1, 15), "Grocery shopping")
            .with_payee("Whole Foods")
            .with_flag('*')
            .with_tag("food")
            .with_synthesized_posting(Posting::new(
                "Expenses:Food",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Checking"));

        assert_eq!(txn.flag, '*');
        assert_eq!(txn.payee.as_deref(), Some("Whole Foods"));
        assert_eq!(txn.postings.len(), 2);
        assert!(txn.is_complete());
    }

    #[test]
    fn test_balance() {
        let bal = Balance::new(
            date(2024, 1, 1),
            "Assets:Checking",
            Amount::new(dec!(1000.00), "USD"),
        );

        assert_eq!(bal.account, "Assets:Checking");
        assert_eq!(bal.amount.number, dec!(1000.00));
    }

    #[test]
    fn test_open() {
        let open = Open::new(date(2024, 1, 1), "Assets:Bank:Checking")
            .with_currencies(vec!["USD".into()])
            .with_booking("FIFO");

        assert_eq!(open.currencies, vec![InternedStr::from("USD")]);
        assert_eq!(open.booking.as_deref(), Some("FIFO"));
    }

    #[test]
    fn test_directive_date() {
        let txn = Transaction::new(date(2024, 1, 15), "Test");
        let dir = Directive::Transaction(txn);

        assert_eq!(dir.date(), date(2024, 1, 15));
        assert!(dir.is_transaction());
        assert_eq!(dir.type_name(), "transaction");
    }

    #[test]
    fn test_posting_display() {
        let posting = Posting::new("Assets:Checking", Amount::new(dec!(100.00), "USD"));
        let s = format!("{posting}");
        assert!(s.contains("Assets:Checking"));
        assert!(s.contains("100.00 USD"));
    }

    #[test]
    fn test_transaction_display() {
        let txn = Transaction::new(date(2024, 1, 15), "Test transaction")
            .with_payee("Test Payee")
            .with_synthesized_posting(Posting::new(
                "Expenses:Test",
                Amount::new(dec!(50.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Cash"));

        let s = format!("{txn}");
        assert!(s.contains("2024-01-15"));
        assert!(s.contains("Test Payee"));
        assert!(s.contains("Test transaction"));
    }

    #[test]
    fn test_directive_priority() {
        // Test that priorities are ordered correctly
        assert!(DirectivePriority::Open < DirectivePriority::Transaction);
        // Balance BEFORE Pad: a balance is checked at the start of the day,
        // so a same-date pad has nothing left to satisfy and is unused
        // (#2150). This assertion previously ran the other way.
        assert!(DirectivePriority::Balance < DirectivePriority::Pad);
        assert!(DirectivePriority::Balance < DirectivePriority::Transaction);
        assert!(DirectivePriority::Transaction < DirectivePriority::Document);
        assert!(DirectivePriority::Document < DirectivePriority::Close);
    }

    #[test]
    fn test_sort_directives_by_date() {
        let mut directives = vec![
            Directive::Transaction(Transaction::new(date(2024, 1, 15), "Third")),
            Directive::Transaction(Transaction::new(date(2024, 1, 1), "First")),
            Directive::Transaction(Transaction::new(date(2024, 1, 10), "Second")),
        ];

        sort_directives(&mut directives);

        assert_eq!(directives[0].date(), date(2024, 1, 1));
        assert_eq!(directives[1].date(), date(2024, 1, 10));
        assert_eq!(directives[2].date(), date(2024, 1, 15));
    }

    #[test]
    fn test_sort_directives_by_type_same_date() {
        // On the same date, open should come before transaction, transaction before close
        let mut directives = vec![
            Directive::Close(Close::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Transaction(Transaction::new(date(2024, 1, 1), "Payment")),
            Directive::Open(Open::new(date(2024, 1, 1), "Assets:Bank")),
            Directive::Balance(Balance::new(
                date(2024, 1, 1),
                "Assets:Bank",
                Amount::new(dec!(0), "USD"),
            )),
        ];

        sort_directives(&mut directives);

        assert_eq!(directives[0].type_name(), "open");
        assert_eq!(directives[1].type_name(), "balance");
        assert_eq!(directives[2].type_name(), "transaction");
        assert_eq!(directives[3].type_name(), "close");
    }

    #[test]
    fn same_date_event_and_custom_keep_file_order_among_transactions() {
        // #2576: beancount ranks `event` and `custom` with transactions
        // (`SORT_ORDER` default 0), so `lineno` decides. They used to rank
        // after notes and documents, and `custom` after `close`.
        let d = date(2024, 1, 1);
        let mut directives = vec![
            Directive::Custom(Custom::new(d, "fava-option")),
            Directive::Transaction(Transaction::new(d, "first")),
            Directive::Event(Event::new(d, "location", "Paris")),
            Directive::Close(Close::new(d, "Assets:Bank")),
            Directive::Transaction(Transaction::new(d, "second")),
            Directive::Document(Document::new(d, "Assets:Bank", "/x.pdf")),
            Directive::Custom(Custom::new(d, "budget")),
        ];

        sort_directives(&mut directives);

        let order: Vec<&str> = directives.iter().map(Directive::type_name).collect();
        assert_eq!(
            order,
            [
                "custom",
                "transaction",
                "event",
                "transaction",
                "custom",
                "document",
                "close"
            ],
            "event and custom keep their file position among same-date \
             transactions, ahead of document and close, as in beancount"
        );
    }

    #[test]
    fn same_date_commodity_note_query_and_price_keep_file_order_among_transactions() {
        // #2629: beancount ranks `commodity`, `note`, `query` and `price`
        // with transactions (`SORT_ORDER` default 0), so `lineno` decides.
        // `commodity` used to rank ahead of the date's balances, and `note`,
        // `query` and `price` after its transactions.
        let d = date(2024, 1, 1);
        let mut directives = vec![
            Directive::Price(Price::new(d, "AAPL", Amount::new(dec!(100), "USD"))),
            Directive::Transaction(Transaction::new(d, "first")),
            Directive::Commodity(Commodity::new(d, "AAPL")),
            Directive::Close(Close::new(d, "Assets:Bank")),
            Directive::Note(Note::new(d, "Assets:Bank", "n")),
            Directive::Balance(Balance::new(d, "Assets:Bank", Amount::new(dec!(0), "USD"))),
            Directive::Transaction(Transaction::new(d, "second")),
            Directive::Document(Document::new(d, "Assets:Bank", "/x.pdf")),
            Directive::Query(Query::new(d, "q", "SELECT 1")),
            Directive::Open(Open::new(d, "Assets:Bank")),
        ];

        sort_directives(&mut directives);

        let order: Vec<&str> = directives.iter().map(Directive::type_name).collect();
        assert_eq!(
            order,
            [
                "open",
                "balance",
                "price",
                "transaction",
                "commodity",
                "note",
                "transaction",
                "query",
                "document",
                "close"
            ],
            "commodity, note, query and price keep their file position among \
             same-date transactions, after open and balance and ahead of \
             document and close, as in beancount"
        );
    }

    #[test]
    fn test_sort_directives_balance_before_pad() {
        // A balance is checked at the START of its day, so it precedes a
        // same-date pad -- and that is exactly why such a pad has nothing left
        // to satisfy and is reported unused (#2150).
        //
        // This test asserted the reverse, down to its name. Under that order a
        // pad and the balance it targets on one date synthesized a padding
        // transaction beancount does not: on the issue's fixture beancount
        // reports 40.00 USD for the account and we reported 100.00.
        let mut directives = vec![
            Directive::Balance(Balance::new(
                date(2024, 1, 1),
                "Assets:Bank",
                Amount::new(dec!(1000), "USD"),
            )),
            Directive::Pad(Pad::new(
                date(2024, 1, 1),
                "Assets:Bank",
                "Equity:Opening-Balances",
            )),
        ];

        sort_directives(&mut directives);

        assert_eq!(directives[0].type_name(), "balance");
        assert_eq!(directives[1].type_name(), "pad");
    }

    #[test]
    fn same_date_directives_sort_in_file_order() {
        // #2093 / #841. These two are the transactions from #841: the
        // "Transfer Received" that looks like a reduction is written before
        // the "Transfer Sent" that creates the lot.
        //
        // The sort deliberately does NOT float the augmentation ahead. Python
        // books same-date entries by `lineno`, and reordering them changes
        // which lots an ambiguous match can see (#2093). #841's ledger is
        // handled by `Inventory::is_booking_reduction` instead: with
        // `Assets:Transit` empty, the -11.11 posting is an augmentation that
        // opens a negative lot, and "Transfer Sent" closes it.
        let looks_like_a_reduction = Directive::Transaction(
            Transaction::new(date(2024, 9, 1), "Transfer Received")
                .with_synthesized_posting(
                    Posting::new("Assets:AccountB", Amount::new(dec!(11.11), "USD")).with_cost(
                        CostSpec::empty()
                            .with_number(crate::CostNumber::PerUnit { value: dec!(0.90) })
                            .with_currency("EUR"),
                    ),
                )
                .with_synthesized_posting(
                    Posting::new("Assets:Transit", Amount::new(dec!(-11.11), "USD")).with_cost(
                        CostSpec::empty()
                            .with_number(crate::CostNumber::PerUnit { value: dec!(0.90) })
                            .with_currency("EUR"),
                    ),
                ),
        );

        let augmentation = Directive::Transaction(
            Transaction::new(date(2024, 9, 1), "Transfer Sent")
                .with_synthesized_posting(Posting::new(
                    "Assets:AccountA",
                    Amount::new(dec!(-10.00), "EUR"),
                ))
                .with_synthesized_posting(
                    Posting::new("Assets:Transit", Amount::new(dec!(11.11), "USD")).with_cost(
                        CostSpec::empty()
                            .with_number(crate::CostNumber::PerUnit { value: dec!(0.90) })
                            .with_currency("EUR"),
                    ),
                ),
        );

        let mut directives = vec![looks_like_a_reduction, augmentation];
        sort_directives(&mut directives);

        let narrations: Vec<&str> = directives
            .iter()
            .map(|d| match d {
                Directive::Transaction(t) => t.narration.as_str(),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            narrations,
            vec!["Transfer Received", "Transfer Sent"],
            "same-date directives must keep file order; floating augmentations \
             ahead of reductions is what #2093 reported"
        );
    }

    #[test]
    fn test_transaction_flags() {
        let make_txn = |flag: char| Transaction::new(date(2024, 1, 15), "Test").with_flag(flag);

        // Standard flags
        assert!(make_txn('*').is_complete());
        assert!(make_txn('!').is_incomplete());
        assert!(make_txn('!').is_pending());

        // Extended flags
        assert!(make_txn('S').is_summarization());
        assert!(make_txn('T').is_transfer());
        assert!(make_txn('C').is_conversion());
        assert!(make_txn('U').is_unrealized());
        assert!(make_txn('R').is_return());
        assert!(make_txn('M').is_merge());
        assert!(make_txn('#').is_bookmarked());
        assert!(make_txn('?').needs_investigation());

        // Negative cases
        assert!(!make_txn('*').is_pending());
        assert!(!make_txn('!').is_complete());
    }

    #[test]
    fn test_is_valid_flag() {
        // Valid flags
        for flag in [
            '*', '!', 'P', 'S', 'T', 'C', 'U', 'R', 'M', '#', '?', '%', '&',
        ] {
            assert!(
                Transaction::is_valid_flag(flag),
                "Flag '{flag}' should be valid"
            );
        }

        // Invalid flags
        for flag in ['x', 'X', '0', ' ', 'a', 'Z'] {
            assert!(
                !Transaction::is_valid_flag(flag),
                "Flag '{flag}' should be invalid"
            );
        }
    }

    #[test]
    fn test_transaction_display_includes_metadata() {
        let mut meta = Metadata::default();
        meta.insert(
            "document".to_string(),
            MetaValue::String("myfile.pdf".to_string()),
        );

        let txn = Transaction {
            date: date(2026, 2, 23),
            flag: '*',
            payee: None,
            narration: "Example".into(),
            extras: crate::TransactionExtras::new(),
            meta: meta.into(),
            postings: vec![
                crate::Spanned::synthesized(Posting::new(
                    "Assets:Bank",
                    Amount::new(dec!(-2), "USD"),
                )),
                crate::Spanned::synthesized(Posting::auto("Expenses:Example")),
            ],
        };

        let output = txn.to_string();
        assert!(
            output.contains("document: \"myfile.pdf\""),
            "Transaction Display should include metadata: {output}"
        );
        assert!(
            output.contains("Assets:Bank"),
            "Transaction Display should include postings: {output}"
        );
    }

    #[test]
    fn test_posting_display_includes_metadata() {
        let mut meta = Metadata::default();
        meta.insert(
            "category".to_string(),
            MetaValue::String("groceries".to_string()),
        );

        let posting = Posting {
            account: "Expenses:Food".into(),
            units: Some(IncompleteAmount::Complete(Amount::new(dec!(50), "USD"))),
            cost: None,
            price: None,
            flag: None,
            meta: meta.into(),
            comments: crate::PostingComments::new(),
            booking: Default::default(),
            solved: SolvedNumbers::NONE,
        };

        let output = posting.to_string();
        assert!(
            output.contains("category: \"groceries\""),
            "Posting Display should include metadata: {output}"
        );
    }

    #[test]
    fn test_directive_display() {
        // Test that Directive enum delegates to inner type's Display
        let txn = Transaction::new(date(2024, 1, 15), "Test transaction");
        let dir = Directive::Transaction(txn.clone());

        // Directive::Display should produce same output as Transaction::Display
        assert_eq!(format!("{dir}"), format!("{txn}"));

        // Test other directive types
        let open = Open::new(date(2024, 1, 1), "Assets:Bank");
        let dir_open = Directive::Open(open.clone());
        assert_eq!(format!("{dir_open}"), format!("{open}"));

        let balance = Balance::new(
            date(2024, 1, 1),
            "Assets:Bank",
            Amount::new(dec!(100), "USD"),
        );
        let dir_balance = Directive::Balance(balance.clone());
        assert_eq!(format!("{dir_balance}"), format!("{balance}"));
    }

    // ----- parse_precision_meta (issue #991) ---------------------------------

    #[test]
    fn parse_precision_meta_accepts_non_negative_integers() {
        // `precision: 2` parses as `Int`; `precision: 2.0` as `Number`. Both
        // must validate identically.
        assert_eq!(parse_precision_meta(&MetaValue::Int(0)), Ok(0));
        assert_eq!(parse_precision_meta(&MetaValue::Int(2)), Ok(2));
        assert_eq!(parse_precision_meta(&MetaValue::Int(28)), Ok(28));
        assert_eq!(parse_precision_meta(&MetaValue::Number(dec!(0))), Ok(0));
        assert_eq!(parse_precision_meta(&MetaValue::Number(dec!(2))), Ok(2));
        assert_eq!(parse_precision_meta(&MetaValue::Number(dec!(28))), Ok(28));
        // Integer-valued decimals (e.g. `precision: 2.0` in source) must
        // round-trip the same as `precision: 2` — the parser will produce
        // `Number(dec!(2.0))` for the dotted form.
        assert_eq!(parse_precision_meta(&MetaValue::Number(dec!(2.0))), Ok(2));
        assert_eq!(parse_precision_meta(&MetaValue::Number(dec!(0.000))), Ok(0));
    }

    #[test]
    fn parse_precision_meta_rejects_negatives() {
        let err = parse_precision_meta(&MetaValue::Number(dec!(-1))).unwrap_err();
        assert!(err.contains("non-negative"), "got: {err}");
        let err = parse_precision_meta(&MetaValue::Int(-1)).unwrap_err();
        assert!(err.contains("non-negative"), "got: {err}");
    }

    #[test]
    fn parse_precision_meta_rejects_fractional() {
        let err = parse_precision_meta(&MetaValue::Number(dec!(2.5))).unwrap_err();
        assert!(err.contains("integer"), "got: {err}");
    }

    #[test]
    fn parse_precision_meta_rejects_overflow() {
        // 2^33 — out of u32 range.
        let err = parse_precision_meta(&MetaValue::Number(dec!(8589934592))).unwrap_err();
        assert!(err.contains("exceeds"), "got: {err}");
        let err = parse_precision_meta(&MetaValue::Int(8_589_934_592)).unwrap_err();
        assert!(err.contains("exceeds"), "got: {err}");
    }

    #[test]
    fn meta_value_int_display_and_kind() {
        assert_eq!(MetaValue::Int(42).to_string(), "42");
        assert_eq!(MetaValue::Int(-7).to_string(), "-7");
        assert_eq!(
            crate::format::format_meta_value(
                &MetaValue::Int(42),
                &crate::format::FormatConfig::default()
            ),
            "42"
        );
        assert_eq!(meta_value_kind(&MetaValue::Int(0)), "int");
    }

    #[test]
    fn parse_precision_meta_rejects_non_number_variants() {
        // Cover every non-Number `MetaValue` variant so the kind-labeling
        // arms in `meta_value_kind` are all exercised. Each error message
        // names the kind ("string value", "bool value", etc.) so users
        // see what they actually wrote.
        use crate::Amount;
        use rust_decimal_macros::dec;
        let cases = [
            (MetaValue::String("2".into()), "string"),
            (MetaValue::Account("Assets:Cash".into()), "account"),
            (MetaValue::Currency("USD".into()), "currency"),
            (MetaValue::Tag("foo".into()), "tag"),
            (MetaValue::Link("bar".into()), "link"),
            (MetaValue::Date(date(2024, 1, 1)), "date"),
            (MetaValue::Bool(true), "bool"),
            (MetaValue::Amount(Amount::new(dec!(2), "USD")), "amount"),
            (MetaValue::None, "none"),
        ];
        for (case, kind) in cases {
            let err = match parse_precision_meta(&case) {
                Ok(_) => panic!("should have rejected {case:?}"),
                Err(e) => e,
            };
            assert!(
                err.contains(kind),
                "error for {case:?} should mention kind {kind:?}, got: {err}"
            );
        }
    }

    /// Beancount's `entry_sortkey` ranks a `pad` with the transactions, so a
    /// same-date `note` written above it comes first, where the booking
    /// order puts the `pad` first; `open`, `balance`, `document` and
    /// `close` keep their places on either key.
    #[test]
    fn test_beancount_entry_sort_key_ranks_a_pad_by_its_place() {
        let day = crate::naive_date(2024, 1, 2).unwrap();
        let note = Directive::Note(Note::new(day, "Assets:A", "n"));
        let pad = Directive::Pad(Pad::new(day, "Assets:A", "Equity:O"));
        let open = Directive::Open(Open::new(day, "Assets:A"));
        let balance = Directive::Balance(Balance::new(
            day,
            "Assets:A",
            crate::Amount::new(rust_decimal::Decimal::ONE, "USD"),
        ));
        let close = Directive::Close(Close::new(day, "Assets:A"));
        assert!(booking_sort_key(&pad) < booking_sort_key(&note));
        assert!(beancount_entry_sort_key(&note, 1) < beancount_entry_sort_key(&pad, 2));
        assert!(beancount_entry_sort_key(&pad, 1) < beancount_entry_sort_key(&note, 2));
        assert!(beancount_entry_sort_key(&open, 9) < beancount_entry_sort_key(&balance, 1));
        assert!(beancount_entry_sort_key(&balance, 9) < beancount_entry_sort_key(&note, 1));
        assert!(beancount_entry_sort_key(&note, 9) < beancount_entry_sort_key(&close, 1));
    }
}
