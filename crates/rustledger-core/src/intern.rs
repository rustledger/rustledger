//! String interning for accounts and currencies.
//!
//! String interning reduces memory usage by storing each unique string once
//! and using references to that single copy. This is especially useful for
//! account names and currencies which appear repeatedly throughout a ledger.
//!
//! # Example
//!
//! ```
//! use rustledger_core::intern::StringInterner;
//!
//! let mut interner = StringInterner::new();
//!
//! let s1 = interner.intern("Expenses:Food");
//! let s2 = interner.intern("Expenses:Food");
//! let s3 = interner.intern("Assets:Bank");
//!
//! // s1 and s2 point to the same string
//! assert!(std::ptr::eq(s1.as_str().as_ptr(), s2.as_str().as_ptr()));
//!
//! // s3 is different
//! assert!(!std::ptr::eq(s1.as_str().as_ptr(), s3.as_str().as_ptr()));
//! ```

use rustc_hash::FxHashSet;
use std::sync::Arc;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// An interned string reference.
///
/// This is a thin wrapper around `Arc<str>` that provides cheap cloning
/// and comparison. Two `InternedStr` values with the same content will
/// share the same underlying memory.
#[derive(Debug, Clone, Eq)]
pub struct InternedStr(Arc<str>);

// rkyv support: use AsString wrapper to serialize as String
#[cfg(feature = "rkyv")]
pub use rkyv_impl::AsInternedStr;

/// Type alias for rkyv wrapper for `Option<InternedStr>`.
/// Use: `#[rkyv(with = rkyv::with::Map<AsInternedStr>)]`
#[cfg(feature = "rkyv")]
pub type AsOptionInternedStr = rkyv::with::Map<AsInternedStr>;

/// Type alias for rkyv wrapper for `Vec<InternedStr>`.
/// Use: `#[rkyv(with = rkyv::with::Map<AsInternedStr>)]`
#[cfg(feature = "rkyv")]
pub type AsVecInternedStr = rkyv::with::Map<AsInternedStr>;

/// A [`StringInterner`] installed for the duration of a deserialization.
///
/// `InternedStr` fields built while it is in scope share one `Arc<str>` per
/// distinct string, rather than being deduplicated by a second pass
/// afterwards.
///
/// The cache-hit path used to do both halves of that: rkyv handed every
/// occurrence its own fresh `Arc` (40,015 of them for a ledger with a few
/// dozen distinct strings), and `reintern_directives` then walked every
/// directive again to collapse them. Interning on the way in makes the walk
/// unnecessary — it establishes exactly the postcondition that pass exists to
/// guarantee, that equal strings share a pointer.
///
/// Scoped rather than process-wide on purpose: an interner that outlives the
/// call would accumulate every distinct payee and narration a long-running
/// LSP or FFI host had ever seen, and this crate already offers explicit
/// [`StringInterner`] / [`AccountInterner`] for callers that want to own one.
/// The table here is dropped with the guard; the `Arc`s it handed out live on
/// in the deserialized values, which is the whole point.
///
/// Nesting is safe: an inner scope observes that one is already installed,
/// leaves it in place, and is a no-op on drop, so the outer scope keeps
/// interning through to its own end.
#[cfg(feature = "rkyv")]
#[must_use = "the interner is uninstalled as soon as the guard drops"]
pub struct InternScope {
    /// Whether THIS guard installed the interner and so must remove it.
    installed: bool,
}

#[cfg(feature = "rkyv")]
thread_local! {
    static SCOPED_INTERNER: std::cell::RefCell<Option<StringInterner>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(feature = "rkyv")]
impl InternScope {
    /// Install an interner for this thread until the returned guard drops.
    pub fn new() -> Self {
        let installed = SCOPED_INTERNER.with(|cell| {
            let mut slot = cell.borrow_mut();
            if slot.is_some() {
                false
            } else {
                *slot = Some(StringInterner::with_capacity(1024));
                true
            }
        });
        Self { installed }
    }
}

#[cfg(feature = "rkyv")]
impl Default for InternScope {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "rkyv")]
impl Drop for InternScope {
    fn drop(&mut self) {
        if self.installed {
            SCOPED_INTERNER.with(|cell| {
                *cell.borrow_mut() = None;
            });
        }
    }
}

/// Intern `s` through the active [`InternScope`], or `None` if none is
/// installed.
#[cfg(feature = "rkyv")]
fn intern_scoped(s: &str) -> Option<InternedStr> {
    SCOPED_INTERNER.with(|cell| {
        // `try_borrow_mut` rather than `borrow_mut`: interning must never
        // panic on a path that is only an optimization. A reentrant call
        // cannot happen through `deserialize_with` today, and if one ever
        // does it falls back to an un-shared `Arc` instead of aborting a
        // load.
        cell.try_borrow_mut()
            .ok()?
            .as_mut()
            .map(|interner| interner.intern(s))
    })
}

#[cfg(feature = "rkyv")]
mod rkyv_impl {
    use super::InternedStr;
    use rkyv::Place;
    use rkyv::rancor::Fallible;
    use rkyv::string::ArchivedString;
    use rkyv::with::{ArchiveWith, DeserializeWith, SerializeWith};

    /// Wrapper to serialize `InternedStr` as String with rkyv.
    /// Use with `#[rkyv(with = AsInternedStr)]` on `InternedStr` fields.
    pub struct AsInternedStr;

    impl ArchiveWith<InternedStr> for AsInternedStr {
        type Archived = ArchivedString;
        type Resolver = rkyv::string::StringResolver;

        fn resolve_with(field: &InternedStr, resolver: Self::Resolver, out: Place<Self::Archived>) {
            ArchivedString::resolve_from_str(field.as_str(), resolver, out);
        }
    }

    impl<S> SerializeWith<InternedStr, S> for AsInternedStr
    where
        S: Fallible + rkyv::ser::Writer + rkyv::ser::Allocator + ?Sized,
        S::Error: rkyv::rancor::Source,
    {
        fn serialize_with(
            field: &InternedStr,
            serializer: &mut S,
        ) -> Result<Self::Resolver, S::Error> {
            ArchivedString::serialize_from_str(field.as_str(), serializer)
        }
    }

    impl<D> DeserializeWith<ArchivedString, InternedStr, D> for AsInternedStr
    where
        D: Fallible + ?Sized,
    {
        fn deserialize_with(
            field: &ArchivedString,
            _deserializer: &mut D,
        ) -> Result<InternedStr, D::Error> {
            // rkyv's deserializer carries no interner, so the sharing comes
            // from an `InternScope` the caller installed. Without one this is
            // the old behavior: a fresh `Arc` per occurrence.
            let s = field.as_str();
            Ok(super::intern_scoped(s).unwrap_or_else(|| InternedStr::new(s)))
        }
    }
}

impl Serialize for InternedStr {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for InternedStr {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        Ok(Self::new(s))
    }
}

impl PartialOrd for InternedStr {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for InternedStr {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

impl InternedStr {
    /// Create a new interned string (without using an interner).
    /// Prefer using `StringInterner::intern` for deduplication.
    pub fn new(s: impl Into<Arc<str>>) -> Self {
        Self(s.into())
    }

    /// Get the string slice.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Check if two interned strings share the same allocation.
    /// This is O(1) pointer comparison.
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl PartialEq for InternedStr {
    fn eq(&self, other: &Self) -> bool {
        // Fast path: pointer comparison
        if Arc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        // Slow path: string comparison
        self.0 == other.0
    }
}

impl std::hash::Hash for InternedStr {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl std::fmt::Display for InternedStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl AsRef<str> for InternedStr {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl std::ops::Deref for InternedStr {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl From<&str> for InternedStr {
    fn from(s: &str) -> Self {
        Self::new(s)
    }
}

impl From<String> for InternedStr {
    fn from(s: String) -> Self {
        Self::new(s)
    }
}

impl From<&String> for InternedStr {
    fn from(s: &String) -> Self {
        Self::new(s.as_str())
    }
}

impl From<&Self> for InternedStr {
    fn from(s: &Self) -> Self {
        s.clone()
    }
}

impl PartialEq<str> for InternedStr {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for InternedStr {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<String> for InternedStr {
    fn eq(&self, other: &String) -> bool {
        self.as_str() == other
    }
}

impl Default for InternedStr {
    fn default() -> Self {
        Self::new("")
    }
}

impl std::borrow::Borrow<str> for InternedStr {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

/// A string interner that deduplicates strings.
///
/// This is useful for reducing memory usage when many strings with the
/// same content are created, such as account names and currencies in
/// a large ledger.
#[derive(Debug, Default)]
pub struct StringInterner {
    /// Set of all interned strings.
    strings: FxHashSet<Arc<str>>,
}

impl StringInterner {
    /// Create a new empty interner.
    pub fn new() -> Self {
        Self {
            strings: FxHashSet::default(),
        }
    }

    /// Create an interner with pre-allocated capacity.
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            strings: FxHashSet::with_capacity_and_hasher(capacity, Default::default()),
        }
    }

    /// Intern a string.
    ///
    /// If the string already exists in the interner, returns a reference
    /// to the existing copy. Otherwise, stores the string and returns
    /// a reference to the new copy.
    pub fn intern(&mut self, s: &str) -> InternedStr {
        self.intern_with_status(s).0
    }

    /// Intern a string, also returning whether it was newly inserted.
    ///
    /// Equivalent to [`Self::intern`] but exposes the insertion bit
    /// without a second hash lookup. Useful for dedup-counting passes
    /// (see `rustledger_loader::dedup`) that previously called
    /// `contains` then `intern` — a redundant double lookup. Returns
    /// `(interned, was_new)`.
    pub fn intern_with_status(&mut self, s: &str) -> (InternedStr, bool) {
        if let Some(existing) = self.strings.get(s) {
            (InternedStr(existing.clone()), false)
        } else {
            let arc: Arc<str> = s.into();
            self.strings.insert(arc.clone());
            (InternedStr(arc), true)
        }
    }

    /// Intern `s` where it stands, returning whether its string was new.
    ///
    /// A string already interned re-points `s` at the shared copy, as
    /// [`Self::intern_with_status`] does. A new one is interned as `s`'s own
    /// allocation, which `s` keeps: [`Self::intern_with_status`] takes a
    /// `&str`, so it allocates a copy for the table and the caller then drops
    /// the original, an allocation and a free per distinct string for the
    /// same result (a re-interning walk over a fresh parse, where every
    /// string is its own allocation, paid it for every payee and narration).
    pub fn intern_in_place(&mut self, s: &mut InternedStr) -> bool {
        if let Some(existing) = self.strings.get(s.as_str()) {
            if !Arc::ptr_eq(existing, &s.0) {
                s.0 = existing.clone();
            }
            false
        } else {
            self.strings.insert(s.0.clone());
            true
        }
    }

    /// Intern a string, taking ownership.
    pub fn intern_string(&mut self, s: String) -> InternedStr {
        if let Some(existing) = self.strings.get(s.as_str()) {
            InternedStr(existing.clone())
        } else {
            let arc: Arc<str> = s.into();
            self.strings.insert(arc.clone());
            InternedStr(arc)
        }
    }

    /// The interned copy of `s`, if there is one. Interns nothing.
    pub fn get(&self, s: &str) -> Option<InternedStr> {
        self.strings
            .get(s)
            .map(|existing| InternedStr(existing.clone()))
    }

    /// Check if a string is already interned.
    pub fn contains(&self, s: &str) -> bool {
        self.strings.contains(s)
    }

    /// Get the number of unique strings.
    pub fn len(&self) -> usize {
        self.strings.len()
    }

    /// Check if the interner is empty.
    pub fn is_empty(&self) -> bool {
        self.strings.is_empty()
    }

    /// Get an iterator over all interned strings.
    pub fn iter(&self) -> impl Iterator<Item = &str> {
        self.strings.iter().map(std::convert::AsRef::as_ref)
    }

    /// Clear all interned strings.
    pub fn clear(&mut self) {
        self.strings.clear();
    }
}

/// A specialized interner for account names.
///
/// Account names follow a specific pattern (Type:Component:Component)
/// and this interner can provide additional functionality like
/// extracting components.
#[derive(Debug, Default)]
pub struct AccountInterner {
    interner: StringInterner,
}

impl AccountInterner {
    /// Create a new account interner.
    pub fn new() -> Self {
        Self {
            interner: StringInterner::new(),
        }
    }

    /// Intern an account name.
    pub fn intern(&mut self, account: &str) -> InternedStr {
        self.interner.intern(account)
    }

    /// Get the number of unique accounts.
    pub fn len(&self) -> usize {
        self.interner.len()
    }

    /// Check if empty.
    pub fn is_empty(&self) -> bool {
        self.interner.is_empty()
    }

    /// Get all interned accounts.
    pub fn accounts(&self) -> impl Iterator<Item = &str> {
        self.interner.iter()
    }

    /// Get accounts matching a prefix.
    pub fn accounts_with_prefix<'a>(&'a self, prefix: &'a str) -> impl Iterator<Item = &'a str> {
        self.interner.iter().filter(move |s| s.starts_with(prefix))
    }
}

/// A specialized interner for currency codes.
///
/// Currency codes are typically short (3-4 characters) and uppercase.
#[derive(Debug, Default)]
pub struct CurrencyInterner {
    interner: StringInterner,
}

impl CurrencyInterner {
    /// Create a new currency interner.
    pub fn new() -> Self {
        Self {
            interner: StringInterner::new(),
        }
    }

    /// Intern a currency code.
    pub fn intern(&mut self, currency: &str) -> InternedStr {
        self.interner.intern(currency)
    }

    /// Get the number of unique currencies.
    pub fn len(&self) -> usize {
        self.interner.len()
    }

    /// Check if empty.
    pub fn is_empty(&self) -> bool {
        self.interner.is_empty()
    }

    /// Get all interned currencies.
    pub fn currencies(&self) -> impl Iterator<Item = &str> {
        self.interner.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // #2365: until this test, the only coverage of the code below lived in
    // `rustledger-booking`, which `cargo mutants --package rustledger-core`
    // never runs, so the mutation gate reported it untested.

    /// A new string is interned as its own allocation; a later equal one is
    /// re-pointed at it; one already shared is left as it is. Same answers as
    /// `intern_with_status`.
    #[test]
    fn test_intern_in_place_keeps_a_new_strings_allocation() {
        let mut interner = StringInterner::new();
        let mut first = InternedStr::new("Assets:Cash");
        let original = first.clone();
        assert!(interner.intern_in_place(&mut first));
        assert!(first.ptr_eq(&original));
        assert_eq!(interner.len(), 1);

        let mut second = InternedStr::new("Assets:Cash");
        assert!(!second.ptr_eq(&original));
        assert!(!interner.intern_in_place(&mut second));
        assert!(second.ptr_eq(&original));
        assert!(!interner.intern_in_place(&mut second));
        assert!(second.ptr_eq(&original));

        let (shared, was_new) = interner.intern_with_status("Assets:Cash");
        assert!(!was_new);
        assert!(shared.ptr_eq(&original));
        let mut other = InternedStr::new("Assets:Bank");
        assert!(interner.intern_in_place(&mut other));
        assert_eq!(interner.len(), 2);
        assert_eq!(other.as_str(), "Assets:Bank");
    }

    #[test]
    fn interned_str_exposes_its_contents_through_as_ref() {
        let s = InternedStr::new("Assets:Cash");
        let r: &str = s.as_ref();
        assert_eq!(r, "Assets:Cash");
    }

    #[test]
    fn interned_str_from_a_string_ref_keeps_the_contents() {
        let owned = String::from("USD");
        let s = InternedStr::from(&owned);
        assert_eq!(s.as_str(), "USD");
    }

    #[test]
    fn test_interned_str_equality() {
        let s1 = InternedStr::new("hello");
        let s2 = InternedStr::new("hello");
        let s3 = InternedStr::new("world");

        assert_eq!(s1, s2);
        assert_ne!(s1, s3);
        assert_eq!(s1, "hello");
        assert_eq!(s1, "hello".to_string());
    }

    #[test]
    fn test_interner_deduplication() {
        let mut interner = StringInterner::new();

        let s1 = interner.intern("Expenses:Food");
        let s2 = interner.intern("Expenses:Food");
        let s3 = interner.intern("Assets:Bank");

        // s1 and s2 should share the same allocation
        assert!(s1.ptr_eq(&s2));

        // s3 is different
        assert!(!s1.ptr_eq(&s3));

        // Only 2 unique strings
        assert_eq!(interner.len(), 2);
    }

    #[test]
    fn test_interner_contains() {
        let mut interner = StringInterner::new();

        interner.intern("hello");

        assert!(interner.contains("hello"));
        assert!(!interner.contains("world"));
    }

    #[test]
    fn test_account_interner() {
        let mut interner = AccountInterner::new();

        interner.intern("Expenses:Food:Coffee");
        interner.intern("Expenses:Food:Groceries");
        interner.intern("Assets:Bank:Checking");

        assert_eq!(interner.len(), 3);

        assert_eq!(interner.accounts_with_prefix("Expenses:").count(), 2);
    }

    #[test]
    fn test_currency_interner() {
        let mut interner = CurrencyInterner::new();

        let usd1 = interner.intern("USD");
        let usd2 = interner.intern("USD");
        let eur = interner.intern("EUR");

        assert!(usd1.ptr_eq(&usd2));
        assert!(!usd1.ptr_eq(&eur));
        assert_eq!(interner.len(), 2);
    }

    #[test]
    fn test_interned_str_hash() {
        use std::collections::HashMap;

        let s1 = InternedStr::new("key");
        let s2 = InternedStr::new("key");

        let mut map = HashMap::new();
        map.insert(s1, 1);

        // s2 should find the same entry as s1
        assert_eq!(map.get(&s2), Some(&1));
    }
}

// rkyv wrapper for rust_decimal::Decimal - serialize as fixed 16 bytes
#[cfg(feature = "rkyv")]
pub use rkyv_decimal::AsDecimal;

#[cfg(feature = "rkyv")]
mod rkyv_decimal {
    use rkyv::Place;
    use rkyv::rancor::Fallible;
    use rkyv::with::{ArchiveWith, DeserializeWith, SerializeWith};
    use rust_decimal::Decimal;

    /// Wrapper to serialize `Decimal` as fixed 16-byte binary with rkyv.
    /// This is more compact and faster than string serialization.
    pub struct AsDecimal;

    impl ArchiveWith<Decimal> for AsDecimal {
        type Archived = [u8; 16];
        type Resolver = [(); 16];

        fn resolve_with(field: &Decimal, resolver: Self::Resolver, out: Place<Self::Archived>) {
            let bytes = field.serialize();
            // Use rkyv's Archive impl for [u8; 16] which handles this safely
            rkyv::Archive::resolve(&bytes, resolver, out);
        }
    }

    impl<S> SerializeWith<Decimal, S> for AsDecimal
    where
        S: Fallible + ?Sized,
    {
        fn serialize_with(
            _field: &Decimal,
            _serializer: &mut S,
        ) -> Result<Self::Resolver, S::Error> {
            // No extra serialization needed - data is inlined
            Ok([(); 16])
        }
    }

    impl<D> DeserializeWith<[u8; 16], Decimal, D> for AsDecimal
    where
        D: Fallible + ?Sized,
    {
        fn deserialize_with(field: &[u8; 16], _deserializer: &mut D) -> Result<Decimal, D::Error> {
            Ok(Decimal::deserialize(*field))
        }
    }
}

// rkyv wrapper for jiff::civil::Date (re-exported as NaiveDate) - serialize
// as i32 (days since Unix epoch). 4 bytes instead of 10+ for ISO string.
#[cfg(feature = "rkyv")]
pub use rkyv_date::AsNaiveDate;

#[cfg(feature = "rkyv")]
mod rkyv_date {
    use crate::NaiveDate;
    use rkyv::Place;
    use rkyv::rancor::Fallible;
    use rkyv::with::{ArchiveWith, DeserializeWith, SerializeWith};

    /// Wrapper to serialize `NaiveDate` as i32 (days since Unix epoch) with rkyv.
    /// This is 4 bytes instead of 10+ for string, and faster to serialize.
    pub struct AsNaiveDate;

    const UNIX_EPOCH: NaiveDate = jiff::civil::date(1970, 1, 1);

    impl ArchiveWith<NaiveDate> for AsNaiveDate {
        type Archived = rkyv::Archived<i32>;
        type Resolver = ();

        fn resolve_with(field: &NaiveDate, _resolver: Self::Resolver, out: Place<Self::Archived>) {
            let days = field.since(UNIX_EPOCH).unwrap_or_default().get_days();
            rkyv::Archive::resolve(&days, (), out);
        }
    }

    impl<S> SerializeWith<NaiveDate, S> for AsNaiveDate
    where
        S: Fallible + ?Sized,
    {
        fn serialize_with(
            _field: &NaiveDate,
            _serializer: &mut S,
        ) -> Result<Self::Resolver, S::Error> {
            Ok(())
        }
    }

    impl<D> DeserializeWith<rkyv::Archived<i32>, NaiveDate, D> for AsNaiveDate
    where
        D: Fallible + ?Sized,
    {
        fn deserialize_with(
            field: &rkyv::Archived<i32>,
            _deserializer: &mut D,
        ) -> Result<NaiveDate, D::Error> {
            let days = field.to_native();
            Ok(UNIX_EPOCH
                .checked_add(jiff::Span::new().days(i64::from(days)))
                .expect("valid date"))
        }
    }
}
