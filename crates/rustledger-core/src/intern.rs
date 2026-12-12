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

/// Archive `InternedStr`s as indices into one table of distinct strings.
///
/// Every `InternedStr` field archives as a `u32`: the index of its string in a
/// table archived once beside the value ([`StringTable`]). The load cache used
/// to archive each occurrence as its own string, so an account named on 50,000
/// postings was written, validated as UTF-8 and hashed into an interner 50,000
/// times on every cache hit; that interning alone was a quarter of a warm
/// `rledger check`. Now each distinct string is read once, into one `Arc`, and
/// every occurrence is a bounds-checked index and a reference-count increment.
/// Equal strings still share one allocation, the postcondition the cache-hit
/// path relies on in place of a re-interning walk.
///
/// The table is per-thread state, installed for the duration of one
/// serialization ([`serialize_with_string_table`]) or deserialization
/// ([`deserialize_with_string_table`]), because rkyv's serializer and
/// deserializer carry no context of their own. Outside those scopes an
/// `InternedStr` neither serializes nor deserializes: each fails with a
/// [`StringTableError`] rather than writing an index into a table nobody keeps.
///
/// The value archived must hold a [`StringTable`] field AFTER every field
/// that holds an `InternedStr`: rkyv serializes a struct's fields in
/// declaration order, and the table is complete only once they are written.
#[cfg(feature = "rkyv")]
pub use rkyv_impl::{
    ArchivedStringTable, ArchivedWithStringTable, AsInternedStr, RestoredStrings, StringTable,
    StringTableError, StringTableScope, WithStringTable, deserialize_with_string_table,
    from_bytes_with_string_table, serialize_with_string_table, to_bytes_with_string_table,
};

/// Type alias for rkyv wrapper for `Option<InternedStr>`.
/// Use: `#[rkyv(with = rkyv::with::Map<AsInternedStr>)]`
#[cfg(feature = "rkyv")]
pub type AsOptionInternedStr = rkyv::with::Map<AsInternedStr>;

/// Type alias for rkyv wrapper for `Vec<InternedStr>`.
/// Use: `#[rkyv(with = rkyv::with::Map<AsInternedStr>)]`
#[cfg(feature = "rkyv")]
pub type AsVecInternedStr = rkyv::with::Map<AsInternedStr>;

#[cfg(feature = "rkyv")]
mod rkyv_impl {
    use super::InternedStr;
    use rkyv::Place;
    use rkyv::rancor::{Fallible, Source};
    use rkyv::string::{ArchivedString, StringResolver};
    use rkyv::vec::{ArchivedVec, VecResolver};
    use rkyv::with::{ArchiveWith, DeserializeWith, SerializeWith};
    use rkyv::{Archive, Archived, Serialize};
    use rustc_hash::FxHashMap;
    use std::cell::RefCell;
    use std::sync::Arc;

    /// The archived form of a [`StringTable`]: the distinct strings, in index
    /// order.
    pub type ArchivedStringTable = ArchivedVec<ArchivedString>;

    /// Why an `InternedStr` could not be archived or restored.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum StringTableError {
        /// Serialized outside [`serialize_with_string_table`], or after the
        /// scope's [`StringTable`] had already been written.
        NoWriter,
        /// Deserialized outside [`deserialize_with_string_table`].
        NoReader,
        /// An archived index past the end of the table: a damaged archive.
        IndexOutOfRange(u32),
        /// More distinct strings than a `u32` index can name.
        TooManyStrings,
    }

    impl std::fmt::Display for StringTableError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Self::NoWriter => {
                    f.write_str("an InternedStr was serialized outside a string-table scope")
                }
                Self::NoReader => {
                    f.write_str("an InternedStr was deserialized outside a string-table scope")
                }
                Self::IndexOutOfRange(index) => {
                    write!(
                        f,
                        "string index {index} is outside the archive's string table"
                    )
                }
                Self::TooManyStrings => {
                    f.write_str("more distinct strings than a string table can index")
                }
            }
        }
    }

    impl std::error::Error for StringTableError {}

    /// The table being built while a value is serialized.
    #[derive(Default)]
    struct Writer {
        /// Index by the string's allocation. Strings interned together share
        /// one, so this answers almost every lookup without hashing the text.
        /// Every key's `Arc` is held by `strings` or `aliases` until the scope
        /// ends, so no address is freed and reused for other text meanwhile.
        by_ptr: FxHashMap<usize, u32>,
        /// Index by text, for equal strings in distinct allocations (two files
        /// parse with two interners), so the table holds each text once and
        /// the restored strings share one `Arc` per text.
        by_text: FxHashMap<InternedStr, u32>,
        /// The distinct strings, in index order.
        strings: Vec<InternedStr>,
        /// Allocations indexed by address whose text `strings` already holds
        /// in another allocation; kept only to pin their addresses.
        aliases: Vec<InternedStr>,
        /// Set once the [`StringTable`] is written: an index handed out after
        /// it would name a string the archive does not hold.
        sealed: bool,
    }

    impl Writer {
        fn index_of(&mut self, s: &InternedStr) -> Result<u32, StringTableError> {
            use std::collections::hash_map::Entry;

            if self.sealed {
                return Err(StringTableError::NoWriter);
            }
            // An allocation nothing else holds occurs once: no later lookup
            // can find it by address, so it skips `by_ptr` altogether. That
            // is every distinct narration, most of a large table. Sound
            // across threads too: holding the only reference, no other
            // thread can be cloning it.
            let shared = Arc::strong_count(&s.0) > 1;
            let ptr = Arc::as_ptr(&s.0).cast::<u8>() as usize;
            if shared && let Some(&index) = self.by_ptr.get(&ptr) {
                return Ok(index);
            }
            let index = match self.by_text.entry(s.clone()) {
                Entry::Occupied(entry) => {
                    if shared {
                        self.aliases.push(s.clone());
                    }
                    *entry.get()
                }
                Entry::Vacant(entry) => {
                    let index = u32::try_from(self.strings.len())
                        .map_err(|_| StringTableError::TooManyStrings)?;
                    self.strings.push(s.clone());
                    entry.insert(index);
                    index
                }
            };
            if shared {
                self.by_ptr.insert(ptr, index);
            }
            Ok(index)
        }
    }

    thread_local! {
        static WRITER: RefCell<Option<Writer>> = const { RefCell::new(None) };
        static READER: RefCell<Option<Arc<[InternedStr]>>> = const { RefCell::new(None) };
    }

    /// Puts a thread-local slot back as it was when dropped, so a scope ends
    /// cleanly on every path out of it, a panic included, and nested scopes
    /// each see their own table.
    struct Restore<T: 'static> {
        key: &'static std::thread::LocalKey<RefCell<Option<T>>>,
        previous: Option<T>,
    }

    impl<T: 'static> Drop for Restore<T> {
        fn drop(&mut self) {
            let previous = self.previous.take();
            self.key.with(|cell| *cell.borrow_mut() = previous);
        }
    }

    fn install<T: 'static>(
        key: &'static std::thread::LocalKey<RefCell<Option<T>>>,
        value: T,
    ) -> Restore<T> {
        let previous = key.with(|cell| cell.borrow_mut().replace(value));
        Restore { key, previous }
    }

    /// Run `f`, which serializes a value holding a [`StringTable`], with a
    /// fresh string table installed for this thread.
    ///
    /// Every `InternedStr` serialized inside `f` archives as its index in the
    /// table, and the value's [`StringTable`] field archives the table itself.
    /// The scope ends with `f`, restoring whatever scope was installed before.
    pub fn serialize_with_string_table<R>(f: impl FnOnce() -> R) -> R {
        let _restore = install(&WRITER, Writer::default());
        f()
    }

    /// Run `f`, which deserializes values archived beside `table`, with the
    /// table's strings installed for this thread.
    ///
    /// Each distinct string is validated and allocated here, once; every
    /// archived `InternedStr` that `f` deserializes is then a clone of its
    /// entry, so equal strings share one `Arc`. The scope ends with `f`,
    /// restoring whatever scope was installed before.
    pub fn deserialize_with_string_table<R>(
        table: &ArchivedStringTable,
        f: impl FnOnce() -> R,
    ) -> R {
        RestoredStrings::new(table.iter().map(|s| InternedStr::new(s.as_str())).collect())
            .deserialize_within(f)
    }

    /// The strings of an archived [`StringTable`], each restored once, for
    /// deserializing the values archived beside it on several threads.
    ///
    /// [`deserialize_with_string_table`] restores the table and installs it
    /// for one thread. A reader that splits the deserialization across
    /// threads restores the table once (`new`, from the strings in table
    /// order, which it may build in parallel), then runs each part inside
    /// [`Self::deserialize_within`] on its own thread. Every thread clones
    /// the same `Arc`s, so equal strings share one allocation however the
    /// work was split, exactly as on one thread. Cloning this is O(1).
    #[derive(Debug, Clone)]
    pub struct RestoredStrings(Arc<[InternedStr]>);

    impl RestoredStrings {
        /// The table, from its strings in index order: entry `i` is what an
        /// archived index `i` deserializes to.
        #[must_use]
        pub fn new(strings: Vec<InternedStr>) -> Self {
            Self(strings.into())
        }

        /// Run `f`, which deserializes values archived beside this table,
        /// with the table installed for the calling thread. The scope ends
        /// with `f`, restoring whatever scope was installed before.
        pub fn deserialize_within<R>(&self, f: impl FnOnce() -> R) -> R {
            let _scope = self.install();
            f()
        }

        /// Install the table for the calling thread until the returned
        /// scope is dropped, which restores whatever scope was installed
        /// before: [`Self::deserialize_within`] for a caller that cannot
        /// wrap its work in one closure, such as a rayon `map_init`, which
        /// makes one scope per piece of work and drops it on the same thread.
        pub fn install(&self) -> StringTableScope {
            StringTableScope {
                _restore: install(&READER, Arc::clone(&self.0)),
            }
        }
    }

    /// A [`RestoredStrings`] installed for one thread
    /// ([`RestoredStrings::install`]); dropping it ends the scope.
    #[must_use]
    pub struct StringTableScope {
        _restore: Restore<Arc<[InternedStr]>>,
    }

    impl std::fmt::Debug for StringTableScope {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("StringTableScope")
        }
    }

    /// A value archived with the table of the strings it names: what to hand
    /// rkyv inside [`serialize_with_string_table`].
    ///
    /// Its archived form, [`ArchivedWithStringTable`], holds the value and,
    /// after it, the table; a reader validates it with `rkyv::access`, then
    /// deserializes `value` inside [`deserialize_with_string_table`] given
    /// `strings`. It borrows the value, so archiving never clones it.
    #[derive(Archive, Serialize)]
    pub struct WithStringTable<'a, T: Archive> {
        /// The value archived.
        #[rkyv(with = rkyv::with::Inline)]
        pub value: &'a T,
        /// Its strings; after `value`, so complete when written.
        pub strings: StringTable,
    }

    impl<'a, T: Archive> WithStringTable<'a, T> {
        /// Archive `value` with its strings.
        pub const fn new(value: &'a T) -> Self {
            Self {
                value,
                strings: StringTable,
            }
        }
    }

    /// Archive `value` with its string table, in memory: `rkyv::to_bytes` for
    /// a value holding `InternedStr`s.
    ///
    /// # Errors
    ///
    /// rkyv's serialization error.
    pub fn to_bytes_with_string_table<T>(
        value: &T,
    ) -> Result<rkyv::util::AlignedVec, rkyv::rancor::Error>
    where
        T: for<'a> Serialize<
            rkyv::api::high::HighSerializer<
                rkyv::util::AlignedVec,
                rkyv::ser::allocator::ArenaHandle<'a>,
                rkyv::rancor::Error,
            >,
        >,
    {
        serialize_with_string_table(|| {
            rkyv::to_bytes::<rkyv::rancor::Error>(&WithStringTable::new(value))
        })
    }

    /// Validate and restore what [`to_bytes_with_string_table`] archived:
    /// `rkyv::from_bytes` for a value holding `InternedStr`s. `bytes` must be
    /// aligned as rkyv reads in place.
    ///
    /// # Errors
    ///
    /// rkyv's validation or deserialization error, which includes a string
    /// index outside the archive's table.
    pub fn from_bytes_with_string_table<T>(bytes: &[u8]) -> Result<T, rkyv::rancor::Error>
    where
        T: Archive,
        T::Archived: for<'a> rkyv::bytecheck::CheckBytes<
                rkyv::api::high::HighValidator<'a, rkyv::rancor::Error>,
            > + rkyv::Deserialize<T, rkyv::api::high::HighDeserializer<rkyv::rancor::Error>>,
    {
        let archived = rkyv::access::<ArchivedWithStringTable<'_, T>, rkyv::rancor::Error>(bytes)?;
        deserialize_with_string_table(&archived.strings, || {
            rkyv::deserialize::<T, rkyv::rancor::Error>(&archived.value)
        })
    }

    /// The table of distinct strings, as a field of the archived value.
    ///
    /// It archives the strings indexed by the enclosing
    /// [`serialize_with_string_table`] scope, so it must come after every
    /// field holding an `InternedStr`. It is never deserialized: a reader
    /// hands the archived table to [`deserialize_with_string_table`] and
    /// deserializes the other fields inside it.
    #[derive(Debug, Default, Clone, Copy)]
    pub struct StringTable;

    /// Where the table's strings were written, and how many there are.
    pub struct StringTableResolver {
        vec: VecResolver,
        len: usize,
    }

    /// One table entry, archived as a plain string.
    struct Entry(InternedStr);

    impl Archive for Entry {
        type Archived = ArchivedString;
        type Resolver = StringResolver;

        fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
            ArchivedString::resolve_from_str(self.0.as_str(), resolver, out);
        }
    }

    impl<S> Serialize<S> for Entry
    where
        S: Fallible + rkyv::ser::Writer + ?Sized,
        S::Error: Source,
    {
        fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
            ArchivedString::serialize_from_str(self.0.as_str(), serializer)
        }
    }

    impl Archive for StringTable {
        type Archived = ArchivedStringTable;
        type Resolver = StringTableResolver;

        fn resolve(&self, resolver: Self::Resolver, out: Place<Self::Archived>) {
            ArchivedVec::resolve_from_len(resolver.len, resolver.vec, out);
        }
    }

    impl<S> Serialize<S> for StringTable
    where
        S: Fallible + rkyv::ser::Writer + rkyv::ser::Allocator + ?Sized,
        S::Error: Source,
    {
        fn serialize(&self, serializer: &mut S) -> Result<Self::Resolver, S::Error> {
            let strings = WRITER
                .with(|cell| {
                    let mut slot = cell.try_borrow_mut().ok()?;
                    let writer = slot.as_mut()?;
                    if writer.sealed {
                        return None;
                    }
                    writer.sealed = true;
                    Some(std::mem::take(&mut writer.strings))
                })
                .ok_or_else(|| S::Error::new(StringTableError::NoWriter))?;
            let entries: Vec<Entry> = strings.into_iter().map(Entry).collect();
            let vec = ArchivedVec::<ArchivedString>::serialize_from_slice(&entries, serializer)?;
            Ok(StringTableResolver {
                vec,
                len: entries.len(),
            })
        }
    }

    /// Archive an `InternedStr` as its index in the string table.
    /// Use with `#[rkyv(with = AsInternedStr)]` on `InternedStr` fields.
    pub struct AsInternedStr;

    impl ArchiveWith<InternedStr> for AsInternedStr {
        type Archived = Archived<u32>;
        type Resolver = u32;

        fn resolve_with(_field: &InternedStr, index: Self::Resolver, out: Place<Self::Archived>) {
            out.write(Archived::<u32>::from_native(index));
        }
    }

    impl<S> SerializeWith<InternedStr, S> for AsInternedStr
    where
        S: Fallible + ?Sized,
        S::Error: Source,
    {
        fn serialize_with(
            field: &InternedStr,
            _serializer: &mut S,
        ) -> Result<Self::Resolver, S::Error> {
            WRITER
                .with(|cell| match cell.try_borrow_mut() {
                    Ok(mut slot) => slot
                        .as_mut()
                        .ok_or(StringTableError::NoWriter)?
                        .index_of(field),
                    Err(_) => Err(StringTableError::NoWriter),
                })
                .map_err(S::Error::new)
        }
    }

    impl<D> DeserializeWith<Archived<u32>, InternedStr, D> for AsInternedStr
    where
        D: Fallible + ?Sized,
        D::Error: Source,
    {
        fn deserialize_with(
            field: &Archived<u32>,
            _deserializer: &mut D,
        ) -> Result<InternedStr, D::Error> {
            let index = field.to_native();
            READER
                .with(|cell| {
                    let slot = cell.try_borrow().map_err(|_| StringTableError::NoReader)?;
                    let strings = slot.as_ref().ok_or(StringTableError::NoReader)?;
                    strings
                        .get(index as usize)
                        .cloned()
                        .ok_or(StringTableError::IndexOutOfRange(index))
                })
                .map_err(D::Error::new)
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

    /// A value with `InternedStr` fields, for the string-table tests: direct,
    /// optional and in a vector, as the directives hold them.
    #[cfg(feature = "rkyv")]
    #[derive(Debug, PartialEq, rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)]
    struct Names {
        #[rkyv(with = AsInternedStr)]
        first: InternedStr,
        #[rkyv(with = AsOptionInternedStr)]
        maybe: Option<InternedStr>,
        #[rkyv(with = AsVecInternedStr)]
        all: Vec<InternedStr>,
        plain: String,
    }

    #[cfg(feature = "rkyv")]
    fn names() -> Names {
        // Every occurrence its own allocation, as two files' interners
        // would leave them.
        Names {
            first: InternedStr::new("Assets:Bank"),
            maybe: Some(InternedStr::new("USD")),
            all: vec![
                InternedStr::new("USD"),
                InternedStr::new("Assets:Bank"),
                InternedStr::new("EUR"),
            ],
            plain: "not interned".to_string(),
        }
    }

    #[cfg(feature = "rkyv")]
    #[test]
    #[cfg_attr(
        miri,
        ignore = "rkyv#436: Stacked Borrows rejects rkyv relative pointers; miri.yml runs this under Tree Borrows"
    )]
    fn test_string_table_roundtrip_shares_one_arc_per_text() {
        let original = names();
        let bytes = to_bytes_with_string_table(&original).unwrap();
        let back: Names = from_bytes_with_string_table(&bytes).unwrap();
        assert_eq!(back, original);
        assert!(back.first.ptr_eq(&back.all[1]));
        assert!(back.maybe.as_ref().unwrap().ptr_eq(&back.all[0]));
        assert!(!back.all[0].ptr_eq(&back.all[2]));

        // Each text archived once, in first-seen order.
        let archived =
            rkyv::access::<ArchivedWithStringTable<'_, Names>, rkyv::rancor::Error>(&bytes)
                .unwrap();
        let table: Vec<&str> = archived
            .strings
            .iter()
            .map(rkyv::string::ArchivedString::as_str)
            .collect();
        assert_eq!(table, ["Assets:Bank", "USD", "EUR"]);
    }

    /// A shared allocation is looked up by address, and must still name the
    /// right text: the same `Arc` on two fields gets one index.
    #[cfg(feature = "rkyv")]
    #[test]
    #[cfg_attr(
        miri,
        ignore = "rkyv#436: Stacked Borrows rejects rkyv relative pointers; miri.yml runs this under Tree Borrows"
    )]
    fn test_string_table_indexes_a_shared_arc_once() {
        let usd = InternedStr::new("USD");
        let value = Names {
            first: usd.clone(),
            maybe: Some(usd.clone()),
            all: vec![usd.clone(), InternedStr::new("EUR"), usd],
            plain: String::new(),
        };
        let bytes = to_bytes_with_string_table(&value).unwrap();
        let archived =
            rkyv::access::<ArchivedWithStringTable<'_, Names>, rkyv::rancor::Error>(&bytes)
                .unwrap();
        assert_eq!(archived.strings.len(), 2);
        let back: Names = from_bytes_with_string_table(&bytes).unwrap();
        assert_eq!(back, value);
    }

    /// An `InternedStr` archived outside a scope would be an index into a
    /// table nobody writes, and one restored outside a scope has no table to
    /// read: both must fail rather than produce something.
    #[cfg(feature = "rkyv")]
    #[test]
    #[cfg_attr(
        miri,
        ignore = "rkyv#436: Stacked Borrows rejects rkyv relative pointers; miri.yml runs this under Tree Borrows"
    )]
    fn test_string_table_is_required_both_ways() {
        let err = rkyv::to_bytes::<rkyv::rancor::Error>(&names()).unwrap_err();
        assert!(
            err.to_string().contains("outside a string-table scope"),
            "{err}"
        );

        let bytes = serialize_with_string_table(|| {
            rkyv::to_bytes::<rkyv::rancor::Error>(&names()).unwrap()
        });
        let err = rkyv::from_bytes::<Names, rkyv::rancor::Error>(&bytes).unwrap_err();
        assert!(
            err.to_string().contains("outside a string-table scope"),
            "{err}"
        );
    }

    /// An index past the table, as a damaged file could hold, is an error and
    /// not a panic or a wrong string. The index sits where validation cannot
    /// see it (any `u32` is a valid archived `u32`), so the bounds check on
    /// restore is what catches it.
    #[cfg(feature = "rkyv")]
    #[test]
    #[cfg_attr(
        miri,
        ignore = "rkyv#436: Stacked Borrows rejects rkyv relative pointers; miri.yml runs this under Tree Borrows"
    )]
    fn test_string_table_rejects_an_index_past_the_table() {
        let value = Names {
            first: InternedStr::new("only"),
            maybe: None,
            all: Vec::new(),
            plain: String::new(),
        };
        let mut bytes = to_bytes_with_string_table(&value).unwrap();
        let archived =
            rkyv::access::<ArchivedWithStringTable<'_, Names>, rkyv::rancor::Error>(&bytes)
                .unwrap();
        assert_eq!(archived.value.first.to_native(), 0);
        let at = std::ptr::from_ref(&archived.value.first).cast::<u8>() as usize
            - bytes.as_ptr() as usize;
        bytes[at..at + 4].copy_from_slice(&7u32.to_le_bytes());
        let err = from_bytes_with_string_table::<Names>(&bytes).unwrap_err();
        assert!(err.to_string().contains("string index 7"), "{err}");
    }

    /// A boxed decimal (`Balance`'s tolerance) archives and restores its
    /// value, as an inline one does (v0.25 mutation audit: nothing in this
    /// crate read a restored tolerance back).
    #[cfg(feature = "rkyv")]
    #[test]
    #[cfg_attr(
        miri,
        ignore = "rkyv#436: Stacked Borrows rejects rkyv relative pointers; miri.yml runs this under Tree Borrows"
    )]
    fn test_boxed_decimal_tolerance_roundtrips_through_the_archive() {
        use crate::{Amount, Balance, Decimal, NaiveDate};
        let tol = Decimal::new(15, 3);
        let bal = Balance::new(
            NaiveDate::constant(2024, 1, 2),
            "Assets:A",
            Amount::new(Decimal::new(100, 2), "USD"),
        )
        .with_tolerance(tol);
        let bytes = to_bytes_with_string_table(&bal).unwrap();
        let back: Balance = from_bytes_with_string_table(&bytes).unwrap();
        assert_eq!(back.tolerance(), Some(tol));
        assert_eq!(back, bal);
    }

    #[cfg(feature = "rkyv")]
    #[test]
    fn test_string_table_scope_debug_names_the_type() {
        let scope = RestoredStrings::new(vec![InternedStr::new("USD")]).install();
        assert_eq!(format!("{scope:?}"), "StringTableScope");
    }

    /// Scopes nest: an inner one has its own table, and the outer one's is
    /// back once it ends. A scope never outlives its call, so a long-running
    /// host does not accumulate every string it ever restored.
    #[cfg(feature = "rkyv")]
    #[test]
    #[cfg_attr(
        miri,
        ignore = "rkyv#436: Stacked Borrows rejects rkyv relative pointers; miri.yml runs this under Tree Borrows"
    )]
    fn test_string_table_scopes_nest_and_end() {
        let outer = Names {
            first: InternedStr::new("outer"),
            maybe: None,
            all: Vec::new(),
            plain: String::new(),
        };
        let bytes = serialize_with_string_table(|| {
            // A nested archive in the middle of the outer one's scope.
            let inner = to_bytes_with_string_table(&names()).unwrap();
            assert_eq!(
                from_bytes_with_string_table::<Names>(&inner).unwrap(),
                names()
            );
            rkyv::to_bytes::<rkyv::rancor::Error>(&WithStringTable::new(&outer)).unwrap()
        });
        assert_eq!(
            from_bytes_with_string_table::<Names>(&bytes).unwrap(),
            outer,
            "the inner scope must not have taken the outer one's table"
        );
        assert!(rkyv::to_bytes::<rkyv::rancor::Error>(&outer).is_err());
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

    // A boxed decimal (`Balance`'s rare tolerance) archives exactly as an
    // inline one: the box is a memory-layout choice, not part of the cache.
    impl ArchiveWith<Box<Decimal>> for AsDecimal {
        type Archived = [u8; 16];
        type Resolver = [(); 16];

        fn resolve_with(
            field: &Box<Decimal>,
            resolver: Self::Resolver,
            out: Place<Self::Archived>,
        ) {
            <Self as ArchiveWith<Decimal>>::resolve_with(field, resolver, out);
        }
    }

    impl<S> SerializeWith<Box<Decimal>, S> for AsDecimal
    where
        S: Fallible + ?Sized,
    {
        fn serialize_with(
            _field: &Box<Decimal>,
            _serializer: &mut S,
        ) -> Result<Self::Resolver, S::Error> {
            Ok([(); 16])
        }
    }

    impl<D> DeserializeWith<[u8; 16], Box<Decimal>, D> for AsDecimal
    where
        D: Fallible + ?Sized,
    {
        fn deserialize_with(
            field: &[u8; 16],
            _deserializer: &mut D,
        ) -> Result<Box<Decimal>, D::Error> {
            Ok(Box::new(Decimal::deserialize(*field)))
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
