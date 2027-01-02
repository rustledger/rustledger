//! Binary cache for parsed ledgers.
//!
//! This module provides a caching layer that can dramatically speed up
//! subsequent loads of unchanged beancount files by serializing the parsed
//! directives to a binary format using rkyv.
//!
//! # How it works
//!
//! 1. When loading a file, compute a hash of all source files
//! 2. Check if a cache file exists with a matching hash
//! 3. If yes, deserialize and return immediately (typically <1ms)
//! 4. If no, parse normally, serialize to cache, and return
//!
//! # Cache location
//!
//! By default, cache files are stored alongside the main ledger as a hidden
//! dotfile: `ledger.beancount` → `.ledger.beancount.cache`. This matches Python
//! beancount's `.{filename}.picklecache` convention.
//!
//! Two environment variables control the location, both compatible with
//! Python beancount and honored at the loader level (so any consumer of
//! [`load_cache_entry`] / [`save_cache_entry`] gets the kill switch for free):
//!
//! - `BEANCOUNT_DISABLE_LOAD_CACHE`: when set (even to an empty value),
//!   [`load_cache_entry`] returns `None` and [`save_cache_entry`] is a no-op.
//! - `BEANCOUNT_LOAD_CACHE_FILENAME`: a path pattern that may contain
//!   `{filename}` (replaced with the source basename). Relative paths resolve
//!   against the source directory; absolute paths are used as-is. If the
//!   target directory doesn't exist, [`save_cache_entry`] creates it.

use crate::Options;
use blake3::Hasher;
use rust_decimal::Decimal;
use rustledger_core::{Directive, DisplayContext};
use rustledger_parser::Spanned;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::str::FromStr;

/// Cached plugin information.
#[derive(Debug, Clone, rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)]
pub struct CachedPlugin {
    /// Plugin module name.
    pub name: String,
    /// Optional configuration string.
    pub config: Option<String>,
    /// Whether the `python:` prefix was used to force Python execution.
    pub force_python: bool,
    /// The file that declares it, by index into [`CacheEntry::files`], so a
    /// hit runs each plugin from the file a load runs it from, in the same
    /// order ([`crate::plugins_in_run_order`]).
    pub file_id: u16,
    /// Declaration span for plugin failures without a more specific location.
    pub span: rustledger_parser::Span,
}

/// An `include` glob a cached load expanded, and what it matched
/// ([`crate::IncludeGlob`]).
///
/// The source hash covers only the files the load read, so a file created
/// since under one of its globs changed none of them. A hit expands every
/// cached glob again and is refused unless each matches what it matched then
/// (#3473).
#[derive(Debug, Clone, PartialEq, Eq, rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)]
pub struct CachedGlob {
    /// The pattern, as the loader passed it to [`crate::FileSystem::glob`].
    pub pattern: String,
    /// The paths it matched, in the order the glob returned them.
    pub matches: Vec<String>,
}

impl From<&crate::IncludeGlob> for CachedGlob {
    fn from(glob: &crate::IncludeGlob) -> Self {
        Self {
            pattern: glob.pattern.clone(),
            matches: glob
                .matches
                .iter()
                .map(|p| p.to_string_lossy().into_owned())
                .collect(),
        }
    }
}

/// Cached options - a serializable subset of Options.
///
/// Persists the warnings raised while the options were set (#3002), with
/// the sites of the applied values, so a cache hit reports the same option
/// diagnostics, at the same lines, as a fresh load. The post-load ones
/// (`crate::POST_LOAD_OPTION_CODES`) are left out and re-derived on the hit
/// by `crate::post_load_option_warnings`, since E7006 asks the filesystem.
///
/// Also persists `set_options`: it is load-bearing downstream, because
/// `resolve_effective_booking_method` gates on
/// `set_options.contains("booking_method")` to decide whether the
/// file-level `option "booking_method"` wins over the API default.
/// Dropping it across the cache round-trip silently re-books FIFO/LIFO
/// ledgers as STRICT on a cache hit (#1340).
/// These fields mirror the Options struct and inherit their meaning.
#[derive(Debug, Clone, rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)]
#[allow(missing_docs)]
pub struct CachedOptions {
    pub title: Option<String>,
    pub filename: Option<String>,
    pub operating_currency: Vec<String>,
    pub name_assets: String,
    pub name_liabilities: String,
    pub name_equity: String,
    pub name_income: String,
    pub name_expenses: String,
    pub account_rounding: Option<String>,
    pub account_previous_balances: String,
    pub account_previous_earnings: String,
    pub account_previous_conversions: String,
    pub account_current_earnings: String,
    pub account_current_conversions: Option<String>,
    pub account_unrealized_gains: Option<String>,
    pub conversion_currency: Option<String>,
    /// Stored as (currency, `tolerance_string`) pairs since Decimal needs special handling
    pub inferred_tolerance_default: Vec<(String, String)>,
    pub inferred_tolerance_multiplier: String,
    pub infer_tolerance_from_cost: bool,
    pub use_precise_interpolation: bool,
    pub booking_method: String,
    /// The experimental `use_total_cost_lot_matching` (beancount#1055): it
    /// changes how a total-only reduction books, so a hit that dropped it
    /// would re-book the ledger without it.
    pub use_total_cost_lot_matching: bool,
    pub render_commas: bool,
    /// `option "display_precision" "USD:0.0001"` overrides (the digit count is
    /// the example number's decimal scale, so `0.0001` → 4), stored as
    /// (currency, digits) pairs. Dropping this on a cache hit silently reverted
    /// number formatting to inferred precision (the bug this field fixes).
    pub display_precision: Vec<(String, u32)>,
    pub allow_pipe_separator: bool,
    pub long_string_maxlines: u32,
    pub documents: Vec<String>,
    pub plugin_processing_mode: String,
    pub custom: Vec<(String, String)>,
    /// Names of options the source explicitly set (e.g.
    /// `"booking_method"`). Restored so downstream resolution that
    /// distinguishes "file set this" from "inherited default" behaves
    /// identically on a cache hit. See the struct-level note (#1340).
    pub set_options: Vec<String>,
    /// [`Options::rejected_booking_method`]: restored so a cache hit still
    /// refuses queries over a ledger whose `booking_method` was rejected
    /// (#2911).
    pub rejected_booking_method: Option<CachedRejectedOption>,
    /// [`Options::warnings`] raised while setting the options, in order:
    /// every option warning except the post-load ones, which a hit re-derives
    /// (see the struct-level note). Before #3002 a load with any option
    /// warning was never cached at all, so one `E7009` made every run
    /// re-parse.
    pub warnings: Vec<CachedOptionWarning>,
    /// Each applied value's `(option, value, (file, line))`, in the order
    /// applied, so the re-derived E7006 / E7010 are located as on a fresh
    /// load (`Options::locate`, `Options::site_of`).
    pub value_sites: Vec<(String, String, (String, u64))>,
}

/// A cached [`crate::OptionWarning`].
#[derive(Debug, Clone, rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)]
#[allow(missing_docs)]
pub struct CachedOptionWarning {
    pub code: String,
    pub message: String,
    pub option: String,
    pub value: String,
    /// The option's file and 1-based line, when known.
    pub site: Option<(String, u64)>,
}

fn cache_site(site: &crate::OptionSite) -> (String, u64) {
    (site.file.clone(), site.line as u64)
}

fn restore_site((file, line): (String, u64)) -> crate::OptionSite {
    crate::OptionSite {
        file,
        line: usize::try_from(line).unwrap_or(usize::MAX),
    }
}

/// A cached [`crate::RejectedOption`].
#[derive(Debug, Clone, rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)]
#[allow(missing_docs)]
pub struct CachedRejectedOption {
    pub key: String,
    pub value: String,
    /// The option's file and 1-based line, when known.
    pub site: Option<(String, u64)>,
}

impl From<&crate::RejectedOption> for CachedRejectedOption {
    fn from(rejected: &crate::RejectedOption) -> Self {
        Self {
            key: rejected.key.clone(),
            value: rejected.value.clone(),
            site: rejected.site.as_ref().map(cache_site),
        }
    }
}

impl From<CachedRejectedOption> for crate::RejectedOption {
    fn from(cached: CachedRejectedOption) -> Self {
        Self {
            key: cached.key,
            value: cached.value,
            site: cached.site.map(restore_site),
        }
    }
}

impl From<&Options> for CachedOptions {
    fn from(opts: &Options) -> Self {
        Self {
            title: opts.title.clone(),
            filename: opts.filename.clone(),
            operating_currency: opts.operating_currency.clone(),
            name_assets: opts.name_assets.clone(),
            name_liabilities: opts.name_liabilities.clone(),
            name_equity: opts.name_equity.clone(),
            name_income: opts.name_income.clone(),
            name_expenses: opts.name_expenses.clone(),
            account_rounding: opts.account_rounding.clone(),
            account_previous_balances: opts.account_previous_balances.clone(),
            account_previous_earnings: opts.account_previous_earnings.clone(),
            account_previous_conversions: opts.account_previous_conversions.clone(),
            account_current_earnings: opts.account_current_earnings.clone(),
            account_current_conversions: opts.account_current_conversions.clone(),
            account_unrealized_gains: opts.account_unrealized_gains.clone(),
            conversion_currency: opts.conversion_currency.clone(),
            inferred_tolerance_default: opts
                .inferred_tolerance_default
                .iter()
                .map(|(k, v)| (k.clone(), v.to_string()))
                .collect(),
            inferred_tolerance_multiplier: opts.inferred_tolerance_multiplier.to_string(),
            infer_tolerance_from_cost: opts.infer_tolerance_from_cost,
            use_precise_interpolation: opts.use_precise_interpolation,
            booking_method: opts.booking_method.clone(),
            use_total_cost_lot_matching: opts.use_total_cost_lot_matching,
            render_commas: opts.render_commas,
            display_precision: opts
                .display_precision
                .iter()
                .map(|(k, v)| (k.clone(), *v))
                .collect(),
            allow_pipe_separator: opts.allow_pipe_separator,
            long_string_maxlines: opts.long_string_maxlines,
            documents: opts.documents.clone(),
            plugin_processing_mode: opts.plugin_processing_mode.clone(),
            custom: opts
                .custom
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
            set_options: opts.set_options.iter().cloned().collect(),
            rejected_booking_method: opts.rejected_booking_method.as_ref().map(Into::into),
            warnings: opts
                .warnings
                .iter()
                .filter(|w| !crate::POST_LOAD_OPTION_CODES.contains(&w.code))
                .map(|w| CachedOptionWarning {
                    code: w.code.to_string(),
                    message: w.message.clone(),
                    option: w.option.clone(),
                    value: w.value.clone(),
                    site: w.site.as_ref().map(cache_site),
                })
                .collect(),
            value_sites: opts
                .value_sites()
                .iter()
                .map(|(k, v, site)| (k.clone(), v.clone(), cache_site(site)))
                .collect(),
        }
    }
}

impl From<CachedOptions> for Options {
    fn from(cached: CachedOptions) -> Self {
        let mut opts = Self::new();
        opts.title = cached.title;
        opts.filename = cached.filename;
        opts.operating_currency = cached.operating_currency;
        opts.name_assets = cached.name_assets;
        opts.name_liabilities = cached.name_liabilities;
        opts.name_equity = cached.name_equity;
        opts.name_income = cached.name_income;
        opts.name_expenses = cached.name_expenses;
        opts.account_rounding = cached.account_rounding;
        opts.account_previous_balances = cached.account_previous_balances;
        opts.account_previous_earnings = cached.account_previous_earnings;
        opts.account_previous_conversions = cached.account_previous_conversions;
        opts.account_current_earnings = cached.account_current_earnings;
        opts.account_current_conversions = cached.account_current_conversions;
        opts.account_unrealized_gains = cached.account_unrealized_gains;
        opts.conversion_currency = cached.conversion_currency;
        opts.inferred_tolerance_default = cached
            .inferred_tolerance_default
            .into_iter()
            .filter_map(|(k, v)| Decimal::from_str(&v).ok().map(|d| (k, d)))
            .collect();
        opts.inferred_tolerance_multiplier =
            Decimal::from_str(&cached.inferred_tolerance_multiplier)
                .unwrap_or_else(|_| Decimal::new(5, 1));
        opts.infer_tolerance_from_cost = cached.infer_tolerance_from_cost;
        opts.use_precise_interpolation = cached.use_precise_interpolation;
        opts.booking_method = cached.booking_method;
        opts.use_total_cost_lot_matching = cached.use_total_cost_lot_matching;
        opts.render_commas = cached.render_commas;
        opts.display_precision = cached.display_precision.into_iter().collect();
        opts.allow_pipe_separator = cached.allow_pipe_separator;
        opts.long_string_maxlines = cached.long_string_maxlines;
        opts.documents = cached.documents;
        opts.plugin_processing_mode = cached.plugin_processing_mode;
        opts.custom = cached.custom.into_iter().collect();
        opts.set_options = cached.set_options.into_iter().collect();
        opts.rejected_booking_method = cached.rejected_booking_method.map(Into::into);
        // A code this build does not know cannot come from a blob of this
        // `CACHE_VERSION`: `OPTION_WARNING_CODES` is pinned against the
        // sources that raise them.
        opts.warnings = cached
            .warnings
            .into_iter()
            .filter_map(|w| {
                Some(crate::OptionWarning {
                    code: crate::OptionWarning::static_code(&w.code)?,
                    message: w.message,
                    option: w.option,
                    value: w.value,
                    site: w.site.map(restore_site),
                })
            })
            .collect();
        opts.set_value_sites(
            cached
                .value_sites
                .into_iter()
                .map(|(k, v, site)| (k, v, restore_site(site)))
                .collect(),
        );
        opts
    }
}

/// Complete cache entry containing all data needed to restore a `LoadResult`.
#[derive(Debug, Clone, rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)]
pub struct CacheEntry {
    /// All parsed directives.
    pub directives: Vec<Spanned<Directive>>,
    /// Parsed options.
    pub options: CachedOptions,
    /// Plugin declarations.
    pub plugins: Vec<CachedPlugin>,
    /// All files that were loaded (as strings, for serialization), each by
    /// the path it was opened by ([`crate::SourceFile::opened_path`]).
    pub files: Vec<String>,
    /// The files each file of [`Self::files`] includes, by index into it
    /// ([`crate::SourceMap::includes`]), so a hit ranks its files in
    /// beancount's parse order as the load did (#2936). A list missing here
    /// records no includes, and its files rank by their place in `files`.
    pub includes: Vec<Vec<u16>>,
    /// Every include glob the load expanded ([`crate::SourceMap::include_globs`]),
    /// expanded again before a hit is served (#3473).
    pub globs: Vec<CachedGlob>,
}

impl CacheEntry {
    /// Get files as `PathBuf` references.
    pub fn file_paths(&self) -> Vec<PathBuf> {
        self.files.iter().map(PathBuf::from).collect()
    }

    /// Reconstruct a [`LoadResult`](crate::LoadResult) equivalent to a
    /// fresh parse of the cached source.
    ///
    /// Re-reads each cached source file for the source map (so error
    /// reporting still has text), converts the cached plugin
    /// declarations back (their span / `file_id` are not meaningful
    /// from cache), and — crucially — rebuilds the display context from
    /// the cached directives + options via the same inference a fresh
    /// load uses, so a cache-hit `LoadResult` formats numbers
    /// identically to an uncached one. Reconstructing it as an empty
    /// `DisplayContext` (as the per-command CLI code used to) would
    /// silently change per-currency display precision for any consumer
    /// that reads it.
    ///
    /// `errors` is empty by construction: the cache is only written for
    /// loads with no load errors. Option warnings are not load errors: the
    /// ones raised while setting options come back from the archive, and the
    /// post-load ones (E7006, E7010) are re-derived here exactly as
    /// [`crate::Loader::load`] derives them (#3002).
    ///
    /// Strings are NOT re-interned here; a caller that wants the memory
    /// dedup should call [`crate::reintern_directives`] on
    /// `self.directives` first (it needs `&mut`).
    #[must_use]
    pub fn into_load_result(self) -> crate::LoadResult {
        self.into_load_result_with_display_context(true)
    }

    /// [`Self::into_load_result`], building the display context only when
    /// `display_context` is set, as [`crate::Loader::with_display_context`]
    /// does for a fresh load; otherwise it is empty.
    ///
    /// The cache never archives a display context, so a hit decides afresh:
    /// an entry saved by a load that skipped it (`rledger check`) serves the
    /// full context to a later load that asks for one (`rledger query`).
    #[must_use]
    pub fn into_load_result_with_display_context(self, display_context: bool) -> crate::LoadResult {
        let sources = read_sources(&self.file_paths());
        self.into_load_result_from(sources, display_context)
    }

    /// [`Self::into_load_result_with_display_context`], given the cached
    /// files as [`read_sources`] read them, in `files` order.
    fn into_load_result_from(
        self,
        sources: Vec<Option<ReadSource>>,
        display_context: bool,
    ) -> crate::LoadResult {
        let mut source_map = crate::SourceMap::new();
        // Each cached file's id in the rebuilt map: a file that can no longer
        // be read is left out, and the includes to and from it with it.
        let mut ids = Vec::with_capacity(self.files.len());
        for source in sources {
            ids.push(source.map(|s| source_map.add_opened_file(s.canonical, s.path, s.content)));
        }
        for (from, includes) in self.includes.iter().enumerate() {
            let Some(Some(from)) = ids.get(from).copied() else {
                continue;
            };
            for &to in includes {
                if let Some(Some(to)) = ids.get(usize::from(to)).copied() {
                    source_map.add_include(from, to);
                }
            }
        }
        for glob in self.globs {
            source_map.add_include_glob(
                glob.pattern,
                glob.matches.into_iter().map(PathBuf::from).collect(),
            );
        }

        let plugins: Vec<crate::Plugin> = self
            .plugins
            .iter()
            .map(|p| crate::Plugin {
                name: p.name.clone(),
                config: p.config.clone(),
                span: p.span,
                // Its file's id in the rebuilt map; a file left out (no
                // longer readable) leaves it at 0.
                file_id: ids
                    .get(usize::from(p.file_id))
                    .copied()
                    .flatten()
                    .unwrap_or(0),
                force_python: p.force_python,
            })
            .collect();

        let mut options: Options = self.options.into();
        let base_dir = source_map.files().first().map(crate::SourceFile::dir);
        let post_load =
            crate::post_load_option_warnings(&options, base_dir, &crate::DiskFileSystem);
        options.warnings.extend(post_load);
        crate::declare_plugins(&mut options, &plugins, &source_map);
        let display_context = if display_context {
            crate::build_display_context(&self.directives, &options)
        } else {
            DisplayContext::default()
        };

        crate::LoadResult {
            directives: self.directives,
            options,
            plugins,
            source_map,
            errors: Vec::new(),
            display_context,
            // A cache is of files on disk: their documents are looked for
            // there too, as on a load that missed the cache.
            filesystem: std::sync::Arc::new(crate::DiskFileSystem),
        }
    }
}

/// What a cache file archives after its header: the entry, then the table of
/// the distinct strings its directives name.
///
/// Every `InternedStr` in the entry (each account, currency, payee, narration,
/// tag, link and metadata key) archives as an index into that table
/// ([`rustledger_core::intern::StringTable`]), so a hit validates and
/// allocates each distinct string once instead of once per occurrence.
type CacheFile<'a> = rustledger_core::intern::WithStringTable<'a, CacheEntry>;

/// The archived form of a [`CacheFile`].
type ArchivedCacheFile<'a> = rustledger_core::intern::ArchivedWithStringTable<'a, CacheEntry>;

/// The archive [`write_cache_contents`] streams to disk for `entry`, built in
/// memory instead.
#[cfg(test)]
fn archive_bytes(entry: &CacheEntry) -> rkyv::util::AlignedVec {
    rustledger_core::intern::to_bytes_with_string_table(entry).expect("archive the entry")
}

/// Magic bytes to identify cache files.
const CACHE_MAGIC: &[u8; 8] = b"RLEDGER\0";

/// Cache version - increment when format changes.
///
/// v1: Initial release with string-based Decimal/NaiveDate
/// v2: Binary Decimal (16 bytes) and `NaiveDate` (i32 days)
/// v3: Fixed account type defaults in `CachedOptions`
/// v4: Hash algorithm switched from SHA-256 to BLAKE3 — same 32-byte
///     output so the header layout is unchanged, but old hashes won't
///     match new files. Bumping the version short-circuits stale
///     caches at the header check instead of paying the rkyv
///     deserialize cost only to fail the hash compare.
/// v5: `Transaction.postings: Vec<Posting>` became
///     `Vec<Spanned<Posting>>` (#1151). The inner posting bytes
///     gained a `Span + file_id` per entry, so old cache files
///     would rkyv-deserialize into the new type as junk. Header
///     check forces a rebuild instead.
/// v6: The #1163 newtype slices (#1169 `Currency`, #1171 `Account`,
///     #1172 `Tag`, #1173 `Link`, #1174 `MetaValue`) swapped variant
///     payload types from `InternedStr`/`String` to typed newtypes.
///     The archived layout coincidentally matches `AsInternedStr`
///     in most cases, but `MetaValue::{Account,Currency,Tag,Link}`
///     and `Transaction.tags`/`links` (plus the parallel `Document`
///     fields) changed their archive wrappers. Bumping the version
///     forces regeneration so we don't risk rkyv reading old bytes
///     into a structurally-different `ArchivedMetaValue`.
/// v7: `PriceAnnotation` refactored from 6-variant enum to
///     `{ kind: PriceKind, amount: Option<IncompleteAmount> }`
///     (#1167). Old cache bytes for the enum's discriminant would
///     deserialize as nonsense in the new struct layout.
/// v8: `CostSpec.{number_per,number_total}: Option<Decimal>` collapsed
///     into `CostSpec.number: Option<CostNumber>` where `CostNumber` is
///     a 3-variant enum (`PerUnit`, `Total`, `PerUnitFromTotal`)
///     (#1164). The archived layout is structurally different
///     (`Option<Decimal>` + `Option<Decimal>` → `Option<discriminant +
///     payload>`); reading v7 bytes into the v8 layout would produce
///     garbage cost numbers. Bumping forces regeneration.
///     Subsequent #1164 follow-up commits converted `CostNumber`'s
///     variants from tuple form (`PerUnit(Decimal)`) to struct form
///     (`PerUnit { value: Decimal }`) so serde could apply
///     `tag = "kind"` for cross-boundary wire unification. The rkyv-
///     archived layout for a single-field struct variant is byte-
///     identical to the tuple variant (both pack `Archived<Decimal>`
///     positionally) — verified against rkyv 0.8.16 — so this change
///     does NOT require a separate version bump. If a future rkyv
///     version changes that encoding, OR if `CostNumber` gains
///     additional fields, bump `CACHE_VERSION` to the next value.
/// v13: `CostNumber` gained the `Compound { per_unit, total }` variant
///     (#1700) and the parser now emits it for `{a # b}` cost specs —
///     exactly the "gains additional fields" case the v12 note calls
///     out. Without the bump, a cache written by a pre-#1700 binary
///     serves the old misparse (`Total{b}` / `PerUnit{b}`) to fixed
///     binaries, resurrecting the bug for any previously-loaded ledger.
/// v14: green compound-cost conversion now retries past unparsable
///     pre-/post-hash NUMBER tokens like red (#1713); inputs with garbage
///     around `{a # b}` parse to different `CostNumber` values than v13
///     cached them as.
/// v15: EOF now terminates a line in the parser's error-recovery walkers, so a
///     malformed FINAL line without a trailing newline emits its diagnostic
///     (#1884). Previously such a file parsed to zero errors and `rledger
///     check` exited 0 on it. The cached `errors` differ, and a cache written
///     by a pre-fix binary would serve the silent-pass result to a fixed one —
///     resurrecting exactly the bug for every ledger already in the cache,
///     which is the worst case since the symptom is "no error reported".
/// v16: a sign separated from its operand is no longer dropped. `- 7.50 USD`
///     (valid beancount) parsed as **+7.50**, and `-,123.00 USD` (malformed)
///     parsed as **+123.00** with no diagnostic, because the sign landed
///     outside the `AMOUNT` node where nothing read it. Cached postings from a
///     pre-fix binary therefore hold the WRONG SIGN, and the malformed case
///     also holds an empty `errors` list. Serving either to a fixed binary
///     reproduces the original bug on every ledger already in the cache — and
///     a flipped sign is silent, so nothing downstream would flag it.
/// v17: `balance` / `price` values are no longer read as "the first NUMBER
///     token". Parenthesized arithmetic evaluated to the leading operand
///     (`(1 + 5) / 2.1 USD` asserted against **1**, not 2.857…), and a split
///     numeral did the same (`1,23,4.50 USD` -> **1**, a thousandfold error).
///     Cached directives from a pre-fix binary therefore hold those wrong
///     VALUES, and the malformed cases also hold an empty `errors` list — both
///     silent, so nothing downstream would flag them.
/// v9: `CachedOptions` gained a `set_options: Vec<String>` field
///     (#1340). It was previously dropped, so a cache hit lost the
///     record of which options the file explicitly set — making
///     `resolve_effective_booking_method` re-book FIFO/LIFO ledgers as
///     STRICT. The new trailing field changes the archived layout, so
///     old bytes must be regenerated.
/// v10: String literals are now escape-decoded at parse (`\"`->`"`, etc.);
///     the stored narration/payee/meta/etc. bytes differ from the old raw
///     form, so a cache hit would serve stale, still-escaped strings.
/// v11: `MetaValue` gained an `Int(i64)` variant (appended last). Integer
///     metadata literals (`key: 42`) now archive as `Int` rather than
///     `Number`, and the new discriminant changes the enum's archived
///     layout, so old bytes must be regenerated.
/// v12: `CachedOptions` gained `display_precision`, `use_precise_interpolation`,
///     and `plugin_processing_mode` — previously dropped, so a cache hit
///     silently ignored `option "display_precision" "USD:0.0001"` (formatting
///     fell back to inferred precision) and the other two settings. New fields
///     change the archived layout, so old bytes must be regenerated.
/// v18: arithmetic in a COST SPEC is now evaluated rather than truncated to
///     its first operand (#1939). `{10.00 * 3 USD}` previously archived a
///     cost of `10.00`; it now archives `30.00`. The layout is unchanged, so
///     nothing here would REJECT the old bytes — which is exactly why the
///     bump is required: a stale cache would keep serving the truncated cost
///     basis, and the file would keep failing to balance, on a build that has
///     the fix. Verified by hitting precisely that during development.
/// v19: arithmetic is now evaluated in METADATA values and BALANCE
///     TOLERANCES as well as cost specs (#1944). `key: 2 * 3` archives 6 not
///     2, and `~ 0.005 * 2` archives 0.010 not 0.005. Values again, not
///     layout — and again the reason the bump is mandatory: a stale cache
///     would keep serving the truncated tolerance and keep rejecting a file
///     the fixed build accepts.
/// v20: account names accept any NON-ASCII character inside a component
///     (#1930). A ledger that previously failed to parse now yields
///     directives, and one that parsed may gain account names it did not
///     have. Layout unchanged, so old bytes would be accepted and a cached
///     PARSE FAILURE served on a build that can read the file.
/// v21: a `#tag` / `^link` on a directive that does not take one is now a
///     parse error (#1949). A file that previously loaded clean can now carry
///     errors, so a stale cache would serve the old clean parse on a build
///     that objects.
/// v22: a metadata key now needs at least two characters, as in beancount
///     (#1955). A file using `k: 42` previously loaded clean and now carries a
///     parse error, so a stale cache would serve the old clean parse on a
///     build that objects.
/// v23: a `^link` is no longer accepted as a metadata VALUE (#1954), so a
///     file using `ref: ^x` moves from clean to erroring. A stale cache would
///     serve the old clean parse.
/// v24: tags and links are no longer accepted as `custom` / `pushmeta`
///     values (#1958), so a file using them moves from clean to erroring and
///     a stale cache would serve the old clean parse.
/// v25: transaction headers beancount's grammar rejects are now parse errors
///     (#2008) - a third header string, a string after a tag/link, or junk
///     after the narration. Same reasoning as v24: those files move from
///     clean to erroring, and this was observed for real - the first
///     `rledger check` run against the fixtures after the change reported
///     only the old downstream `E1001`s, because the cache still held the
///     permissive parse.
/// v26: malformed cost-spec component lists are now parse errors (#2008 cases
///     1 and 2) - an empty comma-delimited component, or a token after a
///     component is already complete. Same clean-to-erroring move as v25, and
///     a separate version because a cache written between the two lands is
///     stale for this change even though it carries v25.
/// v27: a cost spec with no number the author wrote now archives `number:
///     None` instead of an invented zero (#2008). `{ # CCY}` used to become
///     `Compound { per_unit: 0, total: 0 }`, and a malformed spec had a number
///     scraped out of it. Both changed the ARCHIVED `CostSpec`, so a stale cache
///     would serve the invented number to a build that no longer produces one.
///
/// v28: a literal `-0.00` now parses to an UNSIGNED zero (matching
///     beancount, whose parser yields `Decimal('0.00')`), where the green
///     path's bare `-n` previously archived a signed zero. That is parser
///     OUTPUT, so a stale cache would keep serving `-0.00` from a build that
///     no longer produces one.
///
/// v29: `Posting::cost` and `Posting::price` are boxed. rkyv mirrors the
///     in-memory layout, so `ArchivedPosting` changed shape — a v28 file read
///     as v29 would interpret an inline `CostSpec` as a relative pointer.
///     This is a layout change rather than a content change, so unlike the
///     entries above nothing about the ledger's meaning moved.
///
///   v30: options declared in an INCLUDED file are no longer applied unless
///     they accumulate across includes (#2151). `Options` is part of the
///     cached payload, so a v29 cache replays the old resolution and
///     resurrects the behavior: a sub-ledger's `booking_method` still
///     changing lot selection, a sub-ledger's `inferred_tolerance_default`
///     still letting an unbalanced transaction pass. Caught exactly that way
///     while testing the fix -- the matrices kept diverging until the stale
///     caches were cleared.
///
/// v31: `Note` gained `tags` and `links` (#2160). The parser always accepted
///     them on a note header and threw them away; now it keeps them, so the
///     archived layout has two more fields. Without the bump a cache written
///     by an older binary deserializes into the new struct and every note
///     comes back with no tags -- the exact bug, resurrected from disk.
///
/// v32: a blank line before a `note` or `document` no longer eats its tags
///     and links (#2160 review). Parser OUTPUT, not layout: the archived
///     shape is v31's, but a v31 cache holds the empty tag lists the old
///     parser produced, and this build would serve them as fact.
///
/// v33: `~` ends a balance's amount expression, so `0.25 + 0.75 ~ 0.01 USD`
///     parses instead of erroring; and a `price` now refuses a tolerance it
///     used to accept and half-read (#2191). Parser OUTPUT in BOTH
///     directions: a v32 cache holds the error for the balance and the
///     truncated 1.10 for the price, and this build produces neither.
///
/// v34: a `query` carrying a tag or link is now diagnosed (#2194). The
///     DIRECTIVE is unchanged -- `reject_tags_and_links` records an error and
///     conversion still emits the `Query`, as it does for the other seven
///     directives that refuse tags. What moves is the error list, and that is
///     enough: a file with a tagged query used to parse clean and was
///     therefore cacheable, so a v33 blob exists for it, and replaying that
///     blob skips the parse that would now complain. Measured rather than
///     assumed: a pre-#2194 binary run on a tagged query reports 0 errors and
///     writes a cache, and this build reading that same blob reports 0 errors
///     WITHOUT this bump and 2 WITH it. The bump is what surfaces the
///     diagnostic.
///
/// v35: a balance tolerance whose currency disagrees with the amount's, or
///     which carries a second juxtaposed number, is diagnosed instead of
///     read in part and discarded in part (#2193). Like v34 the DIRECTIVE is
///     unchanged and the error list is what moves — and like v34 that is
///     enough, because such a file used to parse clean and was therefore
///     cacheable, so replaying its v34 blob skips the parse that now
///     complains.
///
/// v36: a `*` that begins a cost component anywhere in the list is the merge
///     marker, so `{100.00 USD, *}` parses with `merge: true` (#2329). It used
///     to parse as a plain per-unit spec, so a v35 blob of such a file would
///     keep serving a plain spec and book it as a lot filter.
///
/// v37: the account-name options (`account_previous_*`, `account_current_*`,
///     `account_unrealized_gains`, `account_rounding`) are LEAF names under a
///     root, as beancount defines them, and their defaults changed from full
///     names (`Equity:Opening-Balances`) to leaves (`Opening-Balances`)
///     (#2408). A v36 entry archives the old full-name defaults, which the new
///     code would read as leaves and resolve to `Equity:Equity:Opening-Balances`.
///
/// v38: tags and links are a sorted, deduplicated set (`SortedSet`, #2545),
///     and `pushtag` also tags `document` and `note` entries (#2544). The
///     archived bytes keep their layout (the set archives its backing `Vec`),
///     but a v37 blob holds tags in written order, duplicates included, and
///     untagged documents and notes, which the new code would serve as is.
///
/// v39: a `#tag` / `^link` line after a transaction's first posting is a
///     parse error and its tags are dropped, as beancount drops them (#2575).
///     A v38 blob of such a file holds the late tags on the transaction and
///     no error, because the file used to parse clean and was cacheable.
///
/// v40: two parser-output fixes. A transaction's header-line comment no longer
///     lands in its first posting's `comments` when a blank line or a comment
///     precedes the transaction (#2628), and that transaction's deprecated
///     `|` is diagnosed again. And `\b` / `\f` in a quoted string decode to
///     U+0008 / U+000C, as in beancount, instead of `b` / `f` (#2672). A v39
///     blob holds the misplaced comment, no `|` warning, and the old strings.
///
/// v41: a file's includes and relative `document` paths resolve next to the
///     path it was opened by, symlinks kept, as beancount resolves them
///     (#2635), and `files` holds those opened paths. A v40 entry of a ledger
///     reached through a symlink holds the files next to the link's TARGET,
///     still unchanged and so still hash-valid, and would keep serving them.
///
/// v42: `Posting`/`Transaction` store their `meta` map and comment lists
///     boxed-while-nonempty (`MetaMap`/`CommentList`), so the archived
///     fields are `Option<Box<..>>` where they were a bare map/`Vec`. The
///     in-memory layout rkyv mirrors moved, so a v41 blob would
///     deserialize into the new structs as junk. `MetaValue`,
///     `CostNumber` and the map's own entry encoding are untouched.
///
/// v43: every variant's `meta` map is a `MetaMap` (boxed-while-nonempty,
///     like v42's `Posting`/`Transaction` fields) and `SortedSet` holds its
///     elements in an `Option<Box<Vec<T>>>`, so `TagSet`/`LinkSet` shrink
///     to a pointer. The archived field shapes moved the same way, so a
///     v42 blob would deserialize into the new structs as junk.
///     `MetaValue`, `CostNumber` and the map's entry encoding are
///     untouched.
///
/// v44: PARSER OUTPUT changed, no archived layout moved (#2769). A column-0
///     `#` comment on a CRLF line no longer claims the `\r` its line ending
///     also starts at, so a span that covered such a comment shrinks by one
///     byte: a file ending in a CRLF `#` comment parsed clean before and
///     cached its last directive's span one byte past the end of the file.
///
/// v45: PARSER OUTPUT changed, no archived layout moved (#2775). A `"` in
///     a column-0 `#` comment no longer opens a string that swallows the
///     directives after it. Such a file parsed with NO errors before, so it
///     was cached with those directives missing; a v44 blob would keep
///     hiding them.
///
/// v46: PARSER OUTPUT changed, no archived layout moved (#2778). A `"` in
///     an org-mode `*` heading no longer opens a string that swallows the
///     directives after it. Such a file parsed with NO errors before, so it
///     was cached with those directives missing; a v45 blob would keep
///     hiding them.
///
/// v47: PARSER OUTPUT changed, no archived layout moved (#2783). An
///     indented top-level `*` line is now an error instead of a silenced
///     org-mode heading. Such a file parsed with NO errors before, so it was
///     cached as clean; a v46 blob would keep reporting it clean.
///
/// v48: PARSER OUTPUT changed, no archived layout moved (#2784). An
///     unterminated `"` is an error on its own line and the directives
///     after it are kept, where they were lost behind one error that ran to
///     the end of the file.
///
/// v49: PARSER OUTPUT changed, no archived layout moved (#2774). A run of
///     stray `\r` bytes before a line ending, or at the end of the file, is
///     trivia where it was an error, so such a file now parses with no errors
///     and its directives intact.
///
/// v50: PARSER OUTPUT changed, no archived layout moved (#2802). A stray token
///     on a non-transaction directive's header line (`open! Assets:A`,
///     `open Assets:A U*SD`) is a parse error where it loaded clean, and the
///     directive is kept. A `/`-currency with a digit after the slash (`/6J`)
///     lexes as one currency where it split into `/`, `6`, `J`.
///
/// v51: PARSER OUTPUT changed, no archived layout moved (#2802, stage 2). A
///     stray token on a metadata line (`kk: "v" !`, `kk: USD,EUR`) is a parse
///     error where it loaded clean, and the directive is kept.
///
/// v52: PARSER OUTPUT changed, no archived layout moved (#2806, #2812). An
///     arithmetic expression in a `custom` value is evaluated (`10/4 USD` is
///     `2.5 USD`, not `10` and `4 USD`), a `pushmeta` value is read like a
///     metadata value, and a metadata or `pushmeta` expression with no value
///     (`1/0`) is an error with no value instead of its first number.
///
/// v53: PARSER OUTPUT changed, no archived layout moved (#2802, stage 3). A
///     stray token in a transaction header or posting line is a parse error
///     where it loaded clean (the transaction is kept), as are some posting
///     errors beancount's builder reports (a negative price, a duplicate cost,
///     date or label); `!Assets:A` and `% Assets:A` are flagged postings and
///     `--1 USD` is 1 USD, where they were errors or dropped.
///
/// v54: PARSER OUTPUT changed, no archived layout moved. A posting whose cost
///     and price currencies are both written and differ (`{100 USD} @ 120 EUR`)
///     is a parse error, a purchase too, where a purchase loaded clean.
///
/// v55: PARSER OUTPUT changed, no archived layout moved. A date in a value
///     position that is not a real calendar date (`kk: 2024-02-30`, a `custom`
///     or `pushmeta` value, a cost date), and a year-0 date, are parse errors,
///     where they loaded as no value (#2811).
///
/// v56: PARSER OUTPUT changed, no archived layout moved. Pushed metadata
///     (`pushmeta`) reaches transactions only, and a key a transaction writes
///     itself wins over a pushed one (#2812).
///
/// v57: PARSER OUTPUT changed, no archived layout moved. A date with extra
///     digits (`02024-01-01`, `2024-001-01`) is one date, as in beancount, where
///     it was an error or a number expression (#2808); every invalid date is
///     reported, and stands for its line (#2856).
///
/// v58: PARSER OUTPUT changed, no archived layout moved (#2779). A column-0
///     `!`, `&`, `?` or `:` line is ignored, as in beancount, where it was an
///     error; a bare `#`, `%` or `*` line is an error, as in beancount, where it
///     loaded with no error. A v57 blob would keep serving either file with its
///     old errors.
///
/// v59: PARSER OUTPUT changed, no archived layout moved (#2787). A line
///     beancount cannot read gets as many errors as beancount reports for it:
///     an `ERROR_TOKEN` error inside a line error, which stood for the same
///     problem, is no longer reported twice. A v58 blob would keep serving such
///     a file with its old errors.
///
/// v60: PARSER OUTPUT changed, no archived layout moved (#2813). `True`,
///     `true`, `False` and `false` are no longer booleans, an indented line
///     after a directive that takes no metadata is an error, and so is a
///     posting's `filename:` / `lineno:`, as in beancount. A v59 blob would
///     keep serving such a file with its old values and no error.
///
/// v61: ARCHIVED LAYOUT moved (#2835). `Metadata` is a vector of entries with
///     interned keys, in source order, where it was a hash map with `String`
///     keys. A v60 blob would be read at the wrong offsets.
///
/// v62: PARSER OUTPUT changed, no archived layout moved (#2893). A metadata
///     key repeated on a transaction or a posting keeps its first value, as in
///     beancount, and is a parse error; it kept the last value with no error.
///     A v61 blob would keep serving the last value.
///
/// v63: PARSER OUTPUT changed, no archived layout moved (#2872). An invalid
///     token runs to the next space, tab or line end, as beancount's does, and
///     is one error; each invalid token on a line is reported, with the
///     grammar's error only when it fails first; a `"` or `;` glued into one
///     opens no string or comment; a Unicode digit is no number; and a
///     `pushtag`-like header with an invalid token changes no state. A v62
///     blob would keep serving such a file with its old errors and values.
///
/// v65: PARSER OUTPUT changed, no archived layout moved (#2905). A transaction
///     with no flag after its date (`2024-01-02 "x"`) is a parse error, as in
///     beancount, and a header that starts with a tag or a link no longer
///     reports its postings. An older blob would keep serving such a file with no
///     error.
///
/// v66: PARSER OUTPUT changed, no archived layout moved (#2906). Any non-ASCII
///     character starts an account component, as in beancount's lexer, so
///     `Assets:٣Foo` is one account, not stray tokens; the name is judged
///     after lexing (`E1005`). A v65 blob would keep serving such a file with
///     its old parse errors.
///
/// v67: PARSER OUTPUT changed, no archived layout moved (#2910). A BOM (U+FEFF)
///     inside a string literal or a comment, or glued into an account, is
///     content, as in beancount, where it was a `BomInDirectiveBody` parse
///     error. An older blob would keep serving such a file with that error.
///
/// v68: LOADER OUTPUT changed and ARCHIVED LAYOUT moved (#2911). An option
///     value its converter rejects (an invalid `name_*` root, `account_*` leaf,
///     `booking_method` or `plugin_processing_mode`) is reported and no longer
///     applied, as in beancount: the cached options keep the default or an
///     earlier valid value, and `set_options` no longer lists the option.
///     `CachedOptions` gains `rejected_booking_method`, so a query refuses on
///     a cache hit too. An older blob would keep serving the rejected value,
///     and be read at the wrong offsets.
///
/// v69: LOADER OUTPUT changed and ARCHIVED LAYOUT moved (#2925). Option
///     values are read as beancount reads them (`render_commas "yes"` is
///     true, `inferred_tolerance_default "A:B:0.01"` is currency `A:B`,
///     `tolerance_multiplier ""` is 0), and `CachedOptions` drops
///     `use_legacy_fixed_tolerances` and `experiment_explicit_tolerances`,
///     which are unknown options now. An older blob would keep serving the
///     old values, and be read at the wrong offsets.
///
/// v71: LOADER OUTPUT changed, no archived layout moved (#2925). A `documents`
///     option in an included file is ignored with the `E7009` warning, as in
///     beancount, which keeps only the top-level file's roots: its directory
///     is no longer scanned, so the `document` entries found under it are
///     gone. A v69 blob of a ledger whose include sets an existing
///     `documents` root would keep serving those entries with no `E7009`.
///     (v70 and v72 were held by #2931 and never released: it changes the
///     parser's output only for an input with a parse error, which no cache
///     blob is saved for, so it needs no loader version.)
///
/// v73: PARSER OUTPUT changed, no archived layout moved (#2932). An invalid
///     token after a lone header string moves it to no other field:
///     `* "p" <bad>` keeps payee `p` and an empty narration, where `p` loaded
///     as the narration with no payee. Every such header is a parse error,
///     and this cache is saved only for a load with no errors (`rledger`'s
///     `loadcache`), so no blob holds the old fields; the bump only keeps the
///     convention that a parser output change bumps both caches, which
///     `rustledger-wasm` pins.
///
/// v74: PARSER OUTPUT changed, no archived layout moved (#2928). A `#!` or
///     `#+` that does not start its line is a `#` and the token after it, as
///     in beancount, not a comment running to the end of the line. So an
///     indented `#+STARTUP` or `#!` line, under any directive, is a parse
///     error where it was a comment, and an invalid token after a mid-line
///     one is reported. Such a ledger loaded with no error on v73, so a v73
///     blob of it would keep serving that error-free load.
///
/// v75: PARSER OUTPUT changed, no archived layout moved (#2951). A second date
///     in a transaction header (`2024-01-02 * 2024-01-03 "n"`) is a parse
///     error, as in beancount, where it was accepted with no error. Such a
///     ledger loaded with no error on v74, so a v74 blob of it would keep
///     serving that error-free load.
///
/// v76: ARCHIVED LAYOUT moved, loader output unchanged (#3002).
///     `CachedOptions` gains `warnings` and `value_sites`, so a load with an
///     option warning (an `E7009` for an included file's `option "title"`)
///     is cached and its warnings replayed on a hit, where it was never
///     cached before. A v75 blob would be read at the wrong offsets.
///     `rustledger-wasm` archives no `CachedOptions`, so only its pin moves.
///
/// v77: ARCHIVED LAYOUT moved (#2936). `CacheEntry` gains `includes`, the
///     files each cached file includes, so a hit ranks its files in
///     beancount's breadth-first parse order (`SourceMap::parse_ranks`), as
///     the load did; a v76 blob would be read at the wrong offsets.
///     `rustledger-wasm` archives no `CacheEntry`, but the file ranks it
///     archives per directive now come in that order, so it bumps its own
///     version too.
///
/// v78: CACHED VALUES changed (#3038). `operating_currency` is merged across
///     files in beancount's breadth-first parse order without repeats, and
///     `display_precision` takes the top-level (first parsed) file's value
///     over an included file's (`Options::merge_across_files`); a v77 entry
///     holds the depth-first, repeated, last-wins values. The layout is
///     unchanged. `rustledger-wasm` archives the options it reports, so it
///     bumps its own version too.
/// v79: ARCHIVED LAYOUT moved.
///     `CachedPlugin` gains `file_id`, the file that declares the plugin: a
///     plugin declared in more than one file runs from the first of them
///     only, in beancount's breadth-first file order
///     (`crate::plugins_in_run_order`), and a hit, which restored every
///     plugin as file 0, ran a repeat twice and the files' plugins in
///     depth-first order. A v78 blob would be read at the wrong offsets.
///     `rustledger-wasm` archives no `CachedPlugin`, so only its pin moves
///     (its own version moves for the plugins' output).
/// v80: CACHED VALUES changed. `option
///     "allow_deprecated_none_for_tags_and_links"` raises `E7004`
///     (deprecated, as in beancount) where it raised `E7001` (unknown
///     option), and a hit replays the option warnings it cached (v76), so a
///     v79 entry would keep serving the `E7001`. The layout is unchanged.
///     `rustledger-wasm` archives no `CachedOptions`, so only its pin moves
///     (its own version moves for the new validation findings).
/// v81: PARSER OUTPUT moved (after #3057's v80).
///     A `;`, `%`, `#!` or `#+` comment runs through a `\r` with more of the
///     line after it to the end of its line, as beancount's `;.*` reads it,
///     so a directive's or posting's comment text holds the rest of the line
///     (`; c\rmore`, which an older entry holds as `; c`). The layout is
///     unchanged. `rustledger-wasm` archives the same directives, so it bumps
///     its own version too.
/// v82: CACHED VALUES changed (after #3060's v81). A file with bytes that
///     are not UTF-8 has parse errors now (an invalid token, or an
///     undecodable string) where it had none, and a load with parse errors
///     is never cached; an older entry for such a file would keep serving
///     the error-free load. The layout is unchanged; `rustledger-wasm` only
///     moves its pin.
/// v83: PARSER OUTPUT moved (after #3059's v82). A `pushtag`, `poptag`,
///     `pushmeta` or `popmeta` takes effect exactly where beancount's grammar
///     builds it (the error oracle's record), so one its error recovery builds
///     in the middle of a broken line now pushes or pops: the tags and
///     metadata of later directives, and the push/pop errors, move. Every such
///     source has a parse error, which is never cached, but the bump keeps a
///     stale entry from any older build out regardless. The layout is
///     unchanged. `rustledger-wasm` archives the same directives, so it bumps
///     its own version too.
/// v84: CACHED VALUES changed (after #3096's v83). A second BOM at the
///     start of a file is reported (`P0026`) where line 1 was read as a
///     comment and the file loaded clean (`<BOM><BOM>; x`), and a load with
///     parse errors is never cached; an older entry for such a file would
///     keep serving the error-free load. The layout is unchanged.
///     `rustledger-wasm` bumps its own version too.
/// v85: PARSER OUTPUT moved (after #3101's v84).
///     A stray `\r` after a line's first token is a blank, as in beancount,
///     so a file holding one between two tokens (`10\r USD`, `@@\r 9 EUR`)
///     parses clean, with the posting's units and price it used to drop.
///     Every such file had a parse error, and a load with parse errors is
///     never cached, so no older entry should serve it; the version moves
///     with the parser output all the same. The layout is unchanged.
///     `rustledger-wasm` archives the same directives, so it bumps its own
///     version too.
/// v86: PARSER OUTPUT moved (after #3099's v85).
///     A number beyond `rust_decimal`'s precision is reported wherever it
///     stands (P10): in a cost spec, a balance tolerance, a metadata, `custom`
///     or `pushmeta` value it was dropped with no error, so such a file loaded
///     clean and could be cached. A load with parse errors is never cached; an
///     older entry for such a file would keep serving the error-free load. The
///     layout is unchanged. `rustledger-wasm` bumps its own version too.
/// v87: PARSER OUTPUT moved (after #3158's v86).
///     A run of blanks holding a stray `\r` that starts a line is a `CR_BLANK`
///     token, no indent, so the line reads at column 0, as in beancount: a
///     directive after it (`\r2024-01-01 open Assets:A`) loads where it was a
///     parse error and dropped. Such a file had a parse error and was never
///     cached; the version moves with the parser output all the same. The
///     layout is unchanged. `rustledger-wasm` bumps its own version too.
/// v88: PARSER OUTPUT moved (after #3162's v87).
///     A second BOM at the start of a file reports line 1 as any later line
///     starting with one does: one `P0026` at the BOM, where `<BOM><BOM>*x`
///     named the `x` (`P0012`). Such a file has a parse error and is never
///     cached; the version moves with the parser output all the same. The
///     layout is unchanged. `rustledger-wasm` bumps its own version too.
/// v89: ARCHIVED LAYOUT moved (after #3168's v88). `CachedOptions` gained
///     `use_total_cost_lot_matching`, the experimental option of
///     beancount#1055, which changes how a total-only reduction books. An
///     older entry for a file setting it also replays the `E7001` (unknown
///     option) it raised then. `rustledger-wasm` archives no `CachedOptions`,
///     but a `Ledger` it caches holds booked directives, which move for such
///     a file, so it bumps its own version too.
/// v90: PARSER OUTPUT moved (#3188). An arithmetic expression nested too deep
///     for beancount's parser (about 10,000 levels) is a parse error (`P0012`)
///     in an otherwise clean file, which loaded clean before, so an older
///     entry for such a file replays no error. Such a file has a parse error
///     and is never cached now. The layout is unchanged. `rustledger-wasm`
///     bumps its own version too.
/// v91: LAYOUT moved. Every `InternedStr` (account, currency, payee,
///     narration, tag, link, metadata key) archives as a `u32` index into a
///     table of the distinct strings stored once after the entry
///     (`CacheFile`), where each occurrence was its own string; a hit then
///     validates and allocates each distinct string once. A v90 blob read as
///     v91 would take string bytes for indices. `rustledger-wasm` archives the
///     same directives, so it bumps its own version too.
/// v92: PARSER OUTPUT moved (#3229). A non-zero number with so many decimal
///     places that `rust_decimal` would round it to zero
///     (`0.00000000000000000000000000000001`) is a parse error at the number,
///     where it loaded as zero in a file that loaded clean, so an older entry
///     for such a file replays the zero and no error. Such a file has a parse
///     error and is never cached now. The layout is unchanged.
///     `rustledger-wasm` bumps its own version too.
/// v93: LAYOUT moved. A `Span` archives as two `u32` offsets, where it was
///     two `usize`s; a posting's two comment lists are one
///     `PostingComments` box; a transaction's tags, links and trailing
///     comments are one `TransactionExtras` box. A v92 blob read as v93 would
///     read every span and posting at the wrong offsets. `rustledger-wasm`
///     archives the same directives, so it bumps its own version too.
/// v94: LAYOUT moved. An `open`'s booking method archives as a string-table
///     index (`InternedStr`), where it was an inline string. A `balance`'s
///     tolerance is boxed in memory but archives as the same inline 16-byte
///     decimal. A v93 blob read as v94 would read every `open` at the wrong
///     offsets. `rustledger-wasm` archives the same directives, so it bumps
///     its own version too.
/// v95: PARSER OUTPUT moved (#3233). A capital letter at the very end of an
///     input with no final newline (`...\n  G`), which beancount's lexer
///     rejects, is a parse error in an otherwise clean file, which loaded
///     clean before, so an older entry for such a file replays no error. Such
///     a file has a parse error and is never cached now. The layout is
///     unchanged. `rustledger-wasm` bumps its own version too.
/// v96: LAYOUT moved. `CachedPlugin` gains the declaration span so a cache
///     hit reports plugin failures at the same location as a fresh load.
///     `rustledger-wasm` archives no `CachedPlugin`, so only its pin moves
///     (its own version moves, v185, for the plugins' output).
/// v97: LAYOUT moved (#3473). `CacheEntry` gains `globs`, every include glob
///     the load expanded with what it matched, expanded again before a hit so
///     a file added under a glob is a miss. A v96 entry carries no globs and
///     would keep serving the files it read. `rustledger-wasm` archives no
///     `CacheEntry`, so only its pin moves.
/// v98: OUTPUT moved (#3482). A `document` path is stored resolved next to
///     its file, as beancount stores it, where it was stored as written. A
///     v97 entry would keep serving the path as written. `rustledger-wasm`'s
///     `Ledger` archives the loaded directives, so it bumps its own version.
/// v99: OUTPUT moved (#3518). An include glob leaves out hidden files, as
///     beancount's does. The glob check already refuses a v98 entry of a load
///     that read one, since the glob no longer matches it; the version refuses
///     it without that check. No archived encoding moves.
/// v100: OUTPUT moved (#3494). An option's site names its file by the path
///     the load opened it by (`SourceFile::display_path`), symlinks kept, where
///     it named the symlink's target; a v99 entry for a symlinked ledger
///     would keep reporting the target. A hit is also refused when the entry
///     file was opened by another path. No archived encoding moves.
///     `rustledger-wasm`'s `Ledger` archives the option sites, so it bumps
///     its own version.
/// v101: OUTPUT moved (#3591). A whole-number metadata or `custom` value
///     (`nn: 12`, `kk: 2 * 3`) is stored as `MetaValue::Number`, the
///     `Decimal` beancount loads, where it was `MetaValue::Int`; a v100 entry
///     would keep serving `Int`. No archived encoding moves.
///     `rustledger-wasm`'s `Ledger` archives the directives, so it bumps its
///     own version.
/// v102: PARSER OUTPUT moved (#3612). A comment glued to a tag, a link or a
///     longer currency that ends in a capital (`#O;c\rmore`) runs through a
///     mid-line `\r` as every other comment does; the rest of the line was
///     tokens of its own, often a parse error, so a v101 entry would keep
///     serving that error or a phantom tag. No archived encoding moves.
///     `rustledger-wasm`'s `Ledger` archives the directives, so it bumps its
///     own version.
///
/// Public so `rustledger-wasm` can pin its own cache version against this one.
/// Both caches archive the same `Vec<Directive>`, so a parser change that
/// alters PARSER OUTPUT has to bump both — and on #1942 only this one was
/// bumped, which review caught rather than any test. See
/// `loader_cache_version_is_pinned` in `rustledger-wasm/src/cache.rs`.
pub const CACHE_VERSION: u32 = 102;

/// Cache header stored at the start of cache files.
#[derive(Debug, Clone)]
struct CacheHeader {
    /// Magic bytes for identification.
    magic: [u8; 8],
    /// Cache format version.
    version: u32,
    /// BLAKE3 hash of source files (path + mtime + size).
    hash: [u8; 32],
    /// Length of the serialized data.
    data_len: u64,
}

impl CacheHeader {
    const SIZE: usize = 8 + 4 + 32 + 8;

    fn to_bytes(&self) -> [u8; Self::SIZE] {
        let mut buf = [0u8; Self::SIZE];
        buf[0..8].copy_from_slice(&self.magic);
        buf[8..12].copy_from_slice(&self.version.to_le_bytes());
        buf[12..44].copy_from_slice(&self.hash);
        buf[44..52].copy_from_slice(&self.data_len.to_le_bytes());
        buf
    }

    fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < Self::SIZE {
            return None;
        }

        let mut magic = [0u8; 8];
        magic.copy_from_slice(&bytes[0..8]);

        let version = u32::from_le_bytes(bytes[8..12].try_into().ok()?);

        let mut hash = [0u8; 32];
        hash.copy_from_slice(&bytes[12..44]);

        let data_len = u64::from_le_bytes(bytes[44..52].try_into().ok()?);

        Some(Self {
            magic,
            version,
            hash,
            data_len,
        })
    }
}

/// Compute a hash of the given files and their modification times.
///
/// Files whose metadata cannot be read (e.g., deleted between load and cache)
/// contribute only their path to the hash. This is intentional — the resulting
/// hash mismatch will cause a cache miss on next load.
fn compute_hash(files: &[&Path]) -> [u8; 32] {
    let mut hasher = Hasher::new();

    for file in files {
        // Hash the file path
        hasher.update(file.to_string_lossy().as_bytes());

        // Hash the modification time (skip silently if inaccessible)
        if let Ok(metadata) = fs::metadata(file) {
            if let Ok(mtime) = metadata.modified()
                && let Ok(duration) = mtime.duration_since(std::time::UNIX_EPOCH)
            {
                hasher.update(&duration.as_secs().to_le_bytes());
                hasher.update(&duration.subsec_nanos().to_le_bytes());
            }
            // Hash the file size
            hasher.update(&metadata.len().to_le_bytes());
        }
    }

    *hasher.finalize().as_bytes()
}

/// Environment variable that overrides the default cache filename pattern.
///
/// The value is a path that may contain `{filename}` as a placeholder for the
/// source file's basename. Relative paths are resolved against the source
/// file's directory; absolute paths are used as-is. Mirrors Python beancount's
/// `BEANCOUNT_LOAD_CACHE_FILENAME`.
pub const CACHE_FILENAME_ENV: &str = "BEANCOUNT_LOAD_CACHE_FILENAME";

/// Environment variable that disables the binary cache entirely when set.
///
/// Mirrors Python beancount's `BEANCOUNT_DISABLE_LOAD_CACHE`.
pub const DISABLE_CACHE_ENV: &str = "BEANCOUNT_DISABLE_LOAD_CACHE";

/// Returns the cache file path for a given source file.
///
/// Resolution order:
/// 1. If `BEANCOUNT_LOAD_CACHE_FILENAME` is set, substitute `{filename}` with
///    the source basename and resolve relative paths against the source dir.
/// 2. Otherwise, default to a hidden dotfile alongside the source via
///    [`default_cache_path`]: `path/to/main.beancount` →
///    `path/to/.main.beancount.cache`.
///
/// The dotfile prefix matches Python beancount's `.{filename}.picklecache`
/// convention, so the cache stays out of the way of `ls` and most file
/// explorers without breaking from the established beancount ecosystem
/// behavior. See issue #939.
///
/// This function reads process env; [`cache_path_in`] takes the settings
/// instead, so a test can pass them without touching the environment.
pub fn cache_path(source: &Path) -> PathBuf {
    cache_path_in(source, &CacheEnv::from_process())
}

/// The cache settings the two environment variables carry
/// ([`CACHE_FILENAME_ENV`], [`DISABLE_CACHE_ENV`]), as a value.
///
/// The `*_in` functions take one of these instead of reading process env, so
/// a caller (a test, chiefly) can choose the settings without `set_var`,
/// which races with every other thread reading the environment. The plain
/// functions ([`cache_path`], [`load_cache_entry`], ...) read the process
/// environment through [`CacheEnv::from_process`] and delegate.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CacheEnv {
    /// The `BEANCOUNT_LOAD_CACHE_FILENAME` pattern, if set and not empty.
    pub filename_pattern: Option<String>,
    /// Whether `BEANCOUNT_DISABLE_LOAD_CACHE` is set (to anything, including
    /// the empty string, as Python beancount checks `is None`).
    pub disabled: bool,
}

impl CacheEnv {
    /// The settings in the process environment.
    #[must_use]
    pub fn from_process() -> Self {
        Self::from_lookup(|key| std::env::var_os(key))
    }

    /// The settings `lookup` reports for the two variable names, so the
    /// reading rule can be tested without the process environment. A pattern
    /// that is empty or not valid UTF-8 counts as unset, as before.
    #[must_use]
    pub fn from_lookup(lookup: impl Fn(&str) -> Option<std::ffi::OsString>) -> Self {
        Self {
            filename_pattern: lookup(CACHE_FILENAME_ENV)
                .and_then(|v| v.into_string().ok())
                .filter(|p| !p.is_empty()),
            disabled: lookup(DISABLE_CACHE_ENV).is_some(),
        }
    }
}

/// [`cache_path`] under the settings `env`.
#[must_use]
pub fn cache_path_in(source: &Path, env: &CacheEnv) -> PathBuf {
    match &env.filename_pattern {
        Some(pattern) => resolve_cache_pattern(source, pattern),
        None => default_cache_path(source),
    }
}

/// Returns the default cache file path (no env-var lookup).
///
/// Use this when you need a path that is independent of process env, e.g.
/// in tests that mustn't be perturbed by a developer's
/// `BEANCOUNT_LOAD_CACHE_FILENAME`.
#[must_use]
pub fn default_cache_path(source: &Path) -> PathBuf {
    let mut path = source.to_path_buf();
    let name = path.file_name().map_or_else(
        || ".ledger.cache".to_string(),
        |n| format!(".{}.cache", n.to_string_lossy()),
    );
    path.set_file_name(name);
    path
}

/// Resolve a `BEANCOUNT_LOAD_CACHE_FILENAME` pattern against a source path.
///
/// The `"{filename}"` token below is a literal user-facing substitution
/// placeholder (matching Python beancount), not a `format!` argument — hence
/// the explicit allow.
#[allow(clippy::literal_string_with_formatting_args)]
fn resolve_cache_pattern(source: &Path, pattern: &str) -> PathBuf {
    let filename = source.file_name().map_or_else(
        || "ledger".to_string(),
        |n| n.to_string_lossy().into_owned(),
    );
    let resolved = pattern.replace("{filename}", &filename);
    let p = PathBuf::from(&resolved);
    if p.is_absolute() {
        return p;
    }
    source.parent().map_or(p.clone(), |parent| parent.join(&p))
}

/// Returns the legacy (pre-#939) cache path: `<source>.cache` alongside source.
///
/// Used by `save_cache_entry` to opportunistically clean up stale cache files
/// from earlier rustledger versions. Not part of the lookup path.
fn legacy_cache_path(source: &Path) -> PathBuf {
    let mut path = source.to_path_buf();
    let name = path.file_name().map_or_else(
        || "ledger.cache".to_string(),
        |n| format!("{}.cache", n.to_string_lossy()),
    );
    path.set_file_name(name);
    path
}

/// Returns true if `BEANCOUNT_DISABLE_LOAD_CACHE` is set in the environment.
///
/// Mere presence disables — value is ignored, including empty string. Matches
/// Python beancount's `os.getenv("BEANCOUNT_DISABLE_LOAD_CACHE") is None`
/// check.
#[must_use]
pub fn cache_disabled_by_env() -> bool {
    CacheEnv::from_process().disabled
}

/// Try to load a cache entry from disk.
///
/// Returns `Some(CacheEntry)` if cache is valid and file hashes match,
/// `None` if cache is missing, invalid, outdated, or
/// `BEANCOUNT_DISABLE_LOAD_CACHE` is set.
pub fn load_cache_entry(main_file: &Path) -> Option<CacheEntry> {
    load_cache_entry_in(main_file, &CacheEnv::from_process())
}

/// [`load_cache_entry`] under the settings `env`.
#[must_use]
pub fn load_cache_entry_in(main_file: &Path, env: &CacheEnv) -> Option<CacheEntry> {
    let data = read_cache_archive(main_file, env)?;
    let archived = access_fresh_archive(&data)?;
    if !opened_as_cached(archived, main_file) {
        return None;
    }
    deserialize_entry(archived)
}

/// Whether the cached load was of `main_file` opened by the same path: the
/// entry's first file, the entry file as that load opened it, is `main_file`
/// once both are made absolute with `.` and `..` folded, symlinks kept
/// ([`crate::FileSystem::normalize_lexical`]).
///
/// A cache file can be shared by two spellings of one ledger (a
/// `BEANCOUNT_LOAD_CACHE_FILENAME` with no `{filename}` in it serves every
/// ledger), and the spelling matters: the entry's files are the paths the
/// load opened, which every location reports (#3494), and the includes
/// resolve next to the path opened, not its target (#2635). So a ledger
/// opened through a symlink does not take the entry its target saved, nor
/// another ledger's. Stricter than beancount, whose pickle cache checks the
/// loaded files' hash only.
fn opened_as_cached(archived: &ArchivedCacheFile<'_>, main_file: &Path) -> bool {
    let fs = crate::DiskFileSystem;
    archived.value.files.first().is_some_and(|first| {
        crate::FileSystem::normalize_lexical(&fs, Path::new(first.as_str()))
            == crate::FileSystem::normalize_lexical(&fs, main_file)
    })
}

/// `fs::read`, reading a large file several pieces at once
/// ([`read_at_parallel`]): on a 142 MB ledger one thread took 95 ms.
///
/// The bytes are `fs::read`'s. The file's length is taken first and the
/// pieces read to it; a file that turns out shorter or longer than that
/// (written to meanwhile) is read again by `fs::read`.
fn read_whole_file(path: &Path) -> std::io::Result<Vec<u8>> {
    let mut file = fs::File::open(path)?;
    let Ok(len) = usize::try_from(file.metadata()?.len()) else {
        return fs::read(path);
    };
    if len < 2 * ARCHIVE_READ_CHUNK {
        return fs::read(path);
    }
    let mut bytes = vec![0u8; len];
    if read_at_parallel(&file, &mut bytes, 0).is_err() || !at_end(&mut file, len) {
        return fs::read(path);
    }
    Ok(bytes)
}

/// Whether `file` ends at byte `len`: nothing more to read there.
fn at_end(file: &mut fs::File, len: usize) -> bool {
    use std::io::{Seek, SeekFrom};
    let mut probe = [0u8; 1];
    file.seek(SeekFrom::Start(len as u64)).is_ok() && matches!(file.read(&mut probe), Ok(0))
}

/// A cached source file, read as a fresh load reads it.
struct ReadSource {
    /// Its identity, re-derived the way the loader derives it.
    canonical: PathBuf,
    /// The path it was opened by.
    path: PathBuf,
    content: crate::SourceText,
}

/// Read each of `paths` for the source map of a cache hit, `None` for a file
/// that can no longer be read, in `paths` order. Several files are read at
/// once.
fn read_sources(paths: &[PathBuf]) -> Vec<Option<ReadSource>> {
    use rayon::prelude::*;
    paths
        .par_iter()
        .map(|path| {
            // Read bytes + lossy UTF-8 to match `DiskFileSystem::read`
            // (the uncached loader path). `read_to_string` would error
            // and silently skip a non-UTF8 source file, leaving the
            // cache-hit source map missing text the uncached run has -
            // an error-reporting parity gap.
            //
            // Structured exactly as `DiskFileSystem::read` rather than as
            // `from_utf8_lossy(&bytes).into_owned()`, which is the same
            // operation by a much slower route: it validates through
            // `Utf8Chunks` a byte at a time instead of the word-at-a-time
            // check `String::from_utf8` runs, and then copies the whole file
            // even when every byte was already valid. `String::from_utf8`
            // takes the `Vec` by value and keeps the allocation. Only a
            // genuinely non-UTF-8 file pays for the lossy rebuild, and that
            // branch produces the identical string.
            let bytes = read_whole_file(path).ok()?;
            Some(ReadSource {
                canonical: crate::FileSystem::normalize(&crate::DiskFileSystem, path),
                path: path.clone(),
                content: crate::SourceText::from_utf8_lossy(bytes),
            })
        })
        .collect()
}

/// The archive of a cache file, in memory: its bytes after the header,
/// aligned for every archived type.
///
/// Held as `u128` words rather than in an `AlignedVec`. A zeroed `Vec` of
/// words is allocated zeroed (`calloc`), which for a buffer this size is
/// fresh pages the kernel zeroes as they are first touched, where
/// `AlignedVec::resize` wrote every zero itself, on one thread, before a
/// single byte was read: on a 359 MB cache that was 165 ms, more than the
/// read. The reads then fill the buffer from several threads at once
/// ([`read_cache_archive`]), so the first touch of each page is spread
/// across them too.
struct CacheArchive {
    words: Vec<u128>,
    len: usize,
    /// The header's hash of the source files the archive was made from.
    hash: [u8; 32],
}

impl std::ops::Deref for CacheArchive {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &bytemuck::cast_slice(&self.words)[..self.len]
    }
}

/// Bytes per read of a cache archive: each thread reading it takes one such
/// piece at a time. Large enough that a read is mostly copying, small enough
/// that a 100 MB archive keeps every thread busy.
const ARCHIVE_READ_CHUNK: usize = 4 << 20;

/// The archive of `main_file`'s cache file, read whole, when there is one
/// for this format: `None` when the cache is disabled, the file is missing,
/// or its header names another format or a length the file does not have.
fn read_cache_archive(main_file: &Path, env: &CacheEnv) -> Option<CacheArchive> {
    if env.disabled {
        return None;
    }
    let cache_file = cache_path_in(main_file, env);
    let mut file = fs::File::open(&cache_file).ok()?;

    // Read header
    let mut header_bytes = [0u8; CacheHeader::SIZE];
    file.read_exact(&mut header_bytes).ok()?;
    let header = CacheHeader::from_bytes(&header_bytes)?;

    // Validate magic and version
    if header.magic != *CACHE_MAGIC {
        return None;
    }
    if header.version != CACHE_VERSION {
        return None;
    }
    // The archive must fill the rest of the file exactly. A file cut short
    // (a crash before its pages reached the disk; no writer now leaves one, see
    // `write_cache_file`) is rejected here rather than by `read_exact`
    // below, and a corrupted length no longer sizes the buffer: a huge one
    // used to crash the process trying to allocate it.
    let file_len = file.metadata().ok()?.len();
    if header.data_len.checked_add(CacheHeader::SIZE as u64) != Some(file_len) {
        return None;
    }

    // Read data, straight into a buffer aligned for every archived type.
    // rkyv reads the archive in place, and `ArchivedMetaValue` (every
    // `custom` value and metadata entry) needs 8-byte alignment. A
    // `Vec<u8>` promises only 1; it worked because the system allocator
    // happens to hand back 16-aligned blocks, which nothing guarantees (the
    // WASM cache, whose archive sits after its header, failed on exactly this:
    // #2934).
    //
    // `u128` words are 16-aligned on the targets rustledger builds for; a
    // target where they are not is refused here (a cache miss, never a
    // misaligned read).
    let len = usize::try_from(header.data_len).ok()?;
    let mut words = vec![0u128; len.div_ceil(16)];
    let bytes: &mut [u8] = &mut bytemuck::cast_slice_mut(&mut words)[..len];
    if bytes.as_ptr().align_offset(16) != 0 {
        return None;
    }
    read_at_parallel(&file, bytes, CacheHeader::SIZE as u64).ok()?;
    Some(CacheArchive {
        words,
        len,
        hash: header.hash,
    })
}

/// Fill `buf` from `file` starting at byte `offset`, several pieces at once
/// where the platform reads at an offset without moving a shared cursor.
fn read_at_parallel(file: &fs::File, buf: &mut [u8], offset: u64) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use rayon::prelude::*;
        use std::os::unix::fs::FileExt;
        buf.par_chunks_mut(ARCHIVE_READ_CHUNK)
            .enumerate()
            .try_for_each(|(i, piece)| {
                let at = offset + (i * ARCHIVE_READ_CHUNK) as u64;
                file.read_exact_at(piece, at)
            })
    }
    #[cfg(not(unix))]
    {
        use std::io::{Seek, SeekFrom};
        let mut file = file;
        file.seek(SeekFrom::Start(offset))?;
        file.read_exact(buf)
    }
}

/// Validate `data` as a cache archive, and check it is for the files as they
/// are now, BEFORE anything is deserialized: a stale cache is rejected from
/// the archived file list and globs alone instead of after building every
/// directive.
fn access_fresh_archive(data: &CacheArchive) -> Option<&ArchivedCacheFile<'_>> {
    let archived = rkyv::access::<ArchivedCacheFile<'_>, rkyv::rancor::Error>(data).ok()?;
    let file_paths: Vec<PathBuf> = archived
        .value
        .files
        .iter()
        .map(|f| PathBuf::from(f.as_str()))
        .collect();
    let file_refs: Vec<&Path> = file_paths.iter().map(PathBuf::as_path).collect();
    if data.hash != compute_hash(&file_refs) {
        return None;
    }
    if !globs_match_as_cached(&archived.value.globs) {
        return None;
    }
    Some(archived)
}

/// Whether every include glob of a cached load matches now exactly what it
/// matched then (#3473).
///
/// The source hash covers the files the load read, which catches one of them
/// changing, disappearing or being renamed away, but not a file created since
/// under a glob: that file is none of them. Each pattern is expanded again by
/// the loader's own expansion ([`crate::DiskFileSystem`]'s
/// [`crate::FileSystem::glob`]), the one a fresh load would run, so the two
/// cannot disagree on what a pattern matches; a glob that now fails is a miss.
///
/// Stricter than beancount, whose pickle cache hashes the loaded files only
/// (`compute_input_hash(options_map["include"])`) and so serves the same
/// stale answer: we refuse the hit instead.
fn globs_match_as_cached(globs: &[ArchivedCachedGlob]) -> bool {
    globs.iter().all(|glob| {
        let Ok(now) = crate::FileSystem::glob(&crate::DiskFileSystem, glob.pattern.as_str()) else {
            return false;
        };
        now.len() == glob.matches.len()
            && now
                .iter()
                .zip(glob.matches.iter())
                .all(|(path, cached)| path.to_string_lossy() == cached.as_str())
    })
}

/// Directives per piece of a parallel deserialization: enough that
/// installing the string table per piece is noise.
const DESERIALIZE_CHUNK: usize = 2048;

/// Deserialize a validated archive's entry under its string table: each
/// distinct string is built once and every `InternedStr` shares its `Arc`, so
/// equal strings share a pointer without the `reintern_directives` walk (see
/// `load_result_cached`). A damaged index fails the deserialization.
///
/// The directives, nearly all of an archive, are deserialized in pieces on
/// the rayon pool, each piece under the same restored table
/// ([`RestoredStrings`](rustledger_core::intern::RestoredStrings)): on one
/// thread they were the largest part of a warm `rledger check`. The pieces
/// are put back in archive order, so the result is the one a single
/// `rkyv::deserialize` of the entry gives
/// (`parallel_deserialization_matches_sequential`).
fn deserialize_entry(archived: &ArchivedCacheFile<'_>) -> Option<CacheEntry> {
    use rayon::prelude::*;
    use rkyv::rancor::Error;
    use rustledger_core::intern::{InternedStr, RestoredStrings};

    let strings = RestoredStrings::new(
        archived
            .strings
            .as_slice()
            .par_iter()
            .map(|s| InternedStr::new(s.as_str()))
            .collect(),
    );
    let value = &archived.value;
    // Collected straight into the one `Vec` (`collect_into_vec` writes each
    // directive at its index), not as pieces joined afterwards, which held
    // every directive twice at the peak. A directive that fails to
    // deserialize (a damaged string index) leaves a placeholder in its slot
    // and fails the whole load below.
    let failed = std::sync::atomic::AtomicBool::new(false);
    let mut directives: Vec<Spanned<Directive>> = Vec::new();
    value
        .directives
        .as_slice()
        .par_iter()
        .with_min_len(DESERIALIZE_CHUNK)
        .map_init(
            || strings.install(),
            |_, archived| {
                rkyv::deserialize::<Spanned<Directive>, Error>(archived).unwrap_or_else(|_| {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    Spanned::new(
                        Directive::Close(rustledger_core::Close::new(
                            rustledger_core::NaiveDate::MIN,
                            "",
                        )),
                        rustledger_parser::Span::ZERO,
                    )
                })
            },
        )
        .collect_into_vec(&mut directives);
    if failed.into_inner() {
        return None;
    }
    strings
        .deserialize_within(|| -> Result<CacheEntry, Error> {
            Ok(CacheEntry {
                directives,
                options: rkyv::deserialize::<CachedOptions, Error>(&value.options)?,
                plugins: rkyv::deserialize::<Vec<CachedPlugin>, Error>(&value.plugins)?,
                files: rkyv::deserialize::<Vec<String>, Error>(&value.files)?,
                includes: rkyv::deserialize::<Vec<Vec<u16>>, Error>(&value.includes)?,
                globs: rkyv::deserialize::<Vec<CachedGlob>, Error>(&value.globs)?,
            })
        })
        .ok()
}

/// Save a cache entry to disk.
///
/// No-op (returns Ok) when `BEANCOUNT_DISABLE_LOAD_CACHE` is set.
///
/// # Errors
///
/// As [`save_cache_entry_in`].
pub fn save_cache_entry(main_file: &Path, entry: &CacheEntry) -> Result<(), std::io::Error> {
    save_cache_entry_in(main_file, entry, &CacheEnv::from_process())
}

/// [`save_cache_entry`] under the settings `env`.
///
/// # Errors
///
/// The I/O error from creating the cache file's directory or writing it, or
/// a serialization failure.
pub fn save_cache_entry_in(
    main_file: &Path,
    entry: &CacheEntry,
    env: &CacheEnv,
) -> Result<(), std::io::Error> {
    if env.disabled {
        return Ok(());
    }
    let cache_file = cache_path_in(main_file, env);

    // Compute hash from the files in the entry
    let file_paths = entry.file_paths();
    let file_refs: Vec<&Path> = file_paths.iter().map(PathBuf::as_path).collect();
    let hash = compute_hash(&file_refs);

    // Custom BEANCOUNT_LOAD_CACHE_FILENAME patterns can point at a directory
    // that doesn't exist yet (e.g. ~/.cache/rledger/foo.cache on a fresh
    // install). Create the parent eagerly so caching isn't silently disabled.
    if let Some(parent) = cache_file.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }

    write_cache_file(&cache_file, hash, entry)?;

    // One-shot cleanup of pre-#939 visible cache files. Only attempt when the
    // legacy path differs from the new path (i.e., we're not using a custom
    // pattern that happens to land on the old name) and silently ignore
    // failures — leaving the file is harmless, just untidy.
    let legacy = legacy_cache_path(main_file);
    if legacy != cache_file && legacy.exists() {
        let _ = fs::remove_file(&legacy);
    }

    Ok(())
}

/// Buffer between rkyv's many small writes and the cache file.
const CACHE_WRITE_BUFFER: usize = 256 * 1024;

/// Distinguishes the temporary files of concurrent saves within one process
/// (parallel tests saving the same ledger); the pid distinguishes processes.
static TEMP_FILE_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Write `entry` to `cache_file` as a header followed by its rkyv archive.
///
/// The archive streams straight into the file through a buffered writer. It
/// used to be built whole in memory first (`rkyv::to_bytes`, an `AlignedVec`
/// grown by doubling, so its bytes were copied again on each regrowth), then
/// copied once more into a `Vec` (`to_vec`) and written out: several passes
/// over buffers the size of the cache file (46 MB for a 100,000-transaction
/// ledger), each page of them freshly faulted in. The bytes on disk are
/// unchanged: rkyv lays an archive out by position alone, so it writes the
/// same bytes to any writer, and the header in front of them is the same 52
/// bytes. `streamed_cache_file_matches_in_memory_archive` pins that.
///
/// The header goes first as a zeroed placeholder, since the archive's length
/// is only known once it is written, and is filled in at the end.
///
/// The file is written under a temporary name in the same directory and
/// renamed over `cache_file` only once complete, so a reader never sees a
/// half-written cache, whether from a concurrent run or one killed mid-write
/// (which leaves only its own temporary file, `<cache>.<pid>.<n>.tmp`);
/// on any error the temporary file is removed and the cache left as it was
/// (on Windows that includes a rename refused because another process has
/// the cache open; a failed save is never fatal). It is not `fsync`ed: the cache
/// is derived data, and a file a crash leaves short or zeroed is rejected by
/// [`load_cache_entry_in`] (by its header, its length, or rkyv's validation)
/// and rebuilt.
fn write_cache_file(cache_file: &Path, hash: [u8; 32], entry: &CacheEntry) -> std::io::Result<()> {
    let mut temp_name = cache_file.as_os_str().to_owned();
    temp_name.push(format!(
        ".{}.{}.tmp",
        std::process::id(),
        TEMP_FILE_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let temp_file = PathBuf::from(temp_name);

    let written = write_cache_contents(&temp_file, hash, entry)
        .and_then(|()| fs::rename(&temp_file, cache_file));
    if written.is_err() {
        let _ = fs::remove_file(&temp_file);
    }
    written
}

/// The body of [`write_cache_file`]: create `path` and write the cache to it.
fn write_cache_contents(path: &Path, hash: [u8; 32], entry: &CacheEntry) -> std::io::Result<()> {
    use std::io::{Seek, SeekFrom};

    let file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)?;
    let mut out = std::io::BufWriter::with_capacity(CACHE_WRITE_BUFFER, file);
    out.write_all(&[0u8; CacheHeader::SIZE])?;

    // The writer counts positions from 0 at the archive's start, as
    // `rkyv::to_bytes` does, so the archive is laid out as `archive_bytes`
    // lays it out in memory.
    let writer = rustledger_core::intern::serialize_with_string_table(|| {
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(
            &CacheFile::new(entry),
            rkyv::ser::writer::IoWriter::new(out),
        )
    })
    .map_err(|e| std::io::Error::other(e.to_string()))?;
    let data_len = rkyv::ser::Positional::pos(&writer) as u64;

    let mut file = writer
        .into_inner()
        .into_inner()
        .map_err(std::io::IntoInnerError::into_error)?;
    let header = CacheHeader {
        magic: *CACHE_MAGIC,
        version: CACHE_VERSION,
        hash,
        data_len,
    };
    file.seek(SeekFrom::Start(0))?;
    file.write_all(&header.to_bytes())?;
    Ok(())
}

/// Serialize directives to bytes using rkyv (for benchmarking), with their
/// string table, as [`CacheFile`] archives an entry's.
///
/// Returns the aligned buffer `rkyv::to_bytes` writes, not a `Vec<u8>`
/// (alignment 1): [`deserialize_directives`] reads it in place, and
/// `ArchivedMetaValue` needs 8-byte alignment (#2934).
#[cfg(test)]
fn serialize_directives(
    directives: &Vec<Spanned<Directive>>,
) -> Result<rkyv::util::AlignedVec, std::io::Error> {
    rustledger_core::intern::to_bytes_with_string_table(directives)
        .map_err(|e| std::io::Error::other(e.to_string()))
}

/// Deserialize directives from bytes using rkyv (for benchmarking).
///
/// rkyv reads the archive in place, so this takes the aligned buffer
/// [`serialize_directives`] returns rather than any byte slice (#2934).
#[cfg(test)]
fn deserialize_directives(data: &rkyv::util::AlignedVec) -> Option<Vec<Spanned<Directive>>> {
    rustledger_core::intern::from_bytes_with_string_table(data).ok()
}

/// Invalidate the cache for a file.
///
/// Removes both the current cache file and any legacy pre-#939
/// `<file>.cache` sidecar so a subsequent load can't pick up stale data.
pub fn invalidate_cache(main_file: &Path) {
    invalidate_cache_in(main_file, &CacheEnv::from_process());
}

/// [`invalidate_cache`] under the settings `env`.
pub fn invalidate_cache_in(main_file: &Path, env: &CacheEnv) {
    let cache_file = cache_path_in(main_file, env);
    let _ = fs::remove_file(&cache_file);

    let legacy = legacy_cache_path(main_file);
    if legacy != cache_file {
        let _ = fs::remove_file(&legacy);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dedup::reintern_directives;
    use rust_decimal_macros::dec;
    use rustledger_core::{Amount, IncompleteAmount, Posting, Transaction};
    use rustledger_parser::Span;

    #[test]
    fn test_cache_header_roundtrip() {
        let header = CacheHeader {
            magic: *CACHE_MAGIC,
            version: CACHE_VERSION,
            hash: [42u8; 32],
            data_len: 12345,
        };

        let bytes = header.to_bytes();
        let parsed = CacheHeader::from_bytes(&bytes).unwrap();

        assert_eq!(parsed.magic, header.magic);
        assert_eq!(parsed.version, header.version);
        assert_eq!(parsed.hash, header.hash);
        assert_eq!(parsed.data_len, header.data_len);
    }

    #[test]
    fn test_compute_hash_deterministic() {
        let files: Vec<&Path> = vec![];
        let hash1 = compute_hash(&files);
        let hash2 = compute_hash(&files);
        assert_eq!(hash1, hash2);
    }

    #[test]
    fn test_serialize_deserialize_roundtrip() {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();

        let txn = Transaction::new(date, "Test transaction")
            .with_payee("Test Payee")
            .with_synthesized_posting(Posting::new(
                "Expenses:Test",
                Amount::new(dec!(100.00), "USD"),
            ))
            .with_synthesized_posting(Posting::auto("Assets:Checking"));

        let directives = vec![Spanned::new(Directive::Transaction(txn), Span::new(0, 100))];

        // Serialize
        let serialized = serialize_directives(&directives).expect("serialization failed");

        // Deserialize
        let deserialized = deserialize_directives(&serialized).expect("deserialization failed");

        // Verify roundtrip
        assert_eq!(directives.len(), deserialized.len());
        let orig_txn = directives[0].value.as_transaction().unwrap();
        let deser_txn = deserialized[0].value.as_transaction().unwrap();

        assert_eq!(orig_txn.date, deser_txn.date);
        assert_eq!(orig_txn.payee, deser_txn.payee);
        assert_eq!(orig_txn.narration, deser_txn.narration);
        assert_eq!(orig_txn.postings.len(), deser_txn.postings.len());

        // Check first posting
        assert_eq!(orig_txn.postings[0].account, deser_txn.postings[0].account);
        assert_eq!(orig_txn.postings[0].units, deser_txn.postings[0].units);
    }

    #[test]
    #[ignore = "manual benchmark - run with: cargo test -p rustledger-loader --release -- --ignored --nocapture"]
    fn bench_cache_performance() {
        // Generate test directives
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let mut directives = Vec::with_capacity(10000);

        for i in 0..10000 {
            let txn = Transaction::new(date, format!("Transaction {i}"))
                .with_payee("Store")
                .with_synthesized_posting(Posting::new(
                    "Expenses:Food",
                    Amount::new(dec!(25.00), "USD"),
                ))
                .with_synthesized_posting(Posting::auto("Assets:Checking"));

            directives.push(Spanned::new(Directive::Transaction(txn), Span::new(0, 100)));
        }

        println!("\n=== Cache Benchmark (10,000 directives) ===");

        // Benchmark serialization
        let start = std::time::Instant::now();
        let serialized = serialize_directives(&directives).unwrap();
        let serialize_time = start.elapsed();
        println!(
            "Serialize: {:?} ({:.2} MB)",
            serialize_time,
            serialized.len() as f64 / 1_000_000.0
        );

        // Benchmark deserialization
        let start = std::time::Instant::now();
        let deserialized = deserialize_directives(&serialized).unwrap();
        let deserialize_time = start.elapsed();
        println!("Deserialize: {deserialize_time:?}");

        assert_eq!(directives.len(), deserialized.len());

        println!(
            "\nSpeedup potential: If parsing takes 100ms, cache load would be {:.1}x faster",
            100.0 / deserialize_time.as_millis() as f64
        );
    }

    // Note: coverage of the cache settings (`CacheEnv`, including how the
    // `BEANCOUNT_LOAD_CACHE_FILENAME` and `BEANCOUNT_DISABLE_LOAD_CACHE`
    // variables are read, through an injected lookup) lives in
    // `tests/cache_env_var_test.rs`; nothing there or here touches the process
    // environment. The tests below cover the pure pattern-resolution logic and
    // the legacy-path helper, and the round trips under no settings.

    /// The cache settings these tests run under: none, whatever the
    /// developer's environment holds, so they are hermetic (the `*_in`
    /// functions take the settings instead of reading process env).
    fn no_env() -> CacheEnv {
        CacheEnv::default()
    }

    #[test]
    fn test_resolve_cache_pattern_relative_with_substitution() {
        let source = Path::new("/home/user/finances/main.beancount");
        let resolved = resolve_cache_pattern(source, ".cache/{filename}.bin");
        assert_eq!(
            resolved,
            Path::new("/home/user/finances/.cache/main.beancount.bin")
        );
    }

    #[test]
    fn test_resolve_cache_pattern_absolute() {
        let source = Path::new("/home/user/main.beancount");
        let resolved = resolve_cache_pattern(source, "/var/cache/rledger/{filename}.cache");
        assert_eq!(
            resolved,
            Path::new("/var/cache/rledger/main.beancount.cache")
        );
    }

    #[test]
    fn test_resolve_cache_pattern_no_substitution() {
        // Pattern without {filename} is used verbatim.
        let source = Path::new("/home/user/main.beancount");
        let resolved = resolve_cache_pattern(source, "fixed.cache");
        assert_eq!(resolved, Path::new("/home/user/fixed.cache"));
    }

    #[test]
    fn test_legacy_cache_path() {
        let source = Path::new("/tmp/ledger.beancount");
        assert_eq!(
            legacy_cache_path(source),
            Path::new("/tmp/ledger.beancount.cache")
        );
    }

    /// The directives of a cache hit, deserialized in pieces across the rayon
    /// pool (`deserialize_entry`), are the directives one sequential
    /// deserialization gives, in the same order, and still share one `Arc`
    /// per distinct string across the pieces. Enough directives for several
    /// pieces, each different, so a piece out of place would show.
    #[test]
    fn parallel_deserialization_matches_sequential() {
        let temp_dir = tempfile::tempdir().expect("create a temp dir");
        let file = temp_dir.path().join("many.beancount");
        fs::write(&file, "2024-01-01 open Assets:Test\n").expect("write the ledger");

        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let count = DESERIALIZE_CHUNK * 5 + 17;
        let directives: Vec<_> = (0..count)
            .map(|i| {
                let txn = Transaction::new(date, format!("txn {i}"))
                    .with_payee("SAME-PAYEE")
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(rust_decimal::Decimal::from(i), "USD"),
                    ))
                    .with_synthesized_posting(Posting::auto("Assets:Checking"));
                Spanned::new(Directive::Transaction(txn), Span::new(i, i + 1))
            })
            .collect();
        let sequential = deserialize_directives(
            &serialize_directives(&directives).expect("directives serialize"),
        )
        .expect("directives deserialize");
        let entry = CacheEntry {
            directives,
            options: CachedOptions::from(&Options::new()),
            plugins: Vec::new(),
            files: vec![file.to_string_lossy().into_owned()],
            includes: Vec::new(),
            globs: Vec::new(),
        };
        save_cache_entry_in(&file, &entry, &no_env()).expect("save");
        let loaded = load_cache_entry_in(&file, &no_env()).expect("cache hit");

        assert_eq!(
            format!("{:?}", loaded.directives),
            format!("{sequential:?}")
        );
        assert_eq!(
            format!("{:?}", loaded.directives),
            format!("{:?}", entry.directives)
        );
        let payee = |d: &Spanned<Directive>| match &d.value {
            Directive::Transaction(t) => t.payee.clone().expect("payee"),
            other => panic!("expected a transaction, got {other:?}"),
        };
        let (first, last) = (
            payee(&loaded.directives[0]),
            payee(&loaded.directives[count - 1]),
        );
        assert!(
            first.ptr_eq(&last),
            "pieces deserialized on different threads must share the table's Arc"
        );
    }

    /// A source file large enough to be read in parallel pieces
    /// (`read_whole_file`) reads as `fs::read` reads it: every byte, in
    /// order, including a last piece shorter than the others. A small file
    /// and a missing one behave as `fs::read` too.
    #[test]
    fn read_whole_file_matches_fs_read() {
        let temp_dir = tempfile::tempdir().expect("create a temp dir");
        let large = temp_dir.path().join("large.beancount");
        let bytes: Vec<u8> = (0..ARCHIVE_READ_CHUNK * 3 + 12_345)
            .map(|i| u8::try_from(i % 251).expect("below 251"))
            .collect();
        fs::write(&large, &bytes).expect("write");
        assert!(read_whole_file(&large).expect("read") == bytes);

        let small = temp_dir.path().join("small.beancount");
        fs::write(&small, "2024-01-01 open Assets:Test\n").expect("write");
        assert_eq!(
            read_whole_file(&small).expect("read"),
            fs::read(&small).expect("read")
        );

        assert!(read_whole_file(&temp_dir.path().join("missing.beancount")).is_err());
    }

    /// `at_end` is the check that sends a file which grew while it was read
    /// in pieces back to `fs::read`: true at the file's length only. No test
    /// can grow a file between `read_whole_file`'s two reads, so the v0.25
    /// mutation run found the check unexercised; it is pinned here directly.
    #[test]
    fn at_end_is_true_only_at_the_files_length() {
        let temp_dir = tempfile::tempdir().expect("create a temp dir");
        let path = temp_dir.path().join("ten.beancount");
        fs::write(&path, b"0123456789").expect("write");
        let mut file = fs::File::open(&path).expect("open");
        assert!(at_end(&mut file, 10));
        assert!(!at_end(&mut file, 5), "five bytes remain after byte 5");
        assert!(!at_end(&mut file, 0));
    }

    #[test]
    fn test_save_load_cache_entry_roundtrip() {
        use std::io::Write;

        // Create a temp directory
        let temp_dir = tempfile::tempdir().expect("create a temp dir");

        // Create a temp beancount file
        let beancount_file = temp_dir.path().join("test.beancount");
        let mut f = fs::File::create(&beancount_file).unwrap();
        writeln!(f, "2024-01-01 open Assets:Test").unwrap();
        drop(f);

        // Create a cache entry
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let txn =
            Transaction::new(date, "Test").with_synthesized_posting(Posting::auto("Assets:Test"));
        let directives = vec![Spanned::new(Directive::Transaction(txn), Span::new(0, 50))];

        let entry = CacheEntry {
            directives,
            options: CachedOptions::from(&Options::new()),
            plugins: vec![CachedPlugin {
                name: "test_plugin".to_string(),
                config: Some("config".to_string()),
                force_python: false,
                file_id: 0,
                span: Span::ZERO,
            }],
            files: vec![beancount_file.to_string_lossy().to_string()],
            includes: Vec::new(),
            globs: Vec::new(),
        };

        // Save cache
        save_cache_entry_in(&beancount_file, &entry, &no_env()).expect("save failed");

        // Load cache
        let loaded = load_cache_entry_in(&beancount_file, &no_env()).expect("load failed");

        // Verify
        assert_eq!(loaded.directives.len(), entry.directives.len());
        assert_eq!(loaded.plugins.len(), 1);
        assert_eq!(loaded.plugins[0].name, "test_plugin");
        assert_eq!(loaded.plugins[0].config, Some("config".to_string()));
        assert_eq!(loaded.files.len(), 1);
    }

    /// The cache file streamed through `write_cache_file` holds exactly the
    /// bytes the in-memory path writes: the 52-byte header, then
    /// `archive_bytes` of the entry (`rkyv::to_bytes` of it with its string
    /// table). Streaming must not change the format.
    #[test]
    fn streamed_cache_file_matches_in_memory_archive() {
        let temp_dir = tempfile::tempdir().expect("create a temp dir");
        let file = temp_dir.path().join("main.beancount");
        let mut text = String::from(
            "2020-01-01 open Assets:Bank USD\n2020-01-01 open Assets:Stock\n\
             2020-01-01 open Expenses:Food\n2020-01-01 custom \"budget\" Expenses:Food 10.00 USD\n",
        );
        for i in 0..2000 {
            text.push_str(&format!(
                "2020-02-01 * \"Payee {i}\" \"n\" #t ^l{i}\n  key: {i}\n  \
                 Expenses:Food  {i}.25 USD\n  Assets:Bank\n\
                 2020-02-02 * \"buy\"\n  Assets:Stock  1 HOOL {{{i}.50 USD}} @ {i}.75 USD\n  \
                 Assets:Bank\n"
            ));
        }
        fs::write(&file, text).unwrap();
        let loaded = crate::Loader::new().load(&file).unwrap();
        let entry = CacheEntry {
            directives: loaded.directives,
            options: CachedOptions::from(&loaded.options),
            plugins: vec![CachedPlugin {
                name: "p".to_string(),
                config: Some("c".to_string()),
                force_python: false,
                file_id: 0,
                span: Span::ZERO,
            }],
            files: vec![file.to_string_lossy().into_owned()],
            includes: vec![Vec::new()],
            globs: Vec::new(),
        };

        save_cache_entry_in(&file, &entry, &no_env()).expect("save");
        let on_disk = fs::read(cache_path_in(&file, &no_env())).unwrap();

        let archive = archive_bytes(&entry);
        // Larger than the write buffer, so the stream crossed several flushes.
        assert!(archive.len() > CACHE_WRITE_BUFFER * 2, "{}", archive.len());
        let header = CacheHeader {
            magic: *CACHE_MAGIC,
            version: CACHE_VERSION,
            hash: compute_hash(&[file.as_path()]),
            data_len: archive.len() as u64,
        };
        let mut expected = header.to_bytes().to_vec();
        expected.extend_from_slice(&archive);
        assert!(
            on_disk == expected,
            "the streamed cache file differs from the in-memory archive"
        );
        assert!(load_cache_entry_in(&file, &no_env()).is_some());
    }

    /// `custom` values and metadata, which archive `MetaValue` (8-byte
    /// aligned), survive a save and a load (#2934). The WASM cache failed on
    /// exactly these; this one reads its archive into an aligned buffer so it
    /// cannot, whatever the allocator hands back.
    #[test]
    fn test_save_load_cache_entry_custom_and_metadata() {
        let temp_dir = tempfile::tempdir().expect("create a temp dir");
        let beancount_file = temp_dir.path().join("custom.beancount");
        let source = "2024-01-01 open Assets:Bank USD\n  text: \"s\"\n  int: 42\n  day: 2024-01-02\n\
2024-01-02 custom \"budget\" Assets:Bank \"monthly\" 2024-02-01 TRUE 42 2.5 1.00 USD\n";
        fs::write(&beancount_file, source).expect("write the ledger");

        let (directives, errors) = rustledger_parser::parse_directives(source);
        assert!(errors.is_empty(), "{errors:?}");
        assert!(
            directives
                .iter()
                .any(|d| matches!(d.value, Directive::Custom(_))),
            "the fixture must hold a custom directive"
        );
        let entry = CacheEntry {
            directives,
            options: CachedOptions::from(&Options::new()),
            plugins: vec![],
            files: vec![beancount_file.to_string_lossy().to_string()],
            includes: Vec::new(),
            globs: Vec::new(),
        };

        save_cache_entry_in(&beancount_file, &entry, &no_env()).expect("save failed");
        let loaded = load_cache_entry_in(&beancount_file, &no_env()).expect("load failed");

        let values = |e: &CacheEntry| {
            e.directives
                .iter()
                .map(|d| d.value.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(values(&loaded), values(&entry));
    }

    #[test]
    fn test_invalidate_cache() {
        use std::io::Write;

        let temp_dir = tempfile::tempdir().expect("create a temp dir");

        let beancount_file = temp_dir.path().join("test.beancount");
        let mut f = fs::File::create(&beancount_file).unwrap();
        writeln!(f, "2024-01-01 open Assets:Test").unwrap();
        drop(f);

        // Create and save a cache
        let entry = CacheEntry {
            directives: vec![],
            options: CachedOptions::from(&Options::new()),
            plugins: vec![],
            files: vec![beancount_file.to_string_lossy().to_string()],
            includes: Vec::new(),
            globs: Vec::new(),
        };
        save_cache_entry_in(&beancount_file, &entry, &no_env()).unwrap();

        // Verify cache exists
        assert!(cache_path_in(&beancount_file, &no_env()).exists());

        // Invalidate
        invalidate_cache_in(&beancount_file, &no_env());

        // Verify cache is gone
        assert!(!cache_path_in(&beancount_file, &no_env()).exists());
    }

    #[test]
    fn test_invalidate_cache_removes_legacy_sidecar() {
        // invalidate_cache should remove both the new dotfile cache and any
        // pre-#939 visible cache file alongside the source.
        let temp_dir = tempfile::tempdir().expect("create a temp dir");

        let beancount_file = temp_dir.path().join("legacy.beancount");
        // Synthesize a leftover legacy cache file (no need to be valid — we're
        // only testing that invalidate removes it).
        let legacy = legacy_cache_path(&beancount_file);
        fs::write(&legacy, b"stale").unwrap();
        assert!(legacy.exists());

        invalidate_cache_in(&beancount_file, &no_env());
        assert!(
            !legacy.exists(),
            "invalidate_cache should remove the legacy sidecar file"
        );
    }

    #[test]
    fn test_load_cache_missing_file() {
        let missing = Path::new("/nonexistent/path/to/file.beancount");
        assert!(load_cache_entry_in(missing, &no_env()).is_none());
    }

    #[test]
    fn test_load_cache_invalid_magic() {
        use std::io::Write;

        let temp_dir = tempfile::tempdir().expect("create a temp dir");

        let beancount_file = temp_dir.path().join("test.beancount");
        // Write a malformed cache file at the path load_cache_entry will look up.
        let cache_file = cache_path_in(&beancount_file, &no_env());
        let mut f = fs::File::create(&cache_file).unwrap();
        // Write invalid magic
        f.write_all(b"INVALID\0").unwrap();
        f.write_all(&[0u8; CacheHeader::SIZE - 8]).unwrap();
        drop(f);

        assert!(load_cache_entry_in(&beancount_file, &no_env()).is_none());
    }

    /// Bumping `CACHE_VERSION` must short-circuit at the header so we
    /// never feed an older payload to rkyv with the newer schema. Writes
    /// a header with the correct magic but `version = CACHE_VERSION - 1`
    /// (e.g., v4 from before #1151's `Vec<Spanned<Posting>>` shape
    /// change) and asserts the loader refuses it.
    #[test]
    fn test_load_cache_rejects_older_version() {
        use std::io::Write;

        let temp_dir = tempfile::tempdir().expect("create a temp dir");

        let beancount_file = temp_dir.path().join("test.beancount");
        let cache_file = cache_path_in(&beancount_file, &no_env());
        let mut f = fs::File::create(&cache_file).unwrap();

        // Valid magic + previous CACHE_VERSION. The version check at
        // `load_cache_header` should refuse before any payload is
        // touched, no matter what the tail bytes look like.
        let stale_version: u32 = CACHE_VERSION.checked_sub(1).expect("CACHE_VERSION >= 1");
        f.write_all(CACHE_MAGIC).unwrap();
        f.write_all(&stale_version.to_le_bytes()).unwrap();
        f.write_all(&[0u8; CacheHeader::SIZE - 8 - 4]).unwrap();
        drop(f);

        assert!(
            load_cache_entry_in(&beancount_file, &no_env()).is_none(),
            "loader must reject cache files with an older CACHE_VERSION"
        );
    }

    /// Frozen byte fixtures for the v8 cache layout of
    /// [`rustledger_core::CostNumber`].
    ///
    /// The intra-build distinctness test in `rustledger-core::cost`
    /// (`cost_number_archived_bytes_snapshot`) only catches drift
    /// where variants collide with each other. It would NOT catch a
    /// uniform encoding shift (e.g. a future rkyv minor bump that
    /// changes how `Archived<Decimal>` packs, or an accidental
    /// attribute change). When that happens every variant moves
    /// together so distinctness still holds, but user caches on disk
    /// silently fail to deserialize as garbage in the new layout.
    ///
    /// Capturing the exact bytes here pins the on-disk contract:
    /// any drift trips this test, forcing the developer to either
    /// (a) revert the encoding change, or (b) bump
    /// [`CACHE_VERSION`] so old cache files are short-circuited at
    /// the header check. The companion `cache_version_matches_v8`
    /// assertion below fires if a developer regenerates the fixtures
    /// without bumping the version constant in the same commit.
    ///
    /// **If this test fails** and you intend the new encoding to be
    /// the contract going forward: regenerate the fixtures by
    /// printing `rkyv::to_bytes(&cn)` for each variant, bump
    /// `CACHE_VERSION` to `9`, and update both the fixtures and the
    /// `cache_version_matches_v8` constant below in the same commit.
    ///
    /// Gated to little-endian targets — `rkyv::to_bytes` uses native
    /// endianness, so the hardcoded bytes are valid for `x86_64` /
    /// `aarch64` but would spuriously fail on big-endian platforms
    /// (`s390x`, `ppc64be`). `CACHE_VERSION`'s purpose is same-machine
    /// read guarding, so non-portable bytes aren't a real defect,
    /// just a test-portability footnote.
    #[cfg(target_endian = "little")]
    #[test]
    fn cost_number_archived_bytes_match_v8_fixtures() {
        use rust_decimal_macros::dec;
        use rustledger_core::{BookedCost, CostNumber};

        // Tripwire: regenerating the byte fixtures below without
        // bumping CACHE_VERSION leaves users with rotten caches. The
        // assertion fires when CACHE_VERSION advances past 8, forcing
        // the developer to also update the fixtures (or remove this
        // tripwire if v9's contract is identical to v8 for CostNumber
        // — which is unusual but possible).
        // v9 (#1340), v10 (string escape-decoding), v11 (`MetaValue::Int`), and
        // v12 (`CachedOptions` field-parity) all bumped CACHE_VERSION without
        // touching the `CostNumber` archived layout these fixtures pin, so the
        // byte arrays below are still valid and only FIXTURE_VERSION moves.
        // v13 (#1700) ADDS `CostNumber::Compound` at the END of the enum:
        // existing discriminants and payload encodings are unchanged (the
        // arrays below still pin them), and a fixture for the new variant
        // joins them.
        // v15 (#1884) changes WHICH parse errors are emitted, not how anything
        // is archived, so the byte arrays below still pin the same encoding —
        // only the fixture version moves. The assertions after this one prove
        // that rather than assume it.
        // v19 (#1944) does the same for metadata values and balance
        // tolerances: values move, `CostNumber`'s archived layout does not.
        // v20 (#1930) widens the account-name character set; no archived
        // layout moves, only which inputs produce directives at all.
        // v18 (#1939) changes the cost-spec NUMBER a parse produces
        // (`{10.00 * 3 USD}` archives 30.00, not 10.00). That is a value, not a
        // layout: the `CostNumber` discriminants and payload encodings the byte
        // arrays below pin are untouched, and those assertions prove it rather
        // than take this comment's word for it.
        // v25 (#2008) is another v15: transaction headers beancount rejects now
        // produce a parse error. That changes WHICH errors are emitted, not how
        // a `CostNumber` is archived, so the byte arrays are still valid.
        // v30 (#2151) is the same shape again: options declared in an included
        // file stop being applied. That changes which OPTIONS a load resolves,
        // not how a `CostNumber` is archived, so the byte arrays below are
        // untouched and only FIXTURE_VERSION moves.
        // v31 (#2160) is the FIRST bump in this list that genuinely moves an
        // archived layout: `Note` gained `tags` and `links`. The byte arrays
        // below are still valid, but for a different reason than v25/v30 --
        // not "no layout moved" but "the layout that moved is not this one".
        // They pin `CostNumber` discriminants and payload encodings, which
        // `Note` does not participate in. A future bump that touches
        // `CostNumber` itself has to regenerate them.
        // v32 is a v25/v30 again: a blank line before a `note` or `document`
        // stops eating its tags. That changes which TAGS a parse yields, not
        // how a `CostNumber` is archived, so the byte arrays below hold.
        // v33 (#2191) changes which balance and price VALUES a parse yields,
        // and which of them error at all. `CostNumber`'s discriminants and
        // payload encodings are untouched, so the arrays below still pin them.
        // v34 (#2194) changes which ERRORS a parse yields, not which
        // directives -- the tagged `query` is still emitted, alongside a new
        // diagnostic. Either way it is not how a `CostNumber` is archived, so
        // the byte arrays below still hold.
        // v35 (#2193) is the same shape for balance tolerances: new errors,
        // same archived `CostNumber` encoding.
        // v39 (#2575) drops tags written after a transaction's first posting
        // and adds an error; no `CostNumber` is involved.
        // v40 (#2628, #2672) moves a posting comment and decodes `\b` / `\f`
        // in strings; no `CostNumber` is involved.
        // v41 (#2635) changes which FILES an include through a symlink reads;
        // no archived encoding moves, so the byte arrays below still hold.
        // v42 boxes `Posting`/`Transaction`'s meta map and comment lists
        // (`MetaMap`/`CommentList`); no `CostNumber` is involved, so the
        // byte arrays below still hold.
        // v43 boxes every variant's meta map and the `SortedSet` backing
        // store; no `CostNumber` is involved, so the byte arrays below
        // still hold.
        // v44 (#2769) changes the spans the parser produces around a CRLF
        // `#` comment, not any archived encoding; the byte arrays still hold.
        // v45 (#2775) changes which directives the parser keeps after a `#`
        // comment with a `"`, not any archived encoding; the arrays still hold.
        // v46 (#2778) does the same after an org-mode `*` heading with a `"`;
        // no archived encoding moves, so the arrays still hold.
        // v47 (#2783) reports an indented `*` line instead of silencing it;
        // no archived encoding moves, so the arrays still hold.
        // v48 (#2784) keeps the directives after an unterminated `"`; no
        // archived encoding moves, so the arrays still hold.
        // v49 (#2774) accepts a stray `\r` before a line ending; no archived
        // encoding moves, so the arrays still hold.
        // v50 (#2802) reports a stray header token; no archived encoding
        // moves, so the arrays still hold.
        // v51 (#2802) reports a stray metadata token; likewise.
        // v61 (#2835) moves `Metadata`'s archived layout. No `CostNumber` is
        // in it, so the arrays still hold.
        // v66 (#2906) lexes a non-ASCII account start; no archived encoding
        // moves, so the arrays still hold.
        // v67 (#2910) keeps a BOM inside a string; no archived encoding
        // moves, so the arrays still hold.
        // v68 (#2911) adds a field to `CachedOptions`; no `CostNumber`
        // encoding moves, so the arrays still hold.
        // v69 (#2925) drops two fields from `CachedOptions`; no `CostNumber`
        // encoding moves, so the arrays still hold.
        // v71 (#2925) stops scanning an included `documents` root; no
        // archived encoding moves, so the arrays still hold.
        // v73 (#2932) keeps a header string in its own field; no `CostNumber`
        // encoding moves, so the arrays still hold.
        // v74 (#2928) lexes a mid-line `#!` / `#+` as beancount does; no
        // archived encoding moves, so the arrays still hold.
        // v75 (#2951) rejects a second date in a transaction header; no
        // archived encoding moves, so the arrays still hold.
        // v76 (#3002) adds option warnings to `CachedOptions`; no
        // `CostNumber` encoding moves, so the arrays still hold.
        // v77 (#2936) adds `CacheEntry::includes`; no `CostNumber`
        // encoding moves, so the arrays still hold.
        // v78 (#3038) merges cached option values in beancount's order; no
        // archived encoding moves, so the arrays still hold.
        // v79 adds `CachedPlugin::file_id`; no `CostNumber` encoding moves,
        // so the arrays still hold.
        // v80 replays an option's new E7004 warning; no archived encoding
        // moves, so the arrays still hold.
        // v81 runs a comment through a mid-line `\r` (parser output only);
        // no archived encoding moves, so the arrays still hold.
        // v82 reports invalid UTF-8; no archived encoding moves.
        // v85 reads a mid-line stray `\r` as a blank (parser output only);
        // no archived encoding moves.
        // v86 reports a number beyond precision wherever it stands (parser
        // output only); no archived encoding moves.
        // v87 reads a line-start run holding a stray `\r` as no indent (parser
        // output only); no archived encoding moves.
        // v88 reports a second leading BOM on line 1 as `P0026` (parser output
        // only); no archived encoding moves.
        // v89 adds `CachedOptions::use_total_cost_lot_matching`; no
        // `CostNumber` encoding moves, so the arrays still hold.
        // v90 reports an expression nested past beancount's parser stack
        // (parser output only); no archived encoding moves.
        // v91 archives every `InternedStr` as a string-table index; a
        // `CostNumber` holds none, so the arrays still hold.
        // v92 refuses a non-zero number that would round to zero (#3229,
        // parser output only); no archived encoding moves.
        // v93 narrows `Span` to `u32` offsets and boxes rare transaction and
        // posting fields; a `CostNumber` holds none, so the arrays still hold.
        // v94 interns `Open::booking`; a `CostNumber` holds none, so the
        // arrays still hold.
        // v96 adds `CachedPlugin::span`; the `CostNumber` encoding is unchanged.
        // v97 adds `CacheEntry::globs`; the `CostNumber` encoding is unchanged.
        // v98 resolves `document` paths (loader output only); no archived
        // encoding moves.
        // v99 leaves hidden files out of an include glob (loader output only);
        // no archived encoding moves.
        // v100 names files by their opened path (loader output only); no
        // archived encoding moves.
        // v101 loads whole-number metadata as `Number`, not `Int` (parser output
        // only); no archived encoding moves.
        // v102 runs a comment glued to a tag through a mid-line `\r` (parser
        // output only); no archived encoding moves.
        const FIXTURE_VERSION: u32 = 102;
        assert_eq!(
            CACHE_VERSION, FIXTURE_VERSION,
            "CACHE_VERSION advanced past the fixture version; regenerate \
             the byte fixtures in this test and update FIXTURE_VERSION, \
             or remove the tripwire if v{CACHE_VERSION}'s CostNumber \
             encoding is byte-identical to the fixtures.",
        );

        let cases: &[(&str, CostNumber, &[u8])] = &[
            (
                "PerUnit { value: 150 }",
                CostNumber::PerUnit { value: dec!(150) },
                &[
                    0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0,
                ],
            ),
            (
                "Compound { per_unit: 5, total: 10 }",
                CostNumber::Compound {
                    per_unit: dec!(5),
                    total: dec!(10),
                },
                &[
                    3, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0,
                ],
            ),
            (
                "Total { value: 1500 }",
                CostNumber::Total { value: dec!(1500) },
                &[
                    1, 0, 0, 0, 0, 220, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                    0, 0, 0, 0, 0, 0, 0,
                ],
            ),
            (
                "PerUnitFromTotal { per_unit: 150, total: 300 }",
                CostNumber::PerUnitFromTotal(BookedCost::new(dec!(150), dec!(300), dec!(2))),
                &[
                    2, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 1, 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0,
                ],
            ),
        ];
        let mut mismatches = Vec::new();
        for (name, cn, expected) in cases {
            let bytes = rkyv::to_bytes::<rkyv::rancor::Error>(cn).unwrap();
            if bytes.as_ref() != *expected {
                mismatches.push(format!("  `{name}` → {:?}", bytes.as_ref()));
            }
        }
        assert!(
            mismatches.is_empty(),
            "rkyv layout drifted from v8 fixtures — bump CACHE_VERSION and \
             update the fixtures in this test if intentional. Actual bytes:\n{}",
            mismatches.join("\n"),
        );
    }

    /// Layout-hash tripwire for [`rustledger_core::MetaValue`] — generalizes the
    /// `CostNumber` frozen-byte fixtures above to the metadata value type the
    /// cache also archives.
    ///
    /// The `CostNumber` fixtures only catch drift in cost numbers. A `MetaValue`
    /// variant reorder, or an rkyv encoding shift in how `InternedStr` / `String`
    /// / `Decimal` / `Amount` pack, changes the on-disk metadata bytes while
    /// `CostNumber` stays byte-identical — and `MetaValue::Int` (v11) was
    /// previously guarded only by a code comment, not a test. This hashes the
    /// archived bytes of one of every `MetaValue` variant (declaration order,
    /// length-prefixed) and pins the digest. Any archived-layout drift trips this,
    /// forcing the developer to bump `CACHE_VERSION` (so stale on-disk caches
    /// short-circuit at the header check) and regenerate the hash.
    ///
    /// Little-endian only, like the `CostNumber` fixtures — `rkyv::to_bytes` uses
    /// native endianness, and `CACHE_VERSION` guards same-machine reads.
    #[cfg(target_endian = "little")]
    #[test]
    fn meta_value_archived_layout_hash_matches() {
        use rustledger_core::{Account, Currency, Link, MetaValue, Tag};

        // Tripwire: regenerating the hash without bumping CACHE_VERSION leaves
        // users with rotten metadata caches.
        // v13 (#1700) added a CostNumber variant; MetaValue's archived
        // layout is untouched, so per the tripwire contract only the
        // fixture version moves.
        // v15 (#1884) is a parser-diagnostics change with no layout impact —
        // same reasoning, and the hash assertion below is what verifies it.
        // v18 (#1939) evaluates arithmetic in a cost spec; `MetaValue` is not
        // involved at all, so the hash below must be unchanged — and is.
        // v19 (#1944) DOES touch metadata, but only which VALUE a given source
        // text produces (`2 * 3` -> Int(6) rather than Int(2)). The variants
        // and their archived encodings are untouched, so the hash below must
        // still match — and the assertion, not this comment, is what proves it.
        // v20 (#1930) is an account-name lexer change; `MetaValue` is
        // untouched and the hash below must still match.
        // v28 is the negative-zero parse rule: a literal `-0.00` now archives
        // an UNSIGNED zero. Like v19 that changes which VALUE a source text
        // produces, not the variants or their encodings, so the hash below
        // must still match — and the assertion, not this comment, proves it.
        // v30 (#2151) changes which options an included file contributes,
        // not how a `MetaValue` is archived; the hash below is unchanged.
        // v31 (#2160) adds `tags` and `links` to `Note`. That moves `Note`'s
        // archived layout, not `MetaValue`'s -- the two new fields are
        // `Vec<Tag>` and `Vec<Link>`, neither of which is a `MetaValue` -- so
        // the hash below is unchanged and the assertion proves it.
        // v32 keeps a note's/document's tags across a preceding blank line.
        // Tags and links are not `MetaValue`s, so the hash below is unchanged.
        // v33 (#2191) moves balance and price amounts, which are `Decimal`s on
        // the directive, not `MetaValue`s; the hash below is unchanged.
        // v34 (#2194) adds a syntax error to a tagged `query` and keeps the
        // directive; no `MetaValue` is involved either way, so the hash below
        // is unchanged.
        // v35 (#2193) likewise adds errors on a balance tolerance and touches
        // no `MetaValue`; the hash below is unchanged.
        // v39 (#2575) drops late transaction tags, which are not `MetaValue`s;
        // the hash below is unchanged.
        // v40 (#2628, #2672) changes a posting's comments and string VALUES,
        // not how a `MetaValue` is archived; the hash below is unchanged.
        // v41 (#2635) changes which files a symlinked include reads, not how
        // anything is archived; the hash below is unchanged.
        // v42 boxes `Posting`/`Transaction`'s meta map and comment lists;
        // `MetaValue` itself is archived as before, so the hash below is
        // unchanged.
        // v43 boxes every variant's meta map and the `SortedSet` backing
        // store; `MetaValue` itself is archived as before, so the hash
        // below is unchanged.
        // v44 (#2769) changes parser spans around a CRLF `#` comment, not
        // how a `MetaValue` is archived; the hash below is unchanged.
        // v45 (#2775) changes which directives follow a `#` comment with a
        // `"`, not how a `MetaValue` is archived; the hash below is unchanged.
        // v46 (#2778) does the same after a `*` heading with a `"`; the hash
        // below is unchanged.
        // v47 (#2783) reports an indented `*` line; the hash below is
        // unchanged.
        // v48 (#2784) keeps the directives after an unterminated `"`; the
        // hash below is unchanged.
        // v49 (#2774) accepts a stray `\r` before a line ending; the hash
        // below is unchanged.
        // v50 (#2802) reports a stray header token; the hash below is
        // unchanged.
        // v51 (#2802) reports a stray metadata token; likewise.
        // v61 (#2835) moves the map that holds metadata values, not
        // `MetaValue` itself; the hash below is unchanged.
        // v66 (#2906) lexes a non-ASCII account start; the hash below is
        // unchanged.
        // v67 (#2910) keeps a BOM inside a string; the hash below is
        // unchanged.
        // v68 (#2911) adds a field to `CachedOptions`, not to `MetaValue`;
        // the hash below is unchanged.
        // v69 (#2925) drops two fields from `CachedOptions`, not from
        // `MetaValue`; the hash below is unchanged.
        // v71 (#2925) stops scanning an included `documents` root; no
        // archived layout moves, so the hash below is unchanged.
        // v73 (#2932) keeps a header string in its own field; the hash below
        // is unchanged.
        // v74 (#2928) lexes a mid-line `#!` / `#+` as beancount does; no
        // archived layout moves, so the hash below is unchanged.
        // v75 (#2951) rejects a second date in a transaction header; no
        // archived layout moves, so the hash below is unchanged.
        // v76 (#3002) adds option warnings to `CachedOptions`; the
        // `MetaValue` layout does not move, so the hash below is unchanged.
        // v77 (#2936) adds `CacheEntry::includes`; the `MetaValue`
        // layout does not move, so the hash below is unchanged.
        // v78 (#3038) merges cached option values in beancount's order; no
        // archived layout moves, so the hash below is unchanged.
        // v79 adds `CachedPlugin::file_id`; the `MetaValue` layout does not
        // move, so the hash below is unchanged.
        // v80 replays an option's new E7004 warning; no archived layout
        // moves, so the hash below is unchanged.
        // v81 runs a comment through a mid-line `\r` (parser output only);
        // the `MetaValue` layout does not move, so the hash is unchanged.
        // v82 reports invalid UTF-8; no archived encoding moves.
        // v85 reads a mid-line stray `\r` as a blank (parser output only);
        // the `MetaValue` layout does not move.
        // v86 reports a number beyond precision wherever it stands (parser
        // output only); no archived encoding moves.
        // v87 reads a line-start run holding a stray `\r` as no indent (parser
        // output only); no archived encoding moves.
        // v88 reports a second leading BOM on line 1 as `P0026` (parser output
        // only); no archived encoding moves.
        // v89 adds `CachedOptions::use_total_cost_lot_matching`; the
        // `MetaValue` layout does not move, so the hash is unchanged.
        // v90 reports an expression nested past beancount's parser stack
        // (parser output only); the hash is unchanged.
        // v91 archives every `InternedStr` (the `Account`, `Currency`, `Tag`
        // and `Link` variants, and `Amount`'s currency) as a string-table
        // index, so the hash MOVES; it now covers each variant archived with
        // its string table, so the strings themselves are still pinned.
        // v92 refuses a non-zero number that would round to zero (#3229,
        // parser output only); the hash is unchanged.
        // v93 narrows `Span` to `u32` offsets and boxes rare transaction and
        // posting fields; a `MetaValue` holds none, so the hash is unchanged.
        // v94 interns `Open::booking`; a `MetaValue` holds none, so the hash
        // is unchanged.
        // v96 adds `CachedPlugin::span`; the `MetaValue` layout is unchanged.
        // v97 adds `CacheEntry::globs`; the `MetaValue` layout is unchanged.
        // v98 resolves `document` paths (loader output only); the `MetaValue`
        // layout is unchanged.
        // v99 leaves hidden files out of an include glob (loader output only);
        // the `MetaValue` layout is unchanged.
        // v100 names files by their opened path (loader output only); the
        // `MetaValue` layout is unchanged.
        // v101 stops the parser producing `MetaValue::Int` (values only); the
        // `MetaValue` layout is unchanged, `Int` included.
        // v102 runs a comment glued to a tag through a mid-line `\r` (parser
        // output only); the `MetaValue` layout is unchanged.
        const FIXTURE_VERSION: u32 = 102;
        const META_VALUE_LAYOUT_HASH: &str =
            "c8bc95189f883a016c0f484a370e1807357ddedc1e3d96b510434c0112250cca";
        assert_eq!(
            CACHE_VERSION, FIXTURE_VERSION,
            "CACHE_VERSION advanced past the MetaValue layout-hash fixture; if the \
             MetaValue archived layout changed, bump CACHE_VERSION and regenerate \
             META_VALUE_LAYOUT_HASH below in the same commit, else just bump \
             FIXTURE_VERSION.",
        );

        // One value of every variant in declaration order. Each is archived alone
        // (no metadata map), so the bytes are deterministic.
        let variants: &[MetaValue] = &[
            MetaValue::String("USD".to_string()),
            MetaValue::Account(Account::from("Assets:Bank")),
            MetaValue::Currency(Currency::from("USD")),
            MetaValue::Tag(Tag::from("t")),
            MetaValue::Link(Link::from("t")),
            MetaValue::Date(rustledger_core::naive_date(2024, 1, 15).unwrap()),
            MetaValue::Number(dec!(42)),
            MetaValue::Bool(true),
            MetaValue::Amount(Amount::new(dec!(10), "USD")),
            MetaValue::None,
            MetaValue::Int(42),
        ];

        let mut hasher = Hasher::new();
        for mv in variants {
            // With its string table, so the digest covers the strings an
            // `InternedStr` variant names and not only their indices.
            let bytes = rustledger_core::intern::to_bytes_with_string_table(mv).unwrap();
            // Length-prefix so a byte moving across a variant boundary can't be
            // masked by a compensating change in the neighbor.
            hasher.update(&(bytes.len() as u64).to_le_bytes());
            hasher.update(&bytes);
        }
        let digest = hasher.finalize().to_hex();

        assert_eq!(
            digest.as_str(),
            META_VALUE_LAYOUT_HASH,
            "MetaValue archived layout changed. If intentional, bump CACHE_VERSION \
             and set META_VALUE_LAYOUT_HASH to: {digest}",
        );
    }

    #[test]
    fn test_reintern_directives_deduplication() {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();

        // Create multiple transactions with the same account
        let mut directives = vec![];
        for i in 0..5 {
            let txn = Transaction::new(date, format!("Txn {i}"))
                .with_synthesized_posting(Posting::new(
                    "Expenses:Food",
                    Amount::new(dec!(10.00), "USD"),
                ))
                .with_synthesized_posting(Posting::auto("Assets:Checking"));
            directives.push(Spanned::new(Directive::Transaction(txn), Span::new(0, 50)));
        }

        // Re-intern should deduplicate the repeated account names and currencies
        let dedup_count = reintern_directives(&mut directives);

        // We should have deduplicated:
        // - "Expenses:Food" appears 5 times but only first is new (4 dedup)
        // - "USD" appears 5 times but only first is new (4 dedup)
        // - "Assets:Checking" appears 5 times but only first is new (4 dedup)
        // Total: 12 deduplications
        assert_eq!(dedup_count, 12);
    }

    /// The property `load_result_cached` relies on when it skips
    /// `reintern_directives`: a cache hit leaves equal strings sharing one
    /// `Arc`, which is exactly what that pass exists to guarantee. The
    /// archive's string table holds each text once, and every occurrence is
    /// restored as a clone of its entry.
    ///
    /// Asserts the NEGATIVE half first, on the input: every occurrence there
    /// is its own allocation, so the sharing after the round trip comes from
    /// the table and not from the input's pointers having survived somehow.
    #[test]
    fn cache_hit_directives_share_one_arc_per_distinct_string() {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let mut directives = vec![];
        for _ in 0..5 {
            // Every field the same, so each of the four categories below has
            // five occurrences of one string to share.
            let txn = Transaction::new(date, "SAME-NARRATION")
                .with_payee("SAME-PAYEE")
                .with_synthesized_posting(Posting::new(
                    "Expenses:Food",
                    Amount::new(dec!(10.00), "USD"),
                ))
                .with_synthesized_posting(Posting::auto("Assets:Checking"));
            directives.push(Spanned::new(Directive::Transaction(txn), Span::new(0, 50)));
        }

        // All four categories of `InternedStr` a transaction carries, because
        // `reintern_directives` covers all of them and skipping it is only
        // sound if the table does too. `account` reaches `AsInternedStr`
        // through the `Account` newtype and `currency` through `Amount`,
        // neither of which names the wrapper at the field, so covering one
        // does not imply covering the others.
        let pairs = |ds: &[Spanned<Directive>]| {
            let pick = |d: &Spanned<Directive>| match &d.value {
                Directive::Transaction(t) => {
                    let currency = match &t.postings[0].units {
                        Some(IncompleteAmount::Complete(a)) => a.currency.clone(),
                        other => panic!("expected complete units, got {other:?}"),
                    };
                    (
                        t.postings[0].account.clone(),
                        currency,
                        t.payee.clone().expect("payee"),
                        t.narration.clone(),
                    )
                }
                other => panic!("expected a transaction, got {other:?}"),
            };
            (pick(&ds[0]), pick(&ds[4]))
        };

        let (x, y) = pairs(&directives);
        assert_eq!(x.0.as_str(), y.0.as_str());
        assert!(
            !x.0.ptr_eq(&y.0) && !x.1.ptr_eq(&y.1) && !x.2.ptr_eq(&y.2) && !x.3.ptr_eq(&y.3),
            "the input's occurrences should each be their own Arc - if this \
             now holds, the positive assertions below prove nothing"
        );

        let bytes = serialize_directives(&directives).expect("directives serialize");
        let restored = deserialize_directives(&bytes).expect("directives deserialize");
        let (x, y) = pairs(&restored);
        for (label, shared) in [
            ("account", x.0.ptr_eq(&y.0)),
            ("currency", x.1.ptr_eq(&y.1)),
            ("payee", x.2.ptr_eq(&y.2)),
            ("narration", x.3.ptr_eq(&y.3)),
        ] {
            assert!(
                shared,
                "after a cache round trip {label} must share one Arc, which \
                 is what lets the cache-hit path skip reintern_directives"
            );
        }
    }

    /// Each distinct string is archived once, however often it occurs: the
    /// table is what makes a hit cheap, so pin that it actually dedups.
    #[test]
    fn the_string_table_holds_each_distinct_string_once() {
        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let directives: Vec<_> = (0..50)
            .map(|i| {
                let txn = Transaction::new(date, format!("Txn {}", i % 3))
                    .with_synthesized_posting(Posting::new(
                        "Expenses:Food",
                        Amount::new(dec!(10.00), "USD"),
                    ))
                    .with_synthesized_posting(Posting::auto("Assets:Checking"));
                Spanned::new(Directive::Transaction(txn), Span::new(0, 50))
            })
            .collect();
        let bytes = serialize_directives(&directives).expect("serialize");
        let archived = rkyv::access::<
            rustledger_core::intern::ArchivedWithStringTable<'_, Vec<Spanned<Directive>>>,
            rkyv::rancor::Error,
        >(&bytes)
        .expect("access");
        let mut table: Vec<&str> = archived
            .strings
            .iter()
            .map(rkyv::string::ArchivedString::as_str)
            .collect();
        table.sort_unstable();
        assert_eq!(
            table,
            [
                "Assets:Checking",
                "Expenses:Food",
                "Txn 0",
                "Txn 1",
                "Txn 2",
                "USD"
            ]
        );
    }

    #[test]
    fn test_cached_options_roundtrip() {
        let mut opts = Options::new();
        opts.title = Some("Test Ledger".to_string());
        opts.operating_currency = vec!["USD".to_string(), "EUR".to_string()];
        opts.render_commas = true;

        let cached = CachedOptions::from(&opts);
        let restored: Options = cached.into();

        assert_eq!(restored.title, Some("Test Ledger".to_string()));
        assert_eq!(restored.operating_currency, vec!["USD", "EUR"]);
        assert!(restored.render_commas);
    }

    /// Structural guard (fitness function): populate EVERY non-transient
    /// `Options` field with a non-default value, round-trip through
    /// `CachedOptions`, and assert nothing was dropped. A new `Options` field
    /// that `CachedOptions` forgets to carry fails here — the bug class that
    /// silently dropped `display_precision` / `use_precise_interpolation` /
    /// `plugin_processing_mode` (and `set_options` before #1340).
    ///
    /// `warnings` is intentionally transient (re-derived, not cached), so it is
    /// left default on both sides. **When you add a field to `Options`, set it
    /// here too.**
    #[test]
    fn cached_options_field_parity() {
        use rust_decimal_macros::dec;

        let mut opts = Options::new();
        opts.title = Some("T".into());
        opts.filename = Some("f.beancount".into());
        opts.operating_currency = vec!["USD".into(), "EUR".into()];
        opts.name_assets = "A".into();
        opts.name_liabilities = "L".into();
        opts.name_equity = "Q".into();
        opts.name_income = "I".into();
        opts.name_expenses = "X".into();
        opts.account_rounding = Some("Equity:Round".into());
        opts.account_previous_balances = "Opening".into();
        opts.account_previous_earnings = "Earn".into();
        opts.account_previous_conversions = "Conv".into();
        opts.account_current_earnings = "CurEarn".into();
        opts.account_current_conversions = Some("CurConv".into());
        opts.account_unrealized_gains = Some("Unreal".into());
        opts.conversion_currency = Some("NOTHING".into());
        opts.inferred_tolerance_default =
            std::iter::once(("USD".to_string(), dec!(0.005))).collect();
        opts.inferred_tolerance_multiplier = dec!(1.5);
        opts.infer_tolerance_from_cost = true;
        opts.use_precise_interpolation = true;
        opts.booking_method = "FIFO".into();
        opts.use_total_cost_lot_matching = true;
        opts.render_commas = true;
        opts.display_precision = [("USD".to_string(), 4u32), ("JPY".to_string(), 0)]
            .into_iter()
            .collect();
        opts.allow_pipe_separator = true;
        opts.long_string_maxlines = 99;
        opts.documents = vec!["docs".into()];
        opts.plugin_processing_mode = "raw".into();
        opts.custom = std::iter::once(("k".to_string(), "v".to_string())).collect();
        opts.set_options = std::iter::once("booking_method".to_string()).collect();
        // `warnings` left default (transient — not cached).

        let restored: Options = CachedOptions::from(&opts).into();
        assert_eq!(
            restored, opts,
            "a CachedOptions field was dropped on the cache round-trip"
        );
    }

    /// Regression for #1340: `set_options` must survive the cache
    /// round-trip. It gates `resolve_effective_booking_method`, so
    /// dropping it makes a cache hit re-book FIFO/LIFO ledgers as
    /// STRICT (the file-level `option "booking_method"` is ignored).
    #[test]
    fn test_cached_options_preserves_set_options_for_booking_method() {
        let mut opts = Options::new();
        // `set()` is what a parsed `option "booking_method" "FIFO"`
        // calls — it records both the value AND the set-membership.
        opts.set("booking_method", "FIFO");
        assert!(opts.set_options.contains("booking_method"));

        let cached = CachedOptions::from(&opts);
        let restored: Options = cached.into();

        assert_eq!(restored.booking_method, "FIFO");
        assert!(
            restored.set_options.contains("booking_method"),
            "set_options dropped across cache round-trip — booking method \
             resolution would fall back to the STRICT default on a cache hit"
        );
    }

    #[test]
    fn test_cache_entry_file_paths() {
        let entry = CacheEntry {
            directives: vec![],
            options: CachedOptions::from(&Options::new()),
            plugins: vec![],
            files: vec![
                "/path/to/ledger.beancount".to_string(),
                "/path/to/include.beancount".to_string(),
            ],
            includes: Vec::new(),
            globs: Vec::new(),
        };

        let paths = entry.file_paths();
        assert_eq!(paths.len(), 2);
        assert_eq!(paths[0], PathBuf::from("/path/to/ledger.beancount"));
        assert_eq!(paths[1], PathBuf::from("/path/to/include.beancount"));
    }

    /// A hit builds the display context only when asked to, from the cached
    /// directives, and the context it builds is the fresh load's.
    #[test]
    fn test_into_load_result_with_display_context_builds_only_when_asked() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("main.beancount");
        std::fs::write(
            &file,
            "2024-01-01 price EUR 1.0850 USD\n2024-01-02 price EUR 1.09 USD\n\
             2024-01-03 price EUR 1.10 USD\n",
        )
        .unwrap();
        let fresh = crate::Loader::new().load(&file).unwrap();
        let entry = || CacheEntry {
            directives: fresh.directives.clone(),
            options: CachedOptions::from(&fresh.options),
            plugins: vec![],
            files: vec![file.to_string_lossy().into_owned()],
            includes: Vec::new(),
            globs: Vec::new(),
        };
        let built = entry().into_load_result_with_display_context(true);
        let skipped = entry().into_load_result_with_display_context(false);
        assert_eq!(built.display_context.histogram("USD"), [(2, 2), (4, 1)]);
        assert_eq!(
            built.display_context.resolved_precisions(),
            fresh.display_context.resolved_precisions()
        );
        assert_eq!(
            entry()
                .into_load_result()
                .display_context
                .resolved_precisions(),
            fresh.display_context.resolved_precisions()
        );
        assert!(skipped.display_context.resolved_precisions().is_empty());
        assert_eq!(skipped.directives.len(), built.directives.len());
    }

    /// A cache hit rebuilds each file as the loader built it (#2635): the
    /// stored path is the one the file was opened by, and its identity is
    /// re-derived from it. Storing (or restoring) only the resolved path made
    /// a hit resolve a symlinked ledger's relative paths next to the target.
    #[cfg(unix)]
    #[test]
    fn into_load_result_keeps_the_opened_path() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join("real")).unwrap();
        std::fs::create_dir_all(dir.path().join("view")).unwrap();
        let target = dir.path().join("real/main.beancount");
        std::fs::write(&target, "2024-01-01 open Assets:A\n").unwrap();
        let link = dir.path().join("view/main.beancount");
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let entry = CacheEntry {
            directives: vec![],
            options: CachedOptions::from(&Options::new()),
            plugins: vec![],
            files: vec![link.to_string_lossy().into_owned()],
            includes: Vec::new(),
            globs: Vec::new(),
        };
        let result = entry.into_load_result();
        let file = &result.source_map.files()[0];
        assert_eq!(file.opened_path, link);
        assert_eq!(file.path, target.canonicalize().unwrap());
        assert_eq!(file.dir(), dir.path().join("view"));
    }

    /// #3494: one cache file serving a ledger by two paths (a
    /// `BEANCOUNT_LOAD_CACHE_FILENAME` with no `{filename}`) hits only for
    /// the path its entry was saved by, so a hit never reports the files by
    /// the other path: the link's entry is not served for its target, nor the
    /// target's for the link, while each still hits for itself.
    #[cfg(unix)]
    #[test]
    fn test_load_cache_entry_hits_only_for_the_path_it_was_opened_by() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join("real")).unwrap();
        let target = dir.path().join("real/main.beancount");
        std::fs::write(&target, "2024-01-01 open Assets:A\n").unwrap();
        let link = dir.path().join("main.beancount");
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let env = CacheEnv {
            filename_pattern: Some(dir.path().join("shared.cache").display().to_string()),
            disabled: false,
        };
        let entry = |opened: &Path| CacheEntry {
            directives: vec![],
            options: CachedOptions::from(&Options::new()),
            plugins: vec![],
            files: vec![opened.to_string_lossy().into_owned()],
            includes: Vec::new(),
            globs: Vec::new(),
        };

        save_cache_entry_in(&link, &entry(&link), &env).expect("save");
        assert!(load_cache_entry_in(&link, &env).is_some(), "the link hits");
        assert!(
            load_cache_entry_in(&target, &env).is_none(),
            "not the target"
        );
        // The same path spelled with a `.` is the same path.
        let dotted = dir.path().join("./main.beancount");
        assert!(load_cache_entry_in(&dotted, &env).is_some(), "`./` folded");

        save_cache_entry_in(&target, &entry(&target), &env).expect("save");
        assert!(
            load_cache_entry_in(&target, &env).is_some(),
            "the target hits"
        );
        assert!(load_cache_entry_in(&link, &env).is_none(), "not the link");
    }

    #[test]
    fn test_reintern_balance_directive() {
        use rustledger_core::Balance;

        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let balance = Balance::new(date, "Assets:Checking", Amount::new(dec!(1000.00), "USD"));

        let mut directives = vec![
            Spanned::new(Directive::Balance(balance.clone()), Span::new(0, 50)),
            Spanned::new(Directive::Balance(balance), Span::new(51, 100)),
        ];

        let dedup_count = reintern_directives(&mut directives);
        // Second occurrence of "Assets:Checking" and "USD" should be deduplicated
        assert_eq!(dedup_count, 2);
    }

    #[test]
    fn test_reintern_open_close_directives() {
        use rustledger_core::{Close, Open};

        let date = rustledger_core::naive_date(2024, 1, 15).unwrap();
        let open = Open::new(date, "Assets:Checking");
        let close = Close::new(date, "Assets:Checking");

        let mut directives = vec![
            Spanned::new(Directive::Open(open), Span::new(0, 50)),
            Spanned::new(Directive::Close(close), Span::new(51, 100)),
        ];

        let dedup_count = reintern_directives(&mut directives);
        // Second "Assets:Checking" should be deduplicated
        assert_eq!(dedup_count, 1);
    }
}
