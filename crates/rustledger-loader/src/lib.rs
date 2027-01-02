//! Beancount file loader with include resolution.
//!
//! This crate handles loading beancount files, resolving includes,
//! and collecting options. It builds on the parser to provide a
//! complete loading pipeline.
//!
//! # Features
//!
//! - Recursive include resolution with cycle detection
//! - Options collection and parsing
//! - Plugin directive collection
//! - Source map for error reporting
//! - Push/pop tag and metadata handling
//! - Automatic GPG decryption for encrypted files (`.gpg`, `.asc`)
//!
//! # Example
//!
//! ```ignore
//! use rustledger_loader::Loader;
//! use std::path::Path;
//!
//! let result = Loader::new().load(Path::new("ledger.beancount"))?;
//! for directive in result.directives {
//!     println!("{:?}", directive);
//! }
//! ```

#![forbid(unsafe_code)]
#![warn(missing_docs)]
// Never-panic surface: the loader resolves attacker-controlled `include` paths
// and parser output, so production code must not `unwrap`/`expect`. `not(test)`
// scopes the deny to non-test builds, so this crate's own `#[cfg(test)]` /
// `#[test]` code (incl. `#[cfg(all(test, feature = ...))]` modules) is exempt — it
// compiles with `cfg(test)`. (Integration tests under `tests/` are separate crates
// and aren't governed by this attribute either way.) Proven-safe production sites
// carry an audited `#[allow]` with a justification.
#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used))]

#[cfg(feature = "cache")]
pub mod cache;
mod dedup;
pub mod discover;
mod document_path;
mod fast_paths;
mod include_glob;
mod invalid_utf8;
mod options;
mod parallel_booking;
mod phase;
mod process;
mod source_map;
mod vfs;

pub use phase::{
    Booked, Directives, EarlyValidated, Finalized, LateValidated, Phase, Raw,
    RegularPluginsApplied, Sorted, Synthed,
};
// Note: `FailedBookings` is NOT re-exported. It's internal to the
// pipeline (flowing from `book` to `finalize`) and accessed via the
// `crate::phase::FailedBookings` path within the crate.

#[cfg(feature = "cache")]
pub use cache::{
    CACHE_FILENAME_ENV, CacheEntry, CacheEnv, CachedGlob, CachedOptions, CachedPlugin,
    DISABLE_CACHE_ENV, cache_disabled_by_env, cache_path, cache_path_in, default_cache_path,
    invalidate_cache, invalidate_cache_in, load_cache_entry, load_cache_entry_in, save_cache_entry,
    save_cache_entry_in,
};
pub use dedup::{reintern_directives, reintern_plain_directives};
pub use discover::{
    COMMON_ROOT_NAMES, MAX_CANDIDATES, MAX_SCANNED_BYTES, MAX_SCANNED_FILES, RootCandidates,
    RootScanLimitError, RootScanLimits, VCS_MARKERS, discover_include_roots_within,
    discover_journal_file, discover_journal_upward_within, root_search_ceiling,
};
pub use document_path::{resolve_document_path, resolve_document_paths};
pub use fast_paths::install_fast_paths_from_env;
pub use include_glob::{GlobCase, match_include_glob, resolve_glob_dir};
pub use options::{
    DEFAULT_CURRENT_CONVERSIONS, OptionSite, OptionWarning, Options, RejectedOption,
    is_read_only_option, known_options, option_value_kind, resolve_leaf_account,
};
pub use source_map::{IncludeGlob, LineIndex, SourceFile, SourceMap, SourceText, line_col_in};
pub use vfs::{DiskFileSystem, FileSystem, VirtualFileSystem, normalize_path_text};

// Re-export processing API when features are enabled
/// Shared option→validation mapping and document-dir resolution — single source
/// of truth so the LSP/MCP diagnostics cannot drift from `check` (issue #1648).
#[cfg(feature = "validation")]
pub use process::{
    document_source_dirs, source_lines, source_lines_of_text, source_lines_overlaid,
    validation_error_to_ledger_error, validation_options_from_options,
};

/// Resolve `documents` roots against the ledger's directory.
///
/// Ungated: the loader itself calls these to raise E7006, and it needs to do so
/// whether or not `validation` is on.
pub use process::{document_root_warnings, resolve_document_dirs};

/// Whether an `include`/glob path contains glob metacharacters (`*`, `?`, `[`).
///
/// Single source of truth shared with the LSP's document-link resolver so the
/// two agree on what counts as a glob — a literal-path existence check on a glob
/// wrongly reports "File not found" (issue #1647).
#[must_use]
pub fn is_glob_pattern(path: &str) -> bool {
    path.contains(['*', '?', '['])
}
pub use process::{
    BalanceDiscrepancy, CanonicalSortKey, ErrorLocation, ErrorSeverity, ExtraPlugin, Ledger,
    LedgerError, LoadOptions, ProcessError, canonical_sort_key, load, load_error_to_ledger_error,
    load_raw, load_with_fs, option_warnings_to_errors, parse_errors_to_ledger_errors, process,
};
#[cfg(feature = "plugins")]
pub use process::{PluginPass, early_validation_view, plugin_error_to_ledger_error, run_plugins};

use rustledger_core::fast_paths::FastPath;
use rustledger_core::{Directive, DisplayContext};
use rustledger_parser::{ParseError, Span, Spanned};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use thiserror::Error;

// Path normalization lives in a single place: `FileSystem::normalize`
// (`DiskFileSystem::normalize` is the disk implementation, `VirtualFileSystem`
// the in-memory one). The free `normalize_path` that used to duplicate the disk
// body was removed — all callers go through the injected filesystem so the
// include path-traversal guard normalizes consistently in one namespace.

/// Source location of an `include` that triggered a load failure.
///
/// Missing-include and similar IO failures historically carried only the
/// *target* path. Hosts that surface `file`/`line` (WASM `BeancountError`,
/// the errors UI) then had nothing to show for the directive the user
/// wrote. This records the including file so diagnostics can point at the
/// `include` itself.
#[derive(Debug, Clone)]
pub struct IncludeSite {
    /// File containing the `include` directive.
    pub file: PathBuf,
    /// Byte span of the `include` directive in that file.
    pub span: Span,
    /// Source-map id of [`Self::file`].
    pub file_id: u16,
}

/// Errors that can occur during loading.
#[derive(Debug, Error)]
pub enum LoadError {
    /// IO error reading a file.
    ///
    /// The message is complete on its own, OS error included, because nearly
    /// every consumer shows a `LoadError` through `to_string()` (the loader's
    /// `LOAD` diagnostics, the wasm and LSP error lists, `doctor`). So the
    /// `io::Error` is deliberately NOT exposed through
    /// [`std::error::Error::source`]: a chain printer (`{e:#}`, anyhow) would
    /// then print it again after this message. With the field once named
    /// `source` (which `thiserror` treats as the source) and the variant also
    /// wrapped by [`ProcessError::Load`], `rledger extract --existing` printed
    /// the OS error three times (#2515).
    #[error("failed to read file {path}: {error}")]
    Io {
        /// The path that failed to read.
        path: PathBuf,
        /// The underlying IO error. Part of the message, not the source chain;
        /// see the variant docs.
        error: std::io::Error,
        /// When this failure came from resolving an `include`, the include site.
        include_site: Option<IncludeSite>,
    },

    /// Include cycle detected.
    ///
    /// The Display string intentionally begins with `Duplicate filename
    /// parsed:` to match Python beancount's wording for the same
    /// condition. The pta-standards `include-cycle-detection`
    /// conformance test asserts on the substring `"Duplicate filename"`,
    /// so this wording is load-bearing (#765). The full cycle path is
    /// preserved in a trailing parenthetical for debuggability.
    #[error(
        "Duplicate filename parsed: \"{}\" (include cycle: {})",
        .cycle.last().map_or("", String::as_str),
        .cycle.join(" -> ")
    )]
    IncludeCycle {
        /// The cycle of file paths. The last element is the
        /// re-encountered filename (equal to one of the earlier
        /// entries), and it's the one quoted in the `"Duplicate
        /// filename parsed:"` prefix.
        cycle: Vec<String>,
        /// The `include` that closed the cycle: the directive, in the last
        /// file of the cycle, that names a file already being loaded. Set by
        /// the include walk ([`LoadError::at_include`]); `None` only for an
        /// error built without one.
        include_site: Option<IncludeSite>,
    },

    /// The same file was reached twice in the include graph without forming a
    /// cycle — a "diamond", e.g. a shared prices file included from two
    /// monthly journals.
    ///
    /// The file's directives are loaded ONCE, as beancount does; this records
    /// that the duplicate happened. The wording matches beancount's for the
    /// same condition, and deliberately omits the `(include cycle: …)`
    /// parenthetical of [`LoadError::IncludeCycle`], which this is not.
    ///
    /// Previously the second encounter returned `Ok(())` in silence, so a
    /// ledger beancount rejects with `Duplicate filename parsed` loaded here
    /// without a word (#2084 follow-up).
    #[error("Duplicate filename parsed: \"{path}\"")]
    DuplicateInclude {
        /// The path reached a second time.
        path: String,
    },

    /// Parse errors occurred.
    #[error("parse errors in {path}")]
    ParseErrors {
        /// The file with parse errors.
        path: PathBuf,
        /// The parse errors.
        errors: Vec<ParseError>,
    },

    /// Path traversal attempt detected.
    #[error("path traversal not allowed: {include_path} escapes base directory {base_dir}")]
    PathTraversal {
        /// The include path that attempted traversal.
        include_path: String,
        /// The base directory.
        base_dir: PathBuf,
        /// The `include` that wrote the path or pattern, so a surface reports
        /// the error at that line (#3238). Set by the include walk; `None`
        /// only for an error built without one.
        include_site: Option<IncludeSite>,
    },

    /// GPG decryption failed.
    #[error("failed to decrypt {path}: {message}")]
    Decryption {
        /// The encrypted file path.
        path: PathBuf,
        /// Error message from GPG.
        message: String,
    },

    /// Glob pattern did not match any files.
    #[error("include pattern \"{pattern}\" does not match any files")]
    GlobNoMatch {
        /// The glob pattern that matched nothing.
        pattern: String,
        /// The `include` that wrote the path or pattern, so a surface reports
        /// the error at that line (#3238). Set by the include walk; `None`
        /// only for an error built without one.
        include_site: Option<IncludeSite>,
    },

    /// Glob pattern expansion failed.
    #[error("failed to expand include pattern \"{pattern}\": {message}")]
    GlobError {
        /// The glob pattern that failed.
        pattern: String,
        /// The error message.
        message: String,
        /// The `include` that wrote the path or pattern, so a surface reports
        /// the error at that line (#3238). Set by the include walk; `None`
        /// only for an error built without one.
        include_site: Option<IncludeSite>,
    },

    /// More files were referenced than the 16-bit file-id space allows.
    ///
    /// File ids are `u16` on every `Spanned` value, so a ledger may reference at
    /// most `u16::MAX` files via includes/globs. Reported as an error rather
    /// than panicking, since `load` is a never-panic-on-input surface.
    #[error("too many files: a ledger may reference at most {limit} files (16-bit file ids)")]
    TooManyFiles {
        /// The maximum number of files supported.
        limit: usize,
    },
}

impl LoadError {
    /// The diagnostic code every surface reports this error with, the one
    /// `rledger explain` documents: E0001 a file that cannot be read, E0002
    /// an include cycle, E0003 an include path outside the ledger's
    /// directory, E0004 a duplicate include or a file that cannot be
    /// decrypted, E0005 an include glob that matches nothing, E0006 one that
    /// cannot be expanded, E0007 too many files. A file's parse errors, folded
    /// into one, are `LOAD`: each is reported with its own `P` code (see
    /// [`load_error_to_ledger_error`]).
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::Io { .. } => "E0001",
            Self::IncludeCycle { .. } => "E0002",
            Self::PathTraversal { .. } => "E0003",
            Self::DuplicateInclude { .. } | Self::Decryption { .. } => "E0004",
            Self::GlobNoMatch { .. } => "E0005",
            Self::GlobError { .. } => "E0006",
            Self::TooManyFiles { .. } => "E0007",
            Self::ParseErrors { .. } => "LOAD",
        }
    }

    /// This error with the file it could not read or decrypt named by
    /// `opened`, the path the file was opened by, rather than by the identity
    /// the read was given: an error shows a file as
    /// [`SourceFile::display_path`] does (#3494).
    fn shown_at(mut self, opened: &Path) -> Self {
        if let Self::Io { path, .. } | Self::Decryption { path, .. } = &mut self {
            opened.clone_into(path);
        }
        self
    }

    /// A suggested fix for this error, where there is one.
    #[must_use]
    pub const fn hint(&self) -> Option<&'static str> {
        match self {
            Self::IncludeCycle { .. } => Some("break the cycle by removing one of the includes"),
            Self::PathTraversal { .. } => Some("use paths within the base directory"),
            Self::DuplicateInclude { .. } => Some(
                "the file is included from more than one place; its directives are loaded once",
            ),
            Self::GlobNoMatch { .. } => {
                Some("check that the glob pattern is correct and files exist")
            }
            _ => None,
        }
    }

    /// Whether the ledger the load produced is still every file the include
    /// graph names, read once, despite this error, so a figure derived from it
    /// is right. True for a duplicate include and an include cycle (the file
    /// included again is one the loader already read; beancount says
    /// `Duplicate filename parsed` for both), and for an include glob that
    /// matches nothing (there is nothing to read). The other load errors leave
    /// a named file unread (I/O, decryption, a confined path, a bad glob, too
    /// many files) or unparsed.
    ///
    /// This is what `rledger doctor roundtrip` asks: it can only predict
    /// `rledger format` on every file if it read every file. It is NOT the
    /// rule for whether a query answers; that is [`Self::blocks_queries`].
    #[must_use]
    pub const fn leaves_ledger_complete(&self) -> bool {
        matches!(
            self,
            Self::DuplicateInclude { .. } | Self::IncludeCycle { .. } | Self::GlobNoMatch { .. }
        )
    }

    /// Whether this load error stops a query from answering (#2861).
    ///
    /// The rule every file-based query surface applies (the `rledger query`
    /// CLI, WASM `queryMultiFile` and `Ledger.fromFiles`, FFI `query-file`,
    /// `batch-file` and `session.from-file`), through this predicate and
    /// [`LedgerError::blocks_queries`]: **a query refuses if a file failed to
    /// parse, a named file exists but could not be read (or decrypted), or a
    /// transaction failed to book; otherwise it answers and reports every load
    /// error beside its rows.**
    ///
    /// Matching `bean-query` 0.2.0, a query answers over an include of a file
    /// that does not exist (bean-query: `File glob ... does not match any
    /// files`), an include cycle and a duplicate include (`Duplicate filename
    /// parsed`), and an include glob matching nothing. It refuses, as
    /// bean-query does (an uncaught `OSError`, exit 1, no rows), on a
    /// decryption failure (a locked gpg-agent would otherwise make every
    /// balance silently zero) and when an include names a directory or a file
    /// without read permission.
    ///
    /// Three deliberate differences. Every I/O error other than not-found
    /// refuses, including one bean-query does not see: an include under a
    /// directory without read or search permission (`locked/x.beancount`) is
    /// "no such file" to bean-query's glob, so it answers without the file,
    /// where rledger gets `PermissionDenied` and refuses, because the file may
    /// well exist and answering would silently leave it out. An include
    /// outside the ledger's directory, when rledger confines includes
    /// (`path_security`), is reported and left unread, and the query answers
    /// without it; bean-query does not confine, so it reads the file. And
    /// bean-query answers over a parse error and a
    /// booking error, dropping the entry; there rledger refuses, because
    /// figures from a ledger that did not parse or book are plausible but
    /// wrong (see `bail_on_load_errors` and `bail_on_booking_errors` in the
    /// `rustledger` crate, #1908, #1987).
    #[must_use]
    pub fn blocks_queries(&self) -> bool {
        match self {
            Self::ParseErrors { errors, .. } => !errors.is_empty(),
            Self::Decryption { .. } => true,
            // Stricter than bean-query for a file under an unreadable
            // directory (it globs, sees nothing and answers): see above.
            Self::Io { error, .. } => error.kind() != std::io::ErrorKind::NotFound,
            _ => false,
        }
    }

    /// Attach the `include` site that caused this failure.
    ///
    /// [`LoadError::Io`] (an included file that could not be read),
    /// [`LoadError::IncludeCycle`] (an include of a file already being
    /// loaded), [`LoadError::PathTraversal`] (an include outside the
    /// ledger's directory), [`LoadError::GlobNoMatch`] and
    /// [`LoadError::GlobError`] (an include glob that matches nothing or
    /// cannot be expanded) carry an include site, so a surface can report
    /// them at the `include` line that caused them (#2959, #3238). Other
    /// variants are returned unchanged.
    #[must_use]
    pub fn at_include(mut self, site: IncludeSite) -> Self {
        if let Self::Io {
            include_site: slot, ..
        }
        | Self::IncludeCycle {
            include_site: slot, ..
        }
        | Self::PathTraversal {
            include_site: slot, ..
        }
        | Self::GlobNoMatch {
            include_site: slot, ..
        }
        | Self::GlobError {
            include_site: slot, ..
        } = &mut self
        {
            *slot = Some(site);
        }
        self
    }

    /// The `include` site attached to this error, if any.
    #[must_use]
    pub const fn include_site(&self) -> Option<&IncludeSite> {
        match self {
            Self::Io { include_site, .. }
            | Self::IncludeCycle { include_site, .. }
            | Self::PathTraversal { include_site, .. }
            | Self::GlobNoMatch { include_site, .. }
            | Self::GlobError { include_site, .. } => include_site.as_ref(),
            _ => None,
        }
    }
}

/// Convert a 0-based file index to the `u16` file id stored on `Spanned`
/// values, returning [`LoadError::TooManyFiles`] instead of panicking when a
/// ledger references more files than the id space allows.
///
/// The ids from `FIRST_PLACEHOLDER_FILE_ID` up are reserved for placeholder
/// locations (#2713) and the plugin-synthesized sentinel
/// `SYNTHESIZED_FILE_ID` (`u16::MAX`), so a real file id must be strictly
/// below `FIRST_PLACEHOLDER_FILE_ID`, otherwise a file would alias onto a
/// placeholder. (This is also the boundary `SourceMap::add_file` asserts, so
/// the loader must check it *before* calling `add_file`.)
const fn file_id_to_u16(file_id: usize) -> Result<u16, LoadError> {
    if file_id >= rustledger_parser::FIRST_PLACEHOLDER_FILE_ID as usize {
        return Err(LoadError::TooManyFiles {
            limit: rustledger_parser::FIRST_PLACEHOLDER_FILE_ID as usize,
        });
    }
    Ok(file_id as u16)
}

/// Result of loading a beancount file.
#[derive(Debug)]
pub struct LoadResult {
    /// All directives from all files, in order.
    pub directives: Vec<Spanned<Directive>>,
    /// Parsed options.
    pub options: Options,
    /// Every plugin declaration of every file, in `file_id` order; the ones
    /// run are [`plugins_in_run_order`]'s.
    pub plugins: Vec<Plugin>,
    /// Source map for error reporting.
    pub source_map: SourceMap,
    /// All errors encountered during loading.
    pub errors: Vec<LoadError>,
    /// Display context for formatting numbers (tracks precision per currency).
    ///
    /// Empty (`DisplayContext::default()`) when the load was asked not to
    /// build it ([`Loader::with_display_context`]).
    pub display_context: DisplayContext,
    /// The filesystem the files were read from, for the checks that look at
    /// more files after the load: [`process`](fn@crate::process) asks it
    /// whether each `document` directive's file exists, so an in-memory load
    /// or a host's callbacks answer, not the process's disk (#3621).
    pub filesystem: std::sync::Arc<dyn FileSystem>,
}

impl LoadResult {
    /// Take the parse errors ([`LoadError::ParseErrors`]) out of
    /// [`Self::errors`], for a surface to report one by one, each with its
    /// code, line and span, before it hands the rest of the load to
    /// [`process`](fn@crate::process).
    ///
    /// A parse error does not stop validation: `process` validates the
    /// entries that did parse, as `rledger check` (which reports the load
    /// errors itself, then runs `process` with them cleared) and bean-check
    /// do (#2949). Left in, `process` reports each file's parse errors as one
    /// line-less `parse errors in <path>`. Whether they refuse a query is
    /// still [`LoadError::blocks_queries`], asked of what this returns.
    #[must_use]
    pub fn take_parse_errors(&mut self) -> Vec<LoadError> {
        let (parse_errors, rest) = std::mem::take(&mut self.errors)
            .into_iter()
            .partition(|e| matches!(e, LoadError::ParseErrors { .. }));
        self.errors = rest;
        parse_errors
    }
}

/// A plugin directive.
#[derive(Debug, Clone)]
pub struct Plugin {
    /// Plugin module name (with any `python:` prefix stripped).
    pub name: String,
    /// Optional configuration string.
    pub config: Option<String>,
    /// Source location.
    pub span: Span,
    /// File this plugin was declared in.
    pub file_id: usize,
    /// Whether the `python:` prefix was used to force Python execution.
    pub force_python: bool,
}

/// The file-declared plugins a ledger runs, in the order it runs them.
///
/// That is `plugins` (a load's declarations, [`LoadResult::plugins`]) in
/// beancount's breadth-first parse order of their files
/// ([`SourceMap::parse_ranks`], each file's in declaration order), each
/// distinct plugin run only from the first file that declares it.
///
/// A plugin is the pair beancount runs: its name as written (so
/// `python:x` and `x` differ, as do two spellings of one native plugin)
/// and its config string. The same name with another config is another
/// plugin and runs as well.
///
/// Deliberate deviations from beancount 3.2.3, which runs the plugins of
/// the top-level file only (`options_map["plugin"]`, every declaration,
/// repeats included) and ignores a `plugin` in an included file:
///
/// * rledger runs an included file's plugins too, so a sub-ledger that
///   declares `auto_accounts` for itself still works when included;
/// * and so a plugin declared in more than one file runs from the first of
///   them only. Otherwise a plugin declared in the main file and again in
///   an include (the include written to be checked on its own too) ran
///   twice, and a plugin that adds entries (`implicit_prices`, `forecast`,
///   ...) added them twice.
///
/// A repeat within the one file that runs a plugin is kept, as beancount
/// keeps a repeat in the top-level file (it runs the plugin again), so a
/// single-file ledger runs exactly what bean-check runs.
///
/// The one place this is decided: `run_plugins` runs what this returns,
/// for `rledger check` and every surface that runs `process` (the WASM
/// `Ledger`, the FFI) and for the LSP, which calls `run_plugins` itself
/// over a view's declarations; the FFI reports it as the ledger's plugins.
/// [`LoadResult::plugins`] and `Ledger::plugins` keep every declaration,
/// in `file_id` order, as the LSP's view rebuilding needs them.
#[must_use]
pub fn plugins_in_run_order<'a>(plugins: &'a [Plugin], source_map: &SourceMap) -> Vec<&'a Plugin> {
    let ranks = source_map.parse_ranks();
    let mut ordered: Vec<&Plugin> = plugins.iter().collect();
    // Stable: a file's plugins keep their declaration order. A file the map
    // does not know (none from the loader does) goes last, by id.
    ordered.sort_by_key(|p| {
        (
            ranks.get(p.file_id).copied().unwrap_or(usize::MAX),
            p.file_id,
        )
    });
    // Each pair's first file, the one it runs from.
    let mut first_file: HashMap<(&str, bool, Option<&str>), usize> = HashMap::new();
    ordered.retain(|p| {
        let pair = (p.name.as_str(), p.force_python, p.config.as_deref());
        *first_file.entry(pair).or_insert(p.file_id) == p.file_id
    });
    ordered
}

/// Record on `options` the built-in plugins `plugins` declare, in the order
/// the load runs them ([`plugins_in_run_order`]); see
/// [`Options::declare_plugins`]. A plugin forced onto the Python runtime
/// (`python:`) is not rledger's built-in, so it is left out.
pub(crate) fn declare_plugins(options: &mut Options, plugins: &[Plugin], source_map: &SourceMap) {
    options.declare_plugins(
        plugins_in_run_order(plugins, source_map)
            .into_iter()
            .filter(|p| !p.force_python)
            .map(|p| (p.name.as_str(), p.config.as_deref())),
    );
}

/// Whether the load path builds each file's whole lossless tree before
/// converting it, instead of streaming it (ADR-0011). A debugging escape
/// hatch only, for bisecting a suspected streaming divergence:
/// `RLEDGER_STREAMING_PARSE=0` ([`FastPath::StreamingParse`]). Both parses
/// report the same result (the `streamed_parse_parity` tests and the
/// `fuzz_streamed_eq_whole` target hold them to it, and verify mode on every
/// load); the streamed one does it without the tree in memory.
fn whole_tree_parse() -> bool {
    fast_paths::ensure_installed();
    !rustledger_core::fast_paths::on(FastPath::StreamingParse)
}

/// How many regions of one large file the load path parses at once on the
/// rayon pool (`parse_streamed_parallel`, same result; ADR-0011, "Parallel
/// regions"): [`rustledger_parser::PARALLEL_PARSE_THREADS`] by default,
/// `RLEDGER_PARSE_THREADS=N` for another cap, and 1 (the sequential
/// streamed parse) under `RLEDGER_PARALLEL_PARSE=0`
/// ([`FastPath::ParallelParse`]). Read once per process.
fn parse_threads() -> usize {
    static THREADS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    fast_paths::ensure_installed();
    if !rustledger_core::fast_paths::on(FastPath::ParallelParse) {
        return 1;
    }
    *THREADS.get_or_init(|| {
        parse_threads_from(
            std::env::var("RLEDGER_PARALLEL_PARSE").ok().as_deref(),
            std::env::var("RLEDGER_PARSE_THREADS").ok().as_deref(),
        )
    })
}

/// How far the load path builds each clean item ([`rustledger_parser::StreamedBuild`]).
///
/// Whether it converts clean items without building their tree
/// (ADR-0012, the streamed parse's tree-less setting): on by default,
/// off under `RLEDGER_TREELESS_PARSE=0` ([`FastPath::TreelessParse`]), an
/// escape hatch for bisecting a suspected divergence. Both settings report
/// the same result (the `streamed_parse_parity` tests and the
/// `fuzz_streamed_eq_whole` target hold them to it).
///
/// And whether it converts plain items straight from the tokens (ADR-0013,
/// [`StreamedBuild::Direct`](rustledger_parser::StreamedBuild::Direct)): on
/// by default with the tree-less parse, off under `RLEDGER_DIRECT_PARSE=0`
/// ([`FastPath::DirectParse`]), the same kind of escape hatch, held to the
/// same result by the same tests.
fn streamed_build() -> rustledger_parser::StreamedBuild {
    fast_paths::ensure_installed();
    streamed_build_of(
        rustledger_core::fast_paths::on(FastPath::TreelessParse),
        rustledger_core::fast_paths::on(FastPath::DirectParse),
    )
}

/// [`streamed_build`] from whether the tree-less and direct parses are on.
const fn streamed_build_of(treeless: bool, direct: bool) -> rustledger_parser::StreamedBuild {
    use rustledger_parser::StreamedBuild;
    match (treeless, direct) {
        (false, _) => StreamedBuild::Tree,
        (true, false) => StreamedBuild::Treeless,
        (true, true) => StreamedBuild::Direct,
    }
}

/// [`streamed_build`] from the two variables' values, as
/// [`FastPaths::from_lookup`](rustledger_core::fast_paths::FastPaths::from_lookup)
/// reads them.
#[cfg(test)]
fn streamed_build_from(
    treeless: Option<&str>,
    direct: Option<&str>,
) -> rustledger_parser::StreamedBuild {
    let settings = rustledger_core::fast_paths::FastPaths::from_lookup(|name| match name {
        "RLEDGER_TREELESS_PARSE" => treeless.map(str::to_owned),
        "RLEDGER_DIRECT_PARSE" => direct.map(str::to_owned),
        _ => None,
    });
    streamed_build_of(
        settings.is_on(FastPath::TreelessParse),
        settings.is_on(FastPath::DirectParse),
    )
}

/// The most threads a load keeps busy at once (4 by default).
///
/// The larger of the parse's cap
/// ([`rustledger_parser::PARALLEL_PARSE_THREADS`], `RLEDGER_PARSE_THREADS`,
/// 1 under `RLEDGER_PARALLEL_PARSE=0`) and the booking pass's
/// (`RLEDGER_BOOKING_THREADS`), each 4 by default.
///
/// For a binary that does little but load ledgers to size rayon's global
/// pool by: the pool otherwise starts one thread per core, and the threads
/// a load never gives work to still cost CPU time (their start-up, and the
/// spinning an idle rayon worker does each time work is handed out before
/// it sleeps again), for no wall time.
#[must_use]
pub fn load_threads() -> usize {
    parse_threads().max(parallel_booking::configured_threads())
}

/// [`parse_threads`] from the two variables' values.
fn parse_threads_from(parallel: Option<&str>, threads: Option<&str>) -> usize {
    if parallel.is_some_and(|v| v.trim() == "0") {
        return 1;
    }
    threads
        .and_then(|v| v.trim().parse::<usize>().ok())
        .map_or(rustledger_parser::PARALLEL_PARSE_THREADS, |n| n.max(1))
}

/// Parse a file's text as the load path does: streamed (ADR-0011), without
/// the LSP-only occurrences, and with its invalid UTF-8 reported
/// (`invalid_utf8`).
///
/// Under verify mode the whole-tree parse runs too and must report the same
/// ([`fast_paths::verify_streamed_parse`]); `path` names the file in a
/// report.
fn parse_source(source: &SourceText, path: &Path) -> rustledger_parser::ParseResult {
    if rustledger_core::fast_paths::verifying() {
        return parse_source_verified(source, path);
    }
    let mut parsed = parse_as_set(source);
    let invalid = invalid_utf8::invalid_utf8_errors(source);
    parsed.errors.extend(invalid);
    parsed
}

/// The parser's result for `source`, as the fast-path setting has the parse.
fn parse_as_set(source: &SourceText) -> rustledger_parser::ParseResult {
    if whole_tree_parse() {
        rustledger_parser::parse_without_occurrences(source)
    } else {
        // One thread is the sequential streamed parse, as is a small file.
        rustledger_parser::parse_streamed_parallel(source, parse_threads(), streamed_build())
    }
}

/// [`parse_source`] under verify mode: the parse as set, with `path` named
/// as where a drift guard's report happened, then the lexer checked against
/// itself without its first-byte path ([`rustledger_parser::verify_lexer`])
/// and the streamed parse against the whole-tree one
/// ([`fast_paths::verify_streamed_parse`]). Out of line, so the parse path
/// pays nothing for it.
#[cold]
#[inline(never)]
fn parse_source_verified(source: &SourceText, path: &Path) -> rustledger_parser::ParseResult {
    let _context = rustledger_core::fast_paths::enter_context(path.display().to_string());
    let mut parsed = parse_as_set(source);
    rustledger_parser::verify_lexer(source);
    if !whole_tree_parse() {
        fast_paths::verify_streamed_parse(source, &parsed, streamed_build(), parse_threads());
    }
    let invalid = invalid_utf8::invalid_utf8_errors(source);
    parsed.errors.extend(invalid);
    parsed
}

/// Decrypt a GPG-encrypted file using the system `gpg` command.
///
/// This uses `gpg --batch --decrypt` which will use the user's
/// GPG keyring and gpg-agent for passphrase handling.
pub(crate) fn decrypt_gpg_file(path: &Path) -> Result<String, LoadError> {
    let output = Command::new("gpg")
        .args(["--batch", "--decrypt"])
        .arg(path)
        .output()
        .map_err(|e| LoadError::Decryption {
            path: path.to_path_buf(),
            message: format!("failed to run gpg: {e}"),
        })?;

    if !output.status.success() {
        return Err(LoadError::Decryption {
            path: path.to_path_buf(),
            message: String::from_utf8_lossy(&output.stderr).trim().to_string(),
        });
    }

    String::from_utf8(output.stdout).map_err(|e| LoadError::Decryption {
        path: path.to_path_buf(),
        message: format!("decrypted content is not valid UTF-8: {e}"),
    })
}

/// Beancount file loader.
#[derive(Debug)]
pub struct Loader {
    /// Files that have been loaded (for cycle detection), with their file
    /// ids (to record an include of one in the source map).
    loaded_files: HashMap<PathBuf, u16>,
    /// The files being loaded, outermost first: each one's identity (what
    /// [`Self::include_stack_set`] holds) and the path it was opened by, which
    /// a cycle error shows (#3494).
    include_stack: Vec<(PathBuf, PathBuf)>,
    /// Set for O(1) cycle detection (mirrors `include_stack`).
    include_stack_set: HashSet<PathBuf>,
    /// Root directory for path traversal protection.
    /// If set, includes must resolve to paths within this directory.
    root_dir: Option<PathBuf>,
    /// Whether to enforce path traversal protection.
    enforce_path_security: bool,
    /// Filesystem abstraction for reading files. Shared, so the load can
    /// hand it on ([`LoadResult::filesystem`]).
    fs: std::sync::Arc<dyn FileSystem>,
    /// The directives beancount's grammar discards, as (file id, span
    /// start), left out of the loaded directives once the display context
    /// has sampled their numbers (see `load`).
    dropped: HashSet<(u16, usize)>,
    /// Whether `load` builds [`LoadResult::display_context`]
    /// ([`Self::with_display_context`]).
    display_context: bool,
}

impl Default for Loader {
    fn default() -> Self {
        Self {
            loaded_files: HashMap::new(),
            include_stack: Vec::new(),
            include_stack_set: HashSet::new(),
            root_dir: None,
            enforce_path_security: false,
            fs: std::sync::Arc::new(DiskFileSystem),
            dropped: HashSet::new(),
            display_context: true,
        }
    }
}

impl Loader {
    /// Create a new loader.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Enable path traversal protection.
    ///
    /// When enabled, include directives cannot escape the root directory
    /// of the main beancount file. This prevents malicious ledger files
    /// from accessing sensitive files outside the ledger directory.
    ///
    /// # Example
    ///
    /// ```ignore
    /// let result = Loader::new()
    ///     .with_path_security(true)
    ///     .load(Path::new("ledger.beancount"))?;
    /// ```
    #[must_use]
    pub const fn with_path_security(mut self, enabled: bool) -> Self {
        self.enforce_path_security = enabled;
        self
    }

    /// Set a custom root directory for path security.
    ///
    /// By default, the root directory is the parent directory of the main file.
    /// This method allows overriding that to a custom directory.
    #[must_use]
    pub fn with_root_dir(mut self, root: PathBuf) -> Self {
        self.root_dir = Some(root);
        self.enforce_path_security = true;
        self
    }

    /// Set a custom filesystem for file loading.
    ///
    /// This allows using a virtual filesystem (e.g., for WASM) instead of
    /// the default disk filesystem.
    ///
    /// # Example
    ///
    /// ```
    /// use rustledger_loader::{Loader, VirtualFileSystem};
    ///
    /// let mut vfs = VirtualFileSystem::new();
    /// vfs.add_file("main.beancount", "2024-01-01 open Assets:Bank USD");
    ///
    /// let loader = Loader::new().with_filesystem(Box::new(vfs));
    /// ```
    #[must_use]
    pub fn with_filesystem(mut self, fs: Box<dyn FileSystem>) -> Self {
        self.fs = std::sync::Arc::from(fs);
        self
    }

    /// Whether to build [`LoadResult::display_context`] (default: yes).
    ///
    /// The display context samples every number of the ledger to learn each
    /// currency's precision, which only rendering reads: queries, reports,
    /// the formatter, the editor. A caller that renders no amount, such as
    /// `rledger check`, turns it off and gets an empty context; nothing else
    /// about the load changes.
    ///
    /// # Example
    ///
    /// ```
    /// use rustledger_loader::{Loader, VirtualFileSystem};
    ///
    /// let mut vfs = VirtualFileSystem::new();
    /// vfs.add_file("main.beancount", "2024-01-01 price EUR 1.0850 USD\n");
    ///
    /// let built = Loader::new()
    ///     .with_filesystem(Box::new(vfs.clone()))
    ///     .load("main.beancount".as_ref())
    ///     .unwrap();
    /// assert_eq!(built.display_context.get_precision("USD"), Some(4));
    ///
    /// let skipped = Loader::new()
    ///     .with_filesystem(Box::new(vfs))
    ///     .with_display_context(false)
    ///     .load("main.beancount".as_ref())
    ///     .unwrap();
    /// assert_eq!(skipped.display_context.get_precision("USD"), None);
    /// ```
    #[must_use]
    pub const fn with_display_context(mut self, build: bool) -> Self {
        self.display_context = build;
        self
    }

    /// Load a beancount file and all its includes.
    ///
    /// Uses parallel file parsing when multiple files are discovered via
    /// include directives. The root file is parsed first to resolve the
    /// include tree, then all included files are read and parsed in
    /// parallel using rayon.
    ///
    /// # Errors
    ///
    /// Returns [`LoadError`] in the following cases:
    ///
    /// - [`LoadError::Io`] - Failed to read the file or an included file
    /// - [`LoadError::IncludeCycle`] - Circular include detected
    ///
    /// Note: Parse errors and path traversal errors are collected in
    /// [`LoadResult::errors`] rather than returned directly, allowing
    /// partial results to be returned.
    pub fn load(&mut self, path: &Path) -> Result<LoadResult, LoadError> {
        let mut directives = Vec::new();
        let mut options = Options::default();
        let mut plugins = Vec::new();
        let mut source_map = SourceMap::new();
        let mut errors = Vec::new();

        // The path as opened (symlinks kept) is what relative paths in the
        // file resolve against; the normalized one is its identity (#2635).
        // Identity comes from the opened spelling, so a `..` after a symlink
        // names the file beancount reads, not the one the OS would.
        let opened = self.fs.normalize_lexical(path);
        let canonical = self.fs.normalize(&opened);

        // Set root directory for path security if enabled but not explicitly
        // set: the directory the file was opened from, since that is where
        // its includes resolve. A root file reached through a symlink into
        // another directory therefore guards the LINK's directory: includes
        // must stay under it (checked on their normalized paths, so an
        // include that is itself a link out of the root is still refused).
        if self.enforce_path_security && self.root_dir.is_none() {
            self.root_dir = opened.parent().map(Path::to_path_buf);
        }
        // Normalize the root through the SAME filesystem namespace as the paths
        // it is compared against. An explicit `with_root_dir(...)` may be
        // relative/un-normalized, and on disk `normalize` makes paths absolute —
        // so without this, a relative root never `starts_with` a normalized path
        // and every include would be falsely rejected as a traversal. The
        // default-derived root is the opened (lexical) directory, so this is
        // also what resolves its symlinks to compare against normalized
        // include paths.
        if let Some(root) = self.root_dir.take() {
            self.root_dir = Some(self.fs.normalize(&root));
        }

        // Phase 1: Parse the root file to discover includes.
        // The root file is typically small (just includes + options).
        self.load_recursive(
            &canonical,
            &opened,
            None,
            &mut directives,
            &mut options,
            &mut plugins,
            &mut source_map,
            &mut errors,
        )?;

        // Deduplicate every `InternedStr` reachable from a directive
        // across files. Each file parses with its own per-file
        // `StringInterner`, so identical strings — accounts,
        // currencies, tags, links, payees, narrations — appearing in
        // two included files land in two different `Arc<str>`
        // allocations, defeating the `Arc::ptr_eq` fast path in
        // `InternedStr`'s `PartialEq` and forcing all cross-file
        // equality through byte comparison.
        //
        // This is the fresh-parse path, and it is the only one that needs
        // the walk. A cache hit has no per-file split to repair: it
        // restores every string from the archive's table of distinct
        // strings (see `cache::load_cache_entry`), one `Arc` per text, and so
        // arrives at the same postcondition without a second pass. The
        // WASM parsed-ledger constructor has no scope either and calls
        // `reintern_plain_directives` for itself.
        //
        // Either way every consumer of `LoadResult` sees a deduplicated
        // directive list regardless of how it was produced. Closes #1071.
        //
        // A load of ONE file is one parse, which already shares every account
        // and currency name (`ParseStrings`, `SharedNames` across parallel
        // regions): the walk leaves those, its no-op there, and shares the
        // rest (`reintern_directives_of_one_parse`).
        //
        // A fast path (`FastPath::ReinternSkip`): off, every name is
        // re-interned. Nothing to verify at run time: either way every string
        // keeps its value, and only which allocation it points at differs
        // (`parse_shares_names_drift_guard` pins the sharing).
        if source_map.files().len() == 1 && rustledger_core::fast_paths::on(FastPath::ReinternSkip)
        {
            dedup::reintern_directives_of_one_parse(&mut directives);
        } else {
            dedup::reintern_directives(&mut directives);
        }

        // The options beancount merges across files, in its breadth-first
        // parse order rather than the depth-first order they were read in
        // (#3038). Before the display context, which reads
        // `display_precision`, and before the cache archives the options.
        options.merge_across_files(&source_map.parse_ranks());

        // Build display context from directives and options, unless the
        // caller renders nothing with it (`with_display_context`).
        let display_context = if self.display_context {
            build_display_context(&directives, &options)
        } else {
            DisplayContext::default()
        };

        // A directive beancount's grammar discards is none of its entries: a
        // transaction moves no balance, an `open` opens nothing, and nothing
        // checks it. The parser keeps it
        // under error recovery (for the editor); the loaded ledger leaves it
        // out, so every report and check agrees with beancount's. Its parse
        // error stays. After the display context: beancount's samples the
        // numbers its lexer reads, a discarded statement's included.
        if !self.dropped.is_empty() {
            let dropped = std::mem::take(&mut self.dropped);
            directives.retain(|d| !dropped.contains(&(d.file_id, d.span.start())));
        }

        let base_dir = source_map.files().first().map(SourceFile::dir);
        let post_load = post_load_option_warnings(&options, base_dir, self.fs.as_ref());
        options.warnings.extend(post_load);
        declare_plugins(&mut options, &plugins, &source_map);

        Ok(LoadResult {
            directives,
            options,
            plugins,
            source_map,
            errors,
            display_context,
            filesystem: std::sync::Arc::clone(&self.fs),
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn load_recursive(
        &mut self,
        path: &Path,
        opened: &Path,
        pre_parsed: Option<(SourceText, rustledger_parser::ParseResult)>,
        directives: &mut Vec<Spanned<Directive>>,
        options: &mut Options,
        plugins: &mut Vec<Plugin>,
        source_map: &mut SourceMap,
        errors: &mut Vec<LoadError>,
    ) -> Result<(), LoadError> {
        // Allocate path once for reuse
        let path_buf = path.to_path_buf();

        // Check for cycles using O(1) HashSet lookup
        if self.include_stack_set.contains(&path_buf) {
            // `collect::<Vec<_>>()` on a chain of two `ExactSizeIterator`s
            // preallocates the exact capacity via `size_hint`, so an
            // explicit `Vec::with_capacity(...)` + `extend` + `push` is
            // equivalent and noisier. This is the cycle-error cold path
            // anyway — readability wins over micro-optimization.
            let cycle: Vec<String> = self
                .include_stack
                .iter()
                .map(|(_, opened)| opened.display().to_string())
                .chain(std::iter::once(opened.display().to_string()))
                .collect();
            // The caller's include loop attaches the site (`at_include`).
            return Err(LoadError::IncludeCycle {
                cycle,
                include_site: None,
            });
        }

        // Check if already loaded. Beancount reports this and carries on with
        // the single copy it already has, and `bean-check` exits non-zero for
        // it; record the same and do the same.
        //
        // Stricter than beancount: `path` is the file's identity (symlinks
        // resolved; kept so by #2681), while beancount compares path text,
        // so a file reached through a symlink and by its real path (or two
        // symlinks) is a duplicate here and read twice there. Compatibility
        // row L-12 in docs/reference/compatibility.md, pinned by
        // `test_load_file_included_by_real_path_and_symlink_is_loaded_once`.
        if self.loaded_files.contains_key(&path_buf) {
            errors.push(LoadError::DuplicateInclude {
                // As reached this time, as beancount names it (#3494).
                path: opened.display().to_string(),
            });
            return Ok(());
        }

        // Use pre-parsed data if available (from parallel loading path),
        // otherwise read and parse the file.
        let (source, result) = if let Some(pre) = pre_parsed {
            pre
        } else {
            let src: SourceText = if self.fs.is_encrypted(path) {
                // Route decryption through the filesystem so a sandboxed fs (the
                // WASI component) can delegate to a host capability (#1667); the
                // default impl shells out to gpg.
                self.fs.decrypt(path).map_err(|e| e.shown_at(opened))?
            } else {
                self.fs.read(path).map_err(|e| e.shown_at(opened))?
            };
            // The processing pipeline never reads currency/account occurrences
            // (LSP-only); skip collecting them — see `parse_without_occurrences`.
            let parsed = parse_source(&src, path);
            (src, parsed)
        };

        // Validate the prospective file id BEFORE `add_file` — `add_file`
        // asserts `id < SYNTHESIZED_FILE_ID` and would panic, but `load` must
        // never panic on input. The next id `add_file` assigns is the current
        // file count; reject it here (collected into `LoadResult::errors` by the
        // caller) so an over-large include/glob set fails loudly without a panic.
        let fid_u16 = file_id_to_u16(source_map.files().len())?;
        // The directives beancount discards, left out after the display
        // context is built (`load`); read while the text is at hand.
        for i in rustledger_parser::directives_beancount_drops(&source, &result) {
            if let Some(d) = result.directives.get(i) {
                self.dropped.insert((fid_u16, d.span.start()));
            }
        }
        // Add to source map (the map takes ownership of the shared text:
        // `SourceText` clones are refcount bumps, and this one is the last use).
        let file_id = source_map.add_opened_file(path_buf.clone(), opened.to_path_buf(), source);
        debug_assert_eq!(file_id, fid_u16 as usize);

        // Mark as loading (update both stack and set)
        self.include_stack_set.insert(path_buf.clone());
        self.include_stack
            .push((path_buf.clone(), opened.to_path_buf()));
        self.loaded_files.insert(path_buf, fid_u16);

        // Collect parse errors
        if !result.errors.is_empty() {
            source_map.set_parse_errors(file_id, &result.errors);
            errors.push(LoadError::ParseErrors {
                path: opened.to_path_buf(),
                errors: result.errors,
            });
        }

        // Process options.
        //
        // `include_stack` was pushed with this file just above, so a length of
        // one means we are in the top-level ledger. Options outside
        // `ACCUMULATE_ACROSS_INCLUDES` are taken from that file only: an
        // included sub-ledger must not silently change how the whole tree
        // books or what counts as balanced (#2151).
        let top_level = self.include_stack.len() == 1;
        // Options come in source order, so their lines are counted forward
        // (`line_forward`), not looked up through tables built for it.
        let mut line_cursor = source_map::LineCursor::default();
        for (key, value, span) in result.options {
            // Where the option is: every diagnostic it raises carries this
            // file and line, as beancount's do (#2925), and so does a
            // rejection that refuses queries (`Options::query_refusal`).
            let site = source_map.get(file_id).map(|file| OptionSite {
                file: file.display_path().display().to_string(),
                line: file.line_forward(&mut line_cursor, span.start()),
            });
            options.set_in_file_at(file_id, &key, &value, top_level, site);
        }

        // Process plugins
        for (name, config, span) in result.plugins {
            // Check for "python:" prefix to force Python execution
            let (actual_name, force_python) = if let Some(stripped) = name.strip_prefix("python:") {
                (stripped.to_string(), true)
            } else {
                (name, false)
            };
            plugins.push(Plugin {
                name: actual_name,
                config,
                span,
                file_id,
                force_python,
            });
        }

        // Process includes (with glob pattern support), relative to the
        // directory this file was OPENED from, symlinks kept — beancount's
        // rule (#2635). Resolving against `path`, the normalized identity,
        // read the includes next to a symlink's target instead.
        let base_dir = opened.parent().unwrap_or(Path::new("."));
        for (include_path, span) in &result.includes {
            let include_site = IncludeSite {
                file: opened.to_path_buf(),
                span: *span,
                file_id: fid_u16,
            };
            // Check if the include path contains glob metacharacters
            // (check on include_path, not full_path, to avoid false positives from directory names)
            let has_glob = is_glob_pattern(include_path);

            let full_path = base_dir.join(include_path);

            // Path traversal protection: check BEFORE glob expansion to avoid
            // enumerating files outside the allowed root directory
            if self.enforce_path_security
                && let Some(ref root) = self.root_dir
            {
                // For glob patterns, extract and check the non-glob prefix
                let path_to_check = if has_glob {
                    // Find where the first glob metacharacter is
                    let glob_start = include_path
                        .find(['*', '?', '['])
                        .unwrap_or(include_path.len());
                    // Get the directory prefix before the glob
                    let prefix = &include_path[..glob_start];
                    let prefix_path = if let Some(last_sep) = prefix.rfind('/') {
                        base_dir.join(&include_path[..=last_sep])
                    } else {
                        base_dir.to_path_buf()
                    };
                    // Normalize via the injected filesystem (not a hardcoded
                    // disk path fn), so this pre-glob traversal guard and the
                    // per-matched-file guard below resolve in the SAME namespace
                    // — under a `VirtualFileSystem` the disk `normalize_path`
                    // would have compared a disk-canonicalized prefix against a
                    // pure-string root.
                    self.fs.normalize(&self.fs.normalize_lexical(&prefix_path))
                } else {
                    // The same spelling the file gets below: lexical first,
                    // so a `..` after a symlink is checked as the file read.
                    self.fs.normalize(&self.fs.normalize_lexical(&full_path))
                };

                if !path_to_check.starts_with(root) {
                    errors.push(LoadError::PathTraversal {
                        include_path: include_path.clone(),
                        base_dir: root.clone(),
                        include_site: Some(include_site),
                    });
                    continue;
                }
            }

            let full_path_str = full_path.to_string_lossy();

            // Expand glob patterns or use literal path
            let paths_to_load: Vec<PathBuf> = if has_glob {
                match self.fs.glob(&full_path_str) {
                    Ok(matched) => {
                        // Kept for the load cache, which expands it again
                        // before a hit: a file added under the glob later is
                        // none of the files loaded now (#3473).
                        source_map.add_include_glob(full_path_str.to_string(), matched.clone());
                        matched
                    }
                    Err(e) => {
                        errors.push(LoadError::GlobError {
                            pattern: include_path.clone(),
                            message: e,
                            include_site: Some(include_site),
                        });
                        continue;
                    }
                }
            } else {
                vec![full_path.clone()]
            };

            // Check if glob matched nothing
            if has_glob && paths_to_load.is_empty() {
                errors.push(LoadError::GlobNoMatch {
                    pattern: include_path.clone(),
                    include_site: Some(include_site),
                });
                continue;
            }

            // Normalize and security-check all matched paths first. Each keeps
            // its opened spelling (lexical, what its own includes resolve
            // against) next to its identity.
            let mut valid_paths = Vec::with_capacity(paths_to_load.len());
            for matched_path in paths_to_load {
                let child_opened = self.fs.normalize_lexical(&matched_path);
                let canonical = self.fs.normalize(&child_opened);

                // Security check: glob could match files outside root via symlinks
                if self.enforce_path_security
                    && let Some(ref root) = self.root_dir
                    && !canonical.starts_with(root)
                {
                    errors.push(LoadError::PathTraversal {
                        include_path: matched_path.to_string_lossy().into_owned(),
                        base_dir: root.clone(),
                        include_site: Some(include_site.clone()),
                    });
                    continue;
                }

                valid_paths.push((canonical, child_opened));
            }

            // Parallel optimization: when loading multiple sibling includes
            // from disk, read and parse them in parallel. The expensive work
            // (I/O + tokenize + parse) runs on rayon's thread pool while the
            // main thread coordinates the include tree walk.
            //
            // Each file is read and parsed independently. Results are then
            // merged sequentially to preserve include order and process any
            // nested includes via recursive calls.
            if valid_paths.len() > 1 && self.fs.supports_parallel_read() {
                use rayon::prelude::*;

                // Read + parse non-encrypted files in parallel, preserving
                // original include order. Each entry becomes either
                // Some((source, parsed)) for successful reads, or None for
                // encrypted/failed files (which fall back to sequential).
                //
                // We keep the original index to merge results in order,
                // ensuring option/directive precedence matches the declared
                // include sequence.
                let fs = &*self.fs;
                let pre_parsed: Vec<Option<(SourceText, rustledger_parser::ParseResult)>> =
                    valid_paths
                        .par_iter()
                        .map(|(p, _)| {
                            // Skip encrypted files — they need sequential GPG decryption
                            if fs.is_encrypted(p) {
                                return None;
                            }
                            // Read through the FileSystem trait so all I/O goes
                            // through one code path (UTF-8 handling, error types, etc.)
                            let source = fs.read(p).ok()?;
                            // Occurrences are LSP-only; skip them on the load path.
                            let parsed = parse_source(&source, p);
                            Some((source, parsed))
                        })
                        .collect();

                // Merge in original include order. Files that were
                // pre-parsed pass their data to load_recursive; files
                // that weren't (encrypted or I/O error) are loaded
                // sequentially as a fallback.
                for ((canonical, child_opened), pre) in valid_paths.iter().zip(pre_parsed) {
                    if let Err(e) = self.load_recursive(
                        canonical,
                        child_opened,
                        pre,
                        directives,
                        options,
                        plugins,
                        source_map,
                        errors,
                    ) {
                        errors.push(e.at_include(include_site.clone()));
                    }
                    self.record_include(source_map, file_id, canonical);
                }
            } else {
                // Sequential fallback: single file or VFS.
                for (canonical, child_opened) in valid_paths {
                    if let Err(e) = self.load_recursive(
                        &canonical,
                        &child_opened,
                        None,
                        directives,
                        options,
                        plugins,
                        source_map,
                        errors,
                    ) {
                        errors.push(e.at_include(include_site.clone()));
                    }
                    self.record_include(source_map, file_id, &canonical);
                }
            }
        }

        // Add directives from this file, setting the file_id on the outer
        // Spanned<Directive> and on each inner Spanned<Posting> inside
        // transactions. Postings inside an included file share that file's
        // ID; this keeps inner spans consistent with their containing
        // directive so consumers don't need to traverse parent pointers.
        //
        // file_id is `u16` everywhere (see `Spanned::file_id` rustdoc). `fid_u16`
        // was validated above (before this file was added to the source map), so
        // no overflow/panic is possible here.
        //
        // The ids are set in place and the parse's vector is taken whole when
        // nothing precedes it (a ledger of one file, or a root whose includes
        // hold no directives): extending an empty vector copied every
        // directive into a second allocation of the same size, and the two
        // were both alive at the load's peak (with the syntax tree), 24 MB
        // of 194 MB on a 100,000-transaction ledger.
        //
        // A `document` path is resolved here, once, next to the directory
        // this file was opened from, as beancount's grammar stores it
        // (`abspath(join(dirname(filename), path))`), so every consumer of
        // the entry sees the same path (#3482).
        let mut parsed = result.directives;
        let document_dir = source_map
            .get(file_id)
            .map_or(Path::new("."), SourceFile::dir);
        for d in &mut parsed {
            d.file_id = fid_u16;
            match &mut d.value {
                rustledger_core::Directive::Transaction(txn) => {
                    for p in &mut txn.postings {
                        p.file_id = fid_u16;
                    }
                }
                rustledger_core::Directive::Document(doc) => {
                    if let Some(resolved) =
                        resolve_document_path(self.fs.as_ref(), document_dir, &doc.path)
                    {
                        doc.path = resolved;
                    }
                }
                _ => {}
            }
        }
        if directives.is_empty() {
            *directives = parsed;
        } else {
            directives.append(&mut parsed);
        }

        // Pop from stack and set
        if let Some((popped, _)) = self.include_stack.pop() {
            self.include_stack_set.remove(&popped);
        }

        Ok(())
    }

    /// Record in `source_map` that file `includer` includes `included`,
    /// when `included` is a loaded file: one loaded by this include, or
    /// earlier (a duplicate include, or a cycle). Beancount's parse order,
    /// [`SourceMap::parse_ranks`], is read off these (#2936). An include
    /// that loaded nothing (a missing file) parses nothing in beancount
    /// either, so it is not recorded.
    fn record_include(&self, source_map: &mut SourceMap, includer: usize, included: &Path) {
        if let Some(&to) = self.loaded_files.get(included) {
            source_map.add_include(includer, usize::from(to));
        }
    }
}

/// The option diagnostics raised once every option is set, rather than while
/// one is being set: E7006 (a `documents` root that does not exist) and E7010
/// (an account option written as a full name), in that order, each located.
///
/// The one place both are derived, for [`Loader::load`] and for a parse-cache
/// hit ([`CacheEntry::into_load_result`]). The cache archives only the
/// warnings raised while setting options and re-derives these, because E7006
/// depends on the filesystem, not the parsed source: a cached answer would go
/// stale when the directory is created or removed (#3002). Their codes are
/// [`POST_LOAD_OPTION_CODES`].
///
/// E7006 runs here rather than in option parsing because a relative
/// `documents` path is relative to the LEDGER FILE — the same rule beancount
/// and `include` use — and only the source map knows where that file is
/// (`base_dir`). Doing it during parsing meant `Path::new(value)`, which asked
/// about the process CWD: `rledger check sub/ledger.bean` reported a missing
/// document root that was present, and the same ledger checked clean from
/// inside `sub/` (#1999). E7010 runs here because `name_*` can follow the
/// account options in the file (#2408).
pub(crate) fn post_load_option_warnings(
    options: &Options,
    base_dir: Option<&Path>,
    fs: &dyn FileSystem,
) -> Vec<OptionWarning> {
    let mut warnings = process::document_root_warnings(&options.documents, base_dir, fs);
    options.locate(&mut warnings);
    warnings.extend(options.rooted_leaf_warnings());
    warnings
}

/// The codes [`post_load_option_warnings`] raises, and nothing else does. The
/// parse cache leaves these out of the warnings it archives, since a hit
/// re-derives them; `cache_hit_reports_the_option_warnings_a_fresh_load_does`
/// fails if this list and that function drift apart.
pub(crate) const POST_LOAD_OPTION_CODES: [&str; 2] = ["E7006", "E7010"];

/// Build a display context from loaded directives and options.
///
/// Thin wrapper over the canonical builder
/// [`DisplayContext::from_directives`] (moved to `rustledger-core` so the
/// FFI component's `session.format` shares the exact sampling rules —
/// #1766): amount-scan inference, then `option "display_precision"`
/// overrides, then per-commodity `precision:` metadata. Only
/// `render_commas` — presentation policy, not precision — is applied here.
fn build_display_context(directives: &[Spanned<Directive>], options: &Options) -> DisplayContext {
    DisplayContext::from_directives(
        directives.iter().map(|s| &s.value),
        options
            .display_precision
            .iter()
            .map(|(c, p)| (c.as_str(), *p)),
        options.render_commas,
    )
}

/// The balance discrepancies of a ledger that was loaded WITHOUT validation,
/// recomputed from the sources it was loaded from (#2823).
///
/// `#balances.discrepancy` comes from the balance checker, which only runs
/// when a load validates. Embedders that load without validation (the WASM
/// and FFI query paths keep that cost off ordinary queries) call this only
/// when a query actually reads the column. It re-runs the loader's own
/// pipeline (`load` then [`process()`] with `validate: true`) over an in-memory
/// filesystem holding every file in `source_map`, so the answer is exactly the
/// [`Ledger::balance_discrepancies`] a validating load returns: one
/// computation, not a second copy of the balance check. Files an embedder
/// decrypted or read through its own filesystem are already plain text in the
/// source map, so nothing is read from disk again.
///
/// `options` should be the ones the ledger was loaded with; `validate` is
/// forced on. The first file in `source_map` is the entry point.
///
/// Returns an empty list when the sources cannot be loaded again, for example
/// when the source map's text was dropped (`retain_source_text: false`); the
/// column then reports NULL, as it does for a load that did not validate.
#[must_use]
pub fn recompute_balance_discrepancies(
    source_map: &SourceMap,
    options: &LoadOptions,
) -> Vec<BalanceDiscrepancy> {
    let Some(entry) = source_map.files().first() else {
        return Vec::new();
    };
    // Keyed by the path each file was OPENED by, not its identity: the loader
    // resolves an include against the including file's opened path (#2635),
    // so behind a symlinked directory the identity is a different directory
    // and the rerun would not find the included files.
    let mut vfs = VirtualFileSystem::new();
    for file in source_map.files() {
        vfs.add_file(&file.opened_path, file.source.as_str());
    }
    let Ok(raw) = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(&entry.opened_path)
    else {
        return Vec::new();
    };
    let options = LoadOptions {
        validate: true,
        ..options.clone()
    };
    process(raw, &options)
        .map(|ledger| ledger.balance_discrepancies)
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    #[test]
    fn test_streamed_build_from_defaults_to_direct_and_turns_stages_off_at_0() {
        use super::streamed_build_from;
        use rustledger_parser::StreamedBuild;
        assert_eq!(streamed_build_from(None, None), StreamedBuild::Direct);
        assert_eq!(
            streamed_build_from(Some("1"), Some("")),
            StreamedBuild::Direct
        );
        assert_eq!(
            streamed_build_from(None, Some("0")),
            StreamedBuild::Treeless
        );
        assert_eq!(streamed_build_from(Some(" 0 "), None), StreamedBuild::Tree);
        assert_eq!(
            streamed_build_from(Some("0"), Some("0")),
            StreamedBuild::Tree
        );
    }

    #[test]
    fn test_parse_threads_from_defaults_and_overrides() {
        use super::parse_threads_from;
        let default = rustledger_parser::PARALLEL_PARSE_THREADS;
        assert_eq!(parse_threads_from(None, None), default);
        assert_eq!(parse_threads_from(Some("1"), None), default);
        assert_eq!(parse_threads_from(Some("0"), None), 1);
        assert_eq!(parse_threads_from(Some("0"), Some("8")), 1);
        assert_eq!(parse_threads_from(None, Some("8")), 8);
        assert_eq!(parse_threads_from(None, Some(" 2 ")), 2);
        assert_eq!(parse_threads_from(None, Some("0")), 1);
        assert_eq!(parse_threads_from(None, Some("lots")), default);
    }

    /// A pool of `load_threads()` workers starves neither pass: it is at
    /// least the parse's cap and the booking pass's, whatever the variables
    /// say in this process.
    #[test]
    fn test_load_threads_covers_both_passes() {
        let threads = super::load_threads();
        assert!(threads >= super::parse_threads());
        assert!(threads >= super::parallel_booking::configured_threads());
        assert!(threads >= 1);
    }

    use super::*;
    use std::io::Write;
    use tempfile::NamedTempFile;

    /// What a chain printer (`{e:#}`, anyhow's alternate Display) shows: each
    /// error's message, then each source's, joined by `": "`.
    fn chain(e: &dyn std::error::Error) -> String {
        let mut out = e.to_string();
        let mut cur = e.source();
        while let Some(s) = cur {
            out.push_str(": ");
            out.push_str(&s.to_string());
            cur = s.source();
        }
        out
    }

    /// One of every `LoadError` variant, so a variant added later without a
    /// case here fails to compile in the exhaustive match below.
    fn every_load_error() -> Vec<LoadError> {
        let all = vec![
            LoadError::Io {
                path: PathBuf::from("/nonexistent/x.beancount"),
                error: std::io::Error::new(std::io::ErrorKind::NotFound, "OS-ERROR-TEXT"),
                include_site: None,
            },
            LoadError::IncludeCycle {
                cycle: vec!["a".into(), "b".into(), "a".into()],
                include_site: None,
            },
            LoadError::DuplicateInclude { path: "a".into() },
            LoadError::ParseErrors {
                path: PathBuf::from("a"),
                errors: Vec::new(),
            },
            LoadError::PathTraversal {
                include_path: "../x".into(),
                base_dir: PathBuf::from("/b"),
                include_site: None,
            },
            LoadError::Decryption {
                path: PathBuf::from("a"),
                message: "gpg said no".into(),
            },
            LoadError::GlobNoMatch {
                pattern: "*.bean".into(),
                include_site: None,
            },
            LoadError::GlobError {
                pattern: "[".into(),
                message: "bad glob".into(),
                include_site: None,
            },
            LoadError::TooManyFiles { limit: 1 },
        ];
        for e in &all {
            // Exhaustive: a new variant must be added to the list above.
            match e {
                LoadError::Io { .. }
                | LoadError::IncludeCycle { .. }
                | LoadError::DuplicateInclude { .. }
                | LoadError::ParseErrors { .. }
                | LoadError::PathTraversal { .. }
                | LoadError::Decryption { .. }
                | LoadError::GlobNoMatch { .. }
                | LoadError::GlobError { .. }
                | LoadError::TooManyFiles { .. } => {}
            }
        }
        all
    }

    /// #2515: no error repeats its source's text. A `LoadError` printed
    /// through a chain (`rledger`'s top-level `{e:#}`), alone or wrapped in
    /// `ProcessError::Load`, says each thing once; and the OS error stays in
    /// the plain `to_string()` message every list-of-errors consumer shows.
    #[test]
    fn load_errors_name_each_cause_once() {
        for e in every_load_error() {
            let plain = e.to_string();
            let chained = chain(&e);
            assert_eq!(
                chained, plain,
                "a LoadError has no source to repeat: {chained}"
            );
            let wrapped = crate::ProcessError::Load(e);
            assert_eq!(chain(&wrapped), plain, "ProcessError::Load adds nothing");
        }
        let io = &every_load_error()[0];
        assert_eq!(
            io.to_string(),
            "failed to read file /nonexistent/x.beancount: OS-ERROR-TEXT"
        );
    }

    #[test]
    fn file_id_to_u16_rejects_the_reserved_sentinel_not_panic() {
        // The first reserved id: placeholders (#2713), then the sentinel.
        let sentinel = rustledger_parser::FIRST_PLACEHOLDER_FILE_ID as usize;
        // The last valid real id is one BELOW the reserved range.
        assert_eq!(file_id_to_u16(0).unwrap(), 0);
        assert_eq!(
            file_id_to_u16(sentinel - 1).unwrap(),
            rustledger_parser::FIRST_PLACEHOLDER_FILE_ID - 1
        );
        assert!(file_id_to_u16(rustledger_parser::SYNTHESIZED_FILE_ID as usize).is_err());
        // The sentinel itself (and beyond) is rejected with a LoadError — NOT a
        // panic, and NOT aliased onto SYNTHESIZED_FILE_ID. `load` is a
        // never-panic-on-input surface; the old `expect`/`assert` would have
        // aborted the whole embedder / wasm module at this boundary.
        assert!(matches!(
            file_id_to_u16(sentinel),
            Err(LoadError::TooManyFiles { limit }) if limit == sentinel
        ));
        assert!(matches!(
            file_id_to_u16(sentinel + 1),
            Err(LoadError::TooManyFiles { .. })
        ));
    }

    #[test]
    fn test_is_encrypted_file_gpg_extension() {
        let fs = DiskFileSystem;
        let path = Path::new("test.beancount.gpg");
        assert!(fs.is_encrypted(path));
    }

    #[test]
    fn test_is_encrypted_file_plain_beancount() {
        let fs = DiskFileSystem;
        let path = Path::new("test.beancount");
        assert!(!fs.is_encrypted(path));
    }

    #[test]
    fn test_is_encrypted_file_asc_with_pgp_header() {
        let fs = DiskFileSystem;
        let mut file = NamedTempFile::with_suffix(".asc").unwrap();
        writeln!(file, "-----BEGIN PGP MESSAGE-----").unwrap();
        writeln!(file, "some encrypted content").unwrap();
        writeln!(file, "-----END PGP MESSAGE-----").unwrap();
        file.flush().unwrap();

        assert!(fs.is_encrypted(file.path()));
    }

    #[test]
    fn test_is_encrypted_file_asc_without_pgp_header() {
        let fs = DiskFileSystem;
        let mut file = NamedTempFile::with_suffix(".asc").unwrap();
        writeln!(file, "This is just a plain text file").unwrap();
        writeln!(file, "with .asc extension but no PGP content").unwrap();
        file.flush().unwrap();

        assert!(!fs.is_encrypted(file.path()));
    }

    #[test]
    fn test_decrypt_gpg_file_missing_gpg() {
        // Create a fake .gpg file
        let mut file = NamedTempFile::with_suffix(".gpg").unwrap();
        writeln!(file, "fake encrypted content").unwrap();
        file.flush().unwrap();

        // This will fail because the content isn't actually GPG-encrypted
        // (or gpg isn't installed, or there's no matching key)
        let result = decrypt_gpg_file(file.path());
        assert!(result.is_err());

        if let Err(LoadError::Decryption { path, message }) = result {
            assert_eq!(path, file.path().to_path_buf());
            assert!(!message.is_empty());
        } else {
            panic!("Expected Decryption error");
        }
    }

    #[test]
    fn test_plugin_force_python_prefix() {
        let mut file = NamedTempFile::with_suffix(".beancount").unwrap();
        writeln!(file, r#"plugin "python:my_plugin""#).unwrap();
        writeln!(file, r#"plugin "regular_plugin""#).unwrap();
        file.flush().unwrap();

        let result = Loader::new().load(file.path()).unwrap();

        assert_eq!(result.plugins.len(), 2);

        // First plugin should have force_python = true and name without prefix
        assert_eq!(result.plugins[0].name, "my_plugin");
        assert!(result.plugins[0].force_python);

        // Second plugin should have force_python = false
        assert_eq!(result.plugins[1].name, "regular_plugin");
        assert!(!result.plugins[1].force_python);
    }

    #[test]
    fn test_plugin_force_python_with_config() {
        let mut file = NamedTempFile::with_suffix(".beancount").unwrap();
        writeln!(file, r#"plugin "python:my_plugin" "config_value""#).unwrap();
        file.flush().unwrap();

        let result = Loader::new().load(file.path()).unwrap();

        assert_eq!(result.plugins.len(), 1);
        assert_eq!(result.plugins[0].name, "my_plugin");
        assert!(result.plugins[0].force_python);
        assert_eq!(result.plugins[0].config, Some("config_value".to_string()));
    }

    #[test]
    fn test_virtual_filesystem_include_resolution() {
        // Create a virtual filesystem with multiple files
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
include "accounts.beancount"

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD
"#,
        );
        vfs.add_file(
            "accounts.beancount",
            r"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD
",
        );

        // Load with virtual filesystem
        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // Should have 3 directives: 2 opens + 1 transaction
        assert_eq!(result.directives.len(), 3);
        assert!(result.errors.is_empty());

        // Verify directive types
        let directive_types: Vec<_> = result
            .directives
            .iter()
            .map(|d| match &d.value {
                rustledger_core::Directive::Open(_) => "open",
                rustledger_core::Directive::Transaction(_) => "txn",
                _ => "other",
            })
            .collect();
        assert_eq!(directive_types, vec!["open", "open", "txn"]);
    }

    #[test]
    fn test_virtual_filesystem_nested_includes() {
        // Test deeply nested includes
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("main.beancount", r#"include "level1.beancount""#);
        vfs.add_file(
            "level1.beancount",
            r#"
include "level2.beancount"
2024-01-01 open Assets:Level1 USD
"#,
        );
        vfs.add_file("level2.beancount", "2024-01-01 open Assets:Level2 USD");

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // Should have 2 open directives from nested includes
        assert_eq!(result.directives.len(), 2);
        assert!(result.errors.is_empty());
    }

    /// The names of `result`'s files in beancount's parse order
    /// ([`SourceMap::parse_ranks`]).
    fn parse_order(result: &LoadResult) -> Vec<String> {
        let ranks = result.source_map.parse_ranks();
        let mut files: Vec<&SourceFile> = result.source_map.files().iter().collect();
        files.sort_by_key(|f| ranks[f.id]);
        files
            .iter()
            .map(|f| f.path.file_name().unwrap().to_string_lossy().into_owned())
            .collect()
    }

    /// #2936: the loader records each include in the source map, so the
    /// files rank as beancount parses them, breadth first: a nested chain,
    /// a glob, a duplicate include and a cycle. bean-check 3.2.3 orders the
    /// tied entries of each of these trees this way.
    #[test]
    fn test_load_records_includes_for_the_breadth_first_parse_order() {
        let load = |files: &[(&str, &str)]| {
            let mut vfs = VirtualFileSystem::new();
            for (name, text) in files {
                vfs.add_file(name, *text);
            }
            Loader::new()
                .with_filesystem(Box::new(vfs))
                .load(Path::new(files[0].0))
                .unwrap()
        };
        // A three-level tree.
        let tree = load(&[
            (
                "main.beancount",
                "include \"a.beancount\"\ninclude \"b.beancount\"\n",
            ),
            (
                "a.beancount",
                "include \"c.beancount\"\ninclude \"d.beancount\"\n",
            ),
            ("b.beancount", "include \"f.beancount\"\n"),
            ("c.beancount", "include \"e.beancount\"\n"),
            ("d.beancount", ""),
            ("e.beancount", ""),
            ("f.beancount", ""),
        ]);
        let ids: Vec<String> = tree
            .source_map
            .files()
            .iter()
            .map(|f| f.path.file_name().unwrap().to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            ids,
            ["main", "a", "c", "e", "d", "b", "f"].map(|n| format!("{n}.beancount")),
            "file ids are depth first"
        );
        assert_eq!(
            parse_order(&tree),
            ["main", "a", "b", "c", "d", "f", "e"].map(|n| format!("{n}.beancount"))
        );

        // A glob's matches, in the loader's sorted order, then the next
        // include; a match's own includes come after both.
        let glob = load(&[
            (
                "main.beancount",
                "include \"g/*.beancount\"\ninclude \"y.beancount\"\n",
            ),
            ("g/p.beancount", "include \"../z.beancount\"\n"),
            ("g/q.beancount", ""),
            ("y.beancount", ""),
            ("z.beancount", ""),
        ]);
        assert_eq!(
            parse_order(&glob),
            ["main", "p", "q", "y", "z"].map(|n| format!("{n}.beancount"))
        );

        // `c` includes `b`, which loads there (depth first) and again from
        // `main` (a duplicate), and `a` (a cycle): beancount parses `b` from
        // `main`'s include, ahead of `c`.
        let repeated = load(&[
            (
                "main.beancount",
                "include \"a.beancount\"\ninclude \"b.beancount\"\n",
            ),
            ("a.beancount", "include \"c.beancount\"\n"),
            ("b.beancount", ""),
            (
                "c.beancount",
                "include \"b.beancount\"\ninclude \"a.beancount\"\n",
            ),
        ]);
        assert_eq!(
            parse_order(&repeated),
            ["main", "a", "b", "c"].map(|n| format!("{n}.beancount"))
        );
        assert_eq!(repeated.errors.len(), 2, "{:?}", repeated.errors);
    }

    /// [`plugins_in_run_order`]: the files' plugins in beancount's
    /// breadth-first file order (`main` includes `a` then `c`, `a` includes
    /// `a_child`, so `c` before `a_child`), each distinct `(name, config)` run
    /// from the first file declaring it, that file's repeat included. Another
    /// config, or the `python:` prefix, is another plugin.
    #[test]
    fn test_plugins_in_run_order_breadth_first_from_first_file() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            "plugin \"p\"\ninclude \"a.beancount\"\nplugin \"q\" \"1\"\nplugin \"p\"\ninclude \"c.beancount\"\n",
        );
        vfs.add_file(
            "a.beancount",
            "plugin \"a\"\ninclude \"a_child.beancount\"\nplugin \"p\"\n",
        );
        vfs.add_file(
            "a_child.beancount",
            "plugin \"ac\"\nplugin \"q\" \"2\"\nplugin \"python:p\"\nplugin \"q\" \"1\"\n",
        );
        vfs.add_file("c.beancount", "plugin \"c\"\nplugin \"a\"\nplugin \"p\"\n");

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        assert_eq!(result.plugins.len(), 12, "every declaration is kept");

        let got: Vec<(&str, Option<&str>, bool, usize)> =
            plugins_in_run_order(&result.plugins, &result.source_map)
                .into_iter()
                .map(|p| {
                    (
                        p.name.as_str(),
                        p.config.as_deref(),
                        p.force_python,
                        p.file_id,
                    )
                })
                .collect();
        assert_eq!(
            got,
            [
                ("p", None, false, 0),
                ("q", Some("1"), false, 0),
                ("p", None, false, 0),
                ("a", None, false, 1),
                ("c", None, false, 3),
                ("ac", None, false, 2),
                ("q", Some("2"), false, 2),
                ("p", None, true, 2),
            ]
        );
    }

    /// Plugins are collected in `file_id` order, each file's in declaration
    /// order: a file gets its id and pushes its plugins in one step, before
    /// its includes are followed (even a plugin declared after an include).
    /// The LSP relies on this to order a view's plugins as this loader would
    /// (`view_plugins` in `rustledger-lsp`, #2949), so this pins it.
    #[test]
    fn test_load_plugins_are_collected_in_file_id_order() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            "plugin \"m1\"\ninclude \"a.beancount\"\nplugin \"m2\"\ninclude \"c.beancount\"\n",
        );
        vfs.add_file(
            "a.beancount",
            "plugin \"a1\"\ninclude \"a_child.beancount\"\nplugin \"a2\"\n",
        );
        vfs.add_file("a_child.beancount", "plugin \"ac\"\n");
        vfs.add_file("c.beancount", "plugin \"c\"\n");

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();
        assert!(result.errors.is_empty(), "{:?}", result.errors);

        let got: Vec<(&str, usize)> = result
            .plugins
            .iter()
            .map(|p| (p.name.as_str(), p.file_id))
            .collect();
        assert_eq!(
            got,
            [
                ("m1", 0),
                ("m2", 0),
                ("a1", 1),
                ("a2", 1),
                ("ac", 2),
                ("c", 3)
            ]
        );
        assert!(result.plugins.is_sorted_by_key(|p| p.file_id));
    }

    /// [`test_load_plugins_are_collected_in_file_id_order`] on disk, through
    /// the parallel pre-parse branch of `load_recursive`: that branch is
    /// taken for ONE include that resolves to more than one file (a glob)
    /// on a filesystem that `supports_parallel_read`, which the
    /// `VirtualFileSystem` does not. Pre-parsing the siblings out of order
    /// must not change the order their ids and plugins are given in: the
    /// first sibling's nested include still comes before the second sibling,
    /// and a plugin after the include still belongs to its own file.
    #[test]
    fn test_load_plugins_are_collected_in_file_id_order_on_disk() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dir = tmp.path();
        std::fs::create_dir_all(dir.join("sub/deep")).expect("mkdir");
        std::fs::write(
            dir.join("main.beancount"),
            "plugin \"m1\"\ninclude \"sub/*.beancount\"\nplugin \"m2\"\n",
        )
        .expect("write main");
        std::fs::write(
            dir.join("sub/a.beancount"),
            "plugin \"a1\"\ninclude \"deep/ac.beancount\"\nplugin \"a2\"\n",
        )
        .expect("write a");
        std::fs::write(dir.join("sub/deep/ac.beancount"), "plugin \"ac\"\n").expect("write ac");
        std::fs::write(dir.join("sub/b.beancount"), "plugin \"b\"\n").expect("write b");

        let result = Loader::new()
            .load(&dir.join("main.beancount"))
            .expect("load");
        assert!(result.errors.is_empty(), "{:?}", result.errors);

        let got: Vec<(&str, usize)> = result
            .plugins
            .iter()
            .map(|p| (p.name.as_str(), p.file_id))
            .collect();
        assert_eq!(
            got,
            [
                ("m1", 0),
                ("m2", 0),
                ("a1", 1),
                ("a2", 1),
                ("ac", 2),
                ("b", 3)
            ]
        );
        assert!(result.plugins.is_sorted_by_key(|p| p.file_id));
        let names: Vec<_> = result
            .source_map
            .files()
            .iter()
            .map(|f| f.path.file_name().expect("file name").to_owned())
            .collect();
        assert_eq!(
            names,
            [
                "main.beancount",
                "a.beancount",
                "ac.beancount",
                "b.beancount"
            ]
        );
    }

    #[test]
    fn test_virtual_filesystem_missing_include() {
        let mut vfs = VirtualFileSystem::new();
        // Put the include on line 2 so the attached site is unambiguous.
        vfs.add_file(
            "main.beancount",
            "2024-01-01 open Assets:Cash\ninclude \"nonexistent.beancount\"\n",
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // Should have an error for missing file
        assert!(!result.errors.is_empty());
        let error_msg = result.errors[0].to_string();
        assert!(error_msg.contains("not found") || error_msg.contains("Io"));

        // The IO error must name the include site (main.beancount:2), not just
        // the missing target — otherwise WASM/hosts report Filename/Line as
        // Unknown.
        let site = result.errors[0]
            .include_site()
            .expect("missing-include IO error must carry the include site");
        assert_eq!(site.file, PathBuf::from("main.beancount"));
        let file = result
            .source_map
            .get(site.file_id as usize)
            .expect("include site file_id must resolve in the source map");
        let (line, _col) = file.line_col(site.span.start());
        assert_eq!(line, 2, "include site should be line 2, got {line}");
    }

    #[test]
    fn test_virtual_filesystem_nested_missing_include_names_the_inner_include() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            "2024-01-01 open Assets:Cash\ninclude \"sub/present.beancount\"\n",
        );
        vfs.add_file(
            "sub/present.beancount",
            "2024-01-01 open Expenses:Food\ninclude \"nested-missing.beancount\"\n",
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // The site is the `include` that names the missing file, in the file that
        // wrote it, not the outer `include` that pulled that file in.
        let site = result
            .errors
            .iter()
            .find_map(LoadError::include_site)
            .expect("nested missing-include IO error must carry the include site");
        assert_eq!(site.file, PathBuf::from("sub/present.beancount"));
        let file = result
            .source_map
            .get(site.file_id as usize)
            .expect("include site file_id must resolve in the source map");
        let (line, _col) = file.line_col(site.span.start());
        assert_eq!(line, 2, "nested include site should be line 2, got {line}");
    }

    #[test]
    fn test_virtual_filesystem_glob_include() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
include "transactions/*.beancount"

2024-01-01 open Assets:Bank USD
"#,
        );
        vfs.add_file(
            "transactions/2024.beancount",
            r#"
2024-01-01 open Expenses:Food USD

2024-06-15 * "Groceries"
  Expenses:Food  50.00 USD
  Assets:Bank   -50.00 USD
"#,
        );
        vfs.add_file(
            "transactions/2025.beancount",
            r#"
2025-01-01 open Expenses:Rent USD

2025-02-01 * "Rent"
  Expenses:Rent  1000.00 USD
  Assets:Bank   -1000.00 USD
"#,
        );
        // This file should NOT be matched by the glob
        vfs.add_file(
            "other/ignored.beancount",
            "2024-01-01 open Expenses:Other USD",
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // Should have: 1 open from main + 2 opens from transactions + 2 txns
        let opens = result
            .directives
            .iter()
            .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
            .count();
        assert_eq!(
            opens, 3,
            "expected 3 open directives (1 main + 2 transactions)"
        );

        let txns = result
            .directives
            .iter()
            .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
            .count();
        assert_eq!(txns, 2, "expected 2 transactions from glob-matched files");

        assert!(
            result.errors.is_empty(),
            "expected no errors, got: {:?}",
            result.errors
        );
    }

    #[test]
    fn test_virtual_filesystem_glob_dot_slash_prefix() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
include "./transactions/*.beancount"

2024-01-01 open Assets:Bank USD
"#,
        );
        vfs.add_file(
            "transactions/2024.beancount",
            r#"
2024-01-01 open Expenses:Food USD

2024-06-15 * "Groceries"
  Expenses:Food  50.00 USD
  Assets:Bank   -50.00 USD
"#,
        );
        vfs.add_file(
            "transactions/2025.beancount",
            r#"
2025-01-01 open Expenses:Rent USD

2025-02-01 * "Rent"
  Expenses:Rent  1000.00 USD
  Assets:Bank   -1000.00 USD
"#,
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // Should have: 1 open from main + 2 opens from transactions + 2 txns
        let opens = result
            .directives
            .iter()
            .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
            .count();
        assert_eq!(
            opens, 3,
            "expected 3 open directives (1 main + 2 transactions), ./ prefix should be normalized"
        );

        let txns = result
            .directives
            .iter()
            .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
            .count();
        assert_eq!(
            txns, 2,
            "expected 2 transactions from glob-matched files despite ./ prefix"
        );

        assert!(
            result.errors.is_empty(),
            "expected no errors, got: {:?}",
            result.errors
        );
    }

    #[test]
    fn test_virtual_filesystem_glob_no_match() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("main.beancount", r#"include "nonexistent/*.beancount""#);

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // Should have a GlobNoMatch error
        let has_glob_error = result
            .errors
            .iter()
            .any(|e| matches!(e, LoadError::GlobNoMatch { .. }));
        assert!(
            has_glob_error,
            "expected GlobNoMatch error, got: {:?}",
            result.errors
        );
    }

    /// Regression: with path security under a `VirtualFileSystem`, the pre-glob
    /// traversal guard used the disk `normalize_path` while the per-file guard
    /// used `self.fs.normalize` — different namespaces. So a LEGITIMATE glob
    /// include within the root got its prefix disk-normalized to a real-CWD path
    /// that didn't `starts_with` the VFS root, and was falsely rejected as a
    /// path traversal. Both guards now normalize through the injected filesystem.
    #[test]
    fn test_vfs_glob_include_within_root_not_flagged_as_traversal() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file("ledger/main.beancount", r#"include "sub/*.beancount""#);
        vfs.add_file(
            "ledger/sub/a.beancount",
            "2024-01-01 open Assets:Cash USD\n",
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .with_root_dir(PathBuf::from("ledger")) // enables path security
            .load(Path::new("ledger/main.beancount"))
            .unwrap();

        assert!(
            !result
                .errors
                .iter()
                .any(|e| matches!(e, LoadError::PathTraversal { .. })),
            "legit in-root VFS glob include wrongly flagged as traversal: {:?}",
            result.errors
        );
        // The included file actually loaded (its `open` is present).
        assert!(
            !result.directives.is_empty(),
            "the in-root include should have loaded; errors: {:?}",
            result.errors
        );
    }

    /// Regression test for #1071: a fresh multi-file parse must produce
    /// deduplicated `InternedStr` values, so two `Posting`s referencing
    /// the same account from different files share one `Arc<str>`.
    /// Pre-fix the per-file `StringInterner` kept the two `Arc`s
    /// distinct and `Arc::ptr_eq` fell through to byte comparison.
    #[test]
    fn test_fresh_parse_deduplicates_internedstr_across_files() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
2024-01-01 open Assets:Bank USD
include "transactions.beancount"
"#,
        );
        vfs.add_file(
            "transactions.beancount",
            r#"
2024-01-15 * "Coffee"
  Assets:Bank   -5.00 USD
  Expenses:Coffee  5.00 USD

2024-01-16 open Expenses:Coffee
"#,
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        // Collect every `Assets:Bank` `Account` (one from `open`, one
        // from the posting). They originate in different files, so
        // pre-fix they had distinct `Arc<str>` allocations.
        let bank_accounts: Vec<&rustledger_core::Account> = result
            .directives
            .iter()
            .filter_map(|s| match &s.value {
                rustledger_core::Directive::Open(o) if o.account.as_str() == "Assets:Bank" => {
                    Some(&o.account)
                }
                rustledger_core::Directive::Transaction(t) => t
                    .postings
                    .iter()
                    .find(|p| p.account.as_str() == "Assets:Bank")
                    .map(|p| &p.account),
                _ => None,
            })
            .collect();

        assert_eq!(
            bank_accounts.len(),
            2,
            "expected one Open and one posting for Assets:Bank"
        );
        assert!(
            bank_accounts[0]
                .as_interned()
                .ptr_eq(bank_accounts[1].as_interned()),
            "Assets:Bank from cross-file open/posting must share the same Arc<str> \
             after Loader::load runs reintern_directives"
        );
    }

    /// Companion to the previous test — covers the Transaction-level
    /// `InternedStr` fields (payee, narration, tags, links) that the
    /// pre-Copilot version of `reintern_directive` silently skipped
    /// (Copilot review on PR #1081). Two transactions in different
    /// files share the same payee + tag; after `Loader::load` they
    /// must share one `Arc<str>` per string.
    #[test]
    fn test_fresh_parse_deduplicates_transaction_fields_across_files() {
        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Coffee

2024-01-15 * "Cafe Bench" "Latte" #morning
  Assets:Bank   -5.00 USD
  Expenses:Coffee  5.00 USD

include "more.beancount"
"#,
        );
        vfs.add_file(
            "more.beancount",
            r#"
2024-01-16 * "Cafe Bench" "Espresso" #morning
  Assets:Bank   -3.00 USD
  Expenses:Coffee  3.00 USD
"#,
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        let txns: Vec<&rustledger_core::Transaction> = result
            .directives
            .iter()
            .filter_map(|s| match &s.value {
                rustledger_core::Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .collect();

        assert_eq!(txns.len(), 2, "expected the two transactions");
        let p1 = txns[0].payee.as_ref().expect("first txn has payee");
        let p2 = txns[1].payee.as_ref().expect("second txn has payee");
        assert!(
            p1.ptr_eq(p2),
            "Identical payee \"Cafe Bench\" across files must share one Arc<str>"
        );

        assert!(!txns[0].tags().is_empty() && !txns[1].tags().is_empty());
        assert!(
            txns[0].tags()[0].ptr_eq(&txns[1].tags()[0]),
            "Identical tag #morning across files must share one Arc<str>"
        );
    }

    /// Regression test responding to Copilot review on PR #1174: the
    /// dedup pass must walk every interned payload type inside
    /// `Metadata` maps — `MetaValue::{Account, Currency, Tag, Link,
    /// Amount.currency}` — at both the transaction level and the
    /// posting level. Before the meta walk was added, cross-file
    /// metadata values held distinct `Arc<str>` allocations even when
    /// they referenced identical strings.
    ///
    /// One multi-file fixture exercises all five variants in a single
    /// load to keep the test focused on the dedup invariant rather
    /// than the parse machinery.
    #[test]
    fn test_fresh_parse_deduplicates_metavalue_across_files() {
        use rustledger_core::MetaValue;

        let mut vfs = VirtualFileSystem::new();
        vfs.add_file(
            "main.beancount",
            r#"
2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Coffee

2024-01-15 * "Latte"
  counterparty_account: Assets:Bank
  preferred_currency: USD
  category_tag: #coffee
  fee_amount: 0.50 USD
  Assets:Bank   -5.00 USD
    settled_with: Assets:Bank
  Expenses:Coffee  5.00 USD

include "more.beancount"
"#,
        );
        vfs.add_file(
            "more.beancount",
            r#"
2024-01-16 * "Espresso"
  counterparty_account: Assets:Bank
  preferred_currency: USD
  category_tag: #coffee
  fee_amount: 0.50 USD
  Assets:Bank   -3.00 USD
    settled_with: Assets:Bank
  Expenses:Coffee  3.00 USD
"#,
        );

        let result = Loader::new()
            .with_filesystem(Box::new(vfs))
            .load(Path::new("main.beancount"))
            .unwrap();

        let txns: Vec<&rustledger_core::Transaction> = result
            .directives
            .iter()
            .filter_map(|s| match &s.value {
                rustledger_core::Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .collect();
        assert_eq!(txns.len(), 2);

        // --- Transaction-level meta: three typed variants + Amount.currency ---

        let MetaValue::Account(a1) = &txns[0].meta["counterparty_account"] else {
            panic!("expected MetaValue::Account");
        };
        let MetaValue::Account(a2) = &txns[1].meta["counterparty_account"] else {
            panic!("expected MetaValue::Account");
        };
        assert!(
            a1.ptr_eq(a2),
            "MetaValue::Account in cross-file meta must share Arc<str>"
        );

        let MetaValue::Currency(c1) = &txns[0].meta["preferred_currency"] else {
            panic!("expected MetaValue::Currency");
        };
        let MetaValue::Currency(c2) = &txns[1].meta["preferred_currency"] else {
            panic!("expected MetaValue::Currency");
        };
        assert!(
            c1.ptr_eq(c2),
            "MetaValue::Currency in cross-file meta must share Arc<str>"
        );

        let MetaValue::Tag(t1) = &txns[0].meta["category_tag"] else {
            panic!("expected MetaValue::Tag");
        };
        let MetaValue::Tag(t2) = &txns[1].meta["category_tag"] else {
            panic!("expected MetaValue::Tag");
        };
        assert!(
            t1.ptr_eq(t2),
            "MetaValue::Tag in cross-file meta must share Arc<str>"
        );

        // No `MetaValue::Link` here: a link is no metadata value to
        // beancount (a parse error, which fails the transaction), and the
        // loader leaves a transaction beancount discards out of the ledger.

        let MetaValue::Amount(am1) = &txns[0].meta["fee_amount"] else {
            panic!("expected MetaValue::Amount");
        };
        let MetaValue::Amount(am2) = &txns[1].meta["fee_amount"] else {
            panic!("expected MetaValue::Amount");
        };
        assert!(
            am1.currency.ptr_eq(&am2.currency),
            "MetaValue::Amount.currency in cross-file meta must share Arc<str>"
        );

        // --- Posting-level meta: the per-posting `intern_meta` call ---

        let first_posting_0 = &txns[0].postings[0].value;
        let first_posting_1 = &txns[1].postings[0].value;
        let MetaValue::Account(p1) = &first_posting_0.meta["settled_with"] else {
            panic!("expected MetaValue::Account in posting meta");
        };
        let MetaValue::Account(p2) = &first_posting_1.meta["settled_with"] else {
            panic!("expected MetaValue::Account in posting meta");
        };
        assert!(
            p1.ptr_eq(p2),
            "Posting-level MetaValue::Account in cross-file meta must share Arc<str> \
             (verifies the per-posting `intern_meta` call, not just the directive-level one)"
        );
    }
}
