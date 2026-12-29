//! Ledger state management for multi-file support.
//!
//! This module provides the [`LedgerState`] which loads and maintains
//! the full ledger state from a root journal file and all its includes.

use parking_lot::RwLock;
use rustledger_core::Directive;
use rustledger_loader::{Ledger, LoadOptions, Loader, process};
use rustledger_parser::Spanned;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Discover the root journal file in a workspace directory.
///
/// Delegates to the loader so the LSP and `rledger format` agree on what a
/// root looks like; a file the two disagree about is a file that formats
/// differently on save than in a pre-commit hook.
pub fn discover_journal_file(workspace_root: &Path) -> Option<PathBuf> {
    let found = rustledger_loader::discover_journal_file(workspace_root);
    match &found {
        Some(p) => tracing::info!("Auto-discovered journal file: {}", p.display()),
        None => tracing::debug!(
            "No journal file found in workspace root: {}",
            workspace_root.display()
        ),
    }
    found
}

/// Configuration for the LSP server, parsed from initialization options.
#[derive(Debug, Clone)]
pub struct LspConfig {
    /// Path to the root journal file (e.g., "main.bean").
    /// When set, the LSP loads this file and all its includes for
    /// complete diagnostics and completions across the entire ledger.
    pub journal_file: Option<PathBuf>,
    /// Whether to advertise `textDocument/documentColor` for amount signs.
    ///
    /// On by default. Turning it off suppresses the color swatch an editor
    /// draws beside each amount, which occupies a character cell and so shifts
    /// colored lines relative to uncolored ones -- perturbing the alignment
    /// `rledger format` establishes (#2230, #2245).
    ///
    /// This is the SERVER-side switch, and it exists because the client-side
    /// one is not portable: VS Code offers `editor.colorDecorators`, but an
    /// editor without that setting has no way to decline the decoration. Sign
    /// is still conveyed by the `negative` semantic-token modifier, which
    /// costs no layout, so turning this off loses nothing but the swatch.
    pub amount_colors: bool,
    /// How much the root search's include scan may read when no journal is
    /// configured (`rootSearchMaxFiles`, `rootSearchMaxBytes`). Defaults to
    /// [`rustledger_loader::MAX_SCANNED_FILES`] files and
    /// [`rustledger_loader::MAX_SCANNED_BYTES`] bytes.
    ///
    /// Only the size of the search, never its reach: nothing here lets the
    /// search look above the workspace folder (or, without one, the file's VCS
    /// root or directory). A root up there is named with `journalFile`.
    pub root_scan_limits: rustledger_loader::RootScanLimits,
}

impl Default for LspConfig {
    fn default() -> Self {
        Self {
            journal_file: None,
            // On by default: this preserves the behavior every existing
            // client already sees, so the setting is an opt-OUT.
            amount_colors: true,
            root_scan_limits: rustledger_loader::RootScanLimits::default(),
        }
    }
}

/// Apply the root-search caps in `opts` (`rootSearchMaxFiles` /
/// `root_search_max_files`, `rootSearchMaxBytes` / `root_search_max_bytes`)
/// to `limits`.
///
/// Shared by `initializationOptions` and `workspace/didChangeConfiguration`,
/// so the two cannot accept different values. A missing key leaves its limit
/// alone. A value that is not a whole number, or is outside the accepted range
/// ([`rustledger_loader::RootScanLimits::with_max_files`] /
/// [`with_max_bytes`](rustledger_loader::RootScanLimits::with_max_bytes)),
/// is ignored with a warning: silently clamping it would make the setting
/// mean something other than what the user wrote.
pub fn apply_root_scan_limits(
    opts: &serde_json::Value,
    limits: rustledger_loader::RootScanLimits,
) -> rustledger_loader::RootScanLimits {
    let get = |camel: &str, snake: &str| opts.get(camel).or_else(|| opts.get(snake));
    let mut limits = limits;
    if let Some(v) = get("rootSearchMaxFiles", "root_search_max_files") {
        match v.as_u64().map(|n| limits.with_max_files(n)) {
            Some(Ok(l)) => limits = l,
            Some(Err(e)) => tracing::warn!("ignoring rootSearchMaxFiles: {e}"),
            None => tracing::warn!("ignoring rootSearchMaxFiles: {v} is not a whole number"),
        }
    }
    if let Some(v) = get("rootSearchMaxBytes", "root_search_max_bytes") {
        match v.as_u64().map(|n| limits.with_max_bytes(n)) {
            Some(Ok(l)) => limits = l,
            Some(Err(e)) => tracing::warn!("ignoring rootSearchMaxBytes: {e}"),
            None => tracing::warn!("ignoring rootSearchMaxBytes: {v} is not a whole number"),
        }
    }
    limits
}

impl LspConfig {
    /// Parse configuration from LSP initialization options.
    pub fn from_init_options(options: Option<&serde_json::Value>) -> Self {
        let mut config = Self::default();

        if let Some(opts) = options {
            // Support both camelCase and snake_case
            if let Some(path) = opts
                .get("journalFile")
                .or_else(|| opts.get("journal_file"))
                .and_then(|v| v.as_str())
            {
                config.journal_file = Some(PathBuf::from(path));
            }

            // Only an explicit `false` turns it off. A missing key, or a
            // non-boolean, leaves the default alone rather than silently
            // disabling a feature the client did not ask to disable.
            if let Some(on) = opts
                .get("amountColors")
                .or_else(|| opts.get("amount_colors"))
                .and_then(serde_json::Value::as_bool)
            {
                config.amount_colors = on;
            }

            config.root_scan_limits = apply_root_scan_limits(opts, config.root_scan_limits);
        }

        config
    }
}

#[cfg(test)]
mod root_scan_limits_config {
    use super::LspConfig;

    fn cfg(json: &str) -> LspConfig {
        let v: serde_json::Value = serde_json::from_str(json).expect("valid json");
        LspConfig::from_init_options(Some(&v))
    }

    #[test]
    fn test_root_scan_limits_default_and_custom() {
        let d = LspConfig::default().root_scan_limits;
        assert_eq!(d.max_files(), rustledger_loader::MAX_SCANNED_FILES);
        assert_eq!(d.max_bytes(), rustledger_loader::MAX_SCANNED_BYTES);

        let c = cfg(r#"{"rootSearchMaxFiles": 40, "rootSearchMaxBytes": 1048576}"#);
        assert_eq!(c.root_scan_limits.max_files(), 40);
        assert_eq!(c.root_scan_limits.max_bytes(), 1_048_576);

        let snake = cfg(r#"{"root_search_max_files": 7}"#);
        assert_eq!(snake.root_scan_limits.max_files(), 7, "snake_case too");
    }

    /// Out-of-range and non-integer values are ignored, each on its own, and
    /// leave the default in place.
    #[test]
    fn test_root_scan_limits_invalid_values_keep_the_default() {
        for bad in [
            r#"{"rootSearchMaxFiles": 0}"#,
            r#"{"rootSearchMaxFiles": -5}"#,
            r#"{"rootSearchMaxFiles": 2.5}"#,
            r#"{"rootSearchMaxFiles": "100"}"#,
            r#"{"rootSearchMaxFiles": 100001}"#,
            r#"{"rootSearchMaxBytes": 0}"#,
            r#"{"rootSearchMaxBytes": 1073741825}"#,
        ] {
            assert_eq!(
                cfg(bad).root_scan_limits,
                rustledger_loader::RootScanLimits::default(),
                "{bad} must be ignored"
            );
        }
        let mixed = cfg(r#"{"rootSearchMaxFiles": 0, "rootSearchMaxBytes": 2048}"#);
        assert_eq!(
            mixed.root_scan_limits.max_files(),
            rustledger_loader::MAX_SCANNED_FILES
        );
        assert_eq!(
            mixed.root_scan_limits.max_bytes(),
            2048,
            "a valid sibling still applies"
        );
    }
}

#[cfg(test)]
mod amount_colors_config {
    use super::LspConfig;

    fn cfg(json: &str) -> LspConfig {
        let v: serde_json::Value = serde_json::from_str(json).expect("valid json");
        LspConfig::from_init_options(Some(&v))
    }

    /// The swatch stays on unless a client explicitly declines it, so every
    /// existing client keeps the behavior it has today (#2245).
    #[test]
    fn amount_colors_default_on_and_opt_out_only() {
        assert!(LspConfig::default().amount_colors, "default is on");
        assert!(cfg("{}").amount_colors, "absent key leaves it on");
        assert!(
            cfg(r#"{"journalFile": "main.beancount"}"#).amount_colors,
            "an unrelated option does not disturb it",
        );
        assert!(
            !cfg(r#"{"amountColors": false}"#).amount_colors,
            "false turns it off"
        );
        assert!(
            cfg(r#"{"amountColors": true}"#).amount_colors,
            "true keeps it on"
        );
        assert!(
            !cfg(r#"{"amount_colors": false}"#).amount_colors,
            "snake_case is accepted too, matching journalFile",
        );
    }

    /// A non-boolean must not be read as "off". Silently disabling a feature
    /// because a client sent the wrong type is worse than ignoring the value.
    #[test]
    fn a_non_boolean_leaves_the_default_alone() {
        for bad in [
            r#"{"amountColors": "false"}"#,
            r#"{"amountColors": 0}"#,
            r#"{"amountColors": null}"#,
        ] {
            assert!(cfg(bad).amount_colors, "{bad} must not disable the feature",);
        }
    }
}

/// Holds the loaded ledger state from the root journal file.
///
/// This is used to provide cross-file completions, diagnostics, and navigation.
pub struct LedgerState {
    /// The loaded ledger (if a journal file is configured).
    ledger: Option<Ledger>,
    /// The ledger's directives as the loader read them: unsorted, unbooked,
    /// and before any plugin ran. The LSP's validation runs its own sort,
    /// plugin, booking and validation phases, so it must start from these;
    /// starting from `ledger.directives` ran every plugin a second time on
    /// files without an open buffer (#2654).
    raw_directives: Vec<Spanned<Directive>>,
    /// All files that are part of this ledger (main + includes).
    included_files: HashSet<PathBuf>,
    /// Accounts extracted from the full ledger.
    accounts: Vec<String>,
    /// Currencies extracted from the full ledger.
    currencies: Vec<String>,
    /// Payees extracted from the full ledger.
    payees: Vec<String>,
    /// Tags extracted from the full ledger (without the `#` sigil).
    tags: Vec<String>,
    /// Links extracted from the full ledger (without the `^` sigil).
    links: Vec<String>,
    /// Account to file mapping for go-to-definition.
    account_locations: HashMap<String, (PathBuf, u32)>,
}

impl Default for LedgerState {
    fn default() -> Self {
        Self::new()
    }
}

impl LedgerState {
    /// Create a new empty ledger state.
    pub fn new() -> Self {
        Self {
            ledger: None,
            raw_directives: Vec::new(),
            included_files: HashSet::new(),
            accounts: Vec::new(),
            currencies: Vec::new(),
            payees: Vec::new(),
            tags: Vec::new(),
            links: Vec::new(),
            account_locations: HashMap::new(),
        }
    }

    /// Load the ledger from a journal file.
    ///
    /// Returns the set of files that were loaded (for file watching).
    pub fn load(&mut self, journal_path: &Path) -> Result<HashSet<PathBuf>, String> {
        tracing::info!("Loading journal file: {}", journal_path.display());

        // The LSP runs its own validation in `all_diagnostics` over the open-buffer
        // overlay and reads only the load errors from `ledger.errors`
        // (`load_errors`), so skip the loader's in-process
        // validation pass — otherwise (now that the `validation` feature is enabled
        // for the shared converter) every load/file-watch refresh would validate
        // the whole ledger twice. See diagnostics::all_diagnostics.
        let options = LoadOptions {
            validate: false,
            ..crate::handlers::diagnostics::lsp_load_options()
        };
        // `load` is `Loader::load` then `process`; split here to keep a copy
        // of the raw directives for validation (see `raw_directives`).
        let mut loader = Loader::new();
        if options.path_security {
            loader = loader.with_path_security(true);
        }
        let loaded = loader
            .load(journal_path)
            .map_err(rustledger_loader::ProcessError::from)
            .and_then(|mut raw| {
                let raw_directives = raw.directives.clone();
                // Parse errors are the LSP's own to report, each on its line
                // from a fresh parse of its file. Left in, `process` would
                // also give each file one line-less `parse errors in <path>`
                // LOAD error; taken out, the ledger's load errors are exactly
                // the include failures [`Self::load_errors`] publishes.
                drop(raw.take_parse_errors());
                process(raw, &options).map(|ledger| (ledger, raw_directives))
            });
        match loaded {
            Ok((ledger, raw_directives)) => {
                // Extract included files from source map. Canonicalize
                // each path at insert time so the symmetric lookup in
                // `contains_file` matches editor-supplied URIs whose
                // canonical form may differ (symlinks, `./` segments,
                // relative includes). Fallback to the raw path when
                // canonicalize fails (file was deleted between load
                // and here, or the loader returned a synthetic path);
                // those entries can't be matched by an editor URI
                // anyway.
                self.included_files.clear();
                for file in ledger.source_map.files() {
                    let canonical = file
                        .path
                        .canonicalize()
                        .unwrap_or_else(|_| file.path.clone());
                    self.included_files.insert(canonical);
                }

                // Extract accounts, currencies, payees for completions
                self.extract_completion_data(&ledger.directives);

                // Extract account locations for go-to-definition
                self.extract_account_locations(&ledger);

                let files = self.included_files.clone();
                self.ledger = Some(ledger);
                self.raw_directives = raw_directives;

                tracing::info!(
                    "Loaded {} files, {} accounts, {} currencies",
                    self.included_files.len(),
                    self.accounts.len(),
                    self.currencies.len()
                );

                Ok(files)
            }
            Err(e) => {
                tracing::error!("Failed to load journal: {e}");
                Err(e.to_string())
            }
        }
    }

    /// Check if a file is part of this ledger.
    ///
    /// Canonicalizes `path` before lookup so editor-supplied URIs
    /// (which may carry `./`, `..`, or symlink path segments) match
    /// the canonical paths inserted at load time. A canonicalize
    /// failure (broken symlink, file just deleted) means the file is
    /// not on disk in any form addressable by the loaded ledger, so
    /// the answer is `false`. One stat() per call; the lookup runs
    /// on the codeLens hot path, but the cost is per-request (not
    /// per-included-file as iterating included_files would be).
    pub fn contains_file(&self, path: &Path) -> bool {
        match path.canonicalize() {
            Ok(canonical) => self.included_files.contains(&canonical),
            Err(_) => self.included_files.contains(path),
        }
    }

    /// Whether `path` is a file one of the ledger's `include` globs names,
    /// whether or not the load read it (#3474).
    ///
    /// The loaded files alone cannot answer for a file created under a glob
    /// after the load, nor for one deleted since. The rule is the loader's
    /// own, [`rustledger_loader::match_include_glob`] on each pattern of
    /// [`rustledger_loader::SourceMap::include_globs`], so a hidden file is
    /// left out here exactly as the loader leaves it out.
    ///
    /// The pattern is spelled as the loader spelled the including file, and
    /// `path` as the client spells it. Both are tried as written, then both
    /// with their directories resolved on disk (the pattern's up to its first
    /// wildcard, the path's parent, so a deleted file still resolves): a
    /// ledger reached through a symlink then still matches. Touches the disk
    /// only when the ledger has a glob and the written spellings differ.
    pub fn matches_include_glob(&self, path: &Path) -> bool {
        let Some(ledger) = &self.ledger else {
            return false;
        };
        let globs = ledger.source_map.include_globs();
        if globs.is_empty() {
            return false;
        }
        let matches = |pattern: &str, path: &Path| {
            // These are paths on disk, so they follow the disk's case rule
            // (insensitive on Windows, #3526).
            rustledger_loader::match_include_glob(
                pattern,
                [path.to_path_buf()],
                rustledger_loader::GlobCase::DISK,
            )
            .is_ok_and(|matched| !matched.is_empty())
        };
        if globs.iter().any(|glob| matches(&glob.pattern, path)) {
            return true;
        }
        let resolve = |dir: &Path| dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
        let resolved = match (path.parent(), path.file_name()) {
            (Some(dir), Some(name)) => resolve(dir).join(name),
            _ => return false,
        };
        globs.iter().any(|glob| {
            let pattern = rustledger_loader::resolve_glob_dir(&glob.pattern, resolve);
            matches(&pattern, &resolved)
        })
    }

    /// Every distinct `include` glob pattern of the loaded ledger, as the
    /// loader expanded it: joined to the including file's directory.
    pub fn include_glob_patterns(&self) -> Vec<String> {
        let mut patterns: Vec<String> = self
            .ledger
            .iter()
            .flat_map(|ledger| ledger.source_map.include_globs())
            .map(|glob| glob.pattern.clone())
            .collect();
        patterns.sort();
        patterns.dedup();
        patterns
    }

    /// Get all accounts from the full ledger.
    pub fn accounts(&self) -> &[String] {
        &self.accounts
    }

    /// Get all currencies from the full ledger.
    pub fn currencies(&self) -> &[String] {
        &self.currencies
    }

    /// Get all payees from the full ledger.
    pub fn payees(&self) -> &[String] {
        &self.payees
    }

    /// Get all tags from the full ledger (without the `#` sigil).
    pub fn tags(&self) -> &[String] {
        &self.tags
    }

    /// Get all links from the full ledger (without the `^` sigil).
    pub fn links(&self) -> &[String] {
        &self.links
    }

    /// Get all directives from the full ledger, processed: sorted, booked
    /// and plugin-rewritten.
    pub fn directives(&self) -> Option<&[Spanned<Directive>]> {
        self.ledger.as_ref().map(|l| l.directives.as_slice())
    }

    /// Get all directives from the full ledger as the loader read them,
    /// before sorting, booking or plugins: the input LSP validation runs its
    /// own pipeline on. Feeding it [`Self::directives`] instead runs the
    /// plugins twice (#2654).
    pub fn raw_directives(&self) -> Option<&[Spanned<Directive>]> {
        self.ledger.as_ref().map(|_| self.raw_directives.as_slice())
    }

    /// Get the loaded ledger.
    pub fn ledger(&self) -> Option<&Ledger> {
        self.ledger.as_ref()
    }

    /// The load errors of the loaded ledger (E0001-E0007): a missing or
    /// unreadable include, an include cycle, a duplicate include, an include
    /// glob that matches nothing, and the like, as the loader's `process`
    /// words and locates them, so as `rledger check` reports them (#2959).
    ///
    /// An include failure carries the `include` line that caused it; the
    /// others carry no location. Parse errors are not among them (see
    /// [`Self::load`]).
    pub fn load_errors(&self) -> impl Iterator<Item = &rustledger_loader::LedgerError> {
        self.ledger
            .iter()
            .flat_map(|ledger| ledger.errors.iter())
            .filter(|e| e.is_load_error())
    }

    /// How numerals should be grouped when formatting `path`.
    ///
    /// Formatting honors the ledger's `render_commas` (and any per-commodity
    /// override) the same way `rledger format --ledger <root>` does — the
    /// options come from the journal ROOT, which is the only place they can
    /// come from, since the buffer being formatted is often an `include`d file
    /// with no options of its own.
    ///
    /// Returns the no-grouping default in the two cases where those options
    /// cannot be said to apply:
    ///
    /// - no ledger is loaded (startup race, or the load failed) — formatting
    ///   must still work, so it falls back rather than blocking;
    /// - the buffer is not part of the loaded ledger. Editing a stray
    ///   `.beancount` file that no journal includes must not pick up an
    ///   unrelated ledger's display policy.
    pub fn grouping_style_for(&self, path: &Path) -> rustledger_parser::format::GroupingStyle<'_> {
        match &self.ledger {
            Some(ledger) if self.contains_file(path) => {
                rustledger_parser::format::GroupingStyle::from_context(&ledger.display_context)
            }
            _ => rustledger_parser::format::GroupingStyle::default(),
        }
    }

    /// Get all included files.
    pub fn included_files(&self) -> &HashSet<PathBuf> {
        &self.included_files
    }

    /// Find where an account is defined.
    pub fn find_account_definition(&self, account: &str) -> Option<(PathBuf, u32)> {
        self.account_locations.get(account).cloned()
    }

    /// Extract completion data from directives.
    fn extract_completion_data(&mut self, directives: &[Spanned<Directive>]) {
        self.accounts.clear();
        self.currencies.clear();
        self.payees.clear();
        self.tags.clear();
        self.links.clear();

        let mut accounts_set: HashSet<String> = HashSet::new();
        let mut payees_set: HashSet<String> = HashSet::new();

        for spanned in directives {
            match &spanned.value {
                Directive::Open(open) => {
                    accounts_set.insert(open.account.to_string());
                }
                Directive::Close(close) => {
                    accounts_set.insert(close.account.to_string());
                }
                Directive::Balance(balance) => {
                    accounts_set.insert(balance.account.to_string());
                }
                Directive::Pad(pad) => {
                    accounts_set.insert(pad.account.to_string());
                    accounts_set.insert(pad.source_account.to_string());
                }
                Directive::Transaction(txn) => {
                    if let Some(payee) = &txn.payee {
                        payees_set.insert(payee.to_string());
                    }
                    for posting in &txn.postings {
                        accounts_set.insert(posting.account.to_string());
                    }
                }
                Directive::Document(doc) => {
                    accounts_set.insert(doc.account.to_string());
                }
                Directive::Note(note) => {
                    accounts_set.insert(note.account.to_string());
                }
                _ => {}
            }
        }

        self.accounts = accounts_set.into_iter().collect();
        self.accounts.sort();
        self.payees = payees_set.into_iter().collect();
        self.payees.sort();

        // Currencies, tags and links delegate to the core visitor (the
        // canonical enumeration point) rather than a hand-rolled walk, so
        // the ledger sees them in every position they can occur (`price`
        // directives, metadata, Custom values, ...), and stays in lockstep
        // with the LSP's per-file extraction. The currency walk used to be
        // hand-rolled and missed `price` directives and metadata (#3547).
        self.currencies =
            rustledger_core::extract_currencies_iter(directives.iter().map(|s| &s.value));
        self.tags = rustledger_core::extract_tags_iter(directives.iter().map(|s| &s.value));
        self.links = rustledger_core::extract_links_iter(directives.iter().map(|s| &s.value));
    }

    /// Extract account definition locations from the ledger.
    fn extract_account_locations(&mut self, ledger: &Ledger) {
        self.account_locations.clear();

        for spanned in &ledger.directives {
            if let Directive::Open(open) = &spanned.value {
                // Use file_id from the spanned directive to get the correct source file
                if let Some(file) = ledger.source_map.get(spanned.file_id as usize) {
                    let (line, _col) = file.line_col(spanned.span.start());
                    self.account_locations
                        .insert(open.account.to_string(), (file.path.clone(), line as u32));
                }
            }
        }
    }
}

/// Thread-safe wrapper for ledger state.
pub type SharedLedgerState = Arc<RwLock<LedgerState>>;

/// Create a new shared ledger state.
pub fn new_shared_ledger_state() -> SharedLedgerState {
    Arc::new(RwLock::new(LedgerState::new()))
}

#[cfg(test)]
mod grouping_style_tests {
    use super::*;
    use std::io::Write;

    /// Writes a two-file ledger whose ROOT declares `render_commas`, plus an
    /// unrelated file no journal includes. Returns (dir, root, included,
    /// outsider).
    fn ledger_with_grouping() -> (tempfile::TempDir, PathBuf, PathBuf, PathBuf) {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path().join("main.beancount");
        let included = dir.path().join("postings.beancount");
        let outsider = dir.path().join("scratch.beancount");

        let mut f = std::fs::File::create(&root).expect("create root");
        writeln!(f, "option \"render_commas\" \"TRUE\"").unwrap();
        writeln!(f, "include \"postings.beancount\"").unwrap();
        writeln!(f, "2020-01-01 open Assets:Local").unwrap();
        writeln!(f, "2020-01-01 open Equity:Opening").unwrap();

        let mut f = std::fs::File::create(&included).expect("create include");
        writeln!(f, "2020-01-02 * \"x\"").unwrap();
        writeln!(f, "  Assets:Local     1234567.89 IQD").unwrap();
        writeln!(f, "  Equity:Opening").unwrap();

        std::fs::write(&outsider, "2020-01-01 open Assets:Other\n").expect("create outsider");
        (dir, root, included, outsider)
    }

    /// The journal ROOT's options govern formatting of an INCLUDED buffer.
    ///
    /// This is the whole point of the gate: the file the user is editing
    /// usually has no `option` lines of its own, exactly like the CLI's
    /// `rledger format --ledger <root> <included-file>`.
    #[test]
    fn an_included_buffer_inherits_the_roots_grouping() {
        let (_dir, root, included, _outsider) = ledger_with_grouping();
        let mut state = LedgerState::new();
        state.load(&root).expect("load");

        assert!(
            state.grouping_style_for(&root).groups_anything(),
            "the root declared render_commas"
        );
        assert!(
            state.grouping_style_for(&included).groups_anything(),
            "an included file has no options of its own and must inherit the root's"
        );
    }

    /// A buffer outside the loaded ledger must NOT pick up its display policy,
    /// and neither must anything before a ledger has loaded.
    #[test]
    fn a_buffer_outside_the_ledger_does_not_group() {
        let (_dir, root, _included, outsider) = ledger_with_grouping();

        let fresh = LedgerState::new();
        assert!(
            !fresh.grouping_style_for(&root).groups_anything(),
            "no ledger loaded yet (startup race, or load failed): formatting \
             must still work, ungrouped"
        );

        let mut state = LedgerState::new();
        state.load(&root).expect("load");
        assert!(
            !state.grouping_style_for(&outsider).groups_anything(),
            "a stray file no journal includes must not inherit an unrelated \
             ledger's grouping"
        );
    }

    /// A ledger that declares nothing groups nothing — the overwhelmingly
    /// common case, and the one that keeps the cached-alignment fast path.
    #[test]
    fn a_ledger_without_the_option_does_not_group() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path().join("main.beancount");
        std::fs::write(&root, "2020-01-01 open Assets:Local\n").expect("write");

        let mut state = LedgerState::new();
        state.load(&root).expect("load");
        assert!(!state.grouping_style_for(&root).groups_anything());
    }
}

#[cfg(test)]
mod include_glob_tests {
    use super::*;

    /// `main.beancount` includes `txns/*.beancount`, which holds one file.
    fn ledger_with_glob() -> (tempfile::TempDir, LedgerState) {
        let dir = tempfile::tempdir().expect("tempdir");
        let txns = dir.path().join("txns");
        std::fs::create_dir(&txns).expect("mkdir");
        std::fs::write(
            dir.path().join("main.beancount"),
            "include \"txns/*.beancount\"\n2024-01-01 open Assets:Bank\n",
        )
        .expect("write main");
        std::fs::write(txns.join("a.beancount"), "").expect("write a");
        let mut state = LedgerState::new();
        state
            .load(&dir.path().join("main.beancount"))
            .expect("load");
        (dir, state)
    }

    /// The loader's rule, for files the load never read: one created since,
    /// one that does not exist (deleted), but not a hidden one, another
    /// extension, or a file in a subdirectory `*` does not reach.
    #[test]
    fn test_matches_include_glob_names_files_the_load_did_not_read() {
        let (dir, state) = ledger_with_glob();
        let txns = dir.path().join("txns");
        std::fs::write(txns.join("b.beancount"), "").expect("write b");
        std::fs::write(txns.join(".hidden.beancount"), "").expect("write hidden");

        assert!(state.matches_include_glob(&txns.join("a.beancount")));
        assert!(state.matches_include_glob(&txns.join("b.beancount")));
        assert!(state.matches_include_glob(&txns.join("gone.beancount")));
        assert!(!state.matches_include_glob(&txns.join(".hidden.beancount")));
        assert!(!state.matches_include_glob(&txns.join("notes.txt")));
        assert!(!state.matches_include_glob(&txns.join("sub/c.beancount")));
        assert!(!state.matches_include_glob(&dir.path().join("main.beancount")));
        // As `Path`s: the loader joins `txns/*.beancount` as written, which
        // on Windows mixes separators.
        let patterns = state.include_glob_patterns();
        assert_eq!(patterns.len(), 1, "{patterns:?}");
        assert_eq!(Path::new(&patterns[0]), txns.join("*.beancount"));
    }

    /// A path spelled through a symlink to the ledger's directory still
    /// matches, a deleted file included.
    #[cfg(unix)]
    #[test]
    fn test_matches_include_glob_through_a_symlink() {
        let (dir, state) = ledger_with_glob();
        let other = tempfile::tempdir().expect("tempdir");
        let link = other.path().join("link");
        std::os::unix::fs::symlink(dir.path(), &link).expect("symlink");
        assert!(state.matches_include_glob(&link.join("txns/a.beancount")));
        assert!(state.matches_include_glob(&link.join("txns/new.beancount")));
        assert!(!state.matches_include_glob(&link.join("txns/.new.beancount")));
    }

    /// No glob, no match, and nothing loaded, no match.
    #[test]
    fn test_matches_include_glob_without_a_glob() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("main.beancount"), "").expect("write");
        assert!(!LedgerState::new().matches_include_glob(&dir.path().join("main.beancount")));
        let mut state = LedgerState::new();
        state
            .load(&dir.path().join("main.beancount"))
            .expect("load");
        assert!(!state.matches_include_glob(&dir.path().join("x.beancount")));
        assert!(state.include_glob_patterns().is_empty());
    }
}

#[cfg(test)]
mod completion_data_tests {
    use super::*;

    /// The ledger-wide currency list (offered by completion in every file)
    /// reaches every position the core visitor walks, not only the units,
    /// costs, prices, balances, constraints and declarations the old
    /// hand-rolled walk did (#3547): a `price` directive's two sides, an
    /// amount in metadata, and an amount in a `custom` directive.
    #[test]
    fn test_extract_completion_data_currencies_match_the_core_visitor() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path().join("main.beancount");
        std::fs::write(
            &root,
            "2024-01-01 commodity DECLARED\n\
             2024-01-01 open Assets:Broker STOCK,CONSTR\n\
             2024-01-01 open Assets:Cash\n\
             2024-01-02 * \"buy\"\n  \
               fee: 1 METAFEE\n  \
               Assets:Broker  1 STOCK {10 CAD}\n  \
               Assets:Cash   -7 USD @@ 10 CAD\n\
             2024-01-03 price STOCK 11 PRICED\n\
             2024-01-04 custom \"budget\" Assets:Cash \"monthly\" 100 JPY\n",
        )
        .expect("write");
        let mut state = LedgerState::new();
        state.load(&root).expect("load");

        let ledger = state.ledger().expect("loaded");
        let expected =
            rustledger_core::extract_currencies_iter(ledger.directives.iter().map(|s| &s.value));
        assert_eq!(state.currencies(), expected.as_slice());
        for currency in [
            "DECLARED", "STOCK", "CONSTR", "CAD", "USD", "METAFEE", "PRICED", "JPY",
        ] {
            assert!(
                state.currencies().iter().any(|c| c == currency),
                "{currency} missing from {:?}",
                state.currencies()
            );
        }
    }
}
