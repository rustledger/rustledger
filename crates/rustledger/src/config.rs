//! Configuration file support for rledger CLI.
//!
//! Provides layered configuration with the following precedence (highest to lowest):
//! 1. CLI arguments
//! 2. Environment variables (`RLEDGER_FILE`, `RLEDGER_FORMAT`, etc.)
//! 3. Project config (`.rledger.toml` in current directory, searching upward)
//! 4. User config (`~/.config/rledger/config.toml` or platform equivalent)
//! 5. System config (`/etc/rledger/config.toml` or platform equivalent)
//!
//! # Philosophy
//!
//! This config system only handles **CLI convenience options** that don't affect
//! accounting behavior. Options that affect accounting (like `operating_currency`,
//! `booking_method`) should be set via beancount's in-file `option` directives.
//!
//! # Example Configuration
//!
//! ```toml
//! [default]
//! file = "~/finances/main.beancount"
//!
//! [output]
//! format = "text"
//! color = true
//!
//! [profiles.business]
//! file = "~/work/accounting/main.beancount"
//!
//! [aliases]
//! bal = "report balances"
//! ```

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};

/// The main configuration struct.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Config {
    /// Default settings.
    #[serde(default)]
    pub default: DefaultConfig,

    /// Output settings.
    #[serde(default)]
    pub output: OutputConfig,

    /// Named profiles for different ledgers.
    #[serde(default)]
    pub profiles: HashMap<String, ProfileConfig>,

    /// Command-specific settings.
    #[serde(default)]
    pub commands: CommandsConfig,

    /// Command aliases.
    #[serde(default)]
    pub aliases: HashMap<String, String>,

    /// Price fetching configuration.
    #[serde(default)]
    pub price: PriceConfig,

    /// WASM plugin and importer limits.
    #[serde(default)]
    pub plugins: PluginsConfig,
}

/// WASM plugin and importer limits.
///
/// These are the host's settings. A ledger cannot raise them, so a service
/// that loads ledgers it did not write keeps control of how much CPU their
/// plugins get.
#[derive(Debug, Clone, Copy, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
#[non_exhaustive]
pub struct PluginsConfig {
    /// Time budget, in seconds, for each call into a WASM or Python plugin
    /// or a WASM importer (default: 30). `--plugin-max-time-secs` overrides
    /// it.
    ///
    /// Zero is refused when the file is parsed: the sandbox would treat it
    /// as one second, and many tools read zero as "no limit".
    pub max_time_secs: Option<std::num::NonZeroU64>,
    /// Memory cap, in MiB, for each call into a WASM or Python plugin or a
    /// WASM importer (default: 256; at most 4096, all a wasm32 guest can
    /// address). `--plugin-max-memory-mb` overrides it. A Python plugin
    /// holds every entry as objects, about 1.2 KB per transaction, so a
    /// ledger past about 150,000 transactions needs more than the default.
    #[serde(deserialize_with = "deserialize_memory_mb")]
    pub max_memory_mb: Option<u64>,
}

/// The largest memory cap, in MiB: all a wasm32 guest can address.
pub const MAX_PLUGIN_MEMORY_MB: u64 = 4096;

fn deserialize_memory_mb<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<u64>, D::Error> {
    let mb = <u64 as serde::Deserialize>::deserialize(deserializer)?;
    if (1..=MAX_PLUGIN_MEMORY_MB).contains(&mb) {
        Ok(Some(mb))
    } else {
        Err(serde::de::Error::custom(format!(
            "max_memory_mb must be between 1 and {MAX_PLUGIN_MEMORY_MB}, got {mb}"
        )))
    }
}

impl PluginsConfig {
    /// Merge another plugins config into this one.
    #[must_use]
    const fn merge(mut self, other: Self) -> Self {
        if other.max_time_secs.is_some() {
            self.max_time_secs = other.max_time_secs;
        }
        if other.max_memory_mb.is_some() {
            self.max_memory_mb = other.max_memory_mb;
        }
        self
    }
}

/// Price fetching configuration.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct PriceConfig {
    /// Default price source (defaults to "yahoo").
    pub default_source: Option<String>,

    /// Request timeout in seconds (0 = no limit, default: 30).
    ///
    /// Limits each built-in source's whole HTTP request: connecting,
    /// sending, and reading the response. A `--source-cmd` or custom
    /// command source is not limited by it.
    pub timeout: Option<u64>,

    /// Cache TTL in seconds (0 = disabled, default: 1800 = 30 minutes).
    ///
    /// Cached prices are stored in the platform cache directory
    /// (e.g., `~/.cache/rledger/prices.json` on Linux).
    /// Use `--no-cache` to bypass or `--clear-cache` to reset.
    pub cache_ttl: Option<u64>,

    /// Custom price source definitions.
    #[serde(default)]
    pub sources: HashMap<String, PriceSourceConfig>,

    /// Commodity to source/ticker mappings.
    #[serde(default)]
    pub mapping: HashMap<String, CommodityMapping>,

    /// When `false` (the default), fetching a commodity that has no
    /// CLI `--source`, no `[price.mapping.X]` config, and no `price:`
    /// metadata is an error rather than a silent dispatch to
    /// `default_source`. Prevents the failure mode in #966 where, e.g.,
    /// `rledger price BAM` was sent to Yahoo and returned a stock
    /// price for an unrelated ticker that happened to share the
    /// symbol. Set to `true` to opt back into the previous behavior.
    pub use_default_source: Option<bool>,
}

/// Configuration for a custom price source.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "type")]
pub enum PriceSourceConfig {
    /// A built-in price source.
    #[serde(rename = "builtin")]
    Builtin,

    /// An external command price source.
    #[serde(rename = "command")]
    Command {
        /// The command and arguments to execute.
        command: Vec<String>,

        /// Optional timeout override in seconds.
        #[serde(default)]
        timeout: Option<u64>,

        /// Additional environment variables.
        #[serde(default)]
        env: HashMap<String, String>,
    },
}

/// Mapping configuration for a commodity.
///
/// `Detailed` lives in its own struct (rather than as an inline variant
/// payload) so it can carry `#[serde(deny_unknown_fields)]` — issue #952
/// reported a typo like `currency = "EUR"` (vs the supported
/// `quote_currency = "EUR"`) being silently dropped because serde's
/// permissive default kept the global currency. The dedicated struct
/// makes typos error at config load instead.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(untagged)]
pub enum CommodityMapping {
    /// Simple ticker symbol (uses default source).
    Simple(String),

    /// Detailed mapping with source and optional ticker / quote currency.
    Detailed(DetailedMapping),
}

/// Detailed price mapping for a commodity.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DetailedMapping {
    /// Source reference (single or fallback chain).
    pub source: SourceRef,

    /// Optional ticker symbol override.
    #[serde(default)]
    pub ticker: Option<String>,

    /// Optional per-commodity quote currency. Overrides the global
    /// `--currency` for this one symbol when set. Mirrors the
    /// ledger-side `quote_currency:` metadata.
    #[serde(default)]
    pub quote_currency: Option<String>,
}

/// Reference to one or more price sources.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(untagged)]
pub enum SourceRef {
    /// A single source name.
    Single(String),

    /// Fallback chain of sources (try in order). Each entry can be a
    /// bare source name (uses the parent `DetailedMapping.ticker`) or
    /// an object with its own `ticker` (preserves per-source tickers
    /// for cases like `"EUR:ecbrates/GBP-EUR,EUR:ecb/GBP"` where the
    /// two sources expect different ticker shapes — issue #963).
    Fallback(Vec<FallbackEntry>),
}

/// One entry in a fallback chain. Accepts either a bare source name
/// or `{source = "...", ticker = "..."}` so per-source tickers can be
/// preserved through the chain.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(untagged)]
pub enum FallbackEntry {
    /// Bare source name. Ticker comes from `DetailedMapping.ticker`
    /// (or the commodity name if that's also unset).
    Name(String),

    /// Source paired with its own ticker.
    Detailed(FallbackDetail),
}

/// `{source, ticker}` form of a fallback chain entry.
///
/// Lives in its own struct (rather than as an inline variant payload)
/// so it can carry `#[serde(deny_unknown_fields)]` — without it, a
/// typo like `{ source = "ecb", tickre = "GBP" }` would silently
/// deserialize as `Detailed { source = "ecb", ticker = None }` and
/// fall back to the parent ticker, masking the misconfiguration.
/// Mirrors the same guard `DetailedMapping` carries (issue #952).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FallbackDetail {
    /// Source name (e.g. `"yahoo"`, `"ecb"`).
    pub source: String,
    /// Ticker shape this specific source expects. Overrides the
    /// parent `DetailedMapping.ticker` for this attempt only.
    #[serde(default)]
    pub ticker: Option<String>,
}

impl FallbackEntry {
    /// The source name this entry refers to.
    #[must_use]
    pub fn source_name(&self) -> &str {
        match self {
            Self::Name(s) => s,
            Self::Detailed(d) => &d.source,
        }
    }

    /// The ticker for this entry, if it has its own.
    #[must_use]
    pub fn ticker(&self) -> Option<&str> {
        match self {
            Self::Name(_) => None,
            Self::Detailed(d) => d.ticker.as_deref(),
        }
    }
}

/// Default configuration options.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct DefaultConfig {
    /// Default beancount file path.
    pub file: Option<String>,

    /// Default editor for interactive commands.
    pub editor: Option<String>,
}

/// Output configuration options.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct OutputConfig {
    /// Output format (text, csv, json).
    pub format: Option<String>,

    /// Enable colored output.
    pub color: Option<bool>,

    /// Pager command (e.g., "less -R").
    pub pager: Option<String>,
}

/// Profile configuration (inherits from default and overrides).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct ProfileConfig {
    /// Beancount file for this profile.
    pub file: Option<String>,

    /// Output settings for this profile.
    #[serde(default)]
    pub output: OutputConfig,

    /// Price command settings for this profile.
    #[serde(default)]
    pub commands: ProfileCommandsConfig,
}

/// Command settings supported by profiles.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct ProfileCommandsConfig {
    /// Price command settings.
    pub price: PriceCommandConfig,
}

/// Command-specific configuration.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct CommandsConfig {
    /// Price command settings.
    #[serde(default)]
    pub price: PriceCommandConfig,

    /// Query command settings.
    #[serde(default)]
    pub query: CommandConfig,

    /// Check command settings.
    #[serde(default)]
    pub check: CommandConfig,

    /// Report command settings.
    #[serde(default)]
    pub report: CommandConfig,

    /// Format command settings.
    #[serde(default)]
    pub format: FormatCommandConfig,
}

/// Price command settings.
///
/// Unknown keys are refused (as in [`PluginsConfig`]): this section exists
/// so a script can rely on the exit status, and a misspelt
/// `fail_on_fetch_error` that loaded silently would leave a failed fetch
/// exiting 0. [`ProfileCommandsConfig`] stays lax on purpose: before it
/// existed, `[profiles.<name>.commands.*]` keys were ignored, and refusing
/// them would break configs that load today.
#[derive(Debug, Clone, Copy, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct PriceCommandConfig {
    /// Exit with status 1 if any requested price fetch ultimately fails.
    pub fail_on_fetch_error: Option<bool>,
}

/// Generic command configuration.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct CommandConfig {
    /// Output settings for this command.
    #[serde(default)]
    pub output: OutputConfig,

    /// Verbose output.
    pub verbose: Option<bool>,
}

/// Format command configuration.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct FormatCommandConfig {
    /// Create backup before formatting.
    pub backup: Option<bool>,
}

/// Information about where a config value came from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConfigSource {
    /// Command-line argument.
    Cli,
    /// Environment variable.
    Environment,
    /// Project config file.
    Project(PathBuf),
    /// User config file.
    User(PathBuf),
    /// System config file.
    System(PathBuf),
    /// Default value.
    Default,
}

impl std::fmt::Display for ConfigSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Cli => write!(f, "cli"),
            Self::Environment => write!(f, "env"),
            Self::Project(p) => write!(f, "project ({})", p.display()),
            Self::User(p) => write!(f, "user ({})", p.display()),
            Self::System(p) => write!(f, "system ({})", p.display()),
            Self::Default => write!(f, "default"),
        }
    }
}

/// Loaded configuration with source tracking.
#[derive(Debug, Clone)]
pub struct LoadedConfig {
    /// The merged configuration.
    pub config: Config,
    /// Paths that were loaded, from lowest to highest precedence.
    pub sources: Vec<ConfigSource>,
}

#[derive(Debug, Clone, Default)]
struct EnvironmentConfig {
    config_dir: Option<OsString>,
    file: Option<String>,
    format: Option<String>,
    no_color: bool,
    profile: Option<OsString>,
}

impl EnvironmentConfig {
    fn load() -> Self {
        Self {
            config_dir: non_empty_os_var("RLEDGER_CONFIG_DIR"),
            file: env::var("RLEDGER_FILE").ok(),
            format: env::var("RLEDGER_FORMAT").ok(),
            no_color: env::var("NO_COLOR").is_ok(),
            profile: non_empty_os_var("RLEDGER_PROFILE"),
        }
    }

    const fn has_source(&self) -> bool {
        self.config_dir.is_some()
            || self.file.is_some()
            || self.format.is_some()
            || self.no_color
            || self.profile.is_some()
    }
}

impl Config {
    /// Load configuration from all sources.
    ///
    /// Loads configuration layers in the following order (lowest priority first),
    /// with later layers overriding earlier ones:
    /// 1. System config (`/etc/rledger/config.toml`)
    /// 2. User config (`~/.config/rledger/config.toml`)
    /// 3. Project config (`.rledger.toml` searching upward from cwd)
    /// 4. Environment variables (highest priority)
    pub fn load() -> Result<LoadedConfig> {
        let mut merged = Self::default();
        let mut sources = Vec::new();
        let environment = EnvironmentConfig::load();

        warn_if_rledger_config_set();

        // Load system config (lowest priority)
        if let Some(path) = system_config_path()
            && path.exists()
        {
            let config = Self::load_from_file(&path)?;
            merged = merged.merge(config);
            sources.push(ConfigSource::System(path));
        }

        let user_path =
            user_config_file_with_override(environment.config_dir.clone(), "config.toml");

        // Load user config
        if let Some(path) = user_path
            && path.exists()
        {
            let config = Self::load_from_file(&path)?;
            merged = merged.merge(config);
            sources.push(ConfigSource::User(path));
        }

        // Load project config (highest file priority)
        if let Some(path) = find_project_config() {
            let config = Self::load_from_file(&path)?;
            merged = merged.merge(config);
            sources.push(ConfigSource::Project(path));
        }

        // Apply environment variables (higher than files)
        merged = merged.apply_env_config(&environment);
        if environment.has_source() {
            sources.push(ConfigSource::Environment);
        }

        Ok(LoadedConfig {
            config: merged,
            sources,
        })
    }

    /// Load configuration from a specific file.
    pub fn load_from_file(path: &Path) -> Result<Self> {
        let content = fs::read_to_string(path)
            .with_context(|| format!("Failed to read config file: {}", path.display()))?;
        let config: Self = toml::from_str(&content)
            .with_context(|| format!("Failed to parse config file: {}", path.display()))?;
        Ok(config)
    }

    /// Merge another config into this one (other takes precedence).
    #[must_use]
    pub fn merge(mut self, other: Self) -> Self {
        // Merge default section
        if other.default.file.is_some() {
            self.default.file = other.default.file;
        }
        if other.default.editor.is_some() {
            self.default.editor = other.default.editor;
        }

        // Merge output section
        if other.output.format.is_some() {
            self.output.format = other.output.format;
        }
        if other.output.color.is_some() {
            self.output.color = other.output.color;
        }
        if other.output.pager.is_some() {
            self.output.pager = other.output.pager;
        }
        // Merge profiles (other's profiles override)
        for (name, profile) in other.profiles {
            self.profiles.insert(name, profile);
        }

        // Merge aliases (other's aliases override)
        for (name, alias) in other.aliases {
            self.aliases.insert(name, alias);
        }

        // Merge command configs
        self.commands = self.commands.merge(other.commands);

        // Merge price config
        self.price = self.price.merge(other.price);

        // Merge plugin limits
        self.plugins = self.plugins.merge(other.plugins);

        self
    }

    /// Apply environment variables to the config.
    #[must_use]
    pub fn apply_env(self) -> Self {
        self.apply_env_config(&EnvironmentConfig::load())
    }

    fn apply_env_config(mut self, environment: &EnvironmentConfig) -> Self {
        if let Some(file) = &environment.file {
            self.default.file = Some(file.clone());
        }
        if let Some(format) = &environment.format {
            self.output.format = Some(format.clone());
        }
        if environment.no_color {
            self.output.color = Some(false);
        }
        self
    }

    /// Whether price fetch failures should produce exit status 1, applying a profile override.
    pub fn effective_price_fail_on_fetch_error(&self, profile: Option<&str>) -> bool {
        profile
            .and_then(|name| self.profiles.get(name))
            .and_then(|profile| profile.commands.price.fail_on_fetch_error)
            .or(self.commands.price.fail_on_fetch_error)
            .unwrap_or(false)
    }

    /// Get the effective file path, optionally applying a profile.
    pub fn effective_file(&self, profile: Option<&str>) -> Option<String> {
        if let Some(profile_name) = profile
            && let Some(profile) = self.profiles.get(profile_name)
            && profile.file.is_some()
        {
            return profile.file.clone();
        }
        self.default.file.clone()
    }

    /// Expand `~` and environment variables in a path.
    pub fn expand_path(path: &str) -> PathBuf {
        let expanded = if let Some(rest) = path.strip_prefix("~/") {
            if let Some(home) = dirs::home_dir() {
                home.join(rest)
            } else {
                PathBuf::from(path)
            }
        } else {
            PathBuf::from(path)
        };

        // Expand environment variables
        let path_str = expanded.to_string_lossy().into_owned();
        match shellexpand::env(&path_str) {
            Ok(expanded) => PathBuf::from(expanded.into_owned()),
            Err(_) => PathBuf::from(path_str),
        }
    }

    /// Get the effective file path as a `PathBuf`, with expansion.
    pub fn effective_file_path(&self, profile: Option<&str>) -> Option<PathBuf> {
        self.effective_file(profile).map(|p| Self::expand_path(&p))
    }

    /// Look up an alias by name.
    pub fn resolve_alias(&self, name: &str) -> Option<&str> {
        self.aliases.get(name).map(String::as_str)
    }

    /// Generate a default config file content.
    #[must_use]
    pub fn default_config_content() -> String {
        r#"# rledger configuration file
# See: https://github.com/rustledger/rustledger/issues/493

[default]
# Default beancount file (uncomment and edit)
# file = "~/finances/main.beancount"

# Editor for interactive commands (defaults to $EDITOR)
# editor = "nvim"

[output]
# Output format: text, csv, json
# format = "text"

# Enable colored output (set to false or use NO_COLOR env var to disable)
# color = true

# Pager for long output
# pager = "less -R"

# [profiles.business]
# file = "~/work/accounting/main.beancount"

# [profiles.family]
# file = "/shared/family-budget.beancount"

# [commands.query]
# output.format = "csv"

# [aliases]
# bal = "report balances"
# is = "report income-statement"
# bs = "report balance-sheet"

# [plugins]
# Time budget for each WASM or Python plugin or importer call (default 30). A call is
# stopped within at most this many seconds, usually far sooner.
# max_time_secs = 120
# Memory cap for each WASM or Python plugin or importer call, in MiB (default 256,
# at most 4096). A Python plugin needs about 1.2 KB per transaction.
# max_memory_mb = 1024
"#
        .to_string()
    }
}

impl OutputConfig {
    /// Merge another output config into this one.
    #[must_use]
    fn merge(mut self, other: Self) -> Self {
        if other.format.is_some() {
            self.format = other.format;
        }
        if other.color.is_some() {
            self.color = other.color;
        }
        if other.pager.is_some() {
            self.pager = other.pager;
        }
        self
    }
}

impl CommandConfig {
    /// Merge another command config into this one.
    #[must_use]
    fn merge(mut self, other: Self) -> Self {
        self.output = self.output.merge(other.output);
        if other.verbose.is_some() {
            self.verbose = other.verbose;
        }
        self
    }
}

impl PriceCommandConfig {
    /// Merge another price command config into this one.
    #[must_use]
    const fn merge(mut self, other: Self) -> Self {
        if other.fail_on_fetch_error.is_some() {
            self.fail_on_fetch_error = other.fail_on_fetch_error;
        }
        self
    }
}

impl CommandsConfig {
    /// Merge another commands config into this one.
    #[must_use]
    fn merge(mut self, other: Self) -> Self {
        self.price = self.price.merge(other.price);
        self.query = self.query.merge(other.query);
        self.check = self.check.merge(other.check);
        self.report = self.report.merge(other.report);

        // Merge format config
        if other.format.backup.is_some() {
            self.format.backup = other.format.backup;
        }

        self
    }
}

impl PriceConfig {
    /// Merge another price config into this one.
    #[must_use]
    fn merge(mut self, other: Self) -> Self {
        if other.default_source.is_some() {
            self.default_source = other.default_source;
        }
        if other.timeout.is_some() {
            self.timeout = other.timeout;
        }
        if other.cache_ttl.is_some() {
            self.cache_ttl = other.cache_ttl;
        }
        if other.use_default_source.is_some() {
            self.use_default_source = other.use_default_source;
        }

        // Merge sources (other's sources override)
        for (name, source) in other.sources {
            self.sources.insert(name, source);
        }

        // Merge mappings (other's mappings override)
        for (commodity, mapping) in other.mapping {
            self.mapping.insert(commodity, mapping);
        }

        self
    }

    /// Get the effective default source.
    pub fn effective_default_source(&self) -> &str {
        self.default_source.as_deref().unwrap_or("yahoo")
    }

    /// Get the effective timeout in seconds.
    pub fn effective_timeout(&self) -> u64 {
        self.timeout.unwrap_or(30)
    }

    /// Get the effective cache TTL in seconds (0 = disabled).
    ///
    /// Default: 1800 seconds (30 minutes), matching Python bean-price.
    pub fn effective_cache_ttl(&self) -> u64 {
        self.cache_ttl.unwrap_or(1800)
    }

    /// Whether to fall back to `default_source` for commodities lacking
    /// any explicit source declaration. Defaults to `false` so silent
    /// bad-data fetches (#966) don't happen — opt-in via
    /// `[price] use_default_source = true` to restore the prior
    /// behavior.
    pub fn effective_use_default_source(&self) -> bool {
        self.use_default_source.unwrap_or(false)
    }
}

/// Get the user config directory path.
///
/// Checks `$RLEDGER_CONFIG_DIR` first (an empty value is treated as unset).
/// The override names the application config directory.
/// Without an override, this falls back to `dirs::config_dir()/rledger`.
///
/// The override moves the whole application directory, including `config.toml`
/// and `importers.toml`.
#[must_use]
pub fn user_config_dir() -> Option<PathBuf> {
    user_config_dir_with_override(non_empty_os_var("RLEDGER_CONFIG_DIR"))
}

/// Pure resolution of the user config directory from the `$RLEDGER_CONFIG_DIR`
/// override — env is read by the caller so this is unit-testable.
fn user_config_dir_with_override(override_dir: Option<OsString>) -> Option<PathBuf> {
    if let Some(dir) = override_dir.filter(|d| !d.is_empty()) {
        return Some(expand_os_path(dir));
    }
    dirs::config_dir().map(|p| p.join("rledger"))
}

/// Get the user config file path.
///
/// Precedence:
/// 1. `$RLEDGER_CONFIG_DIR/config.toml` — an explicit config directory, used
///    verbatim (also moves `importers.toml`; see [`user_config_dir`]). The
///    macOS XDG fallback below does not apply: the directory was named
///    explicitly.
/// 2. The platform-native location `dirs::config_dir()/rledger/config.toml`
///    (`~/.config` on Linux, `~/Library/Application Support` on macOS).
/// 3. macOS only: an XDG-style `$XDG_CONFIG_HOME`/`~/.config/rledger/config.toml`
///    when it exists — `dirs` ignores `XDG_CONFIG_HOME` on macOS, so we check it
///    here, letting a single `~/.config/rledger/config.toml` work on Linux *and*
///    macOS without any env var.
#[must_use]
pub fn user_config_path() -> Option<PathBuf> {
    user_config_file("config.toml")
}

/// Resolve a file in the user config directory.
#[must_use]
pub fn user_config_file(filename: &str) -> Option<PathBuf> {
    user_config_file_with_override(non_empty_os_var("RLEDGER_CONFIG_DIR"), filename)
}

fn user_config_file_with_override(
    dir_override: Option<OsString>,
    filename: &str,
) -> Option<PathBuf> {
    let has_dir_override = dir_override.is_some();
    let native = user_config_dir_with_override(dir_override).map(|p| p.join(filename));

    // An explicit config dir disables the macOS XDG fallback.
    if has_dir_override {
        return native;
    }
    resolve_user_config_path(native, filename)
}

fn expand_os_path(path: OsString) -> PathBuf {
    match path.into_string() {
        Ok(path) => Config::expand_path(&path),
        // Preserve `~`/`$VAR` expansion even for non-UTF-8 paths.
        Err(path) => Config::expand_path(&path.to_string_lossy()),
    }
}

fn non_empty_os_var(name: &str) -> Option<OsString> {
    env::var_os(name).filter(|value| !value.is_empty())
}

/// The notice code for the `RLEDGER_CONFIG` deprecation warning
/// ([`rustledger_plugin::notice`]).
pub const RLEDGER_CONFIG_DEPRECATED: &str = "RLEDGER_CONFIG_DEPRECATED";

/// `RLEDGER_CONFIG` (a single-file override) was replaced by `RLEDGER_CONFIG_DIR`
/// (a directory override covering both `config.toml` and `importers.toml`).
/// It is now inert; warn so users relying on it notice instead of silently
/// losing their override.
///
/// Through [`rustledger_plugin::notice`]: `rledger` prints it on stderr as
/// before, and `ag-rledger` captures it into its envelope, where an agent
/// sees it (#2566).
fn warn_if_rledger_config_set() {
    if non_empty_os_var("RLEDGER_CONFIG").is_some() {
        rustledger_plugin::notice::emit_warning(
            RLEDGER_CONFIG_DEPRECATED,
            "RLEDGER_CONFIG is no longer supported and has no effect; \
             set RLEDGER_CONFIG_DIR to the directory containing config.toml instead",
        );
    }
}

/// Pure resolution of a user config file from the platform-native default —
/// separated from the env/`dirs` reads so it is unit-testable. See [`user_config_path`].
// Not a `const fn`: on macOS the body queries the filesystem (`Path::exists`)
// for the XDG fallback. clippy only sees the non-macOS body (which reduces to
// returning `native`) and suggests `const`, but that would fail to compile on
// macOS, so allow the lint rather than cfg-splitting the signature.
#[allow(clippy::missing_const_for_fn)]
fn resolve_user_config_path(native: Option<PathBuf>, filename: &str) -> Option<PathBuf> {
    // macOS: honor an XDG-style config when the native location is absent, so a
    // shared `~/.config/rledger/<filename>` works there too (#1616).
    #[cfg(target_os = "macos")]
    if native.as_ref().is_none_or(|n| !n.exists())
        && let Some(xdg) = macos_xdg_config_path(filename)
        && xdg.exists()
    {
        return Some(xdg);
    }
    #[cfg(not(target_os = "macos"))]
    let _ = filename;
    native
}

/// macOS XDG-style config path: `$XDG_CONFIG_HOME/rledger/<filename>`, else
/// `~/.config/rledger/<filename>`. (On Linux this is already `user_config_dir`.)
#[cfg(target_os = "macos")]
fn macos_xdg_config_path(filename: &str) -> Option<PathBuf> {
    env::var_os("XDG_CONFIG_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| dirs::home_dir().map(|h| h.join(".config")))
        .map(|c| c.join("rledger").join(filename))
}

/// Get the system config file path.
#[must_use]
pub fn system_config_path() -> Option<PathBuf> {
    #[cfg(unix)]
    {
        Some(PathBuf::from("/etc/rledger/config.toml"))
    }
    #[cfg(windows)]
    {
        env::var("PROGRAMDATA")
            .ok()
            .map(|p| PathBuf::from(p).join("rledger").join("config.toml"))
    }
    #[cfg(not(any(unix, windows)))]
    {
        None
    }
}

/// Find project config by searching upward from current directory.
#[must_use]
pub fn find_project_config() -> Option<PathBuf> {
    let cwd = env::current_dir().ok()?;
    find_project_config_from(&cwd)
}

/// Find project config by searching upward from a given directory.
#[must_use]
pub fn find_project_config_from(start: &Path) -> Option<PathBuf> {
    let mut current = start.to_path_buf();

    loop {
        let config_path = current.join(".rledger.toml");
        if config_path.exists() {
            return Some(config_path);
        }

        // Stop at home directory
        if let Some(home) = dirs::home_dir()
            && current == home
        {
            break;
        }

        // Move to parent
        if !current.pop() {
            break;
        }
    }

    None
}

/// Get all config file paths that would be searched.
pub fn config_search_paths() -> Vec<(String, PathBuf, bool)> {
    let mut paths = Vec::new();

    // Project config - show actual found path or default location
    if let Ok(cwd) = env::current_dir() {
        if let Some(found_path) = find_project_config_from(&cwd) {
            // Report the actual found project config path
            paths.push(("project".to_string(), found_path, true));
        } else {
            // No project config found; report the default path in the current directory
            let project_path = cwd.join(".rledger.toml");
            paths.push(("project".to_string(), project_path, false));
        }
    }

    // User config
    if let Some(user_path) = user_config_path() {
        let exists = user_path.exists();
        paths.push(("user".to_string(), user_path, exists));
    }

    // System config
    if let Some(system_path) = system_config_path() {
        let exists = system_path.exists();
        paths.push(("system".to_string(), system_path, exists));
    }

    paths
}

// Simple shell expansion for environment variables
mod shellexpand {
    use std::borrow::Cow;
    use std::env;

    pub fn env(input: &str) -> Result<Cow<'_, str>, env::VarError> {
        if !input.contains('$') {
            return Ok(Cow::Borrowed(input));
        }

        let mut result = String::with_capacity(input.len());
        let mut chars = input.chars().peekable();

        while let Some(c) = chars.next() {
            if c == '$' {
                // Check for ${VAR} or $VAR syntax
                let var_name = if chars.peek() == Some(&'{') {
                    chars.next(); // consume '{'
                    let name: String = chars.by_ref().take_while(|&c| c != '}').collect();
                    name
                } else {
                    // Collect alphanumeric and underscore characters for var name
                    let mut name = String::new();
                    while let Some(&c) = chars.peek() {
                        if c.is_alphanumeric() || c == '_' {
                            name.push(c);
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    name
                };

                if let Ok(value) = env::var(&var_name) {
                    result.push_str(&value);
                } else {
                    // Keep the original if var not found
                    result.push('$');
                    result.push_str(&var_name);
                }
            } else {
                result.push(c);
            }
        }

        Ok(Cow::Owned(result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU64;

    #[test]
    fn test_parse_minimal_config() {
        let content = r#"
[default]
file = "~/ledger.beancount"
"#;
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(config.default.file, Some("~/ledger.beancount".to_string()));
    }

    #[test]
    fn test_parse_full_config() {
        let content = r#"
[default]
file = "~/finances/main.beancount"
editor = "nvim"

[output]
format = "text"
color = true

[profiles.business]
file = "~/work/ledger.beancount"

[aliases]
bal = "report balances"
"#;
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(
            config.default.file,
            Some("~/finances/main.beancount".to_string())
        );
        assert_eq!(config.default.editor, Some("nvim".to_string()));
        assert_eq!(config.output.format, Some("text".to_string()));
        assert_eq!(config.output.color, Some(true));
        assert!(config.profiles.contains_key("business"));
        assert_eq!(
            config.aliases.get("bal"),
            Some(&"report balances".to_string())
        );
    }

    #[test]
    fn test_merge_configs() {
        let base = Config {
            default: DefaultConfig {
                file: Some("base.beancount".to_string()),
                editor: Some("vim".to_string()),
            },
            output: OutputConfig {
                format: Some("text".to_string()),
                color: Some(true),
                ..Default::default()
            },
            ..Default::default()
        };

        let override_config = Config {
            default: DefaultConfig {
                file: Some("override.beancount".to_string()),
                editor: None,
            },
            output: OutputConfig {
                format: Some("csv".to_string()),
                ..Default::default()
            },
            ..Default::default()
        };

        let merged = base.merge(override_config);

        // Override file should win
        assert_eq!(merged.default.file, Some("override.beancount".to_string()));
        // Base editor should remain (override was None)
        assert_eq!(merged.default.editor, Some("vim".to_string()));
        // Override format should win
        assert_eq!(merged.output.format, Some("csv".to_string()));
        // Base color should remain
        assert_eq!(merged.output.color, Some(true));
    }

    #[test]
    fn test_effective_file_with_profile() {
        let config = Config {
            default: DefaultConfig {
                file: Some("default.beancount".to_string()),
                ..Default::default()
            },
            profiles: {
                let mut profiles = HashMap::new();
                profiles.insert(
                    "business".to_string(),
                    ProfileConfig {
                        file: Some("business.beancount".to_string()),
                        ..Default::default()
                    },
                );
                profiles
            },
            ..Default::default()
        };

        assert_eq!(
            config.effective_file(None),
            Some("default.beancount".to_string())
        );
        assert_eq!(
            config.effective_file(Some("business")),
            Some("business.beancount".to_string())
        );
        // Unknown profile falls back to default
        assert_eq!(
            config.effective_file(Some("unknown")),
            Some("default.beancount".to_string())
        );
    }

    #[test]
    fn test_expand_path_tilde() {
        let path = "~/test/file.beancount";
        let expanded = Config::expand_path(path);

        if let Some(home) = dirs::home_dir() {
            assert_eq!(expanded, home.join("test/file.beancount"));
        }
    }

    #[test]
    fn test_alias_resolution() {
        let config = Config {
            aliases: {
                let mut aliases = HashMap::new();
                aliases.insert("bal".to_string(), "report balances".to_string());
                aliases
            },
            ..Default::default()
        };

        assert_eq!(config.resolve_alias("bal"), Some("report balances"));
        assert_eq!(config.resolve_alias("unknown"), None);
    }

    #[test]
    fn test_command_specific_config() {
        let content = r#"
[commands.query]
output.format = "csv"
verbose = true

[commands.format]
backup = true
"#;
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(config.commands.query.output.format, Some("csv".to_string()));
        assert_eq!(config.commands.query.verbose, Some(true));
        assert_eq!(config.commands.format.backup, Some(true));
    }

    #[test]
    fn test_price_fetch_failure_setting_and_profile_override() {
        let config: Config = toml::from_str(
            r"
[commands.price]
fail_on_fetch_error = true

[profiles.personal.commands.price]
fail_on_fetch_error = false
",
        )
        .unwrap();

        assert!(config.effective_price_fail_on_fetch_error(None));
        assert!(config.effective_price_fail_on_fetch_error(Some("business")));
        assert!(!config.effective_price_fail_on_fetch_error(Some("personal")));
    }

    #[test]
    fn test_merge_command_configs() {
        let base = Config {
            commands: CommandsConfig {
                query: CommandConfig {
                    output: OutputConfig {
                        format: Some("text".to_string()),
                        ..Default::default()
                    },
                    verbose: Some(false),
                },
                ..Default::default()
            },
            ..Default::default()
        };

        let override_config = Config {
            commands: CommandsConfig {
                query: CommandConfig {
                    output: OutputConfig {
                        format: Some("csv".to_string()),
                        ..Default::default()
                    },
                    verbose: None,
                },
                ..Default::default()
            },
            ..Default::default()
        };

        let merged = base.merge(override_config);

        // Override format should win
        assert_eq!(merged.commands.query.output.format, Some("csv".to_string()));
        // Base verbose should remain (override was None)
        assert_eq!(merged.commands.query.verbose, Some(false));
    }

    #[test]
    fn test_plugins_max_time_secs_parses_and_merges() {
        let unset: Config = toml::from_str("").unwrap();
        assert_eq!(unset.plugins.max_time_secs, None);

        let user: Config = toml::from_str("[plugins]\nmax_time_secs = 120\n").unwrap();
        assert_eq!(user.plugins.max_time_secs, NonZeroU64::new(120));

        // A later layer (project over user) overrides; one that leaves it
        // unset keeps the earlier value.
        let project: Config = toml::from_str("[plugins]\nmax_time_secs = 5\n").unwrap();
        assert_eq!(
            user.clone().merge(project).plugins.max_time_secs,
            NonZeroU64::new(5)
        );
        assert_eq!(
            user.merge(unset).plugins.max_time_secs,
            NonZeroU64::new(120)
        );
    }

    #[test]
    fn test_plugins_max_time_secs_rejects_zero() {
        // Zero would silently mean one second (the sandbox's floor), where
        // a user might expect "no limit".
        let err = toml::from_str::<Config>("[plugins]\nmax_time_secs = 0\n").unwrap_err();
        assert!(err.to_string().contains("nonzero"), "{err}");
    }

    #[test]
    fn test_plugins_section_rejects_unknown_keys() {
        // A misspelled budget must fail loudly, not fall back to 30 s.
        let err = toml::from_str::<Config>("[plugins]\nmax_time_sec = 120\n").unwrap_err();
        assert!(err.to_string().contains("max_time_sec"), "{err}");
    }

    #[test]
    fn test_price_command_config_rejects_unknown_keys() {
        // A misspelt key must fail loudly, not leave a failed fetch exiting 0,
        // both command-wide and in a profile.
        for content in [
            "[commands.price]\nfail_on_fetch_errors = true\n",
            "[profiles.x.commands.price]\nfail_on_fetch_errors = true\n",
        ] {
            let err = toml::from_str::<Config>(content).unwrap_err();
            assert!(err.to_string().contains("fail_on_fetch_errors"), "{err}");
        }
    }

    #[test]
    fn test_profile_commands_config_ignores_other_commands() {
        // Before profiles had a `commands` section these keys were ignored;
        // keep loading them so existing configs do not break.
        let config: Config =
            toml::from_str("[profiles.x.commands.check.output]\nformat = \"json\"\n").unwrap();
        assert_eq!(
            config.profiles["x"].commands.price.fail_on_fetch_error,
            None
        );
    }

    #[test]
    fn test_parse_empty_config() {
        let content = "";
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(config.default.file, None);
        assert_eq!(config.output.format, None);
        assert!(config.profiles.is_empty());
        assert!(config.aliases.is_empty());
    }

    #[test]
    fn test_parse_output_config_all_fields() {
        let content = r#"
[output]
format = "json"
color = false
pager = "less -R"
"#;
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(config.output.format, Some("json".to_string()));
        assert_eq!(config.output.color, Some(false));
        assert_eq!(config.output.pager, Some("less -R".to_string()));
    }

    #[test]
    fn test_parse_multiple_profiles() {
        let content = r#"
[profiles.personal]
file = "~/personal.beancount"

[profiles.business]
file = "~/business.beancount"

[profiles.family]
file = "/shared/family.beancount"
"#;
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(config.profiles.len(), 3);
        assert_eq!(
            config.profiles.get("personal").unwrap().file,
            Some("~/personal.beancount".to_string())
        );
        assert_eq!(
            config.profiles.get("business").unwrap().file,
            Some("~/business.beancount".to_string())
        );
        assert_eq!(
            config.profiles.get("family").unwrap().file,
            Some("/shared/family.beancount".to_string())
        );
    }

    #[test]
    fn test_parse_profile_with_output() {
        let content = r#"
[profiles.work]
file = "~/work.beancount"

[profiles.work.output]
format = "csv"
color = false
"#;
        let config: Config = toml::from_str(content).unwrap();
        let work = config.profiles.get("work").unwrap();
        assert_eq!(work.file, Some("~/work.beancount".to_string()));
        assert_eq!(work.output.format, Some("csv".to_string()));
        assert_eq!(work.output.color, Some(false));
    }

    #[test]
    fn test_parse_multiple_aliases() {
        let content = r#"
[aliases]
bal = "report balances"
is = "report income"
bs = "report balance-sheet"
expenses = "query 'SELECT account, sum(position) WHERE account ~ \"Expenses\"'"
"#;
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(config.aliases.len(), 4);
        assert_eq!(config.resolve_alias("bal"), Some("report balances"));
        assert_eq!(config.resolve_alias("is"), Some("report income"));
        assert_eq!(config.resolve_alias("bs"), Some("report balance-sheet"));
        assert!(
            config
                .resolve_alias("expenses")
                .unwrap()
                .contains("Expenses")
        );
    }

    #[test]
    fn test_parse_all_command_configs() {
        let content = r#"
[commands.query]
output.format = "csv"
verbose = true

[commands.check]
output.format = "json"
verbose = false

[commands.report]
output.format = "text"

[commands.format]
backup = true
"#;
        let config: Config = toml::from_str(content).unwrap();

        assert_eq!(config.commands.query.output.format, Some("csv".to_string()));
        assert_eq!(config.commands.query.verbose, Some(true));

        assert_eq!(
            config.commands.check.output.format,
            Some("json".to_string())
        );
        assert_eq!(config.commands.check.verbose, Some(false));

        assert_eq!(
            config.commands.report.output.format,
            Some("text".to_string())
        );

        assert_eq!(config.commands.format.backup, Some(true));
    }

    #[test]
    fn test_merge_output_config() {
        let base = OutputConfig {
            format: Some("text".to_string()),
            color: Some(true),
            pager: Some("less".to_string()),
        };

        let override_cfg = OutputConfig {
            format: Some("csv".to_string()),
            color: None,
            pager: None,
        };

        let merged = base.merge(override_cfg);

        assert_eq!(merged.format, Some("csv".to_string())); // overridden
        assert_eq!(merged.color, Some(true)); // kept from base
        assert_eq!(merged.pager, Some("less".to_string())); // kept from base
    }

    #[test]
    fn test_merge_aliases() {
        let base = Config {
            aliases: {
                let mut m = HashMap::new();
                m.insert("bal".to_string(), "report balances".to_string());
                m.insert("is".to_string(), "report income".to_string());
                m
            },
            ..Default::default()
        };

        let override_config = Config {
            aliases: {
                let mut m = HashMap::new();
                m.insert("bal".to_string(), "report balances -f csv".to_string()); // override
                m.insert("bs".to_string(), "report balance-sheet".to_string()); // new
                m
            },
            ..Default::default()
        };

        let merged = base.merge(override_config);

        assert_eq!(merged.aliases.len(), 3);
        assert_eq!(
            merged.resolve_alias("bal"),
            Some("report balances -f csv") // overridden
        );
        assert_eq!(merged.resolve_alias("is"), Some("report income")); // kept
        assert_eq!(merged.resolve_alias("bs"), Some("report balance-sheet")); // new
    }

    #[test]
    fn test_merge_profiles() {
        let base = Config {
            profiles: {
                let mut m = HashMap::new();
                m.insert(
                    "work".to_string(),
                    ProfileConfig {
                        file: Some("~/work.beancount".to_string()),
                        ..Default::default()
                    },
                );
                m
            },
            ..Default::default()
        };

        let override_config = Config {
            profiles: {
                let mut m = HashMap::new();
                m.insert(
                    "work".to_string(),
                    ProfileConfig {
                        file: Some("~/work-new.beancount".to_string()),
                        ..Default::default()
                    },
                );
                m.insert(
                    "personal".to_string(),
                    ProfileConfig {
                        file: Some("~/personal.beancount".to_string()),
                        ..Default::default()
                    },
                );
                m
            },
            ..Default::default()
        };

        let merged = base.merge(override_config);

        assert_eq!(merged.profiles.len(), 2);
        assert_eq!(
            merged.profiles.get("work").unwrap().file,
            Some("~/work-new.beancount".to_string()) // overridden
        );
        assert_eq!(
            merged.profiles.get("personal").unwrap().file,
            Some("~/personal.beancount".to_string()) // new
        );
    }

    #[test]
    fn test_effective_file_no_default() {
        let config = Config::default();
        assert_eq!(config.effective_file(None), None);
        assert_eq!(config.effective_file(Some("nonexistent")), None);
    }

    #[test]
    fn test_effective_file_profile_without_file() {
        let config = Config {
            default: DefaultConfig {
                file: Some("default.beancount".to_string()),
                ..Default::default()
            },
            profiles: {
                let mut m = HashMap::new();
                m.insert(
                    "empty".to_string(),
                    ProfileConfig {
                        file: None, // no file override
                        ..Default::default()
                    },
                );
                m
            },
            ..Default::default()
        };

        // Profile exists but has no file, should fall back to default
        assert_eq!(
            config.effective_file(Some("empty")),
            Some("default.beancount".to_string())
        );
    }

    #[test]
    fn test_expand_path_no_tilde() {
        let path = "/absolute/path/file.beancount";
        let expanded = Config::expand_path(path);
        assert_eq!(expanded, PathBuf::from("/absolute/path/file.beancount"));
    }

    #[test]
    fn test_expand_path_relative() {
        let path = "relative/path/file.beancount";
        let expanded = Config::expand_path(path);
        assert_eq!(expanded, PathBuf::from("relative/path/file.beancount"));
    }

    #[test]
    fn test_shellexpand_unknown_var() {
        let result = shellexpand::env("$UNKNOWN_VAR_RLEDGER_TEST/file").unwrap();
        // Unknown vars are kept as-is
        assert_eq!(&*result, "$UNKNOWN_VAR_RLEDGER_TEST/file");
    }

    #[test]
    fn test_shellexpand_no_vars() {
        let result = shellexpand::env("/path/without/vars").unwrap();
        assert_eq!(&*result, "/path/without/vars");
    }

    #[test]
    fn test_shellexpand_multiple_vars_in_path() {
        // Test that existing env vars like HOME work
        let result = shellexpand::env("$HOME/test");
        // Should succeed (HOME is always set)
        assert!(result.is_ok());
    }

    #[test]
    fn test_default_config_content() {
        let content = Config::default_config_content();
        assert!(content.contains("[default]"));
        assert!(content.contains("# file ="));
        assert!(content.contains("[output]"));
        assert!(content.contains("# format ="));
        assert!(content.contains("[aliases]"));
    }

    #[test]
    fn test_config_source_display() {
        assert_eq!(format!("{}", ConfigSource::Cli), "cli");
        assert_eq!(format!("{}", ConfigSource::Environment), "env");
        assert_eq!(format!("{}", ConfigSource::Default), "default");

        let project = ConfigSource::Project(PathBuf::from("/test/.rledger.toml"));
        assert!(format!("{project}").contains("project"));
        assert!(format!("{project}").contains(".rledger.toml"));

        let user = ConfigSource::User(PathBuf::from("/home/user/.config/rledger/config.toml"));
        assert!(format!("{user}").contains("user"));
    }

    #[test]
    fn test_load_from_file() {
        use std::io::Write;
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("config.toml");

        let mut file = std::fs::File::create(&config_path).unwrap();
        writeln!(
            file,
            r#"
[default]
file = "test.beancount"

[aliases]
t = "check"
"#
        )
        .unwrap();

        let config = Config::load_from_file(&config_path).unwrap();
        assert_eq!(config.default.file, Some("test.beancount".to_string()));
        assert_eq!(config.resolve_alias("t"), Some("check"));
    }

    #[test]
    fn test_load_from_file_invalid_toml() {
        use std::io::Write;
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join("invalid.toml");

        let mut file = std::fs::File::create(&config_path).unwrap();
        writeln!(file, "this is not valid toml [[[").unwrap();

        let result = Config::load_from_file(&config_path);
        assert!(result.is_err());
    }

    // Note: apply_env tests require setting environment variables which is unsafe.
    // These behaviors are tested via integration tests instead.

    /// An empty environment leaves the config untouched — and a populated one
    /// does not, which is what makes the first half mean something.
    ///
    /// The previous version built this config, called `apply_env()`, discarded
    /// the result and asserted NOTHING. Its comment said "just verify the
    /// method doesn't panic" while its name promised no changes, so it passed
    /// against any implementation of `apply_env` — including one that wiped
    /// every field.
    ///
    /// It also read the real environment, and hedged about it: "this test
    /// assumes `RLEDGER_FILE` and `RLEDGER_FORMAT` are not set ... may fail". That
    /// is the #1729 shape. `apply_env` already splits into an injectable
    /// `apply_env_config(&EnvironmentConfig)`, so the test takes that and reads
    /// no environment at all.
    #[test]
    fn an_empty_environment_leaves_the_config_untouched() {
        let config = Config {
            default: DefaultConfig {
                file: Some("/config/file.beancount".to_string()),
                ..Default::default()
            },
            output: OutputConfig {
                format: Some("text".to_string()),
                color: Some(true),
                ..Default::default()
            },
            ..Default::default()
        };

        let untouched = config
            .clone()
            .apply_env_config(&EnvironmentConfig::default());
        assert_eq!(
            untouched.default.file.as_deref(),
            Some("/config/file.beancount"),
            "an empty environment must not replace the configured file",
        );
        assert_eq!(untouched.output.format.as_deref(), Some("text"));
        assert_eq!(untouched.output.color, Some(true));

        // Non-vacuity. Without this the assertions above would be equally
        // satisfied by an `apply_env_config` that ignored its argument
        // entirely — "unchanged" and "never applies anything" would be
        // indistinguishable.
        let overridden = config.apply_env_config(&EnvironmentConfig {
            file: Some("/env/file.beancount".to_string()),
            no_color: true,
            ..Default::default()
        });
        assert_eq!(
            overridden.default.file.as_deref(),
            Some("/env/file.beancount"),
            "a populated environment must override the configured file",
        );
        assert_eq!(overridden.output.color, Some(false), "NO_COLOR must win");
    }

    #[test]
    fn test_user_config_path_uses_platform_default_without_override() {
        let path = user_config_file_with_override(None, "config.toml");
        // Should return Some on most platforms
        if let Some(p) = path {
            assert!(p.to_string_lossy().contains("rledger"));
            assert!(p.to_string_lossy().contains("config.toml"));
        }
    }

    #[test]
    fn resolve_user_config_path_uses_existing_native() {
        // The native file must actually exist here: on macOS the XDG fallback
        // fires for an absent native path, so a fake path would make this
        // assertion depend on the developer's real ~/.config/rledger/config.toml.
        let dir = tempfile::tempdir().unwrap();
        let existing_native = dir.path().join("config.toml");
        std::fs::write(&existing_native, "").unwrap();
        assert_eq!(
            resolve_user_config_path(Some(existing_native.clone()), "config.toml"),
            Some(existing_native)
        );
    }

    /// The no-override → native case is only assertable off macOS: the
    /// macOS XDG fallback (#1616) probes the REAL filesystem for
    /// `~/.config/rledger/config.toml` when the (fake) native path does
    /// not exist, so on any macOS machine with an actual rledger config
    /// the sentinel loses to the user's file and the assertion fails
    /// (#1729 — this exact assertion previously lived in the env-override
    /// test above and broke `cargo test` for macOS users).
    #[cfg(not(target_os = "macos"))]
    #[test]
    fn resolve_user_config_path_uses_native_on_non_macos() {
        let native = Some(PathBuf::from("/home/u/.config/rledger/config.toml"));
        assert_eq!(
            resolve_user_config_path(native.clone(), "config.toml"),
            native
        );
    }

    #[test]
    fn test_user_config_dir_override_used_verbatim() {
        // The override names the app directory itself — no `rledger` is
        // appended (app-specific vars work like GNUPGHOME / CARGO_HOME).
        let dir = user_config_dir_with_override(Some("/custom/config".into()));
        assert_eq!(dir, Some(PathBuf::from("/custom/config")));
    }

    #[test]
    fn test_user_config_dir_override_expands_tilde() {
        if let Some(home) = dirs::home_dir() {
            let dir = user_config_dir_with_override(Some("~/dots/rledger".into()));
            assert_eq!(dir, Some(home.join("dots/rledger")));
        }
    }

    #[test]
    fn test_user_config_path_dir_override_joins_config_file() {
        let path = user_config_file_with_override(Some("/custom/config".into()), "config.toml");
        assert_eq!(path, Some(PathBuf::from("/custom/config/config.toml")));
    }

    #[test]
    fn test_user_config_dir_empty_or_absent_override_uses_platform_default() {
        // An empty RLEDGER_CONFIG_DIR is treated as unset.
        let expected = dirs::config_dir().map(|p| p.join("rledger"));
        assert_eq!(user_config_dir_with_override(Some("".into())), expected);
        assert_eq!(user_config_dir_with_override(None), expected);
    }

    #[test]
    fn test_system_config_path() {
        let path = system_config_path();
        #[cfg(unix)]
        {
            assert!(path.is_some());
            assert!(path.unwrap().to_string_lossy().contains("/etc/rledger"));
        }
    }

    #[test]
    fn test_find_project_config_from_none() {
        let dir = tempfile::tempdir().unwrap();
        let result = find_project_config_from(dir.path());
        assert!(result.is_none());
    }

    #[test]
    fn test_find_project_config_from_current() {
        let dir = tempfile::tempdir().unwrap();
        let config_path = dir.path().join(".rledger.toml");
        std::fs::write(&config_path, "[default]").unwrap();

        let result = find_project_config_from(dir.path());
        assert!(result.is_some());
        assert_eq!(result.unwrap(), config_path);
    }

    #[test]
    fn test_find_project_config_from_parent() {
        let parent = tempfile::tempdir().unwrap();
        let child = parent.path().join("subdir");
        std::fs::create_dir(&child).unwrap();

        let config_path = parent.path().join(".rledger.toml");
        std::fs::write(&config_path, "[default]").unwrap();

        let result = find_project_config_from(&child);
        assert!(result.is_some());
        assert_eq!(result.unwrap(), config_path);
    }

    #[test]
    fn test_config_search_paths_structure() {
        let paths = config_search_paths();

        // Should have project, user, and possibly system
        assert!(!paths.is_empty());

        // Check that we have expected levels
        let levels: Vec<&str> = paths.iter().map(|(l, _, _)| l.as_str()).collect();
        assert!(levels.contains(&"project"));
        assert!(levels.contains(&"user"));
    }

    #[test]
    fn test_merge_full_workflow() {
        // Simulate system -> user -> project merge
        let system = Config {
            default: DefaultConfig {
                file: Some("/etc/default.beancount".to_string()),
                editor: Some("vi".to_string()),
            },
            output: OutputConfig {
                format: Some("text".to_string()),
                color: Some(true),
                ..Default::default()
            },
            ..Default::default()
        };

        let user = Config {
            default: DefaultConfig {
                editor: Some("vim".to_string()), // override
                ..Default::default()
            },
            aliases: {
                let mut m = HashMap::new();
                m.insert("bal".to_string(), "report balances".to_string());
                m
            },
            ..Default::default()
        };

        let project = Config {
            default: DefaultConfig {
                file: Some("./project.beancount".to_string()), // override
                ..Default::default()
            },
            output: OutputConfig {
                format: Some("csv".to_string()), // override
                ..Default::default()
            },
            ..Default::default()
        };

        let merged = system.merge(user).merge(project);

        // Project file wins
        assert_eq!(merged.default.file, Some("./project.beancount".to_string()));
        // User editor wins over system
        assert_eq!(merged.default.editor, Some("vim".to_string()));
        // Project format wins
        assert_eq!(merged.output.format, Some("csv".to_string()));
        // System color preserved
        assert_eq!(merged.output.color, Some(true));
        // User alias preserved
        assert_eq!(merged.resolve_alias("bal"), Some("report balances"));
    }

    #[test]
    fn test_parse_price_config() {
        let content = r#"
[price]
default_source = "coinbase"
timeout = 60
cache_ttl = 300

[price.sources.custom]
type = "command"
command = ["python", "fetch_price.py"]
timeout = 120

[price.mapping]
BTC = "BTC-USD"
"#;
        let config: Config = toml::from_str(content).unwrap();
        assert_eq!(config.price.default_source, Some("coinbase".to_string()));
        assert_eq!(config.price.timeout, Some(60));
        assert_eq!(config.price.cache_ttl, Some(300));
        assert!(config.price.sources.contains_key("custom"));
        assert!(config.price.mapping.contains_key("BTC"));
    }

    #[test]
    fn test_parse_price_source_config() {
        let content = r#"
[price.sources.external]
type = "command"
command = ["./price-fetcher", "--symbol"]
timeout = 45

[price.sources.external.env]
API_KEY = "test-key"
"#;
        let config: Config = toml::from_str(content).unwrap();
        if let Some(PriceSourceConfig::Command {
            command,
            timeout,
            env,
        }) = config.price.sources.get("external")
        {
            assert_eq!(command, &["./price-fetcher", "--symbol"]);
            assert_eq!(*timeout, Some(45));
            assert_eq!(env.get("API_KEY"), Some(&"test-key".to_string()));
        } else {
            panic!("Expected Command source config");
        }
    }

    #[test]
    fn test_parse_commodity_mapping_simple() {
        let content = r#"
[price.mapping]
BTC = "BTC-USD"
ETH = "ETH-USD"
"#;
        let config: Config = toml::from_str(content).unwrap();
        if let Some(CommodityMapping::Simple(ticker)) = config.price.mapping.get("BTC") {
            assert_eq!(ticker, "BTC-USD");
        } else {
            panic!("Expected Simple mapping");
        }
    }

    #[test]
    fn test_parse_commodity_mapping_detailed() {
        let content = r#"
[price.mapping.VTI]
source = "yahoo"
ticker = "VTI"

[price.mapping.EUR]
source = ["ecb", "ratesapi"]
"#;
        let config: Config = toml::from_str(content).unwrap();

        if let Some(CommodityMapping::Detailed(d)) = config.price.mapping.get("VTI") {
            assert!(matches!(&d.source, SourceRef::Single(s) if s == "yahoo"));
            assert_eq!(d.ticker.as_deref(), Some("VTI"));
            assert!(d.quote_currency.is_none());
        } else {
            panic!("Expected Detailed mapping for VTI");
        }

        if let Some(CommodityMapping::Detailed(d)) = config.price.mapping.get("EUR") {
            if let SourceRef::Fallback(entries) = &d.source {
                let names: Vec<&str> = entries.iter().map(FallbackEntry::source_name).collect();
                assert_eq!(names, vec!["ecb", "ratesapi"]);
                // Bare-string entries have no per-source ticker.
                assert!(entries.iter().all(|e| e.ticker().is_none()));
            } else {
                panic!("Expected Fallback source");
            }
            assert!(d.ticker.is_none());
            assert!(d.quote_currency.is_none());
        } else {
            panic!("Expected Detailed mapping for EUR");
        }
    }

    /// Issue #963: a fallback chain entry can carry its own ticker so
    /// that `price: "EUR:ecbrates/GBP-EUR,EUR:ecb/GBP"`-style metadata
    /// survives into the executor without collapsing all sources onto
    /// the first spec's ticker.
    #[test]
    fn test_parse_commodity_mapping_fallback_with_per_source_tickers() {
        let content = r#"
[price.mapping.GBP]
source = [
  { source = "ecbrates", ticker = "GBP-EUR" },
  { source = "ecb", ticker = "GBP" },
]
quote_currency = "EUR"
"#;
        let config: Config = toml::from_str(content).unwrap();
        let Some(CommodityMapping::Detailed(d)) = config.price.mapping.get("GBP") else {
            panic!("Expected Detailed mapping for GBP");
        };
        let SourceRef::Fallback(entries) = &d.source else {
            panic!("Expected Fallback source");
        };
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[0].source_name(), "ecbrates");
        assert_eq!(entries[0].ticker(), Some("GBP-EUR"));
        assert_eq!(entries[1].source_name(), "ecb");
        assert_eq!(entries[1].ticker(), Some("GBP"));
    }

    /// Mixed chain: bare names and `{source, ticker}` objects in the
    /// same list both deserialize via `serde(untagged)` on `FallbackEntry`.
    #[test]
    fn test_parse_commodity_mapping_fallback_mixed_entry_shapes() {
        let content = r#"
[price.mapping.BTC]
source = [
  "yahoo",
  { source = "coingecko", ticker = "bitcoin" },
]
ticker = "BTC-USD"
"#;
        let config: Config = toml::from_str(content).unwrap();
        let Some(CommodityMapping::Detailed(d)) = config.price.mapping.get("BTC") else {
            panic!("Expected Detailed mapping for BTC");
        };
        let SourceRef::Fallback(entries) = &d.source else {
            panic!("Expected Fallback source");
        };
        assert_eq!(entries[0].source_name(), "yahoo");
        assert_eq!(entries[0].ticker(), None);
        assert_eq!(entries[1].source_name(), "coingecko");
        assert_eq!(entries[1].ticker(), Some("bitcoin"));
    }

    /// Copilot review on PR #970: without `deny_unknown_fields`, a
    /// typo in a fallback chain object (e.g. `tickre = "GBP"`) would
    /// silently deserialize with `ticker = None` and fall back to the
    /// parent ticker, masking the misconfiguration. `FallbackDetail`
    /// carries `deny_unknown_fields` so the typo errors at config load,
    /// matching the guard `DetailedMapping` already has (#952).
    ///
    /// Caveat: `SourceRef` and `CommodityMapping` are `serde(untagged)`,
    /// so the inner "unknown field `tickre`" error gets wrapped into a
    /// generic "data did not match any variant" by the time it reaches
    /// the caller. We only assert load failure here — that's enough to
    /// catch the regression. (Without `deny_unknown_fields`, this same
    /// input deserializes successfully with `ticker = None`, the wrong
    /// answer.)
    #[test]
    fn test_parse_commodity_mapping_fallback_rejects_unknown_field_in_entry() {
        let content = r#"
[price.mapping.GBP]
source = [
  { source = "ecb", tickre = "GBP" },
]
"#;
        toml::from_str::<Config>(content)
            .expect_err("a typo in a fallback chain entry must error at load");
    }

    #[test]
    fn test_parse_commodity_mapping_with_quote_currency() {
        // Issue #952: a per-commodity quote currency in the config file
        // should override the global --currency for that one symbol.
        let content = r#"
[price.mapping.AUD]
source = "ecb"
quote_currency = "EUR"
"#;
        let config: Config = toml::from_str(content).unwrap();
        let CommodityMapping::Detailed(d) = config.price.mapping.get("AUD").expect("AUD mapping")
        else {
            panic!("expected Detailed mapping for AUD");
        };
        assert_eq!(d.quote_currency.as_deref(), Some("EUR"));
    }

    #[test]
    fn test_parse_commodity_mapping_rejects_unknown_field() {
        // Issue #952: the user wrote `currency = "EUR"` (vs the supported
        // `quote_currency = "EUR"`) and rledger silently dropped the value.
        // With deny_unknown_fields the typo now errors out at config load.
        let content = r#"
[price.mapping.AUD]
source = "ecb"
currency = "EUR"
"#;
        let err = toml::from_str::<Config>(content)
            .expect_err("Detailed mapping should reject unknown 'currency' field")
            .to_string();
        // Lock in not just "rejects" but "rejects pointing at the bad block".
        // The toml crate's untagged-enum error format varies; we check the
        // failure references the AUD table where the typo lives, so a future
        // loosening of deserialization won't silently mask the rejection.
        assert!(
            err.contains("AUD") || err.contains("currency") || err.contains("unknown field"),
            "expected error pointing at AUD or mentioning the bad key, got: {err}"
        );
    }

    #[test]
    fn test_merge_price_config() {
        let base = Config {
            price: PriceConfig {
                default_source: Some("yahoo".to_string()),
                timeout: Some(30),
                cache_ttl: None,
                sources: HashMap::new(),
                mapping: {
                    let mut m = HashMap::new();
                    m.insert(
                        "BTC".to_string(),
                        CommodityMapping::Simple("BTC-USD".to_string()),
                    );
                    m
                },
                use_default_source: None,
            },
            ..Default::default()
        };

        let override_cfg = Config {
            price: PriceConfig {
                default_source: Some("coinbase".to_string()),
                timeout: None,
                cache_ttl: Some(600),
                sources: {
                    let mut m = HashMap::new();
                    m.insert("custom".to_string(), PriceSourceConfig::Builtin);
                    m
                },
                mapping: {
                    let mut m = HashMap::new();
                    m.insert(
                        "ETH".to_string(),
                        CommodityMapping::Simple("ETH-USD".to_string()),
                    );
                    m
                },
                use_default_source: None,
            },
            ..Default::default()
        };

        let merged = base.merge(override_cfg);

        // Overridden values
        assert_eq!(merged.price.default_source, Some("coinbase".to_string()));
        assert_eq!(merged.price.cache_ttl, Some(600));

        // Preserved from base (override was None)
        assert_eq!(merged.price.timeout, Some(30));

        // Both mappings present
        assert!(merged.price.mapping.contains_key("BTC"));
        assert!(merged.price.mapping.contains_key("ETH"));

        // New source added
        assert!(merged.price.sources.contains_key("custom"));
    }

    #[test]
    fn test_price_config_effective_defaults() {
        let config = PriceConfig::default();
        assert_eq!(config.effective_default_source(), "yahoo");
        assert_eq!(config.effective_timeout(), 30);
        assert!(!config.effective_use_default_source());

        let custom = PriceConfig {
            default_source: Some("coinbase".to_string()),
            timeout: Some(60),
            ..Default::default()
        };
        assert_eq!(custom.effective_default_source(), "coinbase");
        assert_eq!(custom.effective_timeout(), 60);
    }

    /// Copilot review on PR #971: the new `use_default_source` flag
    /// must participate in layered config merging — without this,
    /// setting it in a project/user config wouldn't take effect.
    #[test]
    fn test_merge_price_config_use_default_source() {
        let base = Config {
            price: PriceConfig {
                use_default_source: None,
                ..Default::default()
            },
            ..Default::default()
        };
        let override_cfg = Config {
            price: PriceConfig {
                use_default_source: Some(true),
                ..Default::default()
            },
            ..Default::default()
        };

        let merged = base.merge(override_cfg);
        assert_eq!(merged.price.use_default_source, Some(true));

        // And the reverse: explicit `false` in a higher-precedence layer
        // overrides a `true` from a lower-precedence layer.
        let base_true = Config {
            price: PriceConfig {
                use_default_source: Some(true),
                ..Default::default()
            },
            ..Default::default()
        };
        let override_false = Config {
            price: PriceConfig {
                use_default_source: Some(false),
                ..Default::default()
            },
            ..Default::default()
        };
        let merged = base_true.merge(override_false);
        assert_eq!(merged.price.use_default_source, Some(false));
    }
}
