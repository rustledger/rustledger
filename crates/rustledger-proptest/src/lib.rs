//! The one place the workspace's property tests get their proptest
//! configuration.
//!
//! Every property test builds its [`ProptestConfig`] with [`config!`]
//! (`tests/every_property_uses_config.rs` fails the build of any that does
//! not), which gives all of them the same two behaviors:
//!
//! * **Failures are committed and replayed.** A failing case's seed is
//!   appended to `<crate>/proptest-regressions/<path>.txt`, where `<path>` is
//!   the test's source path inside the crate with a leading `src/` dropped
//!   (`tests/foo.rs` → `proptest-regressions/tests/foo.txt`, `src/order.rs` →
//!   `proptest-regressions/order.txt`). Every run replays the seeds in that
//!   file before generating new cases, so a failure found once, anywhere
//!   (a nightly deep run, a Windows leg, a developer's machine), stays a
//!   failure on every later run once the file is committed with the fix.
//!   proptest's own default cannot do this for an integration test: it looks
//!   for a `lib.rs` above `tests/`, finds none, and falls back to a file
//!   beside the source; and a bare `TestRunner::new` has no source file at
//!   all, so it persists nothing.
//!
//! * **Case counts scale from the environment.** `PROPTEST_CASES` sets the
//!   count outright (proptest's own variable, which a literal
//!   `ProptestConfig::with_cases(n)` silently overrides);
//!   `RLEDGER_PROPTEST_MULTIPLIER` multiplies each test's own default, which
//!   is what a deep run wants, since the defaults range from 5 to 20,000.
//!   Neither set: each test's default, unchanged.
//!
//! A malformed value, or one that asks for zero cases, panics rather than
//! running a property zero times and passing.

use std::fs::OpenOptions;
use std::io::Write as _;
use std::path::{Component, Path, PathBuf};
use std::sync::{Mutex, PoisonError};

pub use proptest::test_runner::Config as ProptestConfig;
use proptest::test_runner::FileFailurePersistence;

/// Sets every property test's case count outright (proptest's own variable).
pub const CASES_ENV: &str = "PROPTEST_CASES";

/// Multiplies every property test's default case count. Not `PROPTEST_`
/// prefixed: proptest warns about every unknown variable with that prefix.
pub const MULTIPLIER_ENV: &str = "RLEDGER_PROPTEST_MULTIPLIER";

/// A file to which each configured property appends
/// `<source file>\t<default cases>\t<cases>`, so a deep run can prove every
/// property ran, and with how many cases.
pub const RECORD_ENV: &str = "RLEDGER_PROPTEST_RECORD";

/// The directory, under each crate, that holds the committed failure seeds.
pub const REGRESSIONS_DIR: &str = "proptest-regressions";

/// The [`ProptestConfig`] for a property test whose default case count is
/// `$cases`.
///
/// Expands at the call site, so the failure file is named after the calling
/// test's own source file:
///
/// ```ignore
/// proptest! {
///     #![proptest_config(rustledger_proptest::config!(256))]
///     #[test]
///     fn prop_roundtrip(x in 0u32..) { /* ... */ }
/// }
/// ```
///
/// Other fields are set with struct update syntax:
/// `ProptestConfig { max_global_rejects: 8192, ..rustledger_proptest::config!(512) }`.
#[macro_export]
macro_rules! config {
    ($cases:expr) => {
        $crate::config_for($cases, ::core::env!("CARGO_MANIFEST_DIR"), ::core::file!())
    };
}

/// The environment inputs of [`config_with`], read once from the process by
/// [`Env::from_process`] and injectable in tests.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Env {
    /// The value of [`CASES_ENV`].
    pub cases: Option<String>,
    /// The value of [`MULTIPLIER_ENV`].
    pub multiplier: Option<String>,
    /// The value of [`RECORD_ENV`].
    pub record: Option<PathBuf>,
}

impl Env {
    /// Read [`CASES_ENV`], [`MULTIPLIER_ENV`] and [`RECORD_ENV`] from the
    /// process environment.
    #[must_use]
    pub fn from_process() -> Self {
        Self {
            cases: std::env::var(CASES_ENV).ok(),
            multiplier: std::env::var(MULTIPLIER_ENV).ok(),
            record: std::env::var_os(RECORD_ENV).map(PathBuf::from),
        }
    }
}

/// What [`config!`] expands to; call that instead.
///
/// # Panics
///
/// If the environment asks for an invalid or zero case count, or names a
/// record file that cannot be appended to.
#[must_use]
pub fn config_for(
    default_cases: u32,
    manifest_dir: &'static str,
    source_file: &'static str,
) -> ProptestConfig {
    config_with(
        default_cases,
        manifest_dir,
        source_file,
        &Env::from_process(),
    )
}

/// [`config_for`] with the environment injected.
///
/// Starts from [`ProptestConfig::default`], so proptest's other variables
/// (`PROPTEST_RNG_SEED`, `PROPTEST_DISABLE_FAILURE_PERSISTENCE`, ...) still
/// apply.
///
/// # Panics
///
/// As [`config_for`].
#[must_use]
pub fn config_with(
    default_cases: u32,
    manifest_dir: &str,
    source_file: &str,
    env: &Env,
) -> ProptestConfig {
    let cases = cases(
        default_cases,
        env.cases.as_deref(),
        env.multiplier.as_deref(),
    )
    .unwrap_or_else(|e| panic!("{source_file}: {e}"));
    let mut config = ProptestConfig {
        cases,
        ..ProptestConfig::default()
    };
    // `None` only when `PROPTEST_DISABLE_FAILURE_PERSISTENCE` asked for it.
    if config.failure_persistence.is_some() {
        let file = regression_file(Path::new(manifest_dir), Path::new(source_file));
        let file = leak_path(file.to_string_lossy().into_owned());
        config.failure_persistence = Some(Box::new(FileFailurePersistence::Direct(file)));
    }
    if let Some(record) = &env.record {
        let line = format!(
            "{}\t{default_cases}\t{cases}\n",
            source_file.replace('\\', "/")
        );
        OpenOptions::new()
            .create(true)
            .append(true)
            .open(record)
            .and_then(|mut f| f.write_all(line.as_bytes()))
            .unwrap_or_else(|e| panic!("{RECORD_ENV}={}: {e}", record.display()));
    }
    config
}

/// `path` as the `&'static str` that `FileFailurePersistence::Direct` takes:
/// leaked once per distinct path, however many properties name it.
///
/// The leaked strings are kept in a static, so they stay reachable for the
/// life of the process. Miri reports a leak only for memory nothing reachable
/// from a static points to, so without the registry every lib target with a
/// property test failed Miri's leak check at exit.
fn leak_path(path: String) -> &'static str {
    static PATHS: Mutex<Vec<&'static str>> = Mutex::new(Vec::new());
    let mut paths = PATHS.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(&leaked) = paths.iter().find(|p| **p == path) {
        return leaked;
    }
    let leaked: &'static str = Box::leak(path.into_boxed_str());
    paths.push(leaked);
    leaked
}

/// The case count for a property whose default is `default_cases`, given the
/// values of [`CASES_ENV`] and [`MULTIPLIER_ENV`].
///
/// # Errors
///
/// A value that is not a positive integer: running a property zero times, or
/// silently at its default after a typo, would pass without testing anything.
pub fn cases(
    default_cases: u32,
    cases_env: Option<&str>,
    multiplier_env: Option<&str>,
) -> Result<u32, String> {
    let positive = |name: &str, value: &str| match value.trim().parse::<u32>() {
        Ok(n) if n > 0 => Ok(n),
        _ => Err(format!("{name}={value:?} is not a positive integer")),
    };
    if let Some(value) = cases_env {
        return positive(CASES_ENV, value);
    }
    let multiplier = multiplier_env.map_or(Ok(1), |v| positive(MULTIPLIER_ENV, v))?;
    if default_cases == 0 {
        return Err("a property test's default case count must be positive".to_owned());
    }
    Ok(default_cases.saturating_mul(multiplier))
}

/// The committed failure file for the property test in `source_file`, of the
/// crate at `manifest_dir`.
///
/// `source_file` is `file!()`: relative to the directory rustc ran in (the
/// workspace root for a member; the crate itself for a standalone build), or
/// absolute. The result is `<manifest_dir>/proptest-regressions/<path>.txt`,
/// `<path>` being the source's path inside the crate minus a leading `src/`,
/// which is where proptest's own default puts the seeds of a `src/` test, so
/// files written before this crate existed are still read.
#[must_use]
pub fn regression_file(manifest_dir: &Path, source_file: &Path) -> PathBuf {
    let absolute = if source_file.is_absolute() {
        Some(source_file.to_path_buf())
    } else {
        // The directory rustc ran in is the crate or one of its ancestors.
        // Outermost first: the first join that lands inside the crate is it
        // (joining onto the crate itself would also "land inside" it, as
        // `crates/x/crates/x/...`).
        let mut ancestors: Vec<&Path> = manifest_dir.ancestors().collect();
        ancestors.reverse();
        ancestors
            .into_iter()
            .map(|dir| dir.join(source_file))
            .find(|p| p.starts_with(manifest_dir))
    };
    let relative: PathBuf = match absolute
        .as_deref()
        .and_then(|p| p.strip_prefix(manifest_dir).ok())
    {
        Some(rel) => {
            let mut parts = rel.components().peekable();
            if parts.peek() == Some(&Component::Normal("src".as_ref())) {
                parts.next();
            }
            parts.collect()
        }
        // Outside the crate (a `#[path]` module from another one): its name.
        None => source_file
            .file_name()
            .map_or_else(|| PathBuf::from("unknown"), PathBuf::from),
    };
    let mut file = manifest_dir.join(REGRESSIONS_DIR).join(relative);
    file.set_extension("txt");
    file
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A path is leaked once however many properties name it, and the copy
    /// handed out is the one the static registry holds (what keeps Miri's
    /// leak check quiet).
    #[test]
    fn test_leak_path_returns_one_copy_per_distinct_path() {
        let a = leak_path("proptest-regressions/leak_path_test_a.txt".to_string());
        let again = leak_path("proptest-regressions/leak_path_test_a.txt".to_string());
        let b = leak_path("proptest-regressions/leak_path_test_b.txt".to_string());
        assert_eq!(a, "proptest-regressions/leak_path_test_a.txt");
        assert!(std::ptr::eq(a, again));
        assert_eq!(b, "proptest-regressions/leak_path_test_b.txt");
        assert!(!std::ptr::eq(a, b));
    }

    #[test]
    fn test_cases_defaults_when_unset() {
        assert_eq!(cases(256, None, None), Ok(256));
    }

    #[test]
    fn test_cases_env_overrides_outright() {
        assert_eq!(cases(256, Some("10"), None), Ok(10));
        assert_eq!(cases(256, Some("10"), Some("50")), Ok(10));
    }

    #[test]
    fn test_cases_multiplier_scales_default() {
        assert_eq!(cases(64, None, Some("20")), Ok(1280));
        assert_eq!(cases(u32::MAX, None, Some("2")), Ok(u32::MAX));
    }

    #[test]
    fn test_cases_zero_or_garbage_is_an_error() {
        assert!(cases(256, Some("0"), None).is_err());
        assert!(cases(256, Some("lots"), None).is_err());
        assert!(cases(256, None, Some("0")).is_err());
        assert!(cases(256, None, Some("")).is_err());
        assert!(cases(0, None, None).is_err());
    }

    #[test]
    fn test_regression_file_integration_test_keeps_tests_dir() {
        let got = regression_file(
            Path::new("/w/crates/rustledger-lsp"),
            Path::new("crates/rustledger-lsp/tests/format_surface_parity.rs"),
        );
        assert_eq!(
            got,
            Path::new(
                "/w/crates/rustledger-lsp/proptest-regressions/tests/format_surface_parity.txt"
            )
        );
    }

    #[test]
    fn test_regression_file_src_test_matches_proptest_default() {
        let got = regression_file(
            Path::new("/w/crates/rustledger-importer"),
            Path::new("crates/rustledger-importer/src/order.rs"),
        );
        assert_eq!(
            got,
            Path::new("/w/crates/rustledger-importer/proptest-regressions/order.txt")
        );
        let nested = regression_file(
            Path::new("/w/crates/rustledger-plugin"),
            Path::new("crates/rustledger-plugin/src/native/plugins/valuation.rs"),
        );
        assert_eq!(
            nested,
            Path::new(
                "/w/crates/rustledger-plugin/proptest-regressions/native/plugins/valuation.txt"
            )
        );
    }

    #[test]
    fn test_regression_file_standalone_and_absolute_sources() {
        let standalone = regression_file(Path::new("/w/crates/x"), Path::new("tests/a.rs"));
        assert_eq!(
            standalone,
            Path::new("/w/crates/x/proptest-regressions/tests/a.txt")
        );
        let absolute = regression_file(
            Path::new("/w/crates/x"),
            Path::new("/w/crates/x/tests/a.rs"),
        );
        assert_eq!(
            absolute,
            Path::new("/w/crates/x/proptest-regressions/tests/a.txt")
        );
    }

    #[test]
    fn test_regression_file_outside_crate_uses_file_name() {
        let got = regression_file(Path::new("/w/crates/x"), Path::new("/elsewhere/gen.rs"));
        assert_eq!(got, Path::new("/w/crates/x/proptest-regressions/gen.txt"));
    }
}
