//! Off switches for the pipeline's performance fast paths, and verify mode.
//!
//! Many stages have a fast path beside a canonical one: a shortcut that
//! gives the same result as the general code for the inputs it takes, and
//! hands every other input to the general code. Each is held to its
//! canonical path by parity tests and by drift guards. This module is how a
//! running process turns a fast path off ([`FastPath`]), and how it runs the
//! drift guards in a release build ([`verifying`]).
//!
//! # How the setting travels
//!
//! A [`FastPaths`] value is built ONCE per process, by the binary or the
//! loader, from the environment ([`FastPaths::from_lookup`], given a lookup
//! such as `std::env::var`), and [`install`]ed. No library crate reads the
//! environment; the code with a fast path asks [`on`], [`plain`] or
//! [`checking`], which read one process-wide atomic word. Until something
//! installs a setting every fast path is on and verify mode is off, which is
//! what a library embedder that never calls [`install`] gets.
//!
//! The setting is process-wide rather than passed down as a parameter
//! because most of these fast paths sit in leaf functions with hundreds of
//! callers (the lexer, `parse_decimal_token`, `Inventory`'s reductions). The
//! options a stage already takes as a parameter stay parameters
//! (`StreamedBuild`, the booking engine's builders, `LoadOptions`): the loader
//! derives them from the installed setting.
//!
//! # Cost
//!
//! A fast path with no guard asks [`on`]: one relaxed load and a bit test,
//! on x86 and aarch64 a plain load. One with a guard asks [`plain`] (on, and
//! not verifying) the same way, and takes an out-of-line branch for anything
//! else. Most callers read the word once per parse, booking engine or
//! report, not per token or posting.
//!
//! # Verify mode
//!
//! `RLEDGER_VERIFY=1` makes every guarded fast path compute its result both
//! ways and compare them. A difference ends the process through
//! [`diverged`]: a panic whose message names the fast path, its off switch,
//! where in the input it happened ([`enter_context`]) and what differed. The
//! guards that debug builds always ran ([`checking`] is true in every debug
//! build) still do; verify mode runs the same guards in a release build.

use std::cell::RefCell;
use std::fmt;
use std::sync::atomic::{AtomicU32, Ordering};

/// One fast path that can be switched off. Its off switch is the environment
/// assignment [`Self::switch`] names; `RLEDGER_FAST_PATHS=0` switches off
/// every one at once.
///
/// The names and switches are a stable interface: tests, CI and the
/// random-ledger differential drive the pipeline through them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum FastPath {
    /// The loader parses a file a chunk of items at a time and drops each
    /// chunk's tree (ADR-0011). Canonical: build the whole file's tree.
    StreamingParse,
    /// The streamed parse runs a large file's regions on several threads.
    /// Canonical: one region, the sequential streamed parse.
    ParallelParse,
    /// The streamed parse converts clean items without building their tree
    /// (ADR-0012). Canonical: build each item's tree and convert it.
    TreelessParse,
    /// The tree-less parse converts plain items straight from their tokens
    /// (ADR-0013). Canonical: the tree-less (green) conversion.
    DirectParse,
    /// The line-check recorder (ADR-0010) lets the converter skip a line check
    /// that cannot report on an item. Canonical: run every line check.
    LineChecks,
    /// The lexer makes the common tokens from their first byte (`lex_fast`),
    /// and the CST path takes them without their text (`next_kind`).
    /// Canonical: the logos lexer and the full token step.
    Lexer,
    /// Plain `YYYY-MM-DD` dates and plain numbers are read from their bytes
    /// (`parse_date_token`, `parse_decimal_token`). Canonical: the general
    /// readers.
    ValueTokens,
    /// The direct parse reuses the date the line-check recorder read as the
    /// token left the lexer (`Recorder::date_at`). Canonical: read it again.
    RecorderDate,
    /// A one-file load leaves the account and currency names the parse
    /// already shares as they are (`reintern_directives_of_one_parse`).
    /// Canonical: re-intern every name.
    ReinternSkip,
    /// Booking pre-books transactions on other threads ahead of the engine.
    /// Canonical: one thread.
    ParallelBooking,
    /// A transaction with every number written and no cost spec skips
    /// interpolation and the general `apply` (`is_simple`). Canonical: the
    /// general pre-booking and `apply`.
    BookingSimple,
    /// A simple transaction whose every account has no inventory
    /// ([`FastPath::UnreadInventories`]) returns before the overflow check.
    /// Canonical: go through the per-posting adds, each of which skips.
    SimpleEarlyExit,
    /// Booking keeps no inventory for the accounts it never reads
    /// (`UnreadInventories`). Canonical: keep every account's.
    UnreadInventories,
    /// A transaction reducing one account more than once books against the
    /// live inventory inside a scratch session (`Inventory::begin_scratch`).
    /// Canonical: book against a copy of the inventory.
    StrictScratch,
    /// AVERAGE booking: the sale is planned from `&self` (`plan_average`),
    /// the cost index kept in step rather than rebuilt, the numerator built in
    /// `i128`, a provably escalating `Decimal` tier skipped, and the quotient
    /// read from 29 digits (`quotient_to_decimal`). Canonical: reduce a copy,
    /// rebuild the index, `BigDecimal` throughout and its 100-digit division.
    Average,
    /// Late validation reads booking's record: the residuals booking found
    /// zero, and the inventory updates of accounts nothing reads
    /// (`BookingReuse`). Canonical: recompute both.
    ValidateBookingReuse,
    /// Validation does not sort a stream already in booking order.
    /// Canonical: sort it.
    ValidateSortedSkip,
    /// Validation skips its error anchoring for a directive that reported
    /// nothing. Canonical: anchor anyway.
    ValidateAnchorSkip,
    /// The register's running total re-renders only the currency a posting
    /// moved and splices it in. Canonical: render every currency.
    RegisterSplice,
    /// The whole-ledger balance reports read booking's inventories.
    /// Canonical: replay the booked stream.
    BalancesReuse,
    /// After the regular plugins, the loader leaves the postings alone when
    /// none can carry booking's interpolation mark (`AUTOMATIC_META`): booking
    /// marked nothing and no plugin changed the stream. Canonical: remove the
    /// mark from every posting.
    AutomaticMetaSkip,
    /// Early validation judges a large stream's directives on several
    /// threads and applies what it found in the stream's order. Canonical:
    /// one thread walks.
    ParallelValidation,
}

impl FastPath {
    /// Every fast path, in pipeline order.
    pub const ALL: [Self; 22] = [
        Self::StreamingParse,
        Self::ParallelParse,
        Self::TreelessParse,
        Self::DirectParse,
        Self::LineChecks,
        Self::Lexer,
        Self::ValueTokens,
        Self::RecorderDate,
        Self::ReinternSkip,
        Self::ParallelBooking,
        Self::BookingSimple,
        Self::SimpleEarlyExit,
        Self::UnreadInventories,
        Self::StrictScratch,
        Self::Average,
        Self::ValidateBookingReuse,
        Self::ValidateSortedSkip,
        Self::ValidateAnchorSkip,
        Self::RegisterSplice,
        Self::BalancesReuse,
        Self::AutomaticMetaSkip,
        Self::ParallelValidation,
    ];

    /// A short name for diagnostics.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::StreamingParse => "streaming-parse",
            Self::ParallelParse => "parallel-parse",
            Self::TreelessParse => "treeless-parse",
            Self::DirectParse => "direct-parse",
            Self::LineChecks => "line-checks",
            Self::Lexer => "lexer",
            Self::ValueTokens => "value-tokens",
            Self::RecorderDate => "recorder-date",
            Self::ReinternSkip => "reintern-skip",
            Self::ParallelBooking => "parallel-booking",
            Self::BookingSimple => "booking-simple",
            Self::SimpleEarlyExit => "simple-early-exit",
            Self::UnreadInventories => "unread-inventories",
            Self::StrictScratch => "strict-scratch",
            Self::Average => "average",
            Self::ValidateBookingReuse => "validate-booking-reuse",
            Self::ValidateSortedSkip => "validate-sorted-skip",
            Self::ValidateAnchorSkip => "validate-anchor-skip",
            Self::RegisterSplice => "register-splice",
            Self::BalancesReuse => "balances-reuse",
            Self::AutomaticMetaSkip => "automatic-meta-skip",
            Self::ParallelValidation => "parallel-validation",
        }
    }

    /// The environment variable that switches this fast path off.
    #[must_use]
    pub const fn env_var(self) -> &'static str {
        match self {
            Self::StreamingParse => "RLEDGER_STREAMING_PARSE",
            Self::ParallelParse => "RLEDGER_PARALLEL_PARSE",
            Self::TreelessParse => "RLEDGER_TREELESS_PARSE",
            Self::DirectParse => "RLEDGER_DIRECT_PARSE",
            Self::LineChecks => "RLEDGER_FAST_LINE_CHECKS",
            Self::Lexer => "RLEDGER_FAST_LEXER",
            Self::ValueTokens => "RLEDGER_FAST_VALUE_TOKENS",
            Self::RecorderDate => "RLEDGER_FAST_RECORDER_DATE",
            Self::ReinternSkip => "RLEDGER_FAST_REINTERN_SKIP",
            Self::ParallelBooking => "RLEDGER_BOOKING_THREADS",
            Self::BookingSimple => "RLEDGER_FAST_BOOKING_SIMPLE",
            Self::SimpleEarlyExit => "RLEDGER_FAST_SIMPLE_EARLY_EXIT",
            Self::UnreadInventories => "RLEDGER_FAST_UNREAD_INVENTORIES",
            Self::StrictScratch => "RLEDGER_FAST_STRICT_SCRATCH",
            Self::Average => "RLEDGER_FAST_AVERAGE",
            Self::ValidateBookingReuse => "RLEDGER_FAST_VALIDATE_BOOKING_REUSE",
            Self::ValidateSortedSkip => "RLEDGER_FAST_VALIDATE_SORTED_SKIP",
            Self::ValidateAnchorSkip => "RLEDGER_FAST_VALIDATE_ANCHOR_SKIP",
            Self::RegisterSplice => "RLEDGER_FAST_REGISTER_SPLICE",
            Self::BalancesReuse => "RLEDGER_FAST_BALANCES_REUSE",
            Self::AutomaticMetaSkip => "RLEDGER_FAST_AUTOMATIC_META_SKIP",
            Self::ParallelValidation => "RLEDGER_FAST_PARALLEL_VALIDATION",
        }
    }

    /// The assignment that switches this fast path off, as a user writes it:
    /// `RLEDGER_FAST_LEXER=0`, or `RLEDGER_BOOKING_THREADS=1`.
    #[must_use]
    pub const fn switch(self) -> &'static str {
        match self {
            Self::StreamingParse => "RLEDGER_STREAMING_PARSE=0",
            Self::ParallelParse => "RLEDGER_PARALLEL_PARSE=0",
            Self::TreelessParse => "RLEDGER_TREELESS_PARSE=0",
            Self::DirectParse => "RLEDGER_DIRECT_PARSE=0",
            Self::LineChecks => "RLEDGER_FAST_LINE_CHECKS=0",
            Self::Lexer => "RLEDGER_FAST_LEXER=0",
            Self::ValueTokens => "RLEDGER_FAST_VALUE_TOKENS=0",
            Self::RecorderDate => "RLEDGER_FAST_RECORDER_DATE=0",
            Self::ReinternSkip => "RLEDGER_FAST_REINTERN_SKIP=0",
            Self::ParallelBooking => "RLEDGER_BOOKING_THREADS=1",
            Self::BookingSimple => "RLEDGER_FAST_BOOKING_SIMPLE=0",
            Self::SimpleEarlyExit => "RLEDGER_FAST_SIMPLE_EARLY_EXIT=0",
            Self::UnreadInventories => "RLEDGER_FAST_UNREAD_INVENTORIES=0",
            Self::StrictScratch => "RLEDGER_FAST_STRICT_SCRATCH=0",
            Self::Average => "RLEDGER_FAST_AVERAGE=0",
            Self::ValidateBookingReuse => "RLEDGER_FAST_VALIDATE_BOOKING_REUSE=0",
            Self::ValidateSortedSkip => "RLEDGER_FAST_VALIDATE_SORTED_SKIP=0",
            Self::ValidateAnchorSkip => "RLEDGER_FAST_VALIDATE_ANCHOR_SKIP=0",
            Self::RegisterSplice => "RLEDGER_FAST_REGISTER_SPLICE=0",
            Self::BalancesReuse => "RLEDGER_FAST_BALANCES_REUSE=0",
            Self::AutomaticMetaSkip => "RLEDGER_FAST_AUTOMATIC_META_SKIP=0",
            Self::ParallelValidation => "RLEDGER_FAST_PARALLEL_VALIDATION=0",
        }
    }

    /// Whether `value`, this fast path's variable's value, switches it off.
    ///
    /// `0` for every switch (surrounding blanks ignored), as the parse
    /// switches have always read it. The booking thread count is a number:
    /// 1 (or 0, which it reads as 1) is the single-threaded booking.
    fn off_by(self, value: &str) -> bool {
        let value = value.trim();
        match self {
            Self::ParallelBooking => value.parse::<usize>().is_ok_and(|n| n <= 1),
            _ => value == "0",
        }
    }

    const fn bit(self) -> u32 {
        1 << (self as u32)
    }
}

impl fmt::Display for FastPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The variable that switches every fast path off at once
/// (`RLEDGER_FAST_PATHS=0`).
pub const ALL_FAST_PATHS_ENV: &str = "RLEDGER_FAST_PATHS";

/// The variable that turns verify mode on (`RLEDGER_VERIFY=1`).
pub const VERIFY_ENV: &str = "RLEDGER_VERIFY";

/// Verify mode's bit in [`STATE`], above every [`FastPath`]'s.
const VERIFY_BIT: u32 = 1 << 31;

/// Which fast paths are on, and whether verify mode is: a process's setting,
/// [`install`]ed once.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FastPaths {
    /// A [`FastPath::bit`] per fast path switched off.
    off: u32,
    verify: bool,
}

impl FastPaths {
    /// Every fast path on, verify mode off: the default.
    pub const DEFAULT: Self = Self {
        off: 0,
        verify: false,
    };

    /// The setting the environment `lookup` reads describes: each
    /// [`FastPath::env_var`], [`ALL_FAST_PATHS_ENV`] and [`VERIFY_ENV`].
    /// `lookup` is `|name| std::env::var(name).ok()` in a binary; a test
    /// passes a map, so the reading rule is tested without the process
    /// environment.
    ///
    /// Verify mode is on for any value of `RLEDGER_VERIFY` but empty and `0`.
    #[must_use]
    pub fn from_lookup(lookup: impl Fn(&str) -> Option<String>) -> Self {
        let all_off = lookup(ALL_FAST_PATHS_ENV).is_some_and(|v| v.trim() == "0");
        let mut settings = Self::DEFAULT;
        for path in FastPath::ALL {
            let off = all_off || lookup(path.env_var()).is_some_and(|v| path.off_by(&v));
            settings = settings.with(path, !off);
        }
        let verify = lookup(VERIFY_ENV).is_some_and(|v| !matches!(v.trim(), "" | "0"));
        settings.with_verify(verify)
    }

    /// Whether `path` is on.
    #[must_use]
    pub const fn is_on(self, path: FastPath) -> bool {
        self.off & path.bit() == 0
    }

    /// Whether verify mode is on.
    #[must_use]
    pub const fn verify(self) -> bool {
        self.verify
    }

    /// Every fast path on and verify mode off.
    #[must_use]
    pub const fn is_default(self) -> bool {
        self.off == 0 && !self.verify
    }

    /// This setting with `path` on or off.
    #[must_use]
    pub const fn with(mut self, path: FastPath, on: bool) -> Self {
        if on {
            self.off &= !path.bit();
        } else {
            self.off |= path.bit();
        }
        self
    }

    /// This setting with verify mode on or off.
    #[must_use]
    pub const fn with_verify(mut self, on: bool) -> Self {
        self.verify = on;
        self
    }

    /// The fast paths this setting switches off.
    pub fn off(self) -> impl Iterator<Item = FastPath> {
        FastPath::ALL.into_iter().filter(move |p| !self.is_on(*p))
    }

    const fn word(self) -> u32 {
        self.off | if self.verify { VERIFY_BIT } else { 0 }
    }

    const fn from_word(word: u32) -> Self {
        Self {
            off: word & !VERIFY_BIT,
            verify: word & VERIFY_BIT != 0,
        }
    }
}

/// The installed setting, as [`FastPaths::word`]: 0 until [`install`].
static STATE: AtomicU32 = AtomicU32::new(0);

/// Make `settings` this process's setting. A binary calls it once, at
/// startup, before any work; installing again replaces the setting for work
/// that starts afterwards.
pub fn install(settings: FastPaths) {
    STATE.store(settings.word(), Ordering::Relaxed);
}

/// The installed setting ([`FastPaths::DEFAULT`] until [`install`]).
#[must_use]
pub fn installed() -> FastPaths {
    FastPaths::from_word(STATE.load(Ordering::Relaxed))
}

/// Whether `path` is on in the installed setting.
#[inline]
#[must_use]
pub fn on(path: FastPath) -> bool {
    STATE.load(Ordering::Relaxed) & path.bit() == 0
}

/// Whether `path` is on and verify mode is off: the caller can take the fast
/// path alone. Anything else (the fast path off, or verify mode asking for
/// both) is the caller's out-of-line branch.
#[inline]
#[must_use]
pub fn plain(path: FastPath) -> bool {
    STATE.load(Ordering::Relaxed) & (path.bit() | VERIFY_BIT) == 0
}

/// Whether verify mode is on (`RLEDGER_VERIFY=1`). The guards that only
/// verify mode runs ask this; the ones debug builds always ran ask
/// [`checking`].
#[inline]
#[must_use]
pub fn verifying() -> bool {
    STATE.load(Ordering::Relaxed) & VERIFY_BIT != 0
}

/// Whether to run the drift guards: always in a debug build, and in a
/// release build under verify mode.
#[inline]
#[must_use]
pub fn checking() -> bool {
    cfg!(debug_assertions) || verifying()
}

thread_local! {
    /// Where in the input this thread is working, for [`diverged`].
    static CONTEXT: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Restores the previous context of [`enter_context`] when dropped.
#[must_use = "the context is left as soon as the guard is dropped"]
#[derive(Debug)]
pub struct ContextGuard {
    previous: Option<String>,
}

impl Drop for ContextGuard {
    fn drop(&mut self) {
        let previous = self.previous.take();
        CONTEXT.with(|c| *c.borrow_mut() = previous);
    }
}

/// Name where in the input this thread now works (`ledger.beancount:12`),
/// for a [`diverged`] report, until the guard is dropped. A caller sets it
/// only when [`checking`], so it costs nothing otherwise.
pub fn enter_context(context: String) -> ContextGuard {
    let previous = CONTEXT.with(|c| c.borrow_mut().replace(context));
    ContextGuard { previous }
}

/// This thread's context ([`enter_context`]), if any: for a caller that hands
/// work to other threads and wants them to report the same place.
#[must_use]
pub fn current_context() -> Option<String> {
    CONTEXT.with(|c| c.borrow().clone())
}

/// The message [`diverged`] panics with.
#[must_use]
pub fn divergence_message(path: FastPath, detail: fmt::Arguments<'_>) -> String {
    let at = current_context();
    format!(
        "rledger verify: the `{}` fast path disagrees with its canonical path \
         ({} switches it off)\n  at: {}\n  {detail}",
        path.name(),
        path.switch(),
        at.as_deref().unwrap_or("(no input location recorded)"),
    )
}

/// Report that `path`'s fast and canonical results differ, and end the
/// process.
///
/// A panic, whose message names the fast path, its off switch, this
/// thread's [`enter_context`] and `detail`. A panic rather than an error
/// because a guard runs deep inside code that has no error to return it
/// through; the binary exits non-zero.
///
/// # Panics
///
/// Always.
#[cold]
#[inline(never)]
#[track_caller]
pub fn diverged(path: FastPath, detail: fmt::Arguments<'_>) -> ! {
    panic!("{}", divergence_message(path, detail))
}

/// `assert!` for a drift guard: on failure, [`diverged`] for the fast path
/// `$path` with the formatted message.
#[macro_export]
macro_rules! verify_assert {
    ($path:expr, $cond:expr, $($arg:tt)+) => {
        if !$cond {
            $crate::fast_paths::diverged($path, format_args!($($arg)+))
        }
    };
}

/// `assert_eq!` for a drift guard: on failure, [`diverged`] for the fast path
/// `$path` with the formatted message and both values' `Debug`.
#[macro_export]
macro_rules! verify_assert_eq {
    ($path:expr, $left:expr, $right:expr, $($arg:tt)+) => {
        match (&$left, &$right) {
            (left, right) => {
                if *left != *right {
                    $crate::fast_paths::diverged(
                        $path,
                        format_args!(
                            "{}\n  left:  {:?}\n  right: {:?}",
                            format_args!($($arg)+),
                            left,
                            right
                        ),
                    )
                }
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    fn settings(vars: &[(&str, &str)]) -> FastPaths {
        let vars: HashMap<String, String> = vars
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect();
        FastPaths::from_lookup(|name| vars.get(name).cloned())
    }

    #[test]
    fn test_from_lookup_defaults_to_every_fast_path_on() {
        assert_eq!(settings(&[]), FastPaths::DEFAULT);
        assert!(settings(&[]).is_default());
        assert!(FastPath::ALL.iter().all(|p| settings(&[]).is_on(*p)));
    }

    #[test]
    fn test_from_lookup_switches_each_fast_path_off_by_its_variable() {
        for path in FastPath::ALL {
            let (name, value) = path.switch().split_once('=').expect("NAME=VALUE");
            assert_eq!(name, path.env_var());
            let s = settings(&[(name, value)]);
            assert_eq!(s.off().collect::<Vec<_>>(), [path], "{}", path.switch());
            assert!(!s.verify());
            // Any other value leaves it on.
            assert!(settings(&[(name, "yes")]).is_on(path));
        }
    }

    #[test]
    fn test_from_lookup_reads_the_booking_thread_count() {
        let p = FastPath::ParallelBooking;
        assert!(!settings(&[("RLEDGER_BOOKING_THREADS", "1")]).is_on(p));
        assert!(!settings(&[("RLEDGER_BOOKING_THREADS", " 0 ")]).is_on(p));
        assert!(settings(&[("RLEDGER_BOOKING_THREADS", "2")]).is_on(p));
        assert!(settings(&[("RLEDGER_BOOKING_THREADS", "many")]).is_on(p));
    }

    #[test]
    fn test_from_lookup_switches_every_fast_path_off_at_once() {
        let s = settings(&[(ALL_FAST_PATHS_ENV, "0")]);
        assert_eq!(s.off().count(), FastPath::ALL.len());
        assert!(settings(&[(ALL_FAST_PATHS_ENV, "1")]).is_default());
    }

    #[test]
    fn test_from_lookup_reads_verify_mode() {
        assert!(settings(&[(VERIFY_ENV, "1")]).verify());
        assert!(settings(&[(VERIFY_ENV, "yes")]).verify());
        assert!(!settings(&[(VERIFY_ENV, "0")]).verify());
        assert!(!settings(&[(VERIFY_ENV, "")]).verify());
        // Verify mode leaves every fast path on: it runs both.
        assert_eq!(settings(&[(VERIFY_ENV, "1")]).off().count(), 0);
    }

    #[test]
    fn test_fast_paths_word_round_trips() {
        let s = FastPaths::DEFAULT
            .with(FastPath::Lexer, false)
            .with(FastPath::BalancesReuse, false)
            .with_verify(true);
        assert_eq!(FastPaths::from_word(s.word()), s);
        assert!(FastPath::ALL.iter().all(|p| p.bit() & VERIFY_BIT == 0));
    }

    #[test]
    fn test_fast_path_names_and_variables_are_distinct() {
        let mut names: Vec<_> = FastPath::ALL.iter().map(|p| p.name()).collect();
        let mut vars: Vec<_> = FastPath::ALL.iter().map(|p| p.env_var()).collect();
        names.sort_unstable();
        names.dedup();
        vars.sort_unstable();
        vars.dedup();
        assert_eq!(names.len(), FastPath::ALL.len());
        assert_eq!(vars.len(), FastPath::ALL.len());
    }

    #[test]
    fn test_divergence_message_names_the_fast_path_its_switch_and_the_context() {
        let guard = enter_context("ledger.beancount:12".to_owned());
        let message = divergence_message(FastPath::Average, format_args!("got {}", 1));
        assert!(message.contains("`average` fast path"), "{message}");
        assert!(message.contains("RLEDGER_FAST_AVERAGE=0"), "{message}");
        assert!(message.contains("at: ledger.beancount:12"), "{message}");
        assert!(message.ends_with("got 1"), "{message}");
        drop(guard);
        assert_eq!(current_context(), None);
    }

    #[test]
    #[should_panic(expected = "`register-splice` fast path")]
    fn test_verify_assert_eq_panics_through_diverged() {
        crate::verify_assert_eq!(FastPath::RegisterSplice, 1, 2, "totals differ");
    }
}
