//! The retry rule the crate's wall-clock "is linear" tests share.
//!
//! A test that times a small input and one four times larger, and fails when
//! the larger one costs more than about nine times the smaller (sixteen being
//! what a quadratic step costs), flakes on a loaded machine: one scheduling
//! stall during the large run, and a linear parse reads as quadratic. Mutation
//! testing runs several test binaries at once and hits exactly that.
//!
//! A stall is an accident of one measurement; a quadratic step is in every
//! one. So each comparison is made up to [`ATTEMPTS`] times and passes on the
//! first attempt within its bound: a linear version fails only if every
//! attempt stalls, while a quadratic one, at sixteen times over a bound of
//! nine, fails them all. The bound itself is unchanged, so the tests catch
//! what they caught before.

/// Measurements of one comparison before it fails.
const ATTEMPTS: usize = 5;

/// Runs `attempt` until it returns `Ok`, at most [`ATTEMPTS`] times, and
/// panics with every attempt's message when none does. A panic inside an
/// attempt (a counter assertion, say) is not retried: it is deterministic.
pub fn assert_on_some_attempt(label: &str, mut attempt: impl FnMut() -> Result<(), String>) {
    let mut failures = Vec::new();
    for _ in 0..ATTEMPTS {
        match attempt() {
            Ok(()) => return,
            Err(failure) => failures.push(failure),
        }
    }
    panic!(
        "{label}: over its bound on all {ATTEMPTS} attempts (quadratic?):\n{}",
        failures.join("\n")
    );
}
