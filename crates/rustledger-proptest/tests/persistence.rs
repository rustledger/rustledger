//! The configuration really persists a failure and replays it first.

use std::sync::{Arc, Mutex};

use proptest::strategy::Strategy;
use proptest::test_runner::{TestCaseError, TestRunner};
use rustledger_proptest::{Env, config_with};

/// Runs `cases` cases of a property over `0..u64::MAX` and returns the first
/// value it was given, and whether the run failed.
fn first_value(dir: &'static str, env: &Env, fail: bool) -> (u64, bool) {
    let seen: Arc<Mutex<Option<u64>>> = Arc::default();
    let record = Arc::clone(&seen);
    let mut runner = TestRunner::new(config_with(32, dir, "tests/fake_property.rs", env));
    let result = runner.run(&(0..u64::MAX).boxed(), move |x| {
        record.lock().unwrap().get_or_insert(x);
        if fail {
            Err(TestCaseError::fail("planted failure"))
        } else {
            Ok(())
        }
    });
    let first = seen
        .lock()
        .unwrap()
        .expect("the property ran at least once");
    (first, result.is_err())
}

#[test]
fn test_config_with_persists_and_replays_failure() {
    let tmp = tempfile::tempdir().unwrap();
    let dir: &'static str = Box::leak(tmp.path().to_str().unwrap().to_owned().into_boxed_str());
    let env = Env::default();
    let file = tmp
        .path()
        .join("proptest-regressions/tests/fake_property.txt");

    let (failing, failed) = first_value(dir, &env, true);
    assert!(failed, "the planted property fails");
    let saved = std::fs::read_to_string(&file).expect("the failure was written");
    assert_eq!(
        saved.lines().filter(|l| l.starts_with("cc ")).count(),
        1,
        "{saved}"
    );

    // A fresh draw from 0..u64::MAX equal to the failing value is a 1 in
    // 2^64 coincidence: equality means the seed was replayed first.
    let (replayed, failed) = first_value(dir, &env, false);
    assert!(!failed);
    assert_eq!(
        replayed, failing,
        "the persisted seed is replayed before new cases"
    );
}

#[test]
fn test_config_with_records_cases() {
    let tmp = tempfile::tempdir().unwrap();
    let record = tmp.path().join("record.tsv");
    let env = Env {
        multiplier: Some("3".to_owned()),
        record: Some(record.clone()),
        ..Env::default()
    };
    let config = config_with(7, "/w/crates/x", "crates/x/tests/a.rs", &env);
    assert_eq!(config.cases, 21);
    let line = std::fs::read_to_string(record).unwrap();
    assert_eq!(line, "crates/x/tests/a.rs\t7\t21\n");
}
