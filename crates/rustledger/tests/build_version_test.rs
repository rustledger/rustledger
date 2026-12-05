//! The version `rledger` reports, and its build-time override.
//!
//! `RLEDGER_BUILD_VERSION`, set only by the nightly builds, replaces the crate
//! version in `--version` (see `rustledger::VERSION`). An ordinary build, a
//! release included, must report exactly the crate version. The overridden
//! case is checked end to end by `release-build.yml`'s `test-old-glibc` job on
//! every nightly, which runs the built binaries; building a second copy of the
//! crate here with the variable set would cost a full rebuild.

mod common;

use std::process::Command;

use rustledger::build_version;

#[test]
fn test_build_version_without_override_is_crate_version() {
    assert_eq!(build_version(None, "0.24.0"), "0.24.0");
}

#[test]
fn test_build_version_empty_override_is_crate_version() {
    assert_eq!(build_version(Some(""), "0.24.0"), "0.24.0");
}

#[test]
fn test_build_version_override_replaces_crate_version() {
    assert_eq!(
        build_version(Some("0.24.0-nightly.20261205+abc1234"), "0.24.0"),
        "0.24.0-nightly.20261205+abc1234"
    );
}

/// This test binary is compiled with the same environment as `rledger`, so
/// `option_env!` here sees what the binary saw.
fn expected_version() -> &'static str {
    match option_env!("RLEDGER_BUILD_VERSION") {
        Some(v) if !v.is_empty() => v,
        _ => env!("CARGO_PKG_VERSION"),
    }
}

#[test]
fn test_version_matches_build() {
    assert_eq!(rustledger::VERSION, expected_version());
    if option_env!("RLEDGER_BUILD_VERSION").is_none_or(str::is_empty) {
        assert_eq!(rustledger::VERSION, env!("CARGO_PKG_VERSION"));
    }
}

#[test]
fn test_rledger_version_flag_prints_build_version() {
    for args in [&["--version"][..], &["check", "--version"][..]] {
        let output = Command::new(common::rledger_binary())
            .args(args)
            .output()
            .expect("run rledger --version");
        assert!(output.status.success(), "{args:?} failed");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let reported = stdout
            .trim_end()
            .rsplit(' ')
            .next()
            .expect("version output has a version");
        assert_eq!(reported, expected_version(), "{args:?} printed {stdout:?}");
    }
}
