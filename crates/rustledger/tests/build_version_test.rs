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
const fn expected_version() -> &'static str {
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

/// Every command reports the build version, the subcommands included. Each
/// subcommand whose `Args` declares `version` of its own keeps it over the
/// root's `propagate_version`, so each one must name `crate::VERSION`; with
/// a bare `version` it would report the crate version on a nightly.
#[test]
fn test_rledger_version_flag_prints_build_version() {
    let commands: &[&[&str]] = &[
        &[],
        &["check"],
        &["query"],
        &["format"],
        &["split"],
        &["merge"],
        &["edit"],
        &["edit", "set-meta"],
        &["edit", "remove-meta"],
        &["edit", "set-amount"],
        &["edit", "delete"],
        &["report"],
        &["doctor"],
        &["extract"],
        &["price"],
        &["lint"],
        &["lint", "transfers"],
        &["lint", "linked-transit"],
        &["lint", "cross-group"],
        &["lint", "closed-nonempty"],
        &["lint", "control-chars"],
    ];
    for command in commands {
        let output = Command::new(common::rledger_binary())
            .args(*command)
            .arg("--version")
            .output()
            .expect("run rledger --version");
        assert!(output.status.success(), "{command:?} --version failed");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let reported = stdout
            .trim_end()
            .rsplit(' ')
            .next()
            .expect("version output has a version");
        assert_eq!(
            reported,
            expected_version(),
            "{command:?} --version printed {stdout:?}"
        );
    }
}

/// The source-level half of the test above: a new command added with a bare
/// `#[command(version)]` would report `CARGO_PKG_VERSION` on a nightly, and
/// the list above would not know about it.
#[test]
fn test_no_command_declares_a_bare_version() {
    let src = common::project_root().join("crates/rustledger/src");
    let mut stack = vec![src];
    let mut offenders = Vec::new();
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).expect("read src dir") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "rs") {
                let text = std::fs::read_to_string(&path).expect("read source");
                // An attribute may span lines (`#[command(\n author,\n version,`).
                for (at, _) in text.match_indices("#[command(") {
                    let rest = &text[at + "#[command(".len()..];
                    let body = &rest[..rest.find(")]").unwrap_or(rest.len())];
                    if body.split(',').any(|item| item.trim() == "version") {
                        let line = text[..at].lines().count() + 1;
                        offenders.push(format!("{}:{line}", path.display()));
                    }
                }
            }
        }
    }
    assert!(
        offenders.is_empty(),
        "use `version = crate::VERSION` (or `rustledger::VERSION` in a binary), not a bare `version`: {offenders:?}"
    );
}
