//! Synthetic regression tests for `rledger price --fail-on-fetch-error`.
#![cfg(unix)]

use std::path::Path;
use std::process::{Command, Output};

fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rledger"))
        .args(args)
        .current_dir(dir)
        .env("RLEDGER_CONFIG_DIR", dir)
        .env("PROGRAMDATA", dir)
        .env_remove("RLEDGER_PROFILE")
        .output()
        .expect("spawn rledger")
}

const COMMAND: &str = "sh -c 'if [ \"$1\" = BAD ]; then exit 1; else echo 150.00 USD; fi' sh";

#[test]
fn failures_are_opt_in_and_successful_quotes_are_written_before_status_one() {
    let dir = tempfile::tempdir().unwrap();
    let base = [
        "price",
        "AAPL",
        "BAD",
        "--source-cmd",
        COMMAND,
        "--date",
        "2024-01-01",
        "--no-cache",
    ];

    let default = run(dir.path(), &base);
    assert_eq!(default.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&default.stdout).contains("AAPL: 150.00 USD"));

    let mut fail = base.to_vec();
    fail.push("--fail-on-fetch-error");
    let result = run(dir.path(), &fail);
    assert_eq!(result.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(stdout.contains("AAPL: 150.00 USD"), "{stdout}");
    assert!(!stdout.contains("BAD:"), "{stdout}");

    let file = dir.path().join("priced.beancount");
    std::fs::write(&file, "2024-01-01 price AAPL 10 USD\n").unwrap();
    let skipped = run(
        dir.path(),
        &[
            "price",
            "AAPL",
            "--file",
            file.to_str().unwrap(),
            "--source-cmd",
            "sh -c 'exit 1' sh",
            "--date",
            "2024-01-01",
            "--no-cache",
            "--fail-on-fetch-error",
        ],
    );
    assert_eq!(skipped.status.code(), Some(0));

    let refused = run(
        dir.path(),
        &[
            "price",
            "AAPL",
            "--source-cmd",
            "sh -c \"echo '{\\\"price\\\":\\\"150.00\\\",\\\"currency\\\":\\\"bad\\\"}'\" sh",
            "--date",
            "2024-01-01",
            "--no-cache",
            "--beancount",
            "--fail-on-fetch-error",
        ],
    );
    assert_eq!(refused.status.code(), Some(1));
    assert!(refused.stdout.is_empty());
}

#[test]
fn fallback_chain_counts_only_after_every_configured_source_fails() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("config.toml"),
        r#"
[price.sources.bad_first]
type = "command"
command = ["sh", "-c", "exit 1"]

[price.sources.good_later]
type = "command"
command = ["sh", "-c", "echo 150.00 USD"]

[price.sources.bad_last]
type = "command"
command = ["sh", "-c", "exit 1"]

[price.mapping.SUCCESS]
source = ["bad_first", "good_later"]

[price.mapping.EXHAUSTED]
source = ["bad_first", "bad_last"]
"#,
    )
    .unwrap();

    let success = run(
        dir.path(),
        &[
            "price",
            "SUCCESS",
            "--date",
            "2024-01-01",
            "--no-cache",
            "--fail-on-fetch-error",
        ],
    );
    assert_eq!(success.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&success.stdout).trim(),
        "SUCCESS: 150.00 USD"
    );

    let exhausted = run(
        dir.path(),
        &[
            "price",
            "EXHAUSTED",
            "--date",
            "2024-01-01",
            "--no-cache",
            "--fail-on-fetch-error",
        ],
    );
    assert_eq!(exhausted.status.code(), Some(1));
    assert!(exhausted.stdout.is_empty());
}

#[test]
fn config_and_profile_control_failure_status_and_inspection_modes_ignore_it() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("config.toml"),
        "[commands.price]\nfail_on_fetch_error = true\n\
         [profiles.personal.commands.price]\nfail_on_fetch_error = false\n",
    )
    .unwrap();

    let base = [
        "price",
        "BAD",
        "--source-cmd",
        "sh -c 'exit 1' sh",
        "--date",
        "2024-01-01",
        "--no-cache",
    ];
    assert_eq!(run(dir.path(), &base).status.code(), Some(1));

    let mut personal = base.to_vec();
    personal.extend(["--profile", "personal"]);
    assert_eq!(run(dir.path(), &personal).status.code(), Some(0));

    personal.push("--fail-on-fetch-error");
    assert_eq!(run(dir.path(), &personal).status.code(), Some(1));

    let mut missing_file = base.to_vec();
    missing_file.extend(["--file", "missing.beancount", "--fail-on-fetch-error"]);
    assert_eq!(run(dir.path(), &missing_file).status.code(), Some(2));

    let mut dry_run = base.to_vec();
    dry_run.extend(["--fail-on-fetch-error", "--dry-run"]);
    assert_eq!(run(dir.path(), &dry_run).status.code(), Some(0));

    let mut list_sources = base.to_vec();
    list_sources.extend(["--fail-on-fetch-error", "--list-sources"]);
    assert_eq!(run(dir.path(), &list_sources).status.code(), Some(0));
}
