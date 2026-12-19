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
fn test_price_fail_on_fetch_error_default_preserves_success_exit() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
        dir.path(),
        &[
            "price",
            "AAPL",
            "BAD",
            "--source-cmd",
            COMMAND,
            "--date",
            "2024-01-01",
            "--no-cache",
        ],
    );
    assert_eq!(result.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&result.stdout).contains("AAPL: 150.00 USD"));
}

#[test]
fn test_price_fail_on_fetch_error_partial_success_exits_1() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
        dir.path(),
        &[
            "price",
            "AAPL",
            "BAD",
            "--source-cmd",
            COMMAND,
            "--date",
            "2024-01-01",
            "--no-cache",
            "--fail-on-fetch-error",
        ],
    );
    assert_eq!(result.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(stdout.contains("AAPL: 150.00 USD"), "{stdout}");
    assert!(!stdout.contains("BAD:"), "{stdout}");
}

#[test]
fn test_price_fail_on_fetch_error_existing_price_skip_exits_0() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("priced.beancount");
    std::fs::write(&file, "2024-01-01 price AAPL 10 USD\n").unwrap();
    let result = run(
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
    assert_eq!(result.status.code(), Some(0));
}

#[test]
fn test_price_fail_on_fetch_error_beancount_refusal_exits_1() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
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
    assert_eq!(result.status.code(), Some(1));
    assert!(result.stdout.is_empty());
}

#[test]
fn test_price_fail_on_fetch_error_fallback_only_counts_exhaustion() {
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
fn test_price_fail_on_fetch_error_config_and_profile_override() {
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
}

#[test]
fn test_price_fail_on_fetch_error_missing_file_exits_2() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
        dir.path(),
        &[
            "price",
            "BAD",
            "--source-cmd",
            "sh -c 'exit 1' sh",
            "--date",
            "2024-01-01",
            "--no-cache",
            "--file",
            "missing.beancount",
            "--fail-on-fetch-error",
        ],
    );
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn test_price_fail_on_fetch_error_invalid_config_exits_2() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("config.toml"), "[commands.price\n").unwrap();
    let result = run(dir.path(), &["price", "AAPL", "--fail-on-fetch-error"]);
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn test_price_fail_on_fetch_error_invalid_date_exits_2() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
        dir.path(),
        &[
            "price",
            "AAPL",
            "--date",
            "notadate",
            "--fail-on-fetch-error",
        ],
    );
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn test_price_fail_on_fetch_error_command_error_exits_2_without_flag() {
    // A command error exits 2 whatever the flag; 1 means only a failed fetch.
    let dir = tempfile::tempdir().unwrap();
    let result = run(dir.path(), &["price", "AAPL", "--date", "notadate"]);
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn test_price_fail_on_fetch_error_misspelt_config_key_exits_2() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("config.toml"),
        "[commands.price]\nfail_on_fetch_errors = true\n",
    )
    .unwrap();
    let result = run(
        dir.path(),
        &[
            "price",
            "BAD",
            "--source-cmd",
            "sh -c 'exit 1' sh",
            "--date",
            "2024-01-01",
            "--no-cache",
        ],
    );
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn test_price_fail_on_fetch_error_empty_source_command_exits_2() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
        dir.path(),
        &["price", "AAPL", "--source-cmd", "", "--fail-on-fetch-error"],
    );
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn test_price_fail_on_fetch_error_dry_run_exits_0() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
        dir.path(),
        &[
            "price",
            "BAD",
            "--source-cmd",
            "sh -c 'exit 1' sh",
            "--date",
            "2024-01-01",
            "--no-cache",
            "--fail-on-fetch-error",
            "--dry-run",
        ],
    );
    assert_eq!(result.status.code(), Some(0));
}

#[test]
fn test_price_fail_on_fetch_error_list_sources_exits_0() {
    let dir = tempfile::tempdir().unwrap();
    let result = run(
        dir.path(),
        &[
            "price",
            "BAD",
            "--source-cmd",
            "sh -c 'exit 1' sh",
            "--date",
            "2024-01-01",
            "--no-cache",
            "--fail-on-fetch-error",
            "--list-sources",
        ],
    );
    assert_eq!(result.status.code(), Some(0));
}
