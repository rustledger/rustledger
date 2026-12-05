//! The fast-path switches and verify mode (`rustledger_core::fast_paths`,
//! docs/development/verify-mode.md), through the binary.
//!
//! A ledger that takes every fast path it can (plain transactions, a STRICT
//! sale naming several lots of one account, AVERAGE sales past the first, a
//! multi-currency register, the whole-ledger balance reports) must:
//!
//! - pass under `RLEDGER_VERIFY=1`, every guard computing both ways;
//! - give the default run's output byte for byte with each fast path
//!   switched off on its own, and with all of them off at once.
//!
//! Each run is a process of its own, since the setting is process-wide.

mod common;

use std::path::Path;
use std::process::{Command, Output};

const LEDGER: &str = r#"option "operating_currency" "USD"

2024-01-01 open Assets:Cash USD,EUR
2024-01-01 open Assets:Strict ABC "STRICT"
2024-01-01 open Assets:Average XYZ "AVERAGE"
2024-01-01 open Expenses:Food USD,EUR
2024-01-01 open Income:Gains USD
2024-01-01 open Equity:Opening

2024-01-02 * "Opening"
  Assets:Cash        1000.00 USD
  Assets:Cash         500.00 EUR
  Equity:Opening

2024-01-03 * "Shop" "Lunch"
  Expenses:Food        12.50 USD
  Assets:Cash         -12.50 USD

2024-01-03 * "Shop" "Dinner"
  Expenses:Food         9.75 EUR
  Assets:Cash          -9.75 EUR

2024-01-04 * "Buy"
  Assets:Strict         10 ABC {10.00 USD, 2024-01-04}
  Assets:Cash        -100.00 USD

2024-01-05 * "Buy"
  Assets:Strict         10 ABC {12.00 USD, 2024-01-05}
  Assets:Cash        -120.00 USD

2024-01-06 * "Sell across two lots"
  Assets:Strict         -5 ABC {10.00 USD, 2024-01-04} @ 15.00 USD
  Assets:Strict         -5 ABC {12.00 USD, 2024-01-05} @ 15.00 USD
  Assets:Cash         150.00 USD
  Income:Gains

2024-01-07 * "Buy"
  Assets:Average         3 XYZ {7.00 USD}
  Assets:Cash         -21.00 USD

2024-01-08 * "Buy"
  Assets:Average         7 XYZ {11.00 USD}
  Assets:Cash         -77.00 USD

2024-01-09 * "Sell"
  Assets:Average        -1 XYZ {} @ 12.00 USD
  Assets:Cash          12.00 USD
  Income:Gains

2024-01-10 * "Buy"
  Assets:Average         1 XYZ {13.00 USD}
  Assets:Cash         -13.00 USD

2024-01-11 * "Sell"
  Assets:Average        -2 XYZ {} @ 14.00 USD
  Assets:Cash          28.00 USD
  Income:Gains

2024-01-12 balance Assets:Strict 10 ABC
"#;

/// The commands each case runs: `check` and the reports with a fast path.
const COMMANDS: &[&[&str]] = &[
    &["check"],
    &["report", "balances"],
    &["report", "balsheet"],
    &["report", "income"],
    &["report", "register"],
    &["report", "journal", "--running"],
    &["report", "holdings"],
];

/// Every fast path's off switch (`FastPath::switch`), and all of them.
const SWITCHES: &[(&str, &str)] = &[
    ("RLEDGER_STREAMING_PARSE", "0"),
    ("RLEDGER_PARALLEL_PARSE", "0"),
    ("RLEDGER_TREELESS_PARSE", "0"),
    ("RLEDGER_DIRECT_PARSE", "0"),
    ("RLEDGER_FAST_LINE_CHECKS", "0"),
    ("RLEDGER_FAST_LEXER", "0"),
    ("RLEDGER_FAST_VALUE_TOKENS", "0"),
    ("RLEDGER_FAST_RECORDER_DATE", "0"),
    ("RLEDGER_FAST_REINTERN_SKIP", "0"),
    ("RLEDGER_BOOKING_THREADS", "1"),
    ("RLEDGER_FAST_BOOKING_SIMPLE", "0"),
    ("RLEDGER_FAST_SIMPLE_EARLY_EXIT", "0"),
    ("RLEDGER_FAST_UNREAD_INVENTORIES", "0"),
    ("RLEDGER_FAST_STRICT_SCRATCH", "0"),
    ("RLEDGER_FAST_AVERAGE", "0"),
    ("RLEDGER_FAST_VALIDATE_BOOKING_REUSE", "0"),
    ("RLEDGER_FAST_VALIDATE_SORTED_SKIP", "0"),
    ("RLEDGER_FAST_VALIDATE_ANCHOR_SKIP", "0"),
    ("RLEDGER_FAST_REGISTER_SPLICE", "0"),
    ("RLEDGER_FAST_BALANCES_REUSE", "0"),
    ("RLEDGER_FAST_AUTOMATIC_META_SKIP", "0"),
    ("RLEDGER_FAST_PARALLEL_VALIDATION", "0"),
    ("RLEDGER_FAST_PATHS", "0"),
];

/// `rledger <args> FILE` with `env` set and nothing else from the caller's
/// environment that could change the run: no config, no load cache.
fn run(bin: &Path, file: &Path, home: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(bin);
    command
        .args(args)
        .arg(file)
        .env("HOME", home)
        .env("XDG_CONFIG_HOME", home)
        .env("BEANCOUNT_DISABLE_LOAD_CACHE", "1")
        .env("NO_COLOR", "1");
    for (name, _) in SWITCHES {
        command.env_remove(name);
    }
    command.env_remove("RLEDGER_VERIFY");
    command.envs(env.iter().copied());
    command.output().expect("run rledger")
}

fn ledger() -> (tempfile::TempDir, std::path::PathBuf) {
    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, LEDGER).expect("write ledger");
    (dir, file)
}

#[test]
fn test_verify_mode_passes_on_a_ledger_taking_every_fast_path() {
    let bin = common::rledger_binary();
    let (dir, file) = ledger();
    for args in COMMANDS {
        let out = run(&bin, &file, dir.path(), args, &[("RLEDGER_VERIFY", "1")]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && !stderr.contains("rledger verify:"),
            "RLEDGER_VERIFY=1 rledger {args:?} failed ({:?}):\n{stderr}",
            out.status
        );
    }
}

#[test]
fn test_each_fast_path_switched_off_gives_the_default_output() {
    let bin = common::rledger_binary();
    let (dir, file) = ledger();
    for args in COMMANDS {
        let default = run(&bin, &file, dir.path(), args, &[]);
        assert!(default.status.success(), "rledger {args:?}: {default:?}");
        assert!(
            !default.stdout.is_empty(),
            "rledger {args:?} printed nothing"
        );
        for &(name, value) in SWITCHES {
            let off = run(&bin, &file, dir.path(), args, &[(name, value)]);
            assert_eq!(
                (off.status.code(), &off.stdout, &off.stderr),
                (default.status.code(), &default.stdout, &default.stderr),
                "{name}={value} rledger {args:?} differs from the default run"
            );
        }
    }
}

#[test]
fn test_verify_mode_with_every_fast_path_off_still_passes() {
    let bin = common::rledger_binary();
    let (dir, file) = ledger();
    let out = run(
        &bin,
        &file,
        dir.path(),
        &["check"],
        &[("RLEDGER_VERIFY", "1"), ("RLEDGER_FAST_PATHS", "0")],
    );
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn test_switched_runs_neither_read_nor_write_the_load_cache() {
    let bin = common::rledger_binary();
    let (dir, file) = ledger();
    let cache = dir.path().join(".ledger.beancount.cache");
    let run_cached = |env: &[(&str, &str)]| {
        let mut command = Command::new(&bin);
        command
            .arg("check")
            .arg(&file)
            .env("HOME", dir.path())
            .env("XDG_CONFIG_HOME", dir.path())
            .env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
            .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME")
            .env_remove("RLEDGER_VERIFY");
        for (name, _) in SWITCHES {
            command.env_remove(name);
        }
        command.envs(env.iter().copied());
        command.output().expect("run rledger")
    };
    assert!(run_cached(&[("RLEDGER_VERIFY", "1")]).status.success());
    assert!(!cache.exists(), "verify mode wrote the load cache");
    assert!(run_cached(&[("RLEDGER_FAST_LEXER", "0")]).status.success());
    assert!(!cache.exists(), "a switched-off run wrote the load cache");
    assert!(run_cached(&[]).status.success());
    assert!(cache.exists(), "the default run writes the load cache");
}

/// A ledger past the early walk's parallel threshold (4096 directives,
/// `FastPath::ParallelValidation`), with findings spread through it:
/// postings to an account never opened and to one already closed. The
/// ledger above is far below the threshold, so without this neither the
/// parallel walk nor its verify-mode check ran in any binary test.
fn large_ledger_with_findings() -> String {
    let mut s = String::from(
        "2024-01-01 open Assets:Cash USD\n\
         2024-01-01 open Expenses:Food USD\n\
         2024-01-01 open Expenses:Old USD\n\
         2024-01-02 close Expenses:Old\n",
    );
    for i in 0..5000u32 {
        let day = 1 + i % 28;
        let month = 2 + (i / 28) % 10;
        let expense = match i % 997 {
            0 => "Expenses:Never",
            500 => "Expenses:Old",
            _ => "Expenses:Food",
        };
        s.push_str(&format!(
            "2024-{month:02}-{day:02} * \"t{i}\"\n  {expense}  1.00 USD\n  Assets:Cash\n\n"
        ));
    }
    s
}

#[test]
fn test_parallel_validation_verify_and_switch_agree_on_a_large_ledger() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("large.beancount");
    std::fs::write(&file, large_ledger_with_findings()).expect("write ledger");
    let default = run(&bin, &file, dir.path(), &["check"], &[]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&default.stdout),
        String::from_utf8_lossy(&default.stderr)
    );
    // The findings are there to compare (11 postings to the two accounts).
    let never = report.matches("Expenses:Never").count();
    let old = report.matches("Expenses:Old").count();
    assert!(
        !default.status.success() && never >= 5 && old >= 5,
        "{default:?}"
    );
    for env in [
        &[("RLEDGER_FAST_PARALLEL_VALIDATION", "0")][..],
        &[("RLEDGER_VERIFY", "1")][..],
    ] {
        let other = run(&bin, &file, dir.path(), &["check"], env);
        assert!(
            !String::from_utf8_lossy(&other.stderr).contains("rledger verify:"),
            "{env:?}: {other:?}"
        );
        assert_eq!(
            (other.status.code(), &other.stdout, &other.stderr),
            (default.status.code(), &default.stdout, &default.stderr),
            "{env:?} rledger check differs from the default run"
        );
    }
}
