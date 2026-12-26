//! `rledger check` caches a load that has option warnings, and a cache hit
//! reports exactly the diagnostics the cold run reported (#3002).
//!
//! Before #3002 any option warning blocked the cache write, so a ledger whose
//! included file sets its own `option "title"` (E7009) re-parsed on every run.

mod common;

use std::path::Path;
use std::process::{Command, Output};

const CHILD: &str = "2020-01-01 open Assets:Cash
2020-01-01 open Expenses:Food

2020-01-01 * \"Store\" \"a purchase\"
  Expenses:Food   10.00 USD
  Assets:Cash
";

/// The issue's four files: two parents that differ only in whether the
/// included child sets one `option`.
fn write_issue_fixture(dir: &Path) {
    std::fs::write(dir.join("child_noopt.beancount"), CHILD).expect("write child_noopt");
    std::fs::write(
        dir.join("child_opt.beancount"),
        format!("option \"title\" \"Some Ledger\"\n{CHILD}"),
    )
    .expect("write child_opt");
    std::fs::write(
        dir.join("parent_noopt.beancount"),
        "include \"child_noopt.beancount\"\n",
    )
    .expect("write parent_noopt");
    std::fs::write(
        dir.join("parent_opt.beancount"),
        "include \"child_opt.beancount\"\n",
    )
    .expect("write parent_opt");
}

/// `rledger check` with the cache at its default path next to the source:
/// hermetic against any cache env the developer or CI has set.
fn check(bin: &Path, file: &Path, extra: &[&str]) -> Output {
    Command::new(bin)
        .arg("check")
        .arg(file)
        .args(extra)
        .env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
        .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME")
        .env("NO_COLOR", "1")
        .output()
        .expect("run rledger check")
}

#[test]
fn test_check_option_warning_is_cached_and_replayed() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    write_issue_fixture(dir.path());
    let parent = dir.path().join("parent_opt.beancount");
    let cache_file = dir.path().join(".parent_opt.beancount.cache");

    // Cold run: parses, reports the E7009, and now writes the cache.
    let cold = check(&bin, &parent, &["--format", "json"]);
    assert!(
        cold.status.success(),
        "a warning must not fail check: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_json: serde_json::Value =
        serde_json::from_slice(&cold.stdout).expect("cold run prints JSON");
    let diagnostics = cold_json["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert_eq!(diagnostics.len(), 1, "{cold_json:#}");
    let warning = &diagnostics[0];
    assert_eq!(warning["code"], "E7009");
    assert_eq!(warning["severity"], "warning");
    assert_eq!(warning["line"], 1);
    assert!(
        warning["file"]
            .as_str()
            .is_some_and(|f| f.ends_with("child_opt.beancount")),
        "E7009 points at the child's option line: {warning:#}"
    );
    assert!(
        cache_file.exists(),
        "a load whose only diagnostic is an option warning must write the cache"
    );

    // Warm run: a cache hit, with byte-identical diagnostics.
    let warm = check(&bin, &parent, &["--format", "json", "--verbose"]);
    assert!(warm.status.success());
    let warm_err = String::from_utf8_lossy(&warm.stderr);
    assert!(
        warm_err.contains("from cache"),
        "the second run must be a cache hit; stderr was:\n{warm_err}"
    );
    assert_eq!(
        String::from_utf8_lossy(&warm.stdout),
        String::from_utf8_lossy(&cold.stdout),
        "a cache hit must report exactly the diagnostics of the cold run"
    );

    // The text output, which the issue observed, agrees too.
    let text_hit = check(&bin, &parent, &["--verbose"]);
    let text_nocache = check(&bin, &parent, &["--no-cache"]);
    let text_hit_out = String::from_utf8_lossy(&text_hit.stdout);
    assert!(
        text_hit_out.contains("(from cache)"),
        "expected a cache hit: {text_hit_out}"
    );
    for out in [&text_hit, &text_nocache] {
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("warning[E7009]") && stdout.contains("1 warning"),
            "both runs report the E7009: {stdout}"
        );
    }
}

#[test]
fn test_check_cache_hit_keeps_the_plugin_declaration_location() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let main = dir.path().join("main.beancount");
    std::fs::write(&main, "include \"plugins.beancount\"\n").expect("write main");
    std::fs::write(
        dir.path().join("plugins.beancount"),
        "\nplugin \"auto_accounts\" \"[]\"\n",
    )
    .expect("write plugin");

    let cold = check(&bin, &main, &["--format", "json"]);
    let warm = check(&bin, &main, &["--format", "json", "--verbose"]);
    assert!(String::from_utf8_lossy(&warm.stderr).contains("from cache"));
    assert_eq!(cold.status.code(), Some(1));
    assert_eq!(warm.status.code(), Some(1));
    let cold: serde_json::Value = serde_json::from_slice(&cold.stdout).expect("cold JSON");
    let warm: serde_json::Value = serde_json::from_slice(&warm.stdout).expect("warm JSON");
    let error = &cold["diagnostics"][0];
    assert_eq!(error["code"], "PLUGIN");
    assert!(
        error["file"]
            .as_str()
            .unwrap()
            .ends_with("plugins.beancount")
    );
    assert_eq!(error["line"], 2);
    assert_eq!(warm["diagnostics"], cold["diagnostics"]);
}

/// The parent without the option was already cached; it still is.
#[test]
fn test_check_without_option_warning_still_cached() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    write_issue_fixture(dir.path());
    let parent = dir.path().join("parent_noopt.beancount");

    assert!(check(&bin, &parent, &[]).status.success());
    let warm = check(&bin, &parent, &["--verbose"]);
    assert!(warm.status.success());
    assert!(
        String::from_utf8_lossy(&warm.stdout).contains("(from cache)"),
        "the second run must be a cache hit"
    );
}

/// A load error still blocks the cache write: `CacheEntry` archives no load
/// errors, so a hit would drop them.
#[test]
fn test_check_load_error_is_not_cached() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("broken.beancount");
    std::fs::write(
        &file,
        "option \"title\" \"T\"\ninclude \"missing.beancount\"\n2020-01-01 open Assets:Cash\n",
    )
    .expect("write ledger");

    let out = check(&bin, &file, &[]);
    assert!(!out.status.success(), "a missing include is an error");
    assert!(
        !dir.path().join(".broken.beancount.cache").exists(),
        "a load with errors must not write the cache"
    );
}

/// A cache hit ranks the files in beancount's breadth-first parse order as
/// the cold run does (#2936): the cache archives which file includes which,
/// so a tie between entries from different files breaks the same way.
/// `main` includes `x` then `y`, and `x` includes `z`; each opens an account
/// on line 2. bean-check 3.2.3 prints `(1 XXX, 1 YYY, 1 ZZZ, ...)`.
#[test]
fn test_check_cache_hit_keeps_the_breadth_first_file_order() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let main = "include \"x.beancount\"\ninclude \"y.beancount\"\n\
        2024-01-01 open Assets:A\n2024-01-01 open Assets:Cash\n2024-01-01 open Equity:O\n\
        2024-02-01 * \"lot\"\n  Assets:A  10 STK {10 USD}\n  Assets:Cash  -100 USD\n\
        2024-02-02 * \"g\"\n  Assets:A:X  1 XXX\n  Assets:A:Y  1 YYY\n  Assets:A:Z  1 ZZZ\n\
        \x20 Equity:O  -1 XXX\n  Equity:O  -1 YYY\n  Equity:O  -1 ZZZ\n\
        2024-02-03 pad Assets:A Equity:O\n2024-02-10 balance Assets:A 11 STK\n";
    for (name, text) in [
        ("main.beancount", main),
        (
            "x.beancount",
            "include \"z.beancount\"\n2024-01-01 open Assets:A:X\n",
        ),
        ("y.beancount", "; y\n2024-01-01 open Assets:A:Y\n"),
        ("z.beancount", "; z\n2024-01-01 open Assets:A:Z\n"),
    ] {
        std::fs::write(dir.path().join(name), text).expect("write");
    }
    let path = dir.path().join("main.beancount");
    let expected = "(1 XXX, 1 YYY, 1 ZZZ, 10 STK {10 USD, 2024-02-01})";

    let cold = check(&bin, &path, &[]);
    let warm = check(&bin, &path, &["--verbose"]);
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("(from cache)"),
        "the second run must be a cache hit: {warm_out}"
    );
    for (run, out) in [("cold", &cold), ("warm", &warm)] {
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains(expected),
            "{run} run lists the tied positions breadth first: {stdout}"
        );
    }
}

/// `rledger <args>` with the cache at its default path next to the source,
/// hermetic as [`check`] is.
fn rledger(bin: &Path, args: &[&str]) -> Output {
    Command::new(bin)
        .args(args)
        .env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
        .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME")
        .env("NO_COLOR", "1")
        .output()
        .expect("run rledger")
}

/// The options beancount merges across files come out in its breadth-first
/// parse order on a cold run and on a cache hit alike (#3038): the cache
/// archives the merged values.
///
/// `main` includes `x` then `y`, and `x` includes `z`. `z` names `ZZZ` and
/// `y` names `YYY` as operating currencies, so beancount 3.2.3's list is
/// `[YYY, ZZZ]` (depth first it was `[ZZZ, YYY]`), and `report returns`
/// reports in the first. `main` fixes `USD` at 2 places and `y` at 3: the
/// top-level file's wins, so bean-query renders `1.23456 USD` as `1.23 USD`.
#[test]
fn test_cache_hit_keeps_the_options_merged_across_files() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    for (name, text) in [
        (
            "main.beancount",
            "option \"display_precision\" \"USD:0.01\"\n\
             plugin \"beancount.plugins.implicit_prices\"\n\
             include \"x.beancount\"\ninclude \"y.beancount\"\n\
             2020-01-01 open Assets:Inv\n2020-01-01 open Assets:Cash\n2020-01-01 open Equity:O\n\
             2020-01-02 * \"buy\"\n  Assets:Inv  10 STK {10 YYY}\n  Assets:Cash  -100 YYY\n\
             2020-01-03 * \"usd\"\n  Assets:Cash  1.23456 USD\n  Equity:O\n",
        ),
        ("x.beancount", "include \"z.beancount\"\n"),
        ("z.beancount", "option \"operating_currency\" \"ZZZ\"\n"),
        (
            "y.beancount",
            "option \"operating_currency\" \"YYY\"\noption \"display_precision\" \"USD:0.001\"\n",
        ),
    ] {
        std::fs::write(dir.path().join(name), text).expect("write");
    }
    let path = dir.path().join("main.beancount");
    let file = path.to_str().expect("utf-8 path");
    let returns = [
        "report",
        "returns",
        "-i",
        "Assets:Inv",
        "--end",
        "2020-12-31",
        file,
        "--verbose",
    ];
    let query = [
        "query",
        file,
        "--verbose",
        "SELECT position WHERE account = 'Assets:Cash' AND currency = 'USD'",
    ];

    for run in ["cold", "warm"] {
        let out = rledger(&bin, &returns);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{run} returns: {stdout}{stderr}");
        assert_eq!(
            stderr.contains("from cache"),
            run == "warm",
            "{run} returns: {stderr}"
        );
        let currency = stdout
            .lines()
            .find(|l| l.starts_with("Reporting currency"))
            .unwrap_or_default();
        assert!(
            currency.split_whitespace().nth(2) == Some("YYY"),
            "{run} returns reports in the first operating currency: {stdout}"
        );

        let out = rledger(&bin, &query);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("from cache"), "{run} query: {stderr}");
        assert!(
            stdout.lines().any(|l| l.trim() == "1.23 USD"),
            "{run} query renders with the top-level file's precision: {stdout}"
        );
    }
}

/// A plugin declared in the main file and again in an included file runs
/// once, cold and from the cache, as every surface runs it
/// (`rustledger_loader::plugins_in_run_order`): `check_commodity` reports
/// the undeclared `HOOL` once, where running each declaration reported it
/// twice. The cache archives the declarations, all of them, so a hit
/// decides the same.
#[test]
fn test_check_repeated_plugin_across_includes_runs_once() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let plugin = "plugin \"beancount.plugins.check_commodity\"\n";
    std::fs::write(
        dir.path().join("main.beancount"),
        format!(
            "{plugin}include \"sub.beancount\"\n\
             2024-01-01 open Assets:Cash\n2024-01-01 open Assets:Stock\n\
             2024-01-01 commodity USD\n\
             2024-01-02 * \"buy\"\n  Assets:Stock  1 HOOL @ 10 USD\n  Assets:Cash\n"
        ),
    )
    .expect("write main");
    std::fs::write(dir.path().join("sub.beancount"), plugin).expect("write sub");
    let path = dir.path().join("main.beancount");

    let cold = check(&bin, &path, &[]);
    let warm = check(&bin, &path, &["--verbose"]);
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("(from cache)"),
        "the second run must be a cache hit: {warm_out}"
    );
    for (run, out) in [("cold", &cold), ("warm", &warm)] {
        let output = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            output
                .matches("Missing Commodity directive for 'HOOL'")
                .count(),
            1,
            "{run} run reports the missing commodity once: {output}"
        );
    }
}

/// A cache file cut short is a miss, not a load of half a ledger: the run
/// parses afresh, reports what a whole cache reports, and saves a whole cache
/// again, which the next run hits. No temporary file is left beside it.
#[test]
fn test_check_truncated_cache_is_rejected_and_rebuilt() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    let mut src = String::from(CHILD);
    for i in 0..200 {
        src.push_str(&format!(
            "2020-02-01 * \"Store {i}\"\n  Expenses:Food   {i}.50 USD\n  Assets:Cash\n"
        ));
    }
    std::fs::write(&file, src).expect("write ledger");
    let cache = dir.path().join(".ledger.beancount.cache");

    let cold = check(&bin, &file, &[]);
    assert!(cold.status.success());
    let whole = std::fs::read(&cache).expect("the cold run writes the cache");

    for cut in [whole.len() / 2, whole.len() - 1] {
        std::fs::write(&cache, &whole[..cut]).expect("truncate cache");
        let rerun = check(&bin, &file, &["--verbose"]);
        assert!(rerun.status.success());
        let out = String::from_utf8_lossy(&rerun.stdout);
        assert!(
            !out.contains("(from cache)"),
            "a cache cut to {cut} of {} bytes must not be served: {out}",
            whole.len()
        );
        assert_eq!(
            std::fs::read(&cache).expect("read rebuilt cache"),
            whole,
            "the rerun rebuilds the whole cache"
        );
        let warm = check(&bin, &file, &["--verbose"]);
        assert!(warm.status.success());
        assert!(
            String::from_utf8_lossy(&warm.stdout).contains("(from cache)"),
            "the rebuilt cache is hit"
        );
        assert_eq!(
            check(&bin, &file, &[]).stdout,
            cold.stdout,
            "a hit on the rebuilt cache reports what the cold run reported"
        );
    }

    let mut names: Vec<String> = std::fs::read_dir(dir.path())
        .expect("read dir")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, [".ledger.beancount.cache", "ledger.beancount"]);
}

/// The issue's ledger (#3473): with the cache warm, a file added under the
/// root's `include "tx/*.bean"` is loaded. `check` reports its failed balance
/// and `query` counts its posting, as they do with `--no-cache`, where a hit
/// that served the cached file list reported no error and `100.00 USD`.
#[test]
fn test_check_warm_cache_loads_a_new_file_matching_an_include_glob() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::create_dir(dir.path().join("tx")).expect("mkdir tx");
    std::fs::write(
        dir.path().join("main.bean"),
        "2024-01-01 open Assets:Cash\n2024-01-01 open Expenses:Food\n\
         2024-01-01 open Equity:Opening\n\ninclude \"tx/*.bean\"\n",
    )
    .expect("write main");
    std::fs::write(
        dir.path().join("tx/jan.bean"),
        "2024-01-02 * \"Deposit\"\n  Assets:Cash        100.00 USD\n  Equity:Opening\n",
    )
    .expect("write jan");
    let main = dir.path().join("main.bean");
    let main_arg = main.to_str().expect("utf-8 path");
    let sum = "SELECT sum(position) WHERE account = 'Assets:Cash'";

    let cold = check(&bin, &main, &[]);
    assert!(
        cold.status.success(),
        "{}",
        String::from_utf8_lossy(&cold.stdout)
    );
    let warm = check(&bin, &main, &["--verbose"]);
    assert!(
        String::from_utf8_lossy(&warm.stdout).contains("(from cache)"),
        "the second run is a cache hit"
    );

    std::fs::write(
        dir.path().join("tx/feb.bean"),
        "2024-02-01 * \"Lunch\"\n  Assets:Cash        -10.00 USD\n  Expenses:Food\n\n\
         2024-02-02 balance Assets:Cash  100.00 USD\n",
    )
    .expect("write feb");

    let after = check(&bin, &main, &["--verbose"]);
    let out = String::from_utf8_lossy(&after.stdout);
    assert!(
        !after.status.success(),
        "the new file's balance fails: {out}"
    );
    assert!(out.contains("E2001"), "{out}");
    assert!(
        !out.contains("(from cache)"),
        "the new file is a miss: {out}"
    );

    let query = rledger(&bin, &["query", main_arg, sum]);
    let rows = String::from_utf8_lossy(&query.stdout);
    assert!(rows.contains("90.00 USD"), "{rows}");
    let uncached = rledger(&bin, &["query", "--no-cache", main_arg, sum]);
    assert_eq!(
        query.stdout, uncached.stdout,
        "a warm query answers as --no-cache"
    );
}
