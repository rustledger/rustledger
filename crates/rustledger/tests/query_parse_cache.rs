//! `rledger query` reuses the on-disk parse cache (shared with `check`
//! / `report`) so a repeated query on an unchanged file skips the
//! expensive parse. These tests pin two guarantees:
//!
//! 1. A query writes the cache and a subsequent query hits it.
//! 2. Cached, uncached, and cache-disabled runs produce byte-identical
//!    output. The query outputs summed amounts, which depend on the
//!    `DisplayContext` (per-currency precision); a cache hit rebuilds
//!    that context, so this would catch an empty-context regression.

mod common;

use std::process::Command;

const SRC: &str = r#"option "operating_currency" "USD"

2024-01-01 open Assets:Bank USD
2024-01-01 open Expenses:Food USD

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank

2024-01-20 * "Lunch"
  Expenses:Food  12.50 USD
  Assets:Bank
"#;

const QUERY: &str = "SELECT account, sum(position) GROUP BY account ORDER BY account";

#[test]
fn query_uses_parse_cache_with_identical_output() {
    let bin = common::rledger_binary();

    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, SRC).expect("write ledger");

    let run = |verbose: bool, disable_cache: bool| {
        let mut cmd = Command::new(&bin);
        cmd.arg("query");
        // `--verbose` must precede the positionals: the QUERY arg is
        // `trailing_var_arg`, so anything after the file is captured as
        // query text.
        if verbose {
            cmd.arg("--verbose");
        }
        cmd.arg(&file).arg(QUERY);
        // Hermetic: ignore any cache env the developer/CI may have set,
        // so the cache lands at the default path next to the source and
        // is actually written.
        cmd.env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
            .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME");
        if disable_cache {
            cmd.env("BEANCOUNT_DISABLE_LOAD_CACHE", "1");
        }
        cmd.output().expect("run rledger query")
    };

    // Cold run: parses and writes the cache.
    let cold = run(false, false);
    assert!(
        cold.status.success(),
        "cold query failed: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_out = String::from_utf8_lossy(&cold.stdout).into_owned();

    // The cache is written alongside the source as `.<name>.cache`.
    let cache_file = dir.path().join(".ledger.beancount.cache");
    assert!(
        cache_file.exists(),
        "a cold query should have written the parse cache at {}",
        cache_file.display()
    );

    // Warm run (verbose): must hit the cache and print identical output.
    let warm = run(true, false);
    assert!(
        warm.status.success(),
        "warm query failed: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&warm.stdout),
        cold_out,
        "cached query output must match the cold run (incl. amount precision)"
    );
    let warm_err = String::from_utf8_lossy(&warm.stderr);
    assert!(
        warm_err.contains("from cache"),
        "a verbose warm run should report a cache hit; stderr was:\n{warm_err}"
    );

    // Cache-disabled run: must still produce the same output.
    let nocache = run(false, true);
    assert!(nocache.status.success());
    assert_eq!(
        String::from_utf8_lossy(&nocache.stdout),
        cold_out,
        "cache-disabled query output must match the cached run"
    );
}

/// Regression for #1340: a file-level `option "booking_method"` must
/// survive the cache round-trip. The `set_options` membership that
/// `resolve_effective_booking_method` consults was previously dropped
/// when reconstructing options from cache, so a warm run silently fell
/// back to the STRICT default — turning a FIFO multi-lot reduction into
/// an "ambiguous lot match" booking failure and producing different
/// (wrong) output than the cold/uncached run.
const FIFO_SRC: &str = r#"option "operating_currency" "USD"
option "booking_method" "FIFO"

2024-01-01 open Assets:Stock
2024-01-01 open Assets:Cash
2024-01-01 open Income:PnL

2024-02-01 * "Buy lot A"
  Assets:Stock   10 STK {1 USD}
  Assets:Cash   -10 USD

2024-03-01 * "Buy lot B"
  Assets:Stock   10 STK {2 USD}
  Assets:Cash   -20 USD

2024-04-01 * "Sell across both lots"
  Assets:Stock  -15 STK {}
  Assets:Cash    30 USD
  Income:PnL
"#;

#[test]
fn query_cache_preserves_file_booking_method() {
    let bin = common::rledger_binary();

    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, FIFO_SRC).expect("write ledger");

    // FIFO booking expands the -15 STK {} reduction into one posting
    // per matched lot (-10 {1 USD} + -5 {2 USD}) → 2 Assets:Stock
    // reduction rows. Under the bug, a cache hit booked STRICT, the
    // reduction failed as ambiguous, and the posting stayed a single
    // un-booked row — so the count differs.
    let query = "SELECT count(*) WHERE account = 'Assets:Stock' AND number < 0";

    let run = |disable_cache: bool| {
        let mut cmd = Command::new(&bin);
        cmd.arg("query").arg(&file).arg(query);
        cmd.env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
            .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME");
        if disable_cache {
            cmd.env("BEANCOUNT_DISABLE_LOAD_CACHE", "1");
        }
        cmd.output().expect("run rledger query")
    };

    // Cold run writes the cache; uncached run is the ground truth.
    let cold = run(false);
    assert!(
        cold.status.success(),
        "cold query failed: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_out = String::from_utf8_lossy(&cold.stdout).into_owned();
    let nocache_out = {
        let o = run(true);
        assert!(o.status.success());
        String::from_utf8_lossy(&o.stdout).into_owned()
    };

    // Warm run must hit the cache and match the cold/uncached output.
    let warm = run(false);
    assert!(warm.status.success());
    let warm_out = String::from_utf8_lossy(&warm.stdout).into_owned();

    assert_eq!(
        warm_out, cold_out,
        "cached FIFO query diverged from the cold run — booking method \
         lost across the cache round-trip (#1340)"
    );
    assert_eq!(warm_out, nocache_out, "cached output must match --no-cache");

    // Parse the COUNT(*) value rather than substring-matching: FIFO
    // expands the multi-lot `-15 STK {}` reduction into 2 per-lot rows,
    // so the count of negative Assets:Stock postings must be exactly 2.
    // (STRICT — the buggy cache path — fails to book it, yielding 1.)
    let count: i64 = warm_out
        .lines()
        .find_map(|l| l.trim().parse::<i64>().ok())
        .expect("query output should contain a numeric COUNT value");
    assert_eq!(
        count, 2,
        "FIFO should expand the multi-lot reduction into 2 rows; got:\n{warm_out}"
    );
}

/// The `--no-cache` flag must disable the cache entirely: a query run
/// with it set must not write a cache file (and must still succeed).
/// `--no-cache` precedes the positionals (QUERY is `trailing_var_arg`).
#[test]
fn query_no_cache_flag_skips_cache() {
    let bin = common::rledger_binary();

    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, SRC).expect("write ledger");

    let out = std::process::Command::new(&bin)
        .arg("query")
        .arg("--no-cache")
        .arg(&file)
        .arg(QUERY)
        .env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
        .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME")
        .output()
        .expect("run rledger query --no-cache");
    assert!(
        out.status.success(),
        "query --no-cache failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let cache_file = dir.path().join(".ledger.beancount.cache");
    assert!(
        !cache_file.exists(),
        "--no-cache must not write the parse cache, but {} exists",
        cache_file.display()
    );
}

/// `check` loads without a display context (it renders no amount), and its
/// cache entry must still give a later `query` the full one: the cache
/// archives no display context, so a hit builds it for the command that
/// asks. The ledger's precision is 2 dp by majority while the sum carries
/// 3, so an empty context would print the sum unrounded.
const PRECISION_SRC: &str = r#"2024-01-01 open Assets:Bank
2024-01-01 open Expenses:Food

2024-01-15 * "Coffee"
  Expenses:Food  5.00 USD
  Assets:Bank   -5.00 USD

2024-01-20 * "Lunch"
  Expenses:Food  12.50 USD
  Assets:Bank   -12.50 USD

2024-01-21 * "Tea"
  Expenses:Food  0.125 USD
  Assets:Bank   -0.125 USD
"#;

#[test]
fn query_after_check_cache_keeps_display_context() {
    let bin = common::rledger_binary();

    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    std::fs::write(&file, PRECISION_SRC).expect("write ledger");

    let rledger = |args: &[&str], disable_cache: bool| {
        let mut cmd = Command::new(&bin);
        cmd.args(args)
            .env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
            .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME");
        if disable_cache {
            cmd.env("BEANCOUNT_DISABLE_LOAD_CACHE", "1");
        }
        let out = cmd.output().expect("run rledger");
        assert!(
            out.status.success(),
            "rledger {args:?} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        out
    };
    let path = file.to_str().expect("utf-8 path");
    let query = "SELECT sum(position) WHERE account ~ 'Expenses'";

    let uncached = rledger(&["query", path, query], true);
    let uncached = String::from_utf8_lossy(&uncached.stdout).into_owned();
    assert!(
        uncached.contains("17.62 USD") && !uncached.contains("17.625"),
        "the sum is rendered at the ledger's 2 dp; got:\n{uncached}"
    );

    rledger(&["check", path], false);
    assert!(
        dir.path().join(".ledger.beancount.cache").exists(),
        "check should have written the parse cache"
    );
    let warm = rledger(&["query", "--verbose", path, query], false);
    assert!(
        String::from_utf8_lossy(&warm.stderr).contains("from cache"),
        "the query should hit the cache check wrote"
    );
    assert_eq!(String::from_utf8_lossy(&warm.stdout), uncached);
}

/// `filename` / `lineno` metadata on `FROM #postings` survive the parse
/// cache, including for a transaction in an included file (#3488). The
/// location comes from the cached source map, so a warm run must give the
/// cold and the uncached run's answer: the entry's line and file for
/// `entry_meta`, the posting's own line for `any_meta`, with the absolute
/// path bean-query reports.
#[test]
fn query_postings_location_meta_identical_with_and_without_cache() {
    let bin = common::rledger_binary();

    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("ledger.beancount");
    std::fs::create_dir(dir.path().join("sub")).expect("mkdir sub");
    std::fs::write(
        &file,
        "2000-01-01 open Assets:Example EUR\n\
         2000-01-01 open Expenses:Example EUR\n\
         2000-01-02 * \"a\"\n  \
           Assets:Example -1 EUR\n  \
           Expenses:Example 1 EUR\n\
         include \"sub/inc.beancount\"\n",
    )
    .expect("write ledger");
    std::fs::write(
        dir.path().join("sub/inc.beancount"),
        "2000-01-03 * \"b\"\n  Assets:Example -2 EUR\n  Expenses:Example 2 EUR\n",
    )
    .expect("write included file");
    let query = "SELECT entry_meta('lineno'), entry_meta('filename'), any_meta('lineno') \
                 FROM #postings WHERE account = 'Expenses:Example'";

    let run = |verbose: bool, disable_cache: bool| {
        let mut cmd = Command::new(&bin);
        cmd.args(["query", "-f", "csv"]);
        if verbose {
            cmd.arg("--verbose");
        }
        cmd.arg(&file).arg(query);
        cmd.env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
            .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME");
        if disable_cache {
            cmd.env("BEANCOUNT_DISABLE_LOAD_CACHE", "1");
        }
        let out = cmd.output().expect("run rledger query");
        assert!(
            out.status.success(),
            "query failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        out
    };

    let main_path = file.canonicalize().expect("canonical ledger path");
    let inc_path = dir
        .path()
        .join("sub/inc.beancount")
        .canonicalize()
        .expect("canonical included path");
    let expected = format!(
        "entry_meta('lineno'),entry_meta('filename'),any_meta('lineno')\n\
         3,{},5\n\
         1,{},3\n",
        main_path.display(),
        inc_path.display()
    );

    let uncached = String::from_utf8_lossy(&run(false, true).stdout).into_owned();
    assert_eq!(uncached, expected);

    let cold = String::from_utf8_lossy(&run(false, false).stdout).into_owned();
    assert!(
        dir.path().join(".ledger.beancount.cache").exists(),
        "the cold query should have written the parse cache"
    );
    let warm = run(true, false);
    assert!(
        String::from_utf8_lossy(&warm.stderr).contains("from cache"),
        "the warm query should hit the cache"
    );
    assert_eq!(cold, expected);
    assert_eq!(String::from_utf8_lossy(&warm.stdout), expected);
}
