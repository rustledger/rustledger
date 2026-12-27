//! A `document` path is stored resolved next to its file (#3482), and a load
//! cache hit serves the same resolved path as the cold load, whatever the
//! working directory of either run.

mod common;

use std::path::Path;
use std::process::{Command, Output};

/// `rledger <args>` run from `cwd`, with the cache at its default path next
/// to the ledger: hermetic against any cache env the developer or CI has set.
fn rledger(bin: &Path, cwd: &Path, args: &[&std::ffi::OsStr]) -> Output {
    Command::new(bin)
        .current_dir(cwd)
        .args(args)
        .env_remove("BEANCOUNT_DISABLE_LOAD_CACHE")
        .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME")
        .env("NO_COLOR", "1")
        .output()
        .expect("run rledger")
}

#[test]
fn test_document_path_cold_and_warm_cache_agree() {
    let bin = common::rledger_binary();
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    std::fs::create_dir_all(root.join("ledger/2026")).unwrap();
    std::fs::create_dir_all(root.join("Docs")).unwrap();
    std::fs::write(root.join("Docs/receipt.pdf"), "%PDF").unwrap();
    std::fs::write(
        root.join("ledger/2026/m.beancount"),
        "2026-01-01 open Assets:Cash\n\
         2026-11-04 document Assets:Cash \"../../Docs/receipt.pdf\"\n",
    )
    .unwrap();
    let main = root.join("main.beancount");
    std::fs::write(
        &main,
        "option \"operating_currency\" \"USD\"\ninclude \"ledger/2026/m.beancount\"\n",
    )
    .unwrap();
    let expected = root.join("Docs").join("receipt.pdf");
    let query = |cwd: &Path, extra: &[&str]| {
        let mut args: Vec<&std::ffi::OsStr> = vec!["query".as_ref(), "--format".as_ref()];
        args.push("json".as_ref());
        args.extend(extra.iter().map(|s| std::ffi::OsStr::new(*s)));
        args.push(main.as_os_str());
        args.push("SELECT filename FROM #documents".as_ref());
        let out = rledger(&bin, cwd, &args);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        out
    };
    let rows = |out: &Output| -> Vec<String> {
        let value: serde_json::Value = serde_json::from_slice(&out.stdout).expect("query json");
        value["rows"]
            .as_array()
            .expect("rows")
            .iter()
            .map(|row| row[0].as_str().expect("filename").to_string())
            .collect()
    };

    // Cold, from the ledger's own directory: writes the cache.
    let cold = query(root, &[]);
    assert_eq!(rows(&cold), [expected.display().to_string()]);
    assert!(
        root.join(".main.beancount.cache").exists(),
        "the cold run writes the cache"
    );

    // Warm, from another directory: a hit, with the same absolute path.
    let elsewhere = root.join("ledger");
    let warm = query(&elsewhere, &["--verbose"]);
    assert!(
        String::from_utf8_lossy(&warm.stderr).contains("from cache"),
        "the second run is a cache hit: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&warm.stdout),
        String::from_utf8_lossy(&cold.stdout),
        "a cache hit answers as the cold load did"
    );

    // And `check` finds it, cold or warm.
    for extra in [&["--no-cache"][..], &[]] {
        let mut args: Vec<&std::ffi::OsStr> = vec!["check".as_ref()];
        args.extend(extra.iter().map(|s| std::ffi::OsStr::new(*s)));
        args.push(main.as_os_str());
        let out = rledger(&bin, &elsewhere, &args);
        assert!(
            out.status.success(),
            "check {extra:?}: {}",
            String::from_utf8_lossy(&out.stdout)
        );
    }

    // BQL `PRINT` prints the entry as loaded, with the resolved path, as
    // bean-query's `PRINT` does. (Unix: on Windows the printer escapes the
    // path's backslashes.)
    if cfg!(windows) {
        return;
    }
    let printed = rledger(
        &bin,
        &elsewhere,
        &[
            "query".as_ref(),
            main.as_os_str(),
            "PRINT FROM type = \"document\"".as_ref(),
        ],
    );
    let printed = String::from_utf8_lossy(&printed.stdout);
    assert!(
        printed.contains(&format!(
            "2026-11-04 document Assets:Cash \"{}\"",
            expected.display()
        )),
        "{printed}"
    );
}
