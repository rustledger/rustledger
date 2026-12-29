//! Drift guard for #3494: every surface that shows a source file's path shows
//! the path the file was opened by, symlinks kept, as beancount does, and none
//! shows the symlink's target (the file's identity, `SourceFile::path`).
//!
//! The decision lives in one accessor, `SourceFile::display_path`; this test
//! pins each surface that shows a path to it from the outside, on one layout
//! with a symlinked entry file, a file included through a symlinked directory
//! and a symlinked included file. bean-check 3.2.3 and bean-query 0.2.0 name
//! every file of it exactly as `opened` below lists them.

#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::Command;

fn rledger() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_rledger"));
    cmd.env_remove("BEANCOUNT_LOAD_CACHE_FILENAME")
        .env_remove("BEANCOUNT_DISABLE_LOAD_CACHE");
    cmd
}

/// The layout, and the paths its four files are opened by, in load order:
///
/// - `link.beancount -> real/main.beancount`, the entry file;
/// - `real/sub/inc.beancount`, no symlink on the way;
/// - `dirlink/d.beancount`, through `dirlink -> realdir`;
/// - `inclink.beancount -> realdir/target.beancount`.
///
/// Each holds one posting to an account nobody opened (E1001) and two prices for
/// one day that disagree, which `unique_prices` (a plugin) reports.
struct Layout {
    _dir: tempfile::TempDir,
    root: PathBuf,
    opened: [PathBuf; 4],
}

fn layout() -> Layout {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().canonicalize().expect("canonical tempdir");
    let txn = |n: u32| {
        format!(
            "2020-01-0{n} * \"bad {n}\"\n  Assets:Nope{n}  -{n} USD\n  Expenses:Food\n\
             2020-01-0{n} price XC{n} 1 USD\n2020-01-0{n} price XC{n} 2 USD\n"
        )
    };
    let files = [
        (
            "real/main.beancount",
            format!(
                "plugin \"beancount.plugins.unique_prices\"\n\
                 include \"real/sub/inc.beancount\"\n\
                 include \"dirlink/d.beancount\"\n\
                 include \"inclink.beancount\"\n\
                 2020-01-01 commodity USD\n\
                 2020-01-01 open Assets:Cash\n\
                 2020-01-01 open Expenses:Food\n{}",
                txn(1)
            ),
        ),
        ("real/sub/inc.beancount", txn(2)),
        ("realdir/d.beancount", txn(3)),
        ("realdir/target.beancount", txn(4)),
    ];
    for (name, text) in &files {
        let path = root.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    std::os::unix::fs::symlink(root.join("realdir"), root.join("dirlink")).unwrap();
    std::os::unix::fs::symlink(
        root.join("realdir/target.beancount"),
        root.join("inclink.beancount"),
    )
    .unwrap();
    std::os::unix::fs::symlink(
        root.join("real/main.beancount"),
        root.join("link.beancount"),
    )
    .unwrap();
    let opened = [
        root.join("link.beancount"),
        root.join("real/sub/inc.beancount"),
        root.join("dirlink/d.beancount"),
        root.join("inclink.beancount"),
    ];
    Layout {
        _dir: dir,
        root,
        opened,
    }
}

impl Layout {
    fn entry(&self) -> &Path {
        &self.opened[0]
    }

    /// The paths of the layout's targets, which no surface may show.
    fn targets(&self) -> [PathBuf; 3] {
        [
            self.root.join("real/main.beancount"),
            self.root.join("realdir/d.beancount"),
            self.root.join("realdir/target.beancount"),
        ]
    }

    fn assert_names_only_opened(&self, surface: &str, text: &str) {
        for target in self.targets() {
            let target = target.display().to_string();
            assert!(
                !text.contains(&target),
                "{surface} shows the symlink target {target}:\n{text}"
            );
        }
        for opened in &self.opened {
            let opened = opened.display().to_string();
            assert!(
                text.contains(&opened),
                "{surface} does not show {opened}:\n{text}"
            );
        }
    }
}

fn stdout_of(cmd: &mut Command) -> String {
    let out = cmd.output().expect("spawn");
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

/// `rledger check`, text and JSON: every error location, the plugin's
/// included, names the file as opened.
#[test]
fn test_check_locates_errors_by_the_opened_path() {
    let l = layout();
    let json = stdout_of(
        rledger()
            .args(["check", "--no-cache", "--format", "json"])
            .arg(l.entry()),
    );
    l.assert_names_only_opened("check --format json", &json);
    let value: serde_json::Value = serde_json::from_str(&json).expect("check JSON");
    let mut located: Vec<(String, String, u64)> = Vec::new();
    collect_locations(&value, &mut located);
    located.sort();
    for opened in &l.opened {
        let opened = opened.display().to_string();
        let codes: Vec<&str> = located
            .iter()
            .filter(|(_, f, _)| *f == opened)
            .map(|(c, _, _)| c.as_str())
            .collect();
        // The validator's E1001 and the plugin's error, each in its file.
        assert!(codes.contains(&"E1001"), "E1001 at {opened}: {located:?}");
        assert!(
            codes.iter().any(|c| *c != "E1001"),
            "unique_prices' error at {opened}: {located:?}"
        );
    }

    let text = String::from_utf8(
        rledger()
            .args(["check", "--no-cache"])
            .arg(l.entry())
            .output()
            .expect("spawn")
            .stderr,
    )
    .unwrap();
    let both = format!(
        "{text}{}",
        stdout_of(rledger().args(["check", "--no-cache"]).arg(l.entry()))
    );
    l.assert_names_only_opened("check", &both);
}

/// Every `(code, file, line)` in a JSON document: each object with a string
/// `file` and a numeric `line`, with the nearest `code` beside them.
fn collect_locations(value: &serde_json::Value, out: &mut Vec<(String, String, u64)>) {
    match value {
        serde_json::Value::Object(map) => {
            if let (Some(file), Some(line)) = (
                map.get("file").and_then(|f| f.as_str()),
                map.get("line").and_then(serde_json::Value::as_u64),
            ) {
                let code = map.get("code").and_then(|c| c.as_str()).unwrap_or_default();
                out.push((code.to_string(), file.to_string(), line));
            }
            for v in map.values() {
                collect_locations(v, out);
            }
        }
        serde_json::Value::Array(items) => {
            for v in items {
                collect_locations(v, out);
            }
        }
        _ => {}
    }
}

/// `rledger query`: the `filename` column, `meta('filename')`,
/// `entry_meta('filename')`, `location` and `#entries`' `filename` give each
/// posting's file as bean-query gives it, the path as opened.
#[test]
fn test_query_filename_is_the_opened_path() {
    let l = layout();
    let query = |q: &str| {
        stdout_of(
            rledger()
                .args(["query", "--no-cache", "-f", "csv"])
                .arg(l.entry())
                .arg(q),
        )
    };
    let distinct =
        query("SELECT DISTINCT filename, meta('filename'), entry_meta('filename') FROM postings");
    let mut rows: Vec<&str> = distinct.lines().skip(1).collect();
    rows.sort_unstable();
    let mut want: Vec<String> = l
        .opened
        .iter()
        .map(|p| {
            let p = p.display().to_string();
            format!("{p},{p},{p}")
        })
        .collect();
    want.sort();
    assert_eq!(rows, want, "{distinct}");

    for q in [
        "SELECT DISTINCT location FROM postings",
        "SELECT filename, lineno FROM #entries",
        "SELECT DISTINCT filename FROM #postings",
    ] {
        l.assert_names_only_opened(q, &query(q));
    }
}

/// A load cache shared by two spellings of the ledger (a cache filename with
/// no `{filename}`) reports the files by the path opened THIS time: the link's
/// entry is not served for the target, nor the target's for the link.
#[test]
fn test_query_cache_hit_reports_the_path_opened_this_time() {
    let l = layout();
    let cache = l.root.join("shared.cache");
    let first_filename = |entry: &Path| {
        let out = stdout_of(
            rledger()
                .env("BEANCOUNT_LOAD_CACHE_FILENAME", &cache)
                .args(["query", "-f", "csv"])
                .arg(entry)
                .arg("SELECT filename FROM postings LIMIT 1"),
        );
        out.lines().nth(1).unwrap_or_default().to_string()
    };
    // Through the symlinked directory: a ledger with errors is never cached,
    // so a clean one is used here.
    let clean = l.root.join("realdir/clean.beancount");
    std::fs::write(
        &clean,
        "2020-01-01 open Assets:A\n2020-01-02 * \"x\"\n  Assets:A  1 USD\n  Assets:A  -1 USD\n",
    )
    .unwrap();
    let via_link = l.root.join("dirlink/clean.beancount");
    let shown = |p: &Path| p.display().to_string();

    assert_eq!(first_filename(&via_link), shown(&via_link));
    assert!(cache.exists(), "the first query saved the cache");
    assert_eq!(
        first_filename(&clean),
        shown(&clean),
        "not the link's entry"
    );
    assert_eq!(
        first_filename(&via_link),
        shown(&via_link),
        "not the target's"
    );
    // And a hit for the same spelling is served as saved.
    assert_eq!(first_filename(&via_link), shown(&via_link));
}

/// Identity is still the symlinks' target: the same file included by its
/// physical path after its path through a symlinked directory is a duplicate
/// include, and a cycle closed through a symlink is a cycle; both are named by
/// the path that reached them.
#[test]
fn test_check_still_finds_duplicates_and_cycles_through_symlinks() {
    let l = layout();
    let main = l.root.join("dup.beancount");
    std::fs::write(
        &main,
        "include \"dirlink/back.beancount\"\ninclude \"realdir/back.beancount\"\n",
    )
    .unwrap();
    std::fs::write(
        l.root.join("realdir/back.beancount"),
        "include \"../duplink.beancount\"\n",
    )
    .unwrap();
    std::os::unix::fs::symlink(&main, l.root.join("duplink.beancount")).unwrap();
    let out = rledger()
        .args(["check", "--no-cache", "--format", "json"])
        .arg(&main)
        .output()
        .expect("spawn");
    assert!(!out.status.success());
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("check JSON");
    let messages: Vec<&str> = json["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .filter_map(|d| d["message"].as_str())
        .collect();
    let text = format!("{messages:#?}");
    assert!(
        messages.contains(
            &format!(
                "Duplicate filename parsed: \"{}\"",
                l.root.join("realdir/back.beancount").display()
            )
            .as_str()
        ),
        "the duplicate, named as reached: {text}"
    );
    assert!(
        messages.iter().any(|m| *m
            == format!(
                "Duplicate filename parsed: \"{}\" (include cycle: {} -> {} -> {})",
                l.root.join("duplink.beancount").display(),
                main.display(),
                l.root.join("dirlink/back.beancount").display(),
                l.root.join("duplink.beancount").display(),
            )),
        "the cycle, named as opened: {text}"
    );
}

/// `ag-rledger check`'s JSON envelope names the files as opened.
#[cfg(feature = "ag-rledger")]
#[test]
fn test_ag_rledger_check_names_the_opened_path() {
    let l = layout();
    let out = Command::new(env!("CARGO_BIN_EXE_ag-rledger"))
        .env_remove("BEANCOUNT_LOAD_CACHE_FILENAME")
        .args(["check", "--no-cache", "--format=json"])
        .arg(l.entry())
        .output()
        .expect("spawn ag-rledger");
    let json = String::from_utf8(out.stdout).expect("utf-8");
    serde_json::from_str::<serde_json::Value>(json.trim()).expect("envelope is JSON");
    l.assert_names_only_opened("ag-rledger check", &json);
}
