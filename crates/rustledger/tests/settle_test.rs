//! `rledger settle` (experimental, #3399) on the fake fixture of
//! `rledger verify` (`tests/fixtures/verify/`), always on a copy in a
//! temporary directory: the dry run's diff pinned, `--write` linking exactly
//! the entries of the statements that settle, the all-or-nothing rule, the
//! refusal of a file changed since it was loaded, and the guarantee that the
//! dry run writes nothing.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::SystemTime;

fn fixture_dir() -> PathBuf {
    common::test_fixtures_dir().join("verify")
}

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("mkdir");
    for entry in std::fs::read_dir(from).expect("read dir") {
        let path = entry.expect("dir entry").path();
        let target = to.join(path.file_name().expect("name"));
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            std::fs::copy(&path, &target).expect("copy");
        }
    }
}

/// A copy of the fixture in a temporary directory, and its ledger file.
fn fixture_copy() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().expect("tempdir");
    copy_tree(&fixture_dir(), dir.path());
    let ledger = dir.path().join("ledger.beancount");
    (dir, ledger)
}

fn run(command: &str, ledger: &Path, args: &[&str]) -> Output {
    Command::new(common::rledger_binary())
        .arg(command)
        .arg(ledger)
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("run rledger {command}: {e}"))
}

/// stdout of a run expected to exit `code`.
fn stdout(output: &Output, code: i32) -> String {
    assert_eq!(
        output.status.code(),
        Some(code),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout.clone()).expect("utf-8 stdout")
}

/// Every file under `dir` with its bytes and modification time.
fn tree_state(dir: &Path) -> BTreeMap<PathBuf, (Vec<u8>, SystemTime)> {
    let mut out = BTreeMap::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for entry in std::fs::read_dir(&d).expect("read dir") {
            let path = entry.expect("dir entry").path();
            let meta = std::fs::metadata(&path).expect("metadata");
            if meta.is_dir() {
                stack.push(path);
            } else {
                out.insert(
                    path.clone(),
                    (
                        std::fs::read(&path).expect("read"),
                        meta.modified().expect("mtime"),
                    ),
                );
            }
        }
    }
    out
}

/// The verify JSON report of `ledger`.
fn verify_json(ledger: &Path) -> serde_json::Value {
    let output = run("verify", ledger, &["-f", "json"]);
    serde_json::from_slice(&output.stdout).expect("verify json")
}

/// `(link, ledger line)` for every entry each statement that would settle
/// settles and that does not carry its link yet, from verify's report.
fn to_link(report: &serde_json::Value) -> BTreeSet<(String, usize)> {
    let mut out = BTreeSet::new();
    for account in report["accounts"].as_array().expect("accounts") {
        for s in account["statements"].as_array().expect("statements") {
            if s["would_settle"] != true {
                continue;
            }
            let link = s["link"].as_str().expect("link").to_string();
            let matched = s["matched"]
                .as_array()
                .expect("matched")
                .iter()
                .map(|m| &m["entry"]);
            let by_sum = s["by_sum"].as_array().into_iter().flatten();
            for entry in matched.chain(by_sum) {
                let links = entry["links"].as_array().expect("links");
                if links.iter().any(|l| l == link.as_str()) {
                    continue;
                }
                let location = entry["location"].as_str().expect("location");
                let line = location
                    .rsplit(':')
                    .next()
                    .and_then(|l| l.parse().ok())
                    .expect("line");
                out.insert((link.clone(), line));
            }
        }
    }
    out
}

#[test]
fn test_settle_dry_run_diff() {
    let (_dir, ledger) = fixture_copy();
    let out = stdout(&run("settle", &ledger, &[]), 1);
    insta::assert_snapshot!("settle_dry_run", out);
}

#[test]
fn test_settle_dry_run_one_account() {
    let (_dir, ledger) = fixture_copy();
    let out = stdout(
        &run("settle", &ledger, &["--account", "Assets:Bank:Checking"]),
        0,
    );
    insta::assert_snapshot!("settle_dry_run_checking", out);
}

#[test]
fn test_settle_dry_run_writes_nothing() {
    let (dir, ledger) = fixture_copy();
    let before = tree_state(dir.path());
    for args in [
        vec![],
        vec!["--account", "Liabilities:Card:Cashback"],
        vec!["--statement", "statements/checking-2026-11.json"],
    ] {
        let output = Command::new(common::rledger_binary())
            .arg("settle")
            .arg(&ledger)
            .args(&args)
            .current_dir(dir.path())
            .output()
            .expect("run rledger settle");
        assert!(
            matches!(output.status.code(), Some(0 | 1)),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("Dry run: nothing written"),
            "{args:?}"
        );
    }
    assert_eq!(
        tree_state(dir.path()),
        before,
        "the dry run changed, created or removed a file"
    );
}

#[test]
fn test_settle_write_links_exactly_the_settled_entries() {
    let (dir, ledger) = fixture_copy();
    let original = std::fs::read_to_string(&ledger).expect("read");
    let check_before = run("check", &ledger, &["--no-cache"]);
    let report = verify_json(&ledger);
    let expected = to_link(&report);
    assert!(expected.len() > 10, "{expected:?}");

    let out = stdout(&run("settle", &ledger, &["--write"]), 1);
    assert!(out.contains("Wrote 27 link(s) in 1 file(s)."), "{out}");
    assert!(out.contains("every entry linked; no new error"), "{out}");

    // Exactly the expected header lines changed, each by its links only.
    let written = std::fs::read_to_string(&ledger).expect("read");
    let old: Vec<&str> = original.split_inclusive('\n').collect();
    let new: Vec<&str> = written.split_inclusive('\n').collect();
    assert_eq!(old.len(), new.len());
    let mut got: BTreeSet<(String, usize)> = BTreeSet::new();
    for (i, (o, n)) in old.iter().zip(&new).enumerate() {
        if o == n {
            continue;
        }
        let added = n
            .strip_prefix(o.trim_end_matches('\n'))
            .and_then(|rest| rest.strip_suffix('\n'))
            .unwrap_or_else(|| panic!("line {} changed beyond its end:\n{o}{n}", i + 1));
        for link in added.split(' ').filter(|t| !t.is_empty()) {
            let link = link.strip_prefix('^').expect("only links are added");
            got.insert((link.to_string(), i + 1));
        }
    }
    assert_eq!(got, expected);

    // verify now reports each of those statements' entries settled.
    let after = verify_json(&ledger);
    assert!(to_link(&after).is_empty());
    for account in after["accounts"].as_array().expect("accounts") {
        for s in account["statements"].as_array().expect("statements") {
            if s["would_settle"] == true {
                // Distinct entries: a multi-commodity entry is matched (or
                // summed) once per commodity.
                let entries: BTreeSet<&str> = s["matched"]
                    .as_array()
                    .expect("matched")
                    .iter()
                    .map(|m| &m["entry"])
                    .chain(s["by_sum"].as_array().into_iter().flatten())
                    .map(|e| e["location"].as_str().expect("location"))
                    .collect();
                assert_eq!(s["already_linked"], entries.len(), "{s}");
            }
        }
    }
    // The statements that would not settle are unchanged, as reported.
    let unsettled = |r: &serde_json::Value| -> Vec<serde_json::Value> {
        r["accounts"]
            .as_array()
            .expect("accounts")
            .iter()
            .flat_map(|a| a["statements"].as_array().expect("statements").clone())
            .filter(|s| s["would_settle"] == false)
            .collect()
    };
    assert_eq!(unsettled(&after), unsettled(&report));

    // `check` reports exactly what it reported before: no new error.
    let check_after = run("check", &ledger, &["--no-cache"]);
    assert_eq!(check_after.status.code(), check_before.status.code());
    assert_eq!(
        String::from_utf8_lossy(&check_after.stdout),
        String::from_utf8_lossy(&check_before.stdout)
    );

    // Idempotent: a second run has nothing to link and writes nothing.
    let state = tree_state(dir.path());
    let out = stdout(&run("settle", &ledger, &["--write"]), 1);
    assert!(out.contains("Nothing to link"), "{out}");
    assert_eq!(tree_state(dir.path()), state);
}

#[test]
fn test_settle_statement_that_would_not_settle_writes_nothing() {
    let (dir, ledger) = fixture_copy();
    let before = tree_state(dir.path());
    // One missing line and one extra entry: four lines match, but nothing
    // is linked.
    let out = stdout(
        &run(
            "settle",
            &ledger,
            &["--account", "Liabilities:Card:Travel", "--write"],
        ),
        1,
    );
    assert!(out.contains("would NOT settle"), "{out}");
    assert!(
        out.contains("Nothing to link: no statement in scope would settle."),
        "{out}"
    );
    assert_eq!(tree_state(dir.path()), before);
}

#[test]
fn test_settle_statement_flag_links_only_that_statement() {
    let (_dir, ledger) = fixture_copy();
    let original = std::fs::read_to_string(&ledger).expect("read");
    let statement = ledger
        .parent()
        .expect("dir")
        .join("statements/checking-2026-11.json");
    let out = stdout(
        &run(
            "settle",
            &ledger,
            &["--statement", statement.to_str().expect("utf-8"), "--write"],
        ),
        0,
    );
    assert!(
        out.contains("Settling ^stmt-checking-2026-11 only"),
        "{out}"
    );
    let written = std::fs::read_to_string(&ledger).expect("read");
    // The transfer to savings gets the checking link, not the savings one.
    assert_eq!(
        written.matches("^stmt-checking-2026-11").count(),
        original.matches("^stmt-checking-2026-11").count() + 3
    );
    assert_eq!(
        written.matches("^stmt-savings-2026-11").count(),
        original.matches("^stmt-savings-2026-11").count()
    );
    assert_eq!(
        written.matches("^stmt-cashback-2026-11").count(),
        original.matches("^stmt-cashback-2026-11").count()
    );
}

#[test]
fn test_settle_refuses_a_file_changed_since_it_was_loaded() {
    let (_dir, ledger) = fixture_copy();
    let args = rustledger::cmd::settle::Args {
        file: Some(ledger.clone()),
        account: Some("Assets:Bank:Checking".into()),
        statement: None,
        date_tolerance: 3,
        write: true,
        prune_feed_links: false,
    };
    let plan = rustledger::cmd::settle::plan(&args).expect("plan");
    assert!(plan.changes_files());
    // Someone edits the ledger between settle's load and its write.
    let edited = format!(
        "{}\n; edited meanwhile\n",
        std::fs::read_to_string(&ledger).expect("read")
    );
    std::fs::write(&ledger, &edited).expect("write");
    let err = rustledger::cmd::settle::apply(&plan).expect_err("must refuse");
    let message = format!("{err:#}");
    assert!(
        message.contains("changed on disk while the plan was being checked; nothing was written"),
        "{message}"
    );
    assert!(
        message.contains("settle did not add the links"),
        "{message}"
    );
    assert_eq!(std::fs::read_to_string(&ledger).expect("read"), edited);
}

#[test]
fn test_settle_reports_a_missing_closing_balance_to_add() {
    let (dir, ledger) = fixture_copy();
    let text = std::fs::read_to_string(&ledger).expect("read");
    let without = text.replace(
        "2026-12-01 balance Assets:Bank:Savings  5508.68 USD\n  rledger-statement: \"stmt-savings-2026-11\"\n",
        "",
    );
    assert_ne!(without, text);
    std::fs::write(&ledger, &without).expect("write");
    let before = tree_state(dir.path());
    let out = stdout(
        &run(
            "settle",
            &ledger,
            &["--account", "Assets:Bank:Savings", "--write"],
        ),
        1,
    );
    assert!(
        out.contains(
            "    to add:\n      2026-12-01 balance Assets:Bank:Savings  5508.68 USD\n        rledger-statement: \"stmt-savings-2026-11\"\n"
        ),
        "{out}"
    );
    assert_eq!(tree_state(dir.path()), before);
}

#[test]
fn test_settle_reports_a_missing_document_to_add() {
    let (dir, ledger) = fixture_copy();
    let text = std::fs::read_to_string(&ledger).expect("read");
    let without = text.replace(
        "2026-11-30 document Assets:Bank:Savings \"statements/savings-2026-11.json\" ^stmt-savings-2026-11\n  rledger-statement-start: 2026-11-01\n",
        "",
    );
    assert_ne!(without, text);
    std::fs::write(&ledger, &without).expect("write");
    let statement = dir.path().join("statements/savings-2026-11.json");
    let output = run(
        "settle",
        &ledger,
        &[
            "--statement",
            statement.to_str().expect("utf-8"),
            "--account",
            "Assets:Bank:Savings",
        ],
    );
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(
            "  2026-11-30 document Assets:Bank:Savings \"statements/savings-2026-11.json\" ^stmt-savings-2026-11\n    rledger-statement-start: 2026-11-01"
        ),
        "{stderr}"
    );
}

#[test]
fn test_settle_prune_feed_links_dry_run() {
    let (dir, ledger) = fixture_copy();
    let before = tree_state(dir.path());
    let out = stdout(
        &run(
            "settle",
            &ledger,
            &["--account", "Assets:Bank:Checking", "--prune-feed-links"],
        ),
        0,
    );
    insta::assert_snapshot!("settle_prune_dry_run_checking", out);
    assert_eq!(tree_state(dir.path()), before, "the dry run wrote");
}

#[test]
fn test_settle_prune_feed_links_write() {
    let (dir, ledger) = fixture_copy();
    let check_before = run("check", &ledger, &["--no-cache"]);
    let out = stdout(
        &run("settle", &ledger, &["--prune-feed-links", "--write"]),
        1,
    );
    assert!(out.contains(" feed link(s) in 1 file(s)."), "{out}");
    assert!(out.contains("the feed links gone; no new error"), "{out}");
    let written = std::fs::read_to_string(&ledger).expect("read");

    // Every statement that settles still does, with every entry linked.
    let after = verify_json(&ledger);
    assert!(to_link(&after).is_empty());
    for account in after["accounts"].as_array().expect("accounts") {
        for s in account["statements"].as_array().expect("statements") {
            if s["would_settle"] != true {
                continue;
            }
            for e in s["matched"]
                .as_array()
                .expect("matched")
                .iter()
                .map(|m| &m["entry"])
                .chain(s["by_sum"].as_array().into_iter().flatten())
            {
                // Every settled entry still carries its statement link.
                let link = s["link"].as_str().expect("link");
                assert!(
                    e["links"]
                        .as_array()
                        .expect("links")
                        .iter()
                        .any(|l| l.as_str() == Some(link)),
                    "{e}"
                );
            }
        }
    }
    // An entry of a statement that does not settle keeps its feed link.
    assert!(
        written.contains("\"Grand Hotel\" \"\" ^simplefin-"),
        "an unsettled entry lost its feed link"
    );
    // A settled card entry lost its feed link and kept its statement link.
    assert!(
        written.contains("2026-11-12 * \"Corner Grocer\" \"\" ^stmt-cashback-2026-11\n"),
        "{written}"
    );
    // A transfer settled on both sides lost both feed links.
    assert!(
        written.contains("\"Transfer to savings\" ^stmt-checking-2026-11 ^stmt-savings-2026-11\n"),
        "{written}"
    );
    // `check` reports exactly what it reported before.
    let check_after = run("check", &ledger, &["--no-cache"]);
    assert_eq!(
        String::from_utf8_lossy(&check_after.stdout),
        String::from_utf8_lossy(&check_before.stdout)
    );
    // Twice is once.
    let state = tree_state(dir.path());
    let out = stdout(
        &run("settle", &ledger, &["--prune-feed-links", "--write"]),
        1,
    );
    assert!(out.contains("Nothing to change"), "{out}");
    assert_eq!(tree_state(dir.path()), state);
}
