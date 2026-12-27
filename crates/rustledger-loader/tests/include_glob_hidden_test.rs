//! An include wildcard skips hidden files and directories, as beancount's
//! `glob.glob(pattern, recursive=True)` does (#3518).
//!
//! The cases are the ones checked against bean-query 3.2.3 (the table in the
//! PR that fixed #3518). The parity guard runs every one through the disk
//! backend and the in-memory one, which expand and match with the same
//! `IncludePattern`, and fails on the first pattern where they disagree.

#![allow(clippy::expect_used)]

use std::path::{Path, PathBuf};

use rustledger_loader::{DiskFileSystem, FileSystem, Loader, VirtualFileSystem};

/// The tree every case runs over: a visible file and hidden ones next to it,
/// a hidden directory, hidden files and directories at depth, and a
/// literally-named hidden directory at the top.
const TREE: &[&str] = &[
    "x/a.beancount",
    "x/.hidden.beancount",
    "x/._a.beancount",
    "x/.h.beancount",
    "x/xh.beancount",
    "x/sub/b.beancount",
    "x/sub/.c.beancount",
    "x/sub/.deep/e.beancount",
    "x/.git/d.beancount",
    ".hidden/f.beancount",
    ".hidden/.g.beancount",
];

/// Each pattern with what bean-query 3.2.3 loads for it.
const CASES: &[(&str, &[&str])] = &[
    ("x/*.beancount", &["x/a.beancount", "x/xh.beancount"]),
    (
        "x/.*.beancount",
        &["x/.h.beancount", "x/._a.beancount", "x/.hidden.beancount"],
    ),
    (
        "x/**/*.beancount",
        &["x/a.beancount", "x/sub/b.beancount", "x/xh.beancount"],
    ),
    (
        "x/**/.*.beancount",
        &[
            "x/.h.beancount",
            "x/._a.beancount",
            "x/.hidden.beancount",
            "x/sub/.c.beancount",
        ],
    ),
    (".hidden/*.beancount", &[".hidden/f.beancount"]),
    (".hidden/.*.beancount", &[".hidden/.g.beancount"]),
    ("x/?h.beancount", &["x/xh.beancount"]),
    ("x/[.x]h.beancount", &["x/xh.beancount"]),
    ("x/._*.beancount", &["x/._a.beancount"]),
    ("x/*/*.beancount", &["x/sub/b.beancount"]),
    ("x/.*/*.beancount", &["x/.git/d.beancount"]),
    ("*/a.beancount", &["x/a.beancount"]),
];

fn write_tree(root: &Path, files: &[&str]) {
    for name in files {
        let path = root.join(name);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(&path, transaction(name)).expect("write");
    }
}

/// One transaction narrated with the file's name, so a load shows which
/// files it read.
fn transaction(name: &str) -> String {
    format!("2024-01-15 * \"{name}\"\n  Assets:Bank  100 USD\n  Income:Salary\n")
}

/// `path` relative to `root`, with `/` separators.
fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .expect("under the root")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

fn sorted(mut v: Vec<String>) -> Vec<String> {
    v.sort();
    v
}

/// What each backend's `glob` returns for every case, against what
/// bean-query loads.
#[test]
fn test_glob_disk_and_virtual_filesystems_agree_with_beancount() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(dir.path(), TREE);
    let vfs = VirtualFileSystem::from_files(TREE.iter().map(|name| (*name, transaction(name))));

    for (pattern, expected) in CASES {
        let expected = sorted(expected.iter().map(|s| (*s).to_string()).collect());
        let on_disk = DiskFileSystem
            .glob(&dir.path().join(pattern).to_string_lossy())
            .expect("valid pattern");
        let on_disk = sorted(on_disk.iter().map(|p| relative(dir.path(), p)).collect());
        let in_memory = vfs.glob(pattern).expect("valid pattern");
        let in_memory = sorted(
            in_memory
                .iter()
                .map(|p| p.to_string_lossy().into_owned())
                .collect(),
        );
        assert_eq!(on_disk, expected, "disk, {pattern}");
        assert_eq!(in_memory, expected, "in memory, {pattern}");
    }
}

/// The narrations of the transactions a load booked, sorted.
fn loaded(result: &rustledger_loader::LoadResult) -> Vec<String> {
    let mut names: Vec<String> = result
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            rustledger_core::Directive::Transaction(t) => Some(t.narration.to_string()),
            _ => None,
        })
        .collect();
    names.sort();
    names
}

const MAIN: &str = "2024-01-01 open Assets:Bank USD\n2024-01-01 open Income:Salary USD\n";

/// The issue's ledger on disk: `include "x/*.beancount"` books `x/a.beancount`
/// and not `x/.hidden.beancount`.
#[test]
fn test_load_wildcard_include_skips_hidden_file_on_disk() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(dir.path(), &["x/a.beancount", "x/.hidden.beancount"]);
    let main = dir.path().join("main.beancount");
    std::fs::write(&main, format!("{MAIN}include \"x/*.beancount\"\n")).expect("main");

    let result = Loader::new().load(&main).expect("loads");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    assert_eq!(loaded(&result), ["x/a.beancount"]);
}

/// `.*` names the hidden file, as it does in beancount.
#[test]
fn test_load_dot_wildcard_include_loads_hidden_file_on_disk() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(dir.path(), &["x/a.beancount", "x/.hidden.beancount"]);
    let main = dir.path().join("main.beancount");
    std::fs::write(&main, format!("{MAIN}include \"x/.*.beancount\"\n")).expect("main");

    let result = Loader::new().load(&main).expect("loads");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    assert_eq!(loaded(&result), ["x/.hidden.beancount"]);
}

/// A wildcard that matches only hidden files matches nothing, which is the
/// "does not match any files" error, as in beancount.
#[test]
fn test_load_wildcard_matching_only_hidden_files_reports_no_match() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(dir.path(), &["x/.hidden.beancount"]);
    let main = dir.path().join("main.beancount");
    std::fs::write(&main, format!("{MAIN}include \"x/*.beancount\"\n")).expect("main");

    let result = Loader::new().load(&main).expect("loads");
    assert!(
        result
            .errors
            .iter()
            .any(|e| matches!(e, rustledger_loader::LoadError::GlobNoMatch { .. })),
        "{:?}",
        result.errors
    );
}

/// `**` does not descend into a hidden directory, and the in-memory backend
/// loads what the disk one does.
#[test]
fn test_load_recursive_include_skips_hidden_directories_on_both_backends() {
    let files = ["x/a.beancount", "x/.git/d.beancount", "x/sub/.c.beancount"];
    let main_text = format!("{MAIN}include \"x/**/*.beancount\"\n");

    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(dir.path(), &files);
    let main = dir.path().join("main.beancount");
    std::fs::write(&main, &main_text).expect("main");
    let on_disk = Loader::new().load(&main).expect("loads");
    assert!(on_disk.errors.is_empty(), "{:?}", on_disk.errors);

    let mut vfs = VirtualFileSystem::from_files(files.iter().map(|n| (*n, transaction(n))));
    vfs.add_file("main.beancount", main_text);
    let in_memory = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(&PathBuf::from("main.beancount"))
        .expect("loads");
    assert!(in_memory.errors.is_empty(), "{:?}", in_memory.errors);

    assert_eq!(loaded(&on_disk), ["x/a.beancount"]);
    assert_eq!(loaded(&in_memory), loaded(&on_disk));
}
