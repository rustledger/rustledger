//! An `include` glob matches what beancount's matches (#3518).
//!
//! Beancount expands an include with Python's
//! `glob.glob(pattern, recursive=True)`: a wildcard matches a name that starts
//! with `.` only where the pattern spells that dot, and `**` neither matches
//! nor enters a hidden directory.

#![allow(clippy::expect_used)]

use std::path::{Path, PathBuf};

use rustledger_loader::{
    DiskFileSystem, FileSystem, GlobCase, Loader, VirtualFileSystem, match_include_glob,
};

const FILES: &[&str] = &[
    "outside.beancount",
    "x/a.beancount",
    "x/.hidden.beancount",
    "x/._a.beancount",
    "x/notes.txt",
    "x/sub/b.beancount",
    "x/sub/.c.beancount",
    "x/sub/deep/d.beancount",
    "x/sub/.old/e.beancount",
    "x/.git/f.beancount",
    "x/.git/.g.beancount",
    "x/.git/refs/h.beancount",
];

/// Pattern, and the files of [`FILES`] that Python's `glob.glob` returns.
const CASES: &[(&str, &[&str])] = &[
    ("x/*.beancount", &["x/a.beancount"]),
    ("x/?a.beancount", &[]),
    ("x/?_a.beancount", &[]),
    ("x/[.]hidden.beancount", &[]),
    ("x/[!a]*.beancount", &[]),
    // The pattern spells the dot.
    (
        "x/.*.beancount",
        &["x/._a.beancount", "x/.hidden.beancount"],
    ),
    ("x/._*.beancount", &["x/._a.beancount"]),
    ("x/.?idden.beancount", &["x/.hidden.beancount"]),
    // One name per wildcard: `*` stops at a separator.
    ("x/*/*.beancount", &["x/sub/b.beancount"]),
    ("*/a.beancount", &["x/a.beancount"]),
    (
        "x/**/*.beancount",
        &[
            "x/a.beancount",
            "x/sub/b.beancount",
            "x/sub/deep/d.beancount",
        ],
    ),
    (
        "x/**/.*.beancount",
        &[
            "x/._a.beancount",
            "x/.hidden.beancount",
            "x/sub/.c.beancount",
        ],
    ),
    // `**` as the last part matches files at every depth.
    (
        "x/**",
        &[
            "x/a.beancount",
            "x/notes.txt",
            "x/sub/b.beancount",
            "x/sub/deep/d.beancount",
        ],
    ),
    (
        "**/sub/**",
        &["x/sub/b.beancount", "x/sub/deep/d.beancount"],
    ),
    // A hidden name without a wildcard names that directory.
    ("x/.git/*.beancount", &["x/.git/f.beancount"]),
    (
        "x/.git/**/*.beancount",
        &["x/.git/f.beancount", "x/.git/refs/h.beancount"],
    ),
    ("x/**/.old/*.beancount", &["x/sub/.old/e.beancount"]),
    // `.*` matches `.git`, and neither `.` nor `..`.
    ("x/.*/*.beancount", &["x/.git/f.beancount"]),
    ("x/./*.beancount", &["x/a.beancount"]),
];

const SALARY: &str = "2024-01-15 * \"Salary\"
  Assets:Bank     100 USD
  Income:Salary  -100 USD
";

/// The files of the issue, without the accounts.
const ISSUE: [(&str, &str); 3] = [
    ("main.beancount", "include \"x/*.beancount\"\n"),
    ("x/a.beancount", SALARY),
    ("x/.hidden.beancount", SALARY),
];

fn paths(names: &[&str]) -> Vec<PathBuf> {
    names.iter().map(PathBuf::from).collect()
}

#[test]
fn test_match_include_glob_follows_python_glob() {
    for (pattern, expected) in CASES {
        let matched = match_include_glob(pattern, paths(FILES), GlobCase::Sensitive)
            .expect("a valid pattern");
        assert_eq!(matched, paths(expected), "{pattern}");
    }
}

/// A pattern that ends with a separator names directories, never a file.
#[test]
fn test_match_include_glob_of_directories_matches_no_file() {
    assert_eq!(
        match_include_glob("x/*/", paths(FILES), GlobCase::Sensitive),
        Ok(Vec::new())
    );
}

/// The position in an error counts from the start of the pattern.
#[test]
fn test_match_include_glob_reports_an_invalid_pattern() {
    let error = match_include_glob("x/sub/[a", paths(FILES), GlobCase::Sensitive)
        .expect_err("an unclosed `[`");
    assert!(error.contains("position 6"), "{error}");
}

/// Files whose names differ from the patterns of [`CASE_CASES`] in case only.
const CASE_FILES: &[&str] = &[
    "x/a.beancount",
    "x/B.Beancount",
    "x/.h.beancount",
    "x/sub/c.BEANCOUNT",
];

/// Pattern, and the files of [`CASE_FILES`] that Python's `glob.glob` returns
/// on POSIX, where `os.path.normcase` leaves names as they are, and on
/// Windows, where it lower-cases name and pattern (#3526).
#[allow(clippy::type_complexity)]
const CASE_CASES: &[(&str, &[&str], &[&str])] = &[
    (
        "x/*.beancount",
        &["x/a.beancount"],
        &["x/B.Beancount", "x/a.beancount"],
    ),
    ("x/*.BEANCOUNT", &[], &["x/B.Beancount", "x/a.beancount"]),
    (
        "x/[a-b]*",
        &["x/a.beancount"],
        &["x/B.Beancount", "x/a.beancount"],
    ),
    ("x/[!a]*", &["x/B.Beancount"], &["x/B.Beancount"]),
    // Case does not make a name hidden or not.
    ("x/.*.BEANCOUNT", &[], &["x/.h.beancount"]),
    (
        "x/**/*.beancount",
        &["x/a.beancount"],
        &["x/B.Beancount", "x/a.beancount", "x/sub/c.BEANCOUNT"],
    ),
];

/// The rule's both ways with letter case, for paths as text: on Windows a
/// part without a wildcard names the file of any case too, as the
/// filesystem's `os.path.lexists` finds it there.
#[test]
fn test_match_include_glob_follows_python_glob_on_case() {
    for (pattern, posix, windows) in CASE_CASES {
        let glob = |case| match_include_glob(pattern, paths(CASE_FILES), case);
        assert_eq!(glob(GlobCase::Sensitive), Ok(paths(posix)), "{pattern}");
        assert_eq!(glob(GlobCase::Insensitive), Ok(paths(windows)), "{pattern}");
    }
    let glob = |case| match_include_glob("X/SUB/*", paths(CASE_FILES), case);
    assert_eq!(glob(GlobCase::Sensitive), Ok(Vec::new()));
    assert_eq!(
        glob(GlobCase::Insensitive),
        Ok(paths(&["x/sub/c.BEANCOUNT"]))
    );
}

/// On disk, case counts except on Windows, as in beancount there. The
/// patterns differ from the files in their wildcard parts only, which the
/// walk compares, not the filesystem. The Windows side runs in CI's
/// `LSP (windows-latest)` job, through the LSP's include links.
#[test]
fn test_disk_glob_minds_case_except_on_windows() {
    let dir = tempfile::tempdir().expect("tempdir");
    for name in CASE_FILES {
        let path = dir.path().join(name);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, "").expect("write");
    }
    for (pattern, posix, windows) in CASE_CASES {
        let mut matched = disk_glob(dir.path(), pattern);
        matched.retain(|path| path.is_file());
        let expected = if cfg!(windows) { windows } else { posix };
        assert_eq!(matched, under(dir.path(), expected), "{pattern}");
    }
}

/// A temp dir holding [`FILES`], all empty.
fn tree() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    for name in FILES {
        let path = dir.path().join(name);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, "").expect("write");
    }
    dir
}

/// What the disk backend gives for `pattern` under `root`.
fn disk_glob(root: &Path, pattern: &str) -> Vec<PathBuf> {
    DiskFileSystem
        .glob(&root.join(pattern).to_string_lossy())
        .expect("a valid pattern")
}

fn under(root: &Path, names: &[&str]) -> Vec<PathBuf> {
    names.iter().map(|name| root.join(name)).collect()
}

#[test]
fn test_disk_glob_follows_python_glob() {
    let dir = tree();
    for (pattern, expected) in CASES {
        let mut matched = disk_glob(dir.path(), pattern);
        matched.retain(|path| path.is_file());
        assert_eq!(matched, under(dir.path(), expected), "{pattern}");
    }
}

/// Directories match as in Python, and a pattern that ends with a separator
/// matches nothing else.
#[test]
fn test_disk_glob_matches_directories() {
    let dir = tree();
    let glob = |pattern| disk_glob(dir.path(), pattern);
    assert_eq!(
        glob("x/**"),
        under(
            dir.path(),
            &[
                "x",
                "x/a.beancount",
                "x/notes.txt",
                "x/sub",
                "x/sub/b.beancount",
                "x/sub/deep",
                "x/sub/deep/d.beancount",
            ]
        )
    );
    assert_eq!(glob("x/*/"), under(dir.path(), &["x/sub"]));
}

/// A file that `**` reaches in two ways is matched once.
#[test]
fn test_disk_glob_matches_a_file_once() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::create_dir_all(dir.path().join("a/a")).expect("mkdir");
    std::fs::write(dir.path().join("a/a/b.beancount"), "").expect("write");
    assert_eq!(
        disk_glob(dir.path(), "**/a/**/*.beancount"),
        under(dir.path(), &["a/a/b.beancount"])
    );
}

/// `**` follows a symlink to a directory, as in Python, and a loop of them
/// ends.
#[cfg(unix)]
#[test]
fn test_disk_glob_follows_symlinks_and_ends() {
    let dir = tempfile::tempdir().expect("tempdir");
    let x = dir.path().join("x");
    std::fs::create_dir_all(dir.path().join("other")).expect("mkdir");
    std::fs::create_dir(&x).expect("mkdir");
    std::fs::write(dir.path().join("other/a.beancount"), "").expect("write");
    std::os::unix::fs::symlink("../other", x.join("link")).expect("symlink");
    assert_eq!(
        disk_glob(dir.path(), "x/**/*.beancount"),
        under(dir.path(), &["x/link/a.beancount"])
    );

    std::os::unix::fs::symlink(".", x.join("loop")).expect("symlink");
    let matched = disk_glob(dir.path(), "x/**/*.beancount");
    assert!(matched.contains(&x.join("loop/link/a.beancount")));
    let real = dir.path().join("other/a.beancount").canonicalize();
    let real = real.expect("canonicalize");
    assert!(
        matched
            .iter()
            .all(|path| path.canonicalize().is_ok_and(|path| path == real))
    );
}

/// The in-memory files as the disk gives them.
#[test]
fn test_virtual_glob_follows_python_glob() {
    let vfs = VirtualFileSystem::from_files(FILES.iter().map(|name| (*name, "")));
    for (pattern, expected) in CASES {
        let matched = vfs.glob(pattern).expect("a valid pattern");
        assert_eq!(matched, paths(expected), "{pattern}");
    }
}

/// The issue's ledger: the transaction in the hidden copy is not booked.
#[test]
fn test_load_leaves_out_a_hidden_file_under_an_include_glob() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::create_dir(dir.path().join("x")).expect("mkdir");
    for (name, text) in ISSUE {
        std::fs::write(dir.path().join(name), text).expect("write");
    }
    let result = Loader::new()
        .load(&dir.path().join("main.beancount"))
        .expect("loads");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    assert_eq!(result.directives.len(), 1);
}

/// The same ledger loaded from memory.
#[test]
fn test_load_from_memory_leaves_out_a_hidden_file_under_an_include_glob() {
    let result = Loader::new()
        .with_filesystem(Box::new(VirtualFileSystem::from_files(ISSUE)))
        .load(Path::new("main.beancount"))
        .expect("loads");
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    assert_eq!(result.directives.len(), 1);
}

/// `..` and a leading `/` before the first wildcard name in memory the files
/// they name on disk, as they do in an include without a wildcard.
#[test]
fn test_load_glob_with_parent_directory_agrees_on_disk_and_in_memory() {
    const FILES: [(&str, &str); 4] = [
        ("main.beancount", "include \"sub/index.beancount\"\n"),
        ("sub/index.beancount", "include \"../x/*.beancount\"\n"),
        ("x/a.beancount", SALARY),
        ("x/.hidden.beancount", SALARY),
    ];
    let dir = tempfile::tempdir().expect("tempdir");
    for (name, text) in FILES {
        let path = dir.path().join(name);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, text).expect("write");
    }
    let disk = Loader::new()
        .load(&dir.path().join("main.beancount"))
        .expect("loads");
    let memory = Loader::new()
        .with_filesystem(Box::new(VirtualFileSystem::from_files(FILES)))
        .load(Path::new("main.beancount"))
        .expect("loads");
    for result in [disk, memory] {
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        assert_eq!(result.directives.len(), 1);
    }

    let vfs = VirtualFileSystem::from_files(FILES);
    for pattern in ["sub/../x/*.beancount", "./x/*.beancount", "/x/*.beancount"] {
        assert_eq!(
            vfs.glob(pattern),
            Ok(paths(&["x/a.beancount"])),
            "{pattern}"
        );
    }
}
