//! An `include` glob matches what beancount's matches (#3518).
//!
//! Beancount expands an include with Python's
//! `glob.glob(pattern, recursive=True)`: a wildcard matches a name that starts
//! with `.` only where the pattern spells that dot, and `**` neither matches
//! nor enters a hidden directory.

#![allow(clippy::expect_used)]

use std::path::PathBuf;

use rustledger_loader::match_include_glob;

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

fn paths(names: &[&str]) -> Vec<PathBuf> {
    names.iter().map(PathBuf::from).collect()
}

#[test]
fn test_match_include_glob_follows_python_glob() {
    for (pattern, expected) in CASES {
        let matched = match_include_glob(pattern, paths(FILES)).expect("a valid pattern");
        assert_eq!(matched, paths(expected), "{pattern}");
    }
}

/// A pattern that ends with a separator names directories, never a file.
#[test]
fn test_match_include_glob_of_directories_matches_no_file() {
    assert_eq!(match_include_glob("x/*/", paths(FILES)), Ok(Vec::new()));
}

/// The position in an error counts from the start of the pattern.
#[test]
fn test_match_include_glob_reports_an_invalid_pattern() {
    let error = match_include_glob("x/sub/[a", paths(FILES)).expect_err("an unclosed `[`");
    assert!(error.contains("position 6"), "{error}");
}
