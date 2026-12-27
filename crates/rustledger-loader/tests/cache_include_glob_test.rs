//! A load cache entry is refused once an `include` glob it expanded matches
//! other files than it did (#3473).
//!
//! The entry's source hash covers only the files the load read, so a file
//! created afterwards under one of its globs changed none of them, and the hit
//! kept answering without it. Each test saves an entry the way `rledger`'s
//! `load_result_cached` does, changes the tree, and asks for the entry again.

#![allow(clippy::expect_used)]

use std::path::{Path, PathBuf};

use rustledger_loader::{
    CacheEntry, CacheEnv, CachedGlob, CachedOptions, Loader, load_cache_entry_in,
    save_cache_entry_in,
};

const MAIN: &str = "2024-01-01 open Assets:Cash
2024-01-01 open Expenses:Food
2024-01-01 open Equity:Opening

include \"tx/*.bean\"
";

const JAN: &str = "2024-01-02 * \"Deposit\"
  Assets:Cash        100.00 USD
  Equity:Opening
";

const FEB: &str = "2024-02-01 * \"Lunch\"
  Assets:Cash        -10.00 USD
  Expenses:Food
";

/// Write `files` (relative path, text) under `root`, creating directories.
fn write_tree(root: &Path, files: &[(&str, &str)]) {
    for (name, text) in files {
        let path = root.join(name);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, text).expect("write");
    }
}

/// Load `main` fresh and save its cache entry under `env`, as `rledger`
/// does; returns the number of transactions the load read.
fn load_and_save(main: &Path, env: &CacheEnv) -> usize {
    let cold = Loader::new().load(main).expect("loads");
    assert!(cold.errors.is_empty(), "{:?}", cold.errors);
    let entry = CacheEntry {
        directives: cold.directives.clone(),
        options: CachedOptions::from(&cold.options),
        plugins: Vec::new(),
        files: cold
            .source_map
            .files()
            .iter()
            .map(|f| f.opened_path.to_string_lossy().into_owned())
            .collect(),
        includes: cold.source_map.include_lists(),
        globs: cold
            .source_map
            .include_globs()
            .iter()
            .map(CachedGlob::from)
            .collect(),
    };
    save_cache_entry_in(main, &entry, env).expect("save");
    transactions(&entry)
}

fn transactions(entry: &CacheEntry) -> usize {
    entry
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count()
}

/// A temp dir holding the issue's ledger: `main.bean` including `tx/*.bean`,
/// which matches `tx/jan.bean`.
fn issue_ledger() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(dir.path(), &[("main.bean", MAIN), ("tx/jan.bean", JAN)]);
    let main = dir.path().join("main.bean");
    (dir, main)
}

#[test]
fn test_cache_unchanged_glob_still_hits() {
    let (_dir, main) = issue_ledger();
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&main, &env), 1);
    let hit = load_cache_entry_in(&main, &env).expect("an unchanged tree hits");
    assert_eq!(transactions(&hit), 1);
    assert_eq!(hit.globs.len(), 1, "the root's glob is recorded");
    assert_eq!(hit.globs[0].matches.len(), 1);
}

/// The issue: a file added under the glob after the cache was written.
#[test]
fn test_cache_new_file_matching_glob_misses() {
    let (dir, main) = issue_ledger();
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&main, &env), 1);

    write_tree(dir.path(), &[("tx/feb.bean", FEB)]);
    assert!(
        load_cache_entry_in(&main, &env).is_none(),
        "a file added under `tx/*.bean` must invalidate the cache"
    );
    // The fresh load that follows reads it, and its entry hits again.
    assert_eq!(load_and_save(&main, &env), 2);
    let hit = load_cache_entry_in(&main, &env).expect("hit after the re-save");
    assert_eq!(transactions(&hit), 2);
}

/// A file the glob does not match changes nothing the load reads.
#[test]
fn test_cache_new_file_not_matching_glob_still_hits() {
    let (dir, main) = issue_ledger();
    let env = CacheEnv::default();
    load_and_save(&main, &env);

    write_tree(dir.path(), &[("tx/notes.txt", "not a ledger\n")]);
    assert!(load_cache_entry_in(&main, &env).is_some());
}

#[test]
fn test_cache_removed_glob_match_misses() {
    let (dir, main) = issue_ledger();
    write_tree(dir.path(), &[("tx/feb.bean", FEB)]);
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&main, &env), 2);

    std::fs::remove_file(dir.path().join("tx/feb.bean")).expect("remove");
    assert!(load_cache_entry_in(&main, &env).is_none());
}

#[test]
fn test_cache_renamed_glob_match_misses() {
    let (dir, main) = issue_ledger();
    let env = CacheEnv::default();
    load_and_save(&main, &env);

    // Renamed within the glob: same content, another name.
    std::fs::rename(
        dir.path().join("tx/jan.bean"),
        dir.path().join("tx/01.bean"),
    )
    .expect("rename");
    assert!(load_cache_entry_in(&main, &env).is_none());
}

/// A glob in an included file, not the root.
#[test]
fn test_cache_new_file_matching_nested_glob_misses() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(
        dir.path(),
        &[
            (
                "main.bean",
                "2024-01-01 open Assets:Cash\n2024-01-01 open Expenses:Food\n\
                 2024-01-01 open Equity:Opening\ninclude \"years/2024.bean\"\n",
            ),
            ("years/2024.bean", "include \"months/*.bean\"\n"),
            ("years/months/jan.bean", JAN),
        ],
    );
    let main = dir.path().join("main.bean");
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&main, &env), 1);
    assert!(load_cache_entry_in(&main, &env).is_some());

    write_tree(dir.path(), &[("years/months/feb.bean", FEB)]);
    assert!(
        load_cache_entry_in(&main, &env).is_none(),
        "a file added under an included file's glob must invalidate the cache"
    );
}

/// A recursive glob: a file added in a new subdirectory.
#[test]
fn test_cache_new_file_in_new_subdirectory_of_recursive_glob_misses() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(
        dir.path(),
        &[
            ("main.bean", &MAIN.replace("tx/*.bean", "tx/**/*.bean")),
            ("tx/2024/jan.bean", JAN),
        ],
    );
    let main = dir.path().join("main.bean");
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&main, &env), 1);

    write_tree(dir.path(), &[("tx/2025/feb.bean", FEB)]);
    assert!(load_cache_entry_in(&main, &env).is_none());
}

/// The ledger opened through a symlink: its glob resolves next to the LINK
/// (#2635), and a file added there is a miss.
#[cfg(unix)]
#[test]
fn test_cache_new_file_matching_glob_next_to_symlinked_ledger_misses() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(
        dir.path(),
        &[("real/main.bean", MAIN), ("book/tx/jan.bean", JAN)],
    );
    let link = dir.path().join("book/main.bean");
    std::os::unix::fs::symlink(dir.path().join("real/main.bean"), &link).expect("symlink");
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&link, &env), 1);
    assert!(load_cache_entry_in(&link, &env).is_some());

    // Next to the target: not what the glob reads, still a hit.
    write_tree(dir.path(), &[("real/tx/feb.bean", FEB)]);
    assert!(load_cache_entry_in(&link, &env).is_some());

    write_tree(dir.path(), &[("book/tx/feb.bean", FEB)]);
    assert!(load_cache_entry_in(&link, &env).is_none());
}

/// A hidden file added under the glob (#3518) is not one the glob matches:
/// the warm load still hits and does not read it, as a fresh load would not.
/// Under the old expansion it was matched, so it would have been a miss and
/// then loaded; a v98 entry that already served one is refused by the
/// `CACHE_VERSION` bump.
#[test]
fn test_cache_new_hidden_file_under_glob_still_hits_without_it() {
    let (dir, main) = issue_ledger();
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&main, &env), 1);

    write_tree(dir.path(), &[("tx/.feb.bean", FEB), ("tx/._jan.bean", JAN)]);
    let hit = load_cache_entry_in(&main, &env).expect("a hidden file changes nothing");
    assert_eq!(transactions(&hit), 1);
    assert_eq!(hit.globs[0].matches.len(), 1);
    // And the fresh load agrees: it does not read the hidden files either.
    assert_eq!(load_and_save(&main, &env), 1);
}

/// The same under `**`: a hidden directory with a file in it changes nothing.
#[test]
fn test_cache_new_file_in_hidden_directory_under_recursive_glob_still_hits() {
    let dir = tempfile::tempdir().expect("tempdir");
    write_tree(
        dir.path(),
        &[
            ("main.bean", &MAIN.replace("tx/*.bean", "tx/**/*.bean")),
            ("tx/2024/jan.bean", JAN),
        ],
    );
    let main = dir.path().join("main.bean");
    let env = CacheEnv::default();
    assert_eq!(load_and_save(&main, &env), 1);

    write_tree(dir.path(), &[("tx/.trash/feb.bean", FEB)]);
    let hit = load_cache_entry_in(&main, &env).expect("a hidden directory changes nothing");
    assert_eq!(transactions(&hit), 1);
}
