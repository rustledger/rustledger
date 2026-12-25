//! A cache file is written whole or not at all, and a damaged one is refused.
//!
//! `save_cache_entry_in` writes under a temporary name and renames the
//! finished file into place, so no reader ever sees a partial cache. A file
//! damaged some other way (cut short by a crash before its pages reached the
//! disk, zeroed, or with a corrupted header) must read as a cache miss, never
//! as data and never as a crash, and the next save must replace it.
//!
//! Each test writes only under its own temporary directory, and the cache
//! settings are injected (`CacheEnv::default()`), never read from the process
//! environment.

#![cfg(feature = "cache")]

use rustledger_loader::{
    CacheEntry, CacheEnv, CachedOptions, Loader, cache_path_in, load_cache_entry_in,
    save_cache_entry_in,
};
use std::fs;
use std::path::{Path, PathBuf};

/// The header in front of the archive: magic, version, hash, length.
const HEADER_SIZE: usize = 8 + 4 + 32 + 8;

/// A ledger with enough directives that its archive spans many pages of
/// metadata, postings, costs and prices, written into `dir`.
fn write_ledger(dir: &Path) -> PathBuf {
    let mut text = String::from(
        "option \"operating_currency\" \"USD\"\n\
         2020-01-01 open Assets:Bank USD\n\
         2020-01-01 open Assets:Stock\n\
         2020-01-01 open Expenses:Food USD\n",
    );
    for i in 0..300 {
        let day = 1 + i % 28;
        text.push_str(&format!(
            "2020-02-{day:02} * \"Payee {i}\" \"narration {i}\" #tag{} ^link{i}\n  \
             note: \"metadata {i}\"\n  \
             Expenses:Food  {i}.25 USD\n  \
             Assets:Bank\n\
             2020-02-{day:02} * \"buy\"\n  \
             Assets:Stock  1 HOOL {{{i}.50 USD}} @ {i}.75 USD\n  \
             Assets:Bank\n",
            i % 7,
        ));
    }
    let file = dir.join("main.beancount");
    fs::write(&file, text).expect("write ledger");
    file
}

/// The entry `rledger` would cache for `file`.
fn cache_entry(file: &Path) -> CacheEntry {
    let loaded = Loader::new().load(file).expect("load");
    assert!(loaded.errors.is_empty(), "{:?}", loaded.errors);
    CacheEntry {
        directives: loaded.directives,
        options: CachedOptions::from(&loaded.options),
        plugins: Vec::new(),
        files: vec![file.to_string_lossy().into_owned()],
        includes: Vec::new(),
        globs: Vec::new(),
    }
}

/// Save `entry` for `file` and return the bytes of the cache file written.
fn save(file: &Path, entry: &CacheEntry) -> Vec<u8> {
    save_cache_entry_in(file, entry, &CacheEnv::default()).expect("save");
    fs::read(cache_path_in(file, &CacheEnv::default())).expect("read cache")
}

/// Whether the cache for `file` loads, and if so that it holds `entry`'s
/// directives.
fn loads(file: &Path, entry: &CacheEntry) -> bool {
    match load_cache_entry_in(file, &CacheEnv::default()) {
        Some(back) => {
            assert_eq!(
                back.directives, entry.directives,
                "a hit must hold the saved directives"
            );
            true
        }
        None => false,
    }
}

/// Write `bytes` as the cache file for `file`, keeping its modification time
/// out of the picture: the hash covers the source files, not the cache.
fn put_cache(file: &Path, bytes: &[u8]) {
    fs::write(cache_path_in(file, &CacheEnv::default()), bytes).expect("write cache");
}

/// The names in `dir` other than the ledger and its cache: any temporary file
/// a save left behind.
fn stray_files(dir: &Path, file: &Path) -> Vec<String> {
    let cache = cache_path_in(file, &CacheEnv::default());
    fs::read_dir(dir)
        .expect("read dir")
        .map(|e| e.expect("dir entry").path())
        .filter(|p| p != file && *p != cache)
        .map(|p| p.display().to_string())
        .collect()
}

#[test]
fn test_load_cache_entry_truncated_file_is_rejected_and_rebuilt() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = write_ledger(dir.path());
    let entry = cache_entry(&file);
    let full = save(&file, &entry);
    assert!(
        full.len() > HEADER_SIZE + 4096,
        "archive spans several pages"
    );
    assert!(loads(&file, &entry), "the complete file is a hit");

    // Every cut: none of the file, part of the header, the header alone, and
    // the archive cut short anywhere, down to its final byte.
    let data_len = full.len() - HEADER_SIZE;
    let cuts = [
        0,
        1,
        HEADER_SIZE / 2,
        HEADER_SIZE - 1,
        HEADER_SIZE,
        HEADER_SIZE + 1,
        HEADER_SIZE + data_len / 3,
        HEADER_SIZE + data_len / 2,
        full.len() - 4096,
        full.len() - 8,
        full.len() - 1,
    ];
    for cut in cuts {
        put_cache(&file, &full[..cut]);
        assert!(
            !loads(&file, &entry),
            "a file cut to {cut} of {} bytes must be refused",
            full.len()
        );
    }

    // A trailing byte is damage as well: the header's length no longer
    // describes the file.
    let mut longer = full.clone();
    longer.push(0);
    put_cache(&file, &longer);
    assert!(
        !loads(&file, &entry),
        "a file with bytes past its archive must be refused"
    );

    // The next save replaces the damaged file with a whole one.
    let rebuilt = save(&file, &entry);
    assert_eq!(
        rebuilt, full,
        "the rebuilt cache is the original, byte for byte"
    );
    assert!(loads(&file, &entry), "the rebuilt cache is a hit");
}

#[test]
fn test_load_cache_entry_corrupted_file_is_rejected() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = write_ledger(dir.path());
    let entry = cache_entry(&file);
    let full = save(&file, &entry);
    let data_len = (full.len() - HEADER_SIZE) as u64;

    // A header length that disagrees with the file, in either direction, or
    // that is absurd. A huge one used to size an allocation and crash.
    for bad_len in [
        0,
        data_len - 1,
        data_len + 1,
        u64::MAX / 2,
        u64::MAX - HEADER_SIZE as u64 + 1,
        u64::MAX,
    ] {
        let mut bytes = full.clone();
        bytes[44..52].copy_from_slice(&bad_len.to_le_bytes());
        put_cache(&file, &bytes);
        assert!(
            !loads(&file, &entry),
            "header length {bad_len} must be refused"
        );
    }

    // The archive zeroed, as a crash can leave a file whose length reached
    // the disk before its data did.
    let mut zeroed = full.clone();
    zeroed[HEADER_SIZE..].fill(0);
    put_cache(&file, &zeroed);
    assert!(!loads(&file, &entry), "a zeroed archive must be refused");

    // A header zeroed the same way.
    let mut zeroed_header = full.clone();
    zeroed_header[..HEADER_SIZE].fill(0);
    put_cache(&file, &zeroed_header);
    assert!(!loads(&file, &entry), "a zeroed header must be refused");

    // The archive's tail, where rkyv puts its root, overwritten.
    let mut bad_root = full.clone();
    let n = bad_root.len();
    bad_root[n - 64..].fill(0xff);
    put_cache(&file, &bad_root);
    assert!(
        !loads(&file, &entry),
        "a corrupted archive root must be refused"
    );

    // And a save replaces any of them.
    assert_eq!(save(&file, &entry), full);
    assert!(loads(&file, &entry));
}

#[test]
fn test_save_cache_entry_leaves_no_temporary_file() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = write_ledger(dir.path());
    let entry = cache_entry(&file);

    save(&file, &entry);
    // Replacing an existing cache goes through the same rename.
    save(&file, &entry);
    assert!(loads(&file, &entry));
    assert_eq!(stray_files(dir.path(), &file), Vec::<String>::new());
}

#[test]
fn test_save_cache_entry_failure_removes_temporary_file() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = write_ledger(dir.path());
    let entry = cache_entry(&file);

    // A non-empty directory where the cache file belongs: the archive is
    // written in full, then the rename over the directory fails.
    let cache = cache_path_in(&file, &CacheEnv::default());
    fs::create_dir(&cache).expect("create dir");
    fs::write(cache.join("keep"), b"x").expect("write");

    assert!(save_cache_entry_in(&file, &entry, &CacheEnv::default()).is_err());
    assert!(
        cache.join("keep").exists(),
        "what was in the way is untouched"
    );
    let stray: Vec<String> = stray_files(dir.path(), &file);
    assert_eq!(
        stray,
        Vec::<String>::new(),
        "the failed save's temporary file is removed"
    );
}

/// Readers running alongside repeated saves only ever see a complete cache.
/// When a save rewrote the cache file in place, a reader could open it
/// between the truncate and the last write and find it short.
#[test]
fn test_load_cache_entry_concurrent_with_save_sees_whole_file() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = write_ledger(dir.path());
    let entry = cache_entry(&file);
    save(&file, &entry);

    std::thread::scope(|s| {
        let readers: Vec<_> = (0..3)
            .map(|_| {
                s.spawn(|| {
                    for _ in 0..40 {
                        assert!(loads(&file, &entry), "a reader found a partial cache");
                    }
                })
            })
            .collect();
        for _ in 0..40 {
            save_cache_entry_in(&file, &entry, &CacheEnv::default()).expect("save");
        }
        for r in readers {
            r.join().expect("reader");
        }
    });
    assert_eq!(stray_files(dir.path(), &file), Vec::<String>::new());
}
