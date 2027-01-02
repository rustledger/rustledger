//! A `document` directive's file is looked for on the loader's filesystem,
//! not the process's disk (#3621).
//!
//! The validator called `std::path::Path::exists`, which reached past the
//! loader's `FileSystem`: on `wasm32-unknown-unknown` it answers "no" to every
//! path, so every existing document of a WASM load was E8001, and a native
//! in-memory load found whatever happened to sit in the working directory.

#![cfg(feature = "validation")]

use std::path::Path;

use rustledger_loader::{LoadOptions, Loader, VirtualFileSystem, process};

const LEDGER: &str = "2024-01-01 open Assets:Bank\n\
                      2024-01-15 document Assets:Bank \"docs/stmt.pdf\"\n";

fn e8001(files: &[(&str, &str)]) -> Vec<String> {
    let mut vfs = VirtualFileSystem::new();
    for (path, text) in files {
        vfs.add_file(*path, *text);
    }
    let raw = Loader::new()
        .with_filesystem(Box::new(vfs))
        .load(Path::new("main.beancount"))
        .expect("load");
    let ledger = process(
        raw,
        &LoadOptions {
            validate: true,
            ..Default::default()
        },
    )
    .expect("process");
    ledger
        .errors
        .iter()
        .filter(|e| e.code == "E8001")
        .map(|e| e.message.clone())
        .collect()
}

#[test]
fn test_process_document_in_the_file_map_is_found() {
    assert_eq!(
        e8001(&[("main.beancount", LEDGER), ("docs/stmt.pdf", "%PDF")]),
        Vec::<String>::new()
    );
}

#[test]
fn test_process_document_missing_from_the_file_map_is_e8001() {
    assert_eq!(
        e8001(&[("main.beancount", LEDGER)]),
        vec!["Document file not found: docs/stmt.pdf".to_string()]
    );
}

/// A file on the process's disk that the file map does not hold is not the
/// ledger's: the map is the whole filesystem of the load.
#[test]
fn test_process_document_on_disk_but_not_in_the_file_map_is_e8001() {
    let dir = tempfile::TempDir::new().expect("tempdir");
    let on_disk = dir.path().join("stmt.pdf");
    std::fs::write(&on_disk, "%PDF").expect("write");
    let ledger = LEDGER.replace(
        "docs/stmt.pdf",
        &on_disk.display().to_string().replace('\\', "/"),
    );
    assert_eq!(e8001(&[("main.beancount", &ledger)]).len(), 1);
}
