//! Integration tests for the loader crate.
//!
//! Tests are based on patterns from beancount's test suite.

use rustledger_loader::{LoadError, Loader, load_raw};
use std::path::Path;

fn fixtures_path(name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name)
}

#[test]
fn test_load_simple_file() {
    let path = fixtures_path("simple.beancount");
    let result = load_raw(&path).expect("should load simple file");

    // Check options were parsed
    assert_eq!(result.options.title, Some("Test Ledger".to_string()));
    assert_eq!(result.options.operating_currency, vec!["USD".to_string()]);

    // Check directives were loaded
    assert_ne!(
        result.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );

    // Should have 3 open directives, 1 transaction, 1 balance
    let opens = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();
    assert_eq!(opens, 3, "expected 3 open directives");

    let txns = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count();
    assert_eq!(txns, 1, "expected 1 transaction");

    // No errors
    assert!(result.errors.is_empty(), "expected no errors");
}

#[test]
fn test_load_with_include() {
    let path = fixtures_path("main_with_include.beancount");
    let result = load_raw(&path).expect("should load file with include");

    // Should have directives from both files
    // main_with_include.beancount: 1 transaction
    // accounts.beancount: 3 open directives
    let opens = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();
    assert_eq!(opens, 3, "expected 3 open directives from included file");

    let txns = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count();
    assert_eq!(txns, 1, "expected 1 transaction from main file");

    // Check source map has both files
    assert_eq!(
        result.source_map.files().len(),
        2,
        "expected 2 files in source map"
    );

    // No errors
    assert!(result.errors.is_empty(), "expected no errors");
}

#[test]
fn a_file_reached_twice_is_loaded_once_and_reported() {
    // #2084 follow-up. A diamond, not a cycle: `shared` is included directly
    // and again through `mid`. beancount reports `Duplicate filename parsed`
    // and `bean-check` exits 1; this used to return `Ok(())` in silence, so a
    // ledger beancount rejects loaded here without a word.
    //
    // The directives must still land exactly once — the report is in addition
    // to loading correctly, not instead of it.
    let dir = tempfile::tempdir().unwrap();
    let sub = dir.path().join("sub");
    std::fs::create_dir_all(&sub).unwrap();
    std::fs::write(
        sub.join("shared.beancount"),
        "2020-03-01 * \"shared txn\"\n  Expenses:Food   100.00 USD\n  Assets:Cash    -100.00 USD\n",
    )
    .unwrap();
    std::fs::write(sub.join("mid.beancount"), "include \"shared.beancount\"\n").unwrap();
    let main = dir.path().join("diamond.beancount");
    std::fs::write(
        &main,
        "2020-01-01 open Assets:Cash USD\n2020-01-01 open Expenses:Food USD\n\
         include \"sub/shared.beancount\"\ninclude \"sub/mid.beancount\"\n",
    )
    .unwrap();

    let result = load(&main, &LoadOptions::default()).expect("should load");

    let txns = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count();
    assert_eq!(
        txns, 1,
        "the shared file's transaction must land exactly once"
    );

    assert!(
        result
            .errors
            .iter()
            .any(|e| e.message.contains("Duplicate filename")),
        "the duplicate must be reported, matching beancount: {:?}",
        result.errors
    );
}

#[test]
fn test_load_include_cycle_detection() {
    let path = fixtures_path("cycle_a.beancount");
    let result = Loader::new().load(&path);

    match result {
        Err(LoadError::IncludeCycle { cycle, .. }) => {
            // The cycle should include both files
            assert!(cycle.len() >= 2, "cycle should have at least 2 entries");
            let cycle_str = cycle.join(" -> ");
            assert!(
                cycle_str.contains("cycle_a.beancount"),
                "cycle should mention cycle_a.beancount"
            );
            assert!(
                cycle_str.contains("cycle_b.beancount"),
                "cycle should mention cycle_b.beancount"
            );
        }
        Ok(result) => {
            // If we get Ok, check if cycle was caught as an error in result.errors
            let has_cycle_error = result
                .errors
                .iter()
                .any(|e| matches!(e, LoadError::IncludeCycle { .. }));
            assert!(has_cycle_error, "expected include cycle to be detected");
        }
        Err(e) => panic!("expected IncludeCycle error, got: {e}"),
    }
}

/// Regression test for issue #765.
///
/// The pta-standards `include-cycle-detection` conformance test
/// asserts on `error_contains: ["Duplicate filename"]`, matching Python
/// beancount's wording for the same condition. rustledger previously
/// said `"include cycle detected: ..."` which was more informative but
/// didn't match the substring. We now lead with `"Duplicate filename
/// parsed: \"<file>\""` and preserve the cycle path in a trailing
/// parenthetical. This test pins the exact phrasing so a refactor
/// can't silently drop the conformance-required substring.
#[test]
fn test_include_cycle_display_contains_duplicate_filename_issue_765() {
    let path = fixtures_path("cycle_a.beancount");
    let result = Loader::new().load(&path);

    // Find the IncludeCycle error in either the Err path or the
    // load_result.errors collection (the loader supports partial
    // results).
    let err: LoadError = match result {
        Err(e @ LoadError::IncludeCycle { .. }) => e,
        Ok(result) => result
            .errors
            .into_iter()
            .find(|e| matches!(e, LoadError::IncludeCycle { .. }))
            .expect("expected IncludeCycle error in load_result.errors"),
        Err(other) => panic!("expected IncludeCycle error, got: {other}"),
    };

    let rendered = err.to_string();
    assert!(
        rendered.contains("Duplicate filename"),
        "IncludeCycle Display must contain 'Duplicate filename' for \
         beancount conformance (#765). Got: {rendered}"
    );
    assert!(
        rendered.contains("cycle_a.beancount"),
        "IncludeCycle Display must mention the cycle file. Got: {rendered}"
    );
    assert!(
        rendered.contains("include cycle:"),
        "IncludeCycle Display should still preserve the cycle path \
         for debuggability. Got: {rendered}"
    );
}

/// #2959: an include cycle carries the `include` that closed it (in
/// `cycle_b`, the include of `cycle_a`), and the ledger's `E0002` error is
/// located there, as an unreadable include's is, so every surface can show
/// it on that line.
#[test]
fn test_include_cycle_is_located_at_the_include_that_closes_it() {
    let path = fixtures_path("cycle_a.beancount");
    let raw = Loader::new().load(&path).expect("a cycle is not fatal");
    let cycle = raw
        .errors
        .iter()
        .find(|e| matches!(e, LoadError::IncludeCycle { .. }))
        .expect("a cycle error");
    let site = cycle.include_site().expect("the cycle's include site");
    assert_eq!(site.file.file_name(), Some("cycle_b.beancount".as_ref()));
    let b = raw.source_map.get(site.file_id as usize).expect("cycle_b");
    assert!(
        b.source.as_str()[site.span.start()..site.span.end()]
            .starts_with("include \"cycle_a.beancount\""),
        "the include directive"
    );

    let ledger = process(raw, &LoadOptions::default()).expect("process");
    let load_error = ledger
        .errors
        .iter()
        .find(|e| e.code == "E0002")
        .expect("the E0002 error");
    assert!(load_error.is_load_error());
    let location = load_error.location.as_ref().expect("located");
    assert_eq!(
        location.file.file_name(),
        Some("cycle_b.beancount".as_ref())
    );
    assert_eq!((location.line, location.column), (2, 1));
    assert!(load_error.message.contains("Duplicate filename parsed"));
}

/// The ledger error `code` that `process` reports for `path`'s load, with the
/// file name and `(line, column)` it is located at.
fn located_load_error(path: &Path, mut loader: Loader, code: &str) -> (String, usize, usize) {
    let raw = loader.load(path).expect("a bad include is not fatal");
    let ledger = process(raw, &LoadOptions::default()).expect("process");
    let err = ledger
        .errors
        .iter()
        .find(|e| e.code == code)
        .unwrap_or_else(|| panic!("an {code} error, got {:?}", ledger.errors));
    assert!(err.is_load_error());
    let location = err
        .location
        .as_ref()
        .unwrap_or_else(|| panic!("{code} has no location"));
    assert!(
        location.file.is_absolute(),
        "{code} is located in the loader's absolute path, as E0001 is: {}",
        location.file.display()
    );
    (
        location
            .file
            .file_name()
            .expect("a file name")
            .to_string_lossy()
            .into_owned(),
        location.line,
        location.column,
    )
}

/// #3238: an include glob that matches nothing (E0005) is located at the
/// `include` that wrote it, in the file that holds it, as an unreadable
/// include (E0001) is, not left without a place.
#[test]
fn test_glob_no_match_is_located_at_its_include() {
    let path = fixtures_path("glob_nomatch.beancount");
    let raw = load_raw(&path).expect("load");
    let err = raw
        .errors
        .iter()
        .find(|e| matches!(e, LoadError::GlobNoMatch { .. }))
        .expect("a GlobNoMatch error");
    let site = err.include_site().expect("the glob's include site");
    let file = raw.source_map.get(site.file_id as usize).expect("the file");
    assert!(
        file.source.as_str()[site.span.start()..site.span.end()]
            .starts_with("include \"nonexistent/*.beancount\""),
        "the include directive"
    );

    assert_eq!(
        located_load_error(&path, Loader::new(), "E0005"),
        ("glob_nomatch.beancount".to_string(), 4, 1)
    );
}

/// #3238: an include glob that cannot be expanded (E0006) is located at its
/// `include`.
#[test]
fn test_glob_error_is_located_at_its_include() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.beancount");
    std::fs::write(
        &main,
        "2024-01-01 open Assets:A\ninclude \"sub/[.beancount\"\n",
    )
    .unwrap();
    assert_eq!(
        located_load_error(&main, Loader::new(), "E0006"),
        ("main.beancount".to_string(), 2, 1)
    );
}

/// A missing include (E0001) is located at the `include` that names it, where
/// bean-check 3.2.3 reports it at `<load>:0`: a documented difference
/// (compatibility.md L-10, #3234), which the semantic differential normalizes
/// (`LOCATED_LOAD_ERRORS` in `scripts/semantic_parity_hooks.py`).
#[test]
fn test_missing_include_is_located_at_its_include() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.beancount");
    std::fs::write(
        &main,
        "2024-01-01 open Assets:A\n\ninclude \"missing.beancount\"\n",
    )
    .unwrap();
    assert_eq!(
        located_load_error(&main, Loader::new(), "E0001"),
        ("main.beancount".to_string(), 3, 1)
    );
}

/// A missing documents root (E7006) is located at the `option "documents"`
/// that names it, where bean-check 3.2.3 reports it in its file at line 0
/// (compatibility.md L-10, #3234).
#[test]
fn test_missing_documents_root_is_located_at_its_option() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.beancount");
    std::fs::write(
        &main,
        "2024-01-01 open Assets:A\noption \"documents\" \"nosuchdir\"\n",
    )
    .unwrap();
    let raw = Loader::new().load(&main).expect("loads");
    let warning = raw
        .options
        .warnings
        .iter()
        .find(|w| w.code == "E7006")
        .unwrap_or_else(|| panic!("an E7006, got {:?}", raw.options.warnings));
    let site = warning.site.as_ref().expect("E7006 has a location");
    assert_eq!(site.line, 2, "{warning:?}");
    assert!(site.file.ends_with("main.beancount"), "{site:?}");
}

/// #3238: an include outside the ledger's directory (E0003) is located at
/// its `include`.
#[test]
fn test_path_traversal_is_located_at_its_include() {
    let path = fixtures_path("path_traversal.beancount");
    assert_eq!(
        located_load_error(&path, Loader::new().with_path_security(true), "E0003"),
        ("path_traversal.beancount".to_string(), 5, 1)
    );
}

#[test]
fn test_load_missing_include() {
    let path = fixtures_path("missing_include.beancount");
    let result = load_raw(&path).expect("should load file even with missing include");

    // Should have IO error for missing file
    let has_io_error = result
        .errors
        .iter()
        .any(|e| matches!(e, LoadError::Io { .. }));
    assert!(has_io_error, "expected IO error for missing include");

    // Should still have the open directive from the main file
    let opens = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();
    assert_eq!(opens, 1, "expected 1 open directive from main file");
}

#[test]
fn test_load_with_plugins() {
    let path = fixtures_path("with_plugin.beancount");
    let result = load_raw(&path).expect("should load file with plugins");

    // Should have 2 plugin directives
    assert_eq!(result.plugins.len(), 2, "expected 2 plugins");

    // Check first plugin
    assert_eq!(result.plugins[0].name, "beancount.plugins.leafonly");
    assert!(result.plugins[0].config.is_none());

    // Check second plugin with config
    assert_eq!(result.plugins[1].name, "beancount.plugins.check_commodity");
    assert_eq!(result.plugins[1].config, Some("config_string".to_string()));
}

#[test]
fn test_load_with_parse_errors() {
    let path = fixtures_path("parse_error.beancount");
    let result = load_raw(&path).expect("should load file even with parse errors");

    // Should have parse errors
    let has_parse_error = result
        .errors
        .iter()
        .any(|e| matches!(e, LoadError::ParseErrors { .. }));
    assert!(has_parse_error, "expected parse error");

    // Should still have valid directives (error recovery)
    // At minimum: 1 open from before error, 1 open from after error
    let opens = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();
    assert!(
        opens >= 1,
        "expected at least 1 open directive despite errors"
    );
}

#[test]
fn test_load_nonexistent_file() {
    let path = fixtures_path("does_not_exist.beancount");
    let result = Loader::new().load(&path);

    match result {
        Err(LoadError::Io { path: err_path, .. }) => {
            assert!(
                err_path.to_string_lossy().contains("does_not_exist"),
                "error should mention the missing file"
            );
        }
        Ok(_) => panic!("expected IO error for nonexistent file"),
        Err(e) => panic!("expected IO error, got: {e}"),
    }
}

#[test]
fn test_loader_reuse() {
    // Test that a single Loader instance can be used to load multiple files
    let mut loader = Loader::new();

    let path1 = fixtures_path("simple.beancount");
    let result1 = loader.load(&path1).expect("should load first file");
    assert_ne!(
        result1.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );

    // Note: Loader tracks loaded files, so loading again might return cached/empty
    // This tests the expected behavior
    let path2 = fixtures_path("accounts.beancount");
    let mut loader2 = Loader::new();
    let result2 = loader2.load(&path2).expect("should load second file");
    assert_ne!(
        result2.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );
}

#[test]
fn test_source_map_line_lookup() {
    let path = fixtures_path("simple.beancount");
    let result = load_raw(&path).expect("should load simple file");

    // Source map should have the file
    assert!(!result.source_map.files().is_empty());

    let file = &result.source_map.files()[0];
    assert!(file.path.to_string_lossy().contains("simple.beancount"));

    // Should be able to look up line/column for positions
    // The first directive should have valid span info
    if let Some(first) = result.directives.first() {
        let (line, col) = file.line_col(first.span.start());
        assert!(line >= 1, "line should be >= 1");
        assert!(col >= 1, "col should be >= 1");
    }
}

#[test]
fn test_duplicate_include_ignored() {
    // Create a scenario where the same file is included multiple times
    // It should only be loaded once
    let path = fixtures_path("main_with_include.beancount");
    let result = load_raw(&path).expect("should load file");

    // Each unique file should only be in source map once
    let file_count = result.source_map.files().len();
    assert_eq!(
        file_count, 2,
        "should have exactly 2 files (main + accounts)"
    );
}

// ============================================================================
// Glob Include Pattern Tests
// ============================================================================

#[test]
fn test_glob_include_pattern() {
    let path = fixtures_path("glob_test/main.beancount");
    let result = load_raw(&path).expect("should load file with glob include");

    // Should have loaded files from the glob pattern
    // main.beancount: 1 open directive
    // transactions/2024.beancount: 1 open, 1 transaction
    // transactions/2025.beancount: 1 open, 1 transaction
    let opens = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();
    assert_eq!(
        opens, 3,
        "expected 3 open directives (1 from main, 2 from transactions)"
    );

    let txns = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count();
    assert_eq!(txns, 2, "expected 2 transactions from glob-matched files");

    // Source map should have 3 files
    assert_eq!(
        result.source_map.files().len(),
        3,
        "expected 3 files in source map (main + 2 from glob)"
    );

    // No errors expected
    assert!(
        result.errors.is_empty(),
        "expected no errors, got: {:?}",
        result.errors
    );
}

#[test]
fn test_glob_include_no_match() {
    let path = fixtures_path("glob_nomatch.beancount");
    let result = load_raw(&path).expect("should load file even with no-match glob");

    // Should have GlobNoMatch error
    let has_glob_error = result
        .errors
        .iter()
        .any(|e| matches!(e, LoadError::GlobNoMatch { .. }));
    assert!(
        has_glob_error,
        "expected GlobNoMatch error for pattern with no matches"
    );

    // Should still have the open directive from the main file
    let opens = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();
    assert_eq!(opens, 1, "expected 1 open directive from main file");
}

#[test]
fn test_glob_include_deterministic_order() {
    // Load twice and ensure same order
    let path = fixtures_path("glob_test/main.beancount");

    let result1 = load_raw(&path).expect("should load file");
    let result2 = load_raw(&path).expect("should load file again");

    // File order in source map should be deterministic
    let files1: Vec<_> = result1
        .source_map
        .files()
        .iter()
        .map(|f| f.path.clone())
        .collect();
    let files2: Vec<_> = result2
        .source_map
        .files()
        .iter()
        .map(|f| f.path.clone())
        .collect();

    assert_eq!(
        files1, files2,
        "file order should be deterministic across loads"
    );
}

// ============================================================================
// Path Security Tests
// ============================================================================

#[test]
fn test_path_traversal_blocked_with_security_enabled() {
    let path = fixtures_path("path_traversal.beancount");
    let result = Loader::new()
        .with_path_security(true)
        .load(&path)
        .expect("should load file even with blocked include");

    // Should have path traversal error
    let has_traversal_error = result
        .errors
        .iter()
        .any(|e| matches!(e, LoadError::PathTraversal { .. }));
    assert!(
        has_traversal_error,
        "expected PathTraversal error when security is enabled"
    );

    // Should still have the open directive from the main file
    let opens = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();
    assert_eq!(opens, 1, "expected 1 open directive from main file");
}

#[test]
fn test_path_traversal_allowed_without_security() {
    let path = fixtures_path("path_traversal.beancount");
    let result = load_raw(&path).expect("should load file");

    // Without security enabled, should NOT have path traversal error
    // (though may have IO error if include target doesn't exist or parse error if not valid beancount)
    let has_traversal_error = result
        .errors
        .iter()
        .any(|e| matches!(e, LoadError::PathTraversal { .. }));
    assert!(
        !has_traversal_error,
        "should not have PathTraversal error when security is disabled"
    );
}

#[test]
fn test_with_custom_root_dir() {
    let path = fixtures_path("main_with_include.beancount");
    let fixtures_dir = fixtures_path("");

    // With root set to fixtures dir, include should work
    let result = Loader::new()
        .with_root_dir(fixtures_dir)
        .load(&path)
        .expect("should load file");

    // Should not have path traversal errors
    let has_traversal_error = result
        .errors
        .iter()
        .any(|e| matches!(e, LoadError::PathTraversal { .. }));
    assert!(
        !has_traversal_error,
        "should not have PathTraversal error for valid include"
    );

    // Should have loaded the include
    assert_eq!(result.source_map.files().len(), 2, "should have 2 files");
}

// ============================================================================
// Process Pipeline Tests (Coverage improvement for process.rs)
// ============================================================================

use rustledger_loader::{ErrorSeverity, LedgerError, LoadOptions, load, process};

#[test]
fn test_process_pipeline_with_validation() {
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions {
        validate: true,
        ..Default::default()
    };

    let ledger = load(&path, &options).expect("should load and process");

    // Should have processed directives
    assert_ne!(
        ledger.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );

    // Options should be preserved
    assert_eq!(ledger.options.title, Some("Test Ledger".to_string()));
}

#[test]
fn test_process_pipeline_without_validation() {
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions {
        validate: false,
        ..Default::default()
    };

    let ledger = load(&path, &options).expect("should load without validation");

    // Should still have directives
    assert_ne!(
        ledger.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );
}

#[test]
fn test_process_directives_sorted_by_date() {
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    // Check that directives are sorted by date
    let mut last_date = None;
    for dir in &ledger.directives {
        let date = dir.value.date();
        if let Some(prev) = last_date {
            assert!(
                date >= prev,
                "directives should be sorted by date: {prev} should come before {date}"
            );
        }
        last_date = Some(date);
    }
}

#[test]
fn test_process_raw_mode() {
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions::raw();

    let ledger = load(&path, &options).expect("should load in raw mode");

    // Raw mode should still have directives but skip plugins/validation
    assert_ne!(
        ledger.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );
}

#[test]
fn test_process_with_extra_plugins() {
    use rustledger_loader::ExtraPlugin;
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions {
        run_plugins: false, // Don't run file plugins
        extra_plugins: vec![ExtraPlugin {
            name: "check_commodity".to_string(),
            config: None,
        }],
        ..Default::default()
    };

    let ledger = load(&path, &options).expect("should load with extra plugins");

    // The check_commodity plugin should have been run
    // It adds warnings for undeclared commodities
    // Just check that we processed without error
    assert_ne!(
        ledger.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );
}

#[test]
fn test_process_with_auto_accounts() {
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions {
        auto_accounts: true,
        ..Default::default()
    };

    let ledger = load(&path, &options).expect("should load with auto_accounts");

    // auto_accounts plugin adds Open directives for used accounts
    // Just verify it processed successfully
    assert_ne!(
        ledger.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );
}

#[test]
fn test_ledger_error_creation() {
    use rustledger_loader::ErrorLocation;

    // Test error creation
    let err = LedgerError::error("E001", "Test error message");
    assert_eq!(err.code, "E001");
    assert_eq!(err.message, "Test error message");
    assert!(matches!(err.severity, ErrorSeverity::Error));
    assert!(err.location.is_none());

    // Test warning creation
    let warn = LedgerError::warning("W001", "Test warning");
    assert!(matches!(warn.severity, ErrorSeverity::Warning));

    // Test with location
    let err_with_loc = LedgerError::error("E002", "Located error").with_location(ErrorLocation {
        file: std::path::PathBuf::from("test.beancount"),
        line: 10,
        column: 5,
    });
    assert!(err_with_loc.location.is_some());
    let loc = err_with_loc.location.unwrap();
    assert_eq!(loc.line, 10);
    assert_eq!(loc.column, 5);
}

#[test]
fn test_load_options_default() {
    let options = LoadOptions::default();

    assert!(options.validate);
    assert!(options.run_plugins);
    assert!(!options.auto_accounts);
    assert!(options.extra_plugins.is_empty());
    assert!(!options.path_security);
}

#[test]
fn test_load_options_raw() {
    let options = LoadOptions::raw();

    assert!(!options.validate);
    assert!(!options.run_plugins);
    assert!(!options.auto_accounts);
}

#[test]
fn test_process_from_load_result() {
    // Test calling process() directly on a LoadResult
    let path = fixtures_path("simple.beancount");
    let raw = load_raw(&path).expect("should load raw");

    let options = LoadOptions {
        validate: true,
        ..Default::default()
    };

    let ledger = process(raw, &options).expect("should process");
    assert_ne!(
        ledger.directives,
        [] as [rustledger_core::Spanned<rustledger_core::Directive>; 0]
    );
}

#[test]
fn test_process_preserves_display_context() {
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load");

    // Display context should be available for formatting
    // Just check it exists (it's populated from directives)
    let _ctx = &ledger.display_context;
    // If we got here, display context was created successfully
}

// ============================================================================
// Booking Method Default Tests (Issue #775)
// ============================================================================

#[test]
fn test_file_level_booking_method_applied() {
    // The file has `option "booking_method" "FIFO"` and a sell posting
    // that matches 2 lots. Under STRICT this would be an ambiguous lot
    // match error. Under FIFO the oldest lot is selected.
    let path = fixtures_path("booking_method_fifo.beancount");
    let options = LoadOptions::default(); // default = Strict, but file says FIFO

    let ledger = load(&path, &options).expect("should load and process");

    // No booking errors — FIFO resolves the ambiguity.
    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures under file-level FIFO, got: {booking_errors:?}"
    );
    // And the ledger reports the method it booked with, so consumers that
    // realize balances again default to it too (#2386).
    assert_eq!(ledger.booking_method, rustledger_core::BookingMethod::Fifo);
}

#[test]
fn test_api_booking_method_used_when_file_does_not_set_option() {
    // simple.beancount does NOT set `option "booking_method"`. The
    // API-level LoadOptions.booking_method should be used as-is.
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions {
        booking_method: rustledger_core::BookingMethod::Fifo,
        ..Default::default()
    };

    let ledger = load(&path, &options).expect("should load and process");

    // No errors — simple.beancount has no cost-based transactions, so
    // the booking method doesn't matter. But the important thing is
    // that the API-level override is accepted (not overridden by the
    // file's default "STRICT").
    assert!(
        ledger.errors.is_empty(),
        "unexpected errors: {:?}",
        ledger.errors
    );
    assert_eq!(
        ledger.booking_method,
        rustledger_core::BookingMethod::Fifo,
        "with no file option, the API-level method is the effective one (#2386)"
    );
    let default = load(&path, &LoadOptions::default()).expect("should load and process");
    assert_eq!(
        default.booking_method,
        rustledger_core::BookingMethod::Strict
    );
}

// ============================================================================
// Booking Method Tests for All Methods
// ============================================================================

#[test]
fn test_booking_method_lifo() {
    let path = fixtures_path("booking_lifo.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures under LIFO, got: {booking_errors:?}"
    );
}

#[test]
fn test_booking_method_hifo() {
    let path = fixtures_path("booking_hifo.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures under HIFO, got: {booking_errors:?}"
    );
}

#[test]
fn test_booking_method_average() {
    // Note: AVERAGE is a rustledger extension — Python beancount v3.2.0
    // does not implement it and reports "AVERAGE method is not supported".
    // This test verifies rustledger handles it correctly without errors.
    let path = fixtures_path("booking_average.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures under AVERAGE, got: {booking_errors:?}"
    );
}

#[test]
fn test_booking_method_none() {
    let path = fixtures_path("booking_none.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures under NONE, got: {booking_errors:?}"
    );
}

/// Regression for #1182. The reporter's fixture (two `{{ total }}`
/// buys followed by a `{{ total }}` sell against the accumulated
/// inventory) failed end-to-end under `option "booking_method" "NONE"`:
///
/// 1. The booker treated the sell as a reduction (signs differ),
///    matched FIFO across both buy lots, and rewrote the cost spec
///    from `{{ 210 GBP }}` to `PerUnit { 10 GBP }` (first lot's
///    per-unit). The residual calc then weighed the posting at
///    `-10*10 + -5*12 = -160 GBP` against `Assets:Cash +210 GBP`,
///    producing a phantom E3001 imbalance of 50 GBP.
/// 2. After gating the booker on `BookingMethod::None`, the validator's
///    parallel lot-match pass still ran (because `AccountState.booking`
///    defaulted to STRICT — the file-level option wasn't plumbed
///    through), re-raising E4001/E4003.
///
/// The fix gates both paths on `method != BookingMethod::None` AND
/// plumbs the file-level default into `ValidationOptions` so opens
/// without an explicit method inherit it.
///
/// Asserts no error of any kind, including E3001/E4001/E4003 — they all
/// regress the same root cause from different angles.
#[test]
fn test_booking_none_total_cost_no_lot_matching_1182() {
    let path = fixtures_path("booking_none_total_cost_1182.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    assert!(
        ledger.errors.is_empty(),
        "issue #1182: NONE booking with {{{{ total }}}} reductions must \
         not raise any errors — got: {:?}",
        ledger.errors,
    );
}

#[test]
fn test_booking_method_strict_with_size() {
    let path = fixtures_path("booking_strict_with_size.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures under STRICT_WITH_SIZE, got: {booking_errors:?}"
    );
}

#[test]
fn test_booking_method_strict_ambiguous_errors() {
    let path = fixtures_path("booking_strict_ambiguous.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load and process");

    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        !booking_errors.is_empty(),
        "expected booking failures under STRICT with ambiguous lots, got: {booking_errors:?}"
    );
}

#[test]
fn test_per_account_booking_method() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("per_account_booking.beancount");
    std::fs::write(
        &path,
        r#"option "operating_currency" "USD"
option "booking_method" "STRICT"

2020-01-01 open Assets:Stock "FIFO"
2020-01-01 open Assets:Cash    USD

2020-02-01 * "Buy lot 1"
  Assets:Stock    10 CORP {1 USD}
  Assets:Cash    -10 USD

2020-03-01 * "Buy lot 2"
  Assets:Stock    10 CORP {2 USD}
  Assets:Cash    -20 USD

; Sell 5 - per-account FIFO should match lot 1 without ambiguity
2020-04-01 * "Sell"
  Assets:Stock    -5 CORP {}
  Assets:Cash      10 USD
"#,
    )
    .unwrap();

    let options = LoadOptions::default(); // default = Strict
    let ledger = load(&path, &options).expect("should load and process");

    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures with per-account FIFO override, got: {booking_errors:?}"
    );
}

#[test]
fn test_booking_method_api_override() {
    // File sets FIFO, but API overrides to LIFO
    let path = fixtures_path("booking_method_fifo.beancount");
    let options = LoadOptions {
        booking_method: rustledger_core::BookingMethod::Lifo,
        ..Default::default()
    };

    let ledger = load(&path, &options).expect("should load and process");

    // File-level option takes precedence when explicitly set
    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert!(
        booking_errors.is_empty(),
        "expected no booking failures (file FIFO overrides API LIFO), got: {booking_errors:?}"
    );
}

// ============================================================================
// Document Discovery Tests (Issue #466)
// ============================================================================

#[test]
fn test_document_discovery_from_option() {
    // Test that documents are auto-discovered from `option "documents"` directories.
    // See: https://github.com/rustledger/rustledger/issues/466
    let path = fixtures_path("doc_discovery.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load with document discovery");

    // Count document directives
    let documents: Vec<_> = ledger
        .directives
        .iter()
        .filter_map(|d| {
            if let rustledger_core::Directive::Document(doc) = &d.value {
                Some(doc)
            } else {
                None
            }
        })
        .collect();

    // Should have discovered 3 documents:
    // - Assets/Bank/Checking/2024-01-15.statement.pdf
    // - Assets/Bank/Checking/2024-02-15.statement.pdf
    // - Expenses/Food/2024-03-10.receipt.jpg
    assert_eq!(
        documents.len(),
        3,
        "expected 3 discovered documents, got: {documents:?}"
    );

    // Check accounts are correctly constructed from directory paths
    let accounts: Vec<&str> = documents.iter().map(|d| d.account.as_ref()).collect();
    assert!(
        accounts.contains(&"Assets:Bank:Checking"),
        "should have Assets:Bank:Checking document"
    );
    assert!(
        accounts.contains(&"Expenses:Food"),
        "should have Expenses:Food document"
    );

    // Check dates are correctly parsed from filenames
    let dates: Vec<_> = documents.iter().map(|d| d.date.to_string()).collect();
    assert!(
        dates.contains(&"2024-01-15".to_string()),
        "should have document dated 2024-01-15"
    );
    assert!(
        dates.contains(&"2024-02-15".to_string()),
        "should have document dated 2024-02-15"
    );
    assert!(
        dates.contains(&"2024-03-10".to_string()),
        "should have document dated 2024-03-10"
    );
}

#[test]
fn test_relative_document_resolves_against_directive_file() {
    // Regression: a relative `document` path must resolve against the
    // directive's own source file (like Beancount + `include`), NOT the
    // process CWD. The test CWD is the crate dir, so CWD-relative resolution
    // would report the document as missing.
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("ledger.beancount"),
        "2024-01-01 open Assets:Cash\n2024-01-02 document Assets:Cash \"receipt.pdf\"\n",
    )
    .unwrap();
    std::fs::write(dir.path().join("receipt.pdf"), b"pdf").unwrap();

    let ledger = load(
        &dir.path().join("ledger.beancount"),
        &LoadOptions::default(),
    )
    .expect("should load");
    let missing: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.code == "E8001") // DocumentNotFound (stable code, not message text)
        .collect();
    assert!(
        missing.is_empty(),
        "relative document should resolve against the ledger's dir, got: {missing:?}"
    );
}

#[test]
fn test_relative_document_in_included_file_resolves_against_that_file() {
    // The path must resolve against the INCLUDED file's directory, not the
    // main file's — exercising the per-`file_id` resolution.
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("sub")).unwrap();
    std::fs::write(
        dir.path().join("main.beancount"),
        "2024-01-01 open Assets:Cash\ninclude \"sub/sub.beancount\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("sub/sub.beancount"),
        "2024-01-05 document Assets:Cash \"receipt.pdf\"\n",
    )
    .unwrap();
    // receipt.pdf lives next to sub.beancount, NOT next to main.beancount.
    std::fs::write(dir.path().join("sub/receipt.pdf"), b"pdf").unwrap();

    let ledger =
        load(&dir.path().join("main.beancount"), &LoadOptions::default()).expect("should load");
    let missing: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.code == "E8001") // DocumentNotFound (stable code, not message text)
        .collect();
    assert!(
        missing.is_empty(),
        "document in an included file should resolve against that file's dir, got: {missing:?}"
    );
}

#[test]
fn test_unused_pad_error_has_source_location() {
    // Regression: E2003 (Unused Pad) must be anchored to the pad's own line,
    // not rendered as `<unknown>:`. The pad below is never consumed by a
    // following balance assertion.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("ledger.beancount");
    std::fs::write(
        &path,
        "2024-01-01 open Assets:Checking USD\n\
         2024-01-01 open Equity:Opening USD\n\
         2024-03-15 pad Assets:Checking Equity:Opening\n",
    )
    .unwrap();

    let ledger = load(&path, &LoadOptions::default()).expect("should load");
    let e2003 = ledger
        .errors
        .iter()
        .find(|e| e.code == "E2003")
        .expect("expected an E2003 unused-pad error");
    let loc = e2003
        .location
        .as_ref()
        .expect("E2003 must carry a source location, not <unknown>");
    assert_eq!(
        loc.line, 3,
        "E2003 should point at the pad's line; got {loc:?}"
    );
}

#[test]
fn test_document_discovery_no_option() {
    // Test that document discovery doesn't happen when option "documents" is not set
    let path = fixtures_path("simple.beancount");
    let options = LoadOptions::default();

    // simple.beancount doesn't have option "documents", so no discovery should happen
    let ledger = load(&path, &options).expect("should load");

    // Count document directives (should be 0)
    let doc_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Document(_)))
        .count();

    assert_eq!(doc_count, 0, "should have no documents without option");
}

#[test]
fn test_document_discovery_no_duplicates() {
    // Test that document discovery doesn't create duplicates if a document directive
    // already exists for one of the discoverable files.
    //
    // The `doc_discovery_with_explicit.beancount` fixture:
    //   * Enables document discovery for `documents/` directory
    //   * Contains an explicit `document` directive for one file that would also be discovered
    //
    // If de-duplication is working correctly, the explicitly referenced file must not
    // be added again by discovery.
    let path = fixtures_path("doc_discovery_with_explicit.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load");

    let doc_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Document(_)))
        .count();

    // The fixture has 3 document files in the directory:
    //   - documents/Assets/Bank/Checking/2024-01-15.statement.pdf
    //   - documents/Assets/Bank/Checking/2024-02-15.statement.pdf
    //   - documents/Expenses/Food/2024-03-10.receipt.jpg
    // One of them (2024-01-15.statement.pdf) is explicitly declared in the file.
    // If duplicates were being created, we'd see 4 documents instead of 3.
    assert_eq!(
        doc_count, 3,
        "document discovery should not create duplicate Document directives"
    );
}

/// Regression for #1434: a discovered document under a directory that maps to
/// an *unopened* account must not become a hard `E1001` error. `bean-check`
/// skips such files silently; rustledger skips synthesizing the document but
/// emits a warning naming the file (so a stale path after an account rename is
/// noticed), and the load still succeeds without an error.
#[test]
fn test_document_discovery_unknown_account_warns_not_errors() {
    use rustledger_loader::{ErrorSeverity, LoadOptions, load};

    let path = fixtures_path("doc_discovery_unknown.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load");

    // No document is synthesized for the unopened account.
    let doc_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Document(_)))
        .count();
    assert_eq!(
        doc_count, 0,
        "a document for an unopened account should be skipped, not synthesized"
    );

    // No error-severity diagnostic — so `rledger check` passes, like bean-check.
    let errors: Vec<&str> = ledger
        .errors
        .iter()
        .filter(|e| matches!(e.severity, ErrorSeverity::Error))
        .map(|e| e.message.as_str())
        .collect();
    assert!(
        errors.is_empty(),
        "should not error on a stale-account document, got: {errors:?}"
    );

    // ...but a warning names the unopened account, the file, and suggests the
    // opened account sharing the same leaf (the rename case).
    let warning = ledger
        .errors
        .iter()
        .find(|e| {
            matches!(e.severity, ErrorSeverity::Warning)
                && e.message.contains("Expenses:Electricity")
        })
        .unwrap_or_else(|| {
            panic!(
                "expected an unknown-account warning, got: {:?}",
                ledger
                    .errors
                    .iter()
                    .map(|e| (&e.severity, &e.message))
                    .collect::<Vec<_>>()
            )
        });
    assert!(warning.message.contains("unknown account"));
    assert!(warning.message.contains("edf.txt"), "should name the file");
    assert!(
        warning.message.contains("Expenses:Home:Electricity"),
        "should suggest the renamed account, got: {}",
        warning.message
    );
}

// ============================================================================
// Plugin execution through process::process() pipeline (Issue #788)
// ============================================================================

/// Test that plugins declared in a beancount file execute through the
/// process.rs pipeline and their output is visible in the Ledger.
///
/// `auto_accounts` should synthesize Open directives for all implicitly-used
/// accounts. Without the plugin, these accounts would have no opens.
#[test]
fn test_plugin_execution_auto_accounts() {
    use rustledger_loader::{LoadOptions, load};

    let path = fixtures_path("auto_accounts_plugin.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load file with plugin");

    // The file has NO explicit open directives — auto_accounts should
    // generate them for Assets:Bank:Checking, Income:Salary, Expenses:Food.
    let opens: Vec<_> = ledger
        .directives
        .iter()
        .filter_map(|d| {
            if let rustledger_core::Directive::Open(o) = &d.value {
                Some(o.account.to_string())
            } else {
                None
            }
        })
        .collect();

    assert!(
        opens.iter().any(|a| a == "Assets:Bank:Checking"),
        "auto_accounts should generate Open for Assets:Bank:Checking. Opens: {opens:?}"
    );
    assert!(
        opens.iter().any(|a| a == "Income:Salary"),
        "auto_accounts should generate Open for Income:Salary. Opens: {opens:?}"
    );
    assert!(
        opens.iter().any(|a| a == "Expenses:Food"),
        "auto_accounts should generate Open for Expenses:Food. Opens: {opens:?}"
    );

    // Validation should pass (no E1001 errors) since opens are auto-generated.
    let validation_errors: Vec<_> = ledger.errors.iter().filter(|e| e.code == "E1001").collect();
    assert!(
        validation_errors.is_empty(),
        "auto_accounts should prevent E1001 (account not opened). Got: {validation_errors:?}"
    );
}

/// Test the interaction between booking and plugins: booking runs first,
/// then plugins see booked transactions.
///
/// With FIFO booking + `auto_accounts`: the sell transaction should match
/// lot 1 (FIFO) without ambiguity, and `auto_accounts` should generate
/// opens for the implicitly-used accounts.
#[test]
fn test_plugin_and_booking_interaction() {
    use rustledger_loader::{LoadOptions, load};

    let path = fixtures_path("fifo_with_plugin.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load FIFO + plugin file");

    // auto_accounts should have generated opens
    let opens: Vec<_> = ledger
        .directives
        .iter()
        .filter_map(|d| {
            if let rustledger_core::Directive::Open(o) = &d.value {
                Some(o.account.to_string())
            } else {
                None
            }
        })
        .collect();

    assert!(
        opens.iter().any(|a| a == "Assets:Stock"),
        "auto_accounts should generate Open for Assets:Stock. Opens: {opens:?}"
    );
    assert!(
        opens.iter().any(|a| a == "Assets:Cash"),
        "auto_accounts should generate Open for Assets:Cash. Opens: {opens:?}"
    );

    // FIFO booking should have resolved the sell without ambiguity error.
    // The sell is -5 CORP {} which should match lot 1 (cost 1 USD) under FIFO.
    let booking_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.message.contains("ambiguous"))
        .collect();
    assert!(
        booking_errors.is_empty(),
        "FIFO booking should resolve sell without ambiguity. Errors: {booking_errors:?}"
    );

    // No validation errors expected (auto_accounts generates opens, FIFO resolves lots)
    assert!(
        ledger.errors.is_empty(),
        "No errors expected with FIFO + auto_accounts. Got: {:?}",
        ledger.errors
    );
}

/// Test that unknown plugin names are gracefully skipped without crashing.
///
/// The loader's `run_plugins()` only executes native plugins. Non-native
/// plugin names (Python modules, unknown names) are silently skipped.
/// This test verifies the pipeline doesn't panic or error on unknown plugins.
#[test]
fn test_unknown_plugin_skipped_gracefully() {
    use rustledger_loader::{LoadOptions, load};

    let path = fixtures_path("unknown_plugin.beancount");
    let ledger =
        load(&path, &LoadOptions::default()).expect("should load file with unknown plugin");

    // Unknown plugins should NOT crash the pipeline — they report an error
    // but loading continues with the remaining directives.
    assert!(
        !ledger.directives.is_empty(),
        "Ledger should still have directives even with unknown plugin"
    );

    // Should report the plugin as not found (not silently skip)
    assert!(
        ledger.errors.iter().any(|e| e.phase == "plugin"),
        "expected a plugin error for unknown plugin, got: {:?}",
        ledger.errors.iter().map(|e| &e.message).collect::<Vec<_>>()
    );
}

/// Test that plugin-synthesized directives are visible in the `Ledger`.
/// This verifies that the directive conversion round-trip (`Directive` →
/// `DirectiveWrapper` → `Directive`) preserves the synthesized data.
#[test]
fn test_plugin_output_directives_visible_in_ledger() {
    use rustledger_loader::{LoadOptions, load};

    let path = fixtures_path("auto_accounts_plugin.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load");

    // Count directives: the file has 2 transactions. auto_accounts should
    // add 3 open directives (Assets:Bank:Checking, Income:Salary, Expenses:Food).
    // Total should be at least 5.
    let total = ledger.directives.len();
    let txn_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count();
    let open_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Open(_)))
        .count();

    assert_eq!(txn_count, 2, "Should have 2 transactions");
    assert!(
        open_count >= 3,
        "auto_accounts should synthesize at least 3 Open directives. Got {open_count}"
    );
    assert!(
        total >= 5,
        "Total directives should be at least 5 (2 txn + 3 opens). Got {total}"
    );
}

/// Test that parallel loading of multiple sibling includes produces
/// the same results as sequential loading. The fixture has a root file
/// with 3 includes (triggering the parallel path on `DiskFileSystem`).
#[test]
fn test_parallel_loading_multiple_includes() {
    use rustledger_loader::{LoadOptions, load};

    let path = fixtures_path("parallel_main.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load parallel fixture");

    // All 3 accounts should be opened (from parallel_a and parallel_b)
    let opens: Vec<_> = ledger
        .directives
        .iter()
        .filter_map(|d| {
            if let rustledger_core::Directive::Open(o) = &d.value {
                Some(o.account.to_string())
            } else {
                None
            }
        })
        .collect();

    assert!(
        opens.iter().any(|a| a == "Assets:Bank"),
        "Should have Assets:Bank from parallel_a. Opens: {opens:?}"
    );
    assert!(
        opens.iter().any(|a| a == "Expenses:Food"),
        "Should have Expenses:Food from parallel_a. Opens: {opens:?}"
    );
    assert!(
        opens.iter().any(|a| a == "Income:Salary"),
        "Should have Income:Salary from parallel_b. Opens: {opens:?}"
    );

    // 2 transactions (from parallel_a and parallel_b)
    let txn_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count();
    assert_eq!(
        txn_count, 2,
        "Should have 2 transactions from included files"
    );

    // 1 balance assertion (from parallel_c)
    let balance_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Balance(_)))
        .count();
    assert_eq!(
        balance_count, 1,
        "Should have 1 balance assertion from parallel_c"
    );

    // Options from root file should be preserved
    assert_eq!(
        ledger.options.title,
        Some("Parallel Test Ledger".to_string())
    );

    // No errors expected
    assert!(
        ledger.errors.is_empty(),
        "Parallel loading should produce no errors. Got: {:?}",
        ledger.errors
    );

    // Source map should have 4 files (root + 3 includes)
    assert_eq!(
        ledger.source_map.files().len(),
        4,
        "Source map should have 4 files"
    );
}

/// Test that WASM plugins are attempted during load (not silently skipped).
///
/// This is a regression test for issue #842: WASM plugins were parsed
/// but never executed by the loader, only by `rledger check`.
///
/// Note: the passthrough WASM plugin may fail in some environments
/// (e.g., coverage instrumentation), so we verify the plugin was
/// *attempted* (not "not found"), not that execution succeeded.
#[cfg(feature = "wasm-plugins")]
#[test]
fn test_wasm_plugin_executed_during_load() {
    use rustledger_loader::{LoadOptions, load};

    let path = fixtures_path("with_wasm_plugin.beancount");
    let options = LoadOptions::default();

    let ledger = load(&path, &options).expect("should load file with WASM plugin");

    // The key assertion: the plugin was NOT reported as "not found".
    // Before the fix, unknown plugins (including .wasm) were silently skipped
    // with no error at all. Now they're either executed or report a WASM error.
    let not_found_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.message.contains("not found") || e.message.contains("Not found"))
        .collect();
    assert!(
        not_found_errors.is_empty(),
        "WASM plugin should be recognized (not 'not found'), got: {not_found_errors:?}"
    );

    assert!(
        !ledger.directives.is_empty(),
        "directives should survive WASM plugin processing"
    );
}

/// Test that unknown plugins report an error (not silently skipped).
#[test]
fn test_unknown_plugin_reports_error() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.beancount");
    std::fs::write(
        &path,
        "plugin \"nonexistent_plugin\"\n2024-01-01 open Assets:Bank USD\n",
    )
    .unwrap();

    let options = LoadOptions::default();
    let ledger = load(&path, &options).expect("should not panic");

    // Should have an error about the unknown plugin
    assert!(
        ledger
            .errors
            .iter()
            .any(|e| e.message.contains("not found")),
        "expected 'not found' error for unknown plugin, got: {:?}",
        ledger.errors.iter().map(|e| &e.message).collect::<Vec<_>>()
    );
}

/// Test that Python module-style plugins report helpful errors when feature is disabled.
#[test]
fn test_python_module_plugin_reports_error() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.beancount");
    std::fs::write(
        &path,
        "plugin \"beancount.plugins.my_custom_plugin\"\n2024-01-01 open Assets:Bank USD\n",
    )
    .unwrap();

    let options = LoadOptions::default();
    let ledger = load(&path, &options).expect("should not panic");

    // Should have an error — not silently skip
    assert!(
        !ledger.errors.is_empty(),
        "python module plugin should produce an error, not be silently skipped"
    );
}

/// Regression for #1432: a Python plugin referenced by *module name* must give
/// an actionable error ("not supported by module name; reference the file
/// directly") rather than the misleading "execution failed: module not found",
/// which reads as a venv/PYTHONPATH problem the user cannot fix.
#[cfg(feature = "python-plugins")]
#[test]
fn test_python_module_plugin_error_is_actionable() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.beancount");
    // A module name that the host Python cannot resolve, so the message is
    // deterministic regardless of what is installed.
    std::fs::write(
        &path,
        "plugin \"definitely.not.a.real.module.zzz\"\n2024-01-01 open Assets:Bank USD\n",
    )
    .unwrap();

    let options = LoadOptions::default();
    let ledger = load(&path, &options).expect("should not panic");

    let plugin_err = ledger
        .errors
        .iter()
        .find(|e| e.message.contains("definitely.not.a.real.module.zzz"))
        .unwrap_or_else(|| {
            panic!(
                "expected a plugin error, got: {:?}",
                ledger.errors.iter().map(|e| &e.message).collect::<Vec<_>>()
            )
        });

    // Actionable: names the unsupported form and points at the file-path fix.
    assert!(
        plugin_err.message.contains("not supported by module name")
            && plugin_err.message.contains("reference the file directly"),
        "expected an actionable file-path message, got: {:?}",
        plugin_err.message
    );
    // Must NOT surface the misleading raw runtime error.
    assert!(
        !plugin_err.message.contains("execution failed"),
        "should not surface the confusing 'execution failed' wrapper, got: {:?}",
        plugin_err.message
    );
}

/// Test that missing WASM file produces a clear error.
#[cfg(feature = "wasm-plugins")]
#[test]
fn test_missing_wasm_plugin_reports_error() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.beancount");
    std::fs::write(
        &path,
        "plugin \"does_not_exist.wasm\"\n2024-01-01 open Assets:Bank USD\n",
    )
    .unwrap();

    let options = LoadOptions::default();
    let ledger = load(&path, &options).expect("should not panic");

    assert!(
        ledger
            .errors
            .iter()
            .any(|e| e.message.contains("WASM") && e.message.contains("failed")),
        "expected WASM error for missing file, got: {:?}",
        ledger.errors.iter().map(|e| &e.message).collect::<Vec<_>>()
    );
}

// ----- precision: N metadata on commodity directives (issue #991) ------------
//
// All tests use load_raw (not the full load() path) so the assertions stay
// scoped to display_context construction and aren't affected by validation /
// booking. Validator behavior for invalid values is exercised separately.

#[test]
fn precision_metadata_sets_fixed_precision() {
    // `precision: 2` alone should pin USD to 2dp regardless of the inferred
    // dp distribution (here 4dp would normally win under MostCommon).
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_meta.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 commodity USD
  precision: 2

2024-01-01 open Assets:Cash
2024-01-01 open Income:Salary

2024-01-15 * "test"
  Assets:Cash       100.0000 USD
  Income:Salary
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(
        result.display_context.get_precision("USD"),
        Some(2),
        "commodity precision metadata should pin USD to 2dp"
    );
    assert!(result.display_context.has_fixed_precision("USD"));
}

#[test]
fn precision_metadata_zero_is_valid() {
    // JPY-style integer-only currency: `precision: 0` must be honored.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_zero.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 commodity JPY
  precision: 0

2024-01-01 open Assets:Cash
2024-01-15 * "yen"
  Assets:Cash    1000 JPY
  Assets:Cash   -1000 JPY
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(result.display_context.get_precision("JPY"), Some(0));
}

#[test]
fn precision_metadata_wins_over_option_display_precision() {
    // option says 2dp (`USD:0.01` — the colon-encoded form rledger's
    // option parser accepts; precision = scale of the example value),
    // commodity meta says 4dp → meta wins (per #991).
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_vs_option.beancount");
    std::fs::write(
        &path,
        r#"option "display_precision" "USD:0.01"

2024-01-01 commodity USD
  precision: 4

2024-01-01 open Assets:Cash
2024-01-15 * "test"
  Assets:Cash    1.00 USD
  Assets:Cash   -1.00 USD
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(
        result.display_context.get_precision("USD"),
        Some(4),
        "commodity metadata must override option display_precision"
    );
}

#[test]
fn precision_metadata_multi_declaration_last_wins() {
    // Two commodity directives for USD; the second's precision wins.
    // Last-wins matches typical option-stacking semantics.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_multi.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 commodity USD
  precision: 2

2024-06-01 commodity USD
  precision: 6

2024-01-01 open Assets:Cash
2024-01-15 * "test"
  Assets:Cash    1 USD
  Assets:Cash   -1 USD
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(
        result.display_context.get_precision("USD"),
        Some(6),
        "last commodity declaration's precision must win"
    );
}

#[test]
fn precision_metadata_invalid_falls_back_to_inference() {
    // `precision: -1` is invalid → loader silently skips it. With no
    // `option "display_precision"` set, inference takes over (USD postings
    // are 4dp in this fixture). The option-present case is covered
    // separately by `precision_metadata_invalid_with_option_keeps_option`.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_invalid.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 commodity USD
  precision: -1

2024-01-01 open Assets:Cash
2024-01-15 * "test"
  Assets:Cash    1.2345 USD
  Assets:Cash   -1.2345 USD
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(
        result.display_context.get_precision("USD"),
        Some(4),
        "invalid precision must fall back to inferred dp"
    );
    assert!(
        !result.display_context.has_fixed_precision("USD"),
        "invalid precision must NOT install a fixed override"
    );
}

#[test]
fn precision_metadata_non_integer_falls_back() {
    // `precision: 2.5` is non-integer → invalid → inference wins (3dp here).
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_non_integer.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 commodity USD
  precision: 2.5

2024-01-01 open Assets:Cash
2024-01-15 * "test"
  Assets:Cash    1.234 USD
  Assets:Cash   -1.234 USD
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(result.display_context.get_precision("USD"), Some(3));
    assert!(!result.display_context.has_fixed_precision("USD"));
}

#[test]
fn precision_metadata_invalid_with_option_keeps_option() {
    // option says 2dp; commodity meta is invalid (-1). The invalid value is
    // ignored; the option override stays at 2dp. Pins the precedence stack
    // documented in docs/commands/query.md ("Overriding inference"):
    //   valid precision metadata > option "display_precision" > inference.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_invalid_with_option.beancount");
    std::fs::write(
        &path,
        r#"option "display_precision" "USD:0.01"

2024-01-01 commodity USD
  precision: -1

2024-01-01 open Assets:Cash
2024-01-15 * "test"
  Assets:Cash    1.2345 USD
  Assets:Cash   -1.2345 USD
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(
        result.display_context.get_precision("USD"),
        Some(2),
        "option fixed precision must persist when commodity meta is invalid"
    );
    assert!(
        result.display_context.has_fixed_precision("USD"),
        "option fixed override must remain in effect"
    );
}

#[test]
fn precision_metadata_valid_then_invalid_keeps_first() {
    // Same currency declared twice: first valid (2), second invalid (-1).
    // The invalid declaration is silently skipped by the loader, so the
    // earlier valid override stays in place. This pins the
    // "first-valid-wins-when-later-is-invalid" behavior — it's a
    // deliberate choice over strict last-wins because falling back to
    // inference because of a typo two pages later would be more
    // surprising. The validator still emits E5003 for the bad one
    // (covered separately).
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_valid_then_invalid.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 commodity USD
  precision: 2

2024-06-01 commodity USD
  precision: -1

2024-01-01 open Assets:Cash
2024-01-15 * "test"
  Assets:Cash    1.2345 USD
  Assets:Cash   -1.2345 USD
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(
        result.display_context.get_precision("USD"),
        Some(2),
        "earlier valid precision must persist when a later declaration is invalid"
    );
    assert!(result.display_context.has_fixed_precision("USD"));
}

#[test]
fn precision_metadata_string_value_falls_back() {
    // `precision: "abc"` is the wrong MetaValue variant → invalid →
    // inference wins (2dp here).
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("precision_string.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 commodity USD
  precision: "abc"

2024-01-01 open Assets:Cash
2024-01-15 * "test"
  Assets:Cash    1.23 USD
  Assets:Cash   -1.23 USD
"#,
    )
    .unwrap();
    let result = load_raw(&path).expect("load");
    assert_eq!(result.display_context.get_precision("USD"), Some(2));
    assert!(!result.display_context.has_fixed_precision("USD"));
}

#[test]
fn same_date_directives_keep_file_order_after_booking() {
    // Issue #1049: directives reach downstream consumers in Python's
    // `(date, type_priority, lineno)` order, so BQL output does not
    // diverge from bean-query on same-date tie-breaks.
    //
    // This fixture has a Sell stamped *before* a Buy on the same date.
    // Booking no longer reorders them (#2093 — that reordering changed
    // which lots a match could see), so this pins the property directly:
    // what booking iterated is what consumers see. The Sell names its lot
    // explicitly, so it resolves against the earlier-dated purchase and is
    // order-independent.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("same_date_order.beancount");
    std::fs::write(
        &path,
        r#"2024-01-01 open Assets:Stock
2024-01-01 open Assets:Cash
2024-01-01 open Equity:Opening

2024-01-10 * "Initial cash"
  Assets:Cash       2000.00 USD
  Equity:Opening   -2000.00 USD

2024-01-12 * "Buy — the lot the Sell names"
  Assets:Stock     10 STK {100.00 USD}
  Assets:Cash   -1000.00 USD

2024-01-15 * "Sell — appears first in file"
  Assets:Stock     -5 STK {100.00 USD}
  Assets:Cash     500.00 USD

2024-01-15 * "Buy — appears second in file, same date as the Sell"
  Assets:Stock     10 STK {120.00 USD}
  Assets:Cash   -1200.00 USD
"#,
    )
    .unwrap();
    let options = LoadOptions::default();
    let ledger = load(&path, &options).expect("should load");

    // Booking succeeded: the Sell names {100.00 USD}, which the
    // 2024-01-12 purchase supplies, so the same-date Buy at {120.00 USD}
    // is irrelevant to it.
    assert!(
        ledger
            .errors
            .iter()
            .all(|e| !matches!(e.severity, ErrorSeverity::Error)),
        "booking should succeed across same-date sell-before-buy: {:?}",
        ledger
            .errors
            .iter()
            .filter(|e| matches!(e.severity, ErrorSeverity::Error))
            .collect::<Vec<_>>()
    );

    // Find the two same-date transactions and assert file order is
    // preserved: the textually-first "Sell" before the textually-second "Buy".
    let target_date = jiff::civil::date(2024, 1, 15);
    let txns_on_date: Vec<&str> = ledger
        .directives
        .iter()
        .filter_map(|d| {
            if let rustledger_core::Directive::Transaction(t) = &d.value
                && t.date == target_date
            {
                return Some(t.narration.as_str());
            }
            None
        })
        .collect();
    assert_eq!(
        txns_on_date.len(),
        2,
        "expected two same-date transactions, got {txns_on_date:?}"
    );
    assert!(
        txns_on_date[0].starts_with("Sell"),
        "textually-first Sell should come first after post-booking sort, got: {txns_on_date:?}"
    );
    assert!(
        txns_on_date[1].starts_with("Buy"),
        "textually-second Buy should come second, got: {txns_on_date:?}"
    );
}

#[test]
fn same_date_buy_after_sell_does_not_make_an_empty_cost_spec_ambiguous() {
    // #2093. The Sell uses an empty cost spec and is written BEFORE a
    // same-date Buy. At the moment the Sell books, the account holds exactly
    // one lot, so `{}` is unambiguous — which is what Python reports, because
    // it books same-date entries by `lineno`.
    //
    // Booking used to float cost augmentations ahead of reductions within a
    // date (#841), which put the second lot in the inventory before the Sell
    // ran and turned an unambiguous `{}` into an AmbiguousMatch. #841 itself
    // does not need that reordering: see `booking_sort_key`.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("same_date_empty_spec.beancount");
    std::fs::write(
        &path,
        r#"2020-01-01 open Assets:Invest:Stock AAPL
2020-01-01 open Income:Gains USD
2020-01-01 open Assets:Cash USD

2020-01-01 * "Deposit"
  Assets:Cash        5000 USD
  Income:Gains      -5000 USD

2020-06-01 * "Buy 10 AAPL"
  Assets:Invest:Stock  10 AAPL {100 USD}
  Assets:Cash       -1000 USD

2020-12-01 * "Sell 10 AAPL"
  Assets:Invest:Stock -10 AAPL {} @ 120 USD
  Assets:Cash        1200 USD
  Income:Gains       -200 USD

2020-12-01 * "Buy 20 AAPL"
  Assets:Invest:Stock  20 AAPL {130 USD}
  Assets:Cash       -2600 USD

2020-12-02 balance Assets:Invest:Stock  20 AAPL
2020-12-02 balance Assets:Cash         2600 USD
"#,
    )
    .unwrap();
    let ledger = load(&path, &LoadOptions::default()).expect("should load");
    let errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| matches!(e.severity, ErrorSeverity::Error))
        .collect();
    assert!(
        errors.is_empty(),
        "the sell sees one lot when it books, so `{{}}` is unambiguous, and \
         both balance assertions hold: {errors:?}"
    );
}

#[test]
fn same_date_reordering_does_not_change_which_lot_hifo_selects() {
    // #2093, the silent half. The reordering did not only turn valid ledgers
    // into errors — where it did NOT error it could still change the answer.
    //
    // HIFO takes the highest-cost lot available *at the moment the sale
    // books*. Here the expensive lot is bought after the sale in file order,
    // so Python never offers it to the sale: the cheap lot goes, and 5 X
    // {50} + 10 X {80} = 1050.00 USD of basis remains. Floating the buys
    // ahead of the sale offered HIFO the expensive lot instead, leaving
    // 10 X {50} + 5 X {80} = 900.00 USD.
    //
    // Neither version reports an error. Verified against beancount 3.2.3,
    // which answers 1050.00 USD.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("hifo_same_date.beancount");
    std::fs::write(
        &path,
        r#"option "operating_currency" "USD"
2020-01-01 open Assets:Inv "HIFO"
2020-01-01 open Assets:Cash
2020-01-01 open Income:PnL

2020-06-01 * "buy cheap"
  Assets:Inv    10 X {50.00 USD}
  Assets:Cash  -500.00 USD

2020-06-01 * "sell"
  Assets:Inv    -5 X {} @ 90.00 USD
  Assets:Cash  450.00 USD
  Income:PnL

2020-06-01 * "buy expensive - written AFTER the sell"
  Assets:Inv    10 X {80.00 USD}
  Assets:Cash  -800.00 USD
"#,
    )
    .unwrap();
    let ledger = load(&path, &LoadOptions::default()).expect("should load");
    assert!(
        ledger
            .errors
            .iter()
            .all(|e| !matches!(e.severity, ErrorSeverity::Error)),
        "fixture books cleanly on both sides of this fix; that is the point"
    );

    // Which lot did the sale take? Assert on the booked cost, not on the
    // absence of errors — an error is exactly what this case does NOT
    // produce when it is wrong.
    let sold_at = ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            rustledger_core::Directive::Transaction(t) if t.narration.as_str() == "sell" => t
                .postings
                .iter()
                .find(|p| p.account.as_str() == "Assets:Inv")
                .and_then(|p| p.cost.as_deref())
                .and_then(|c| c.number.as_ref()),
            _ => None,
        })
        .expect("the sell posting should be booked against a lot");
    let rustledger_core::CostNumber::PerUnit { value } = sold_at else {
        panic!("expected a resolved per-unit cost, got {sold_at:?}");
    };
    assert_eq!(
        *value,
        rust_decimal::Decimal::new(5000, 2),
        "HIFO must take the 50.00 lot -- the only one bought before this sale. \
         Taking 80.00 means a same-date buy written later was floated ahead of it."
    );
}

// ─── Zero-value interpolated posting handling (#877 + Python compat) ────
//
// Two competing invariants:
//
// 1. (#877) When an elided posting interpolates to zero on an account that
//    was never `open`ed, validation must still emit E1001. Pruning the
//    posting before validation hides the error.
//
// 2. (Python compat) When the elided posting interpolates to zero on a
//    legitimately-opened account, user-facing output (BQL, JSON, format)
//    should NOT show it. Python beancount drops these from its rendered
//    output; rledger should too.
//
// The fix: the loader's `process()` runs `validate_early` BEFORE
// booking, so account-presence checks (E1001) fire on every elided
// posting — including ones that would later interpolate to zero.
// Then booking runs and prunes zero-value interpolated postings (to
// match Python's user-facing display). Then `validate_late` runs for
// balance/inventory checks. See `rustledger_validate::Phase` and the
// "Python Compatibility Policy" section in AGENTS.md.

#[test]
fn test_zero_interpolated_posting_pruned_on_opened_account() {
    use rustledger_loader::{LoadOptions, process};

    let tmp = tempfile::tempdir().expect("tempdir");
    let path = tmp.path().join("zero_interp.beancount");
    std::fs::write(
        &path,
        "option \"operating_currency\" \"USD\"\n\
         2020-01-01 open Assets:Bank USD\n\
         2020-01-01 open Income:Trading\n\
         \n\
         2020-01-15 * \"Balanced trade with zero income\"\n  \
         Assets:Bank      100 USD\n  \
         Assets:Bank     -100 USD\n  \
         Income:Trading\n",
    )
    .unwrap();

    let raw = rustledger_loader::load_raw(&path).expect("load raw");
    let ledger = process(raw, &LoadOptions::default()).expect("process");

    let txn = ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            rustledger_core::Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .expect("transaction present");

    // The Income:Trading posting was interpolated to 0 USD and should
    // have been pruned post-validation.
    let accounts: Vec<&str> = txn.postings.iter().map(|p| p.account.as_str()).collect();
    assert!(
        !accounts.contains(&"Income:Trading"),
        "zero-value interpolated Income:Trading should be pruned, got: {accounts:?}"
    );
    assert_eq!(txn.postings.len(), 2, "expected only the two cash postings");

    // No validation errors expected on opened accounts.
    let errors: Vec<&str> = ledger.errors.iter().map(|e| e.message.as_str()).collect();
    assert!(
        errors.is_empty(),
        "expected no errors on legitimately-opened accounts, got: {errors:?}"
    );
}

#[test]
fn test_zero_interpolated_posting_keeps_e1001_on_unopened_account() {
    // Reproduces #877. The interpolated posting on Expenses:NeverOpened
    // resolves to 0 USD but must still surface as E1001 because the
    // account was never opened.
    use rustledger_loader::{LoadOptions, process};

    let tmp = tempfile::tempdir().expect("tempdir");
    let path = tmp.path().join("issue877.beancount");
    std::fs::write(
        &path,
        "option \"operating_currency\" \"USD\"\n\
         2020-01-01 open Assets:Bank USD\n\
         \n\
         2020-01-15 * \"Zero balance to unopened account\"\n  \
         Assets:Bank  0.00 USD\n  \
         Expenses:NeverOpened\n",
    )
    .unwrap();

    let raw = rustledger_loader::load_raw(&path).expect("load raw");
    let ledger = process(raw, &LoadOptions::default()).expect("process");

    let has_e1001 = ledger.errors.iter().any(|e| e.code == "E1001");
    assert!(
        has_e1001,
        "expected E1001 for never-opened account (per #877); got errors: {:?}",
        ledger.errors.iter().map(|e| &e.code).collect::<Vec<_>>()
    );
}

#[test]
fn test_non_zero_interpolated_posting_is_preserved() {
    // Sanity: only ZERO-value interpolated postings are pruned. A
    // legitimate interpolated residual (non-zero) must stay in output.
    use rustledger_loader::{LoadOptions, process};

    let tmp = tempfile::tempdir().expect("tempdir");
    let path = tmp.path().join("nonzero_interp.beancount");
    std::fs::write(
        &path,
        "option \"operating_currency\" \"USD\"\n\
         2020-01-01 open Assets:Bank USD\n\
         2020-01-01 open Income:Trading\n\
         \n\
         2020-01-15 * \"Trade with non-zero income\"\n  \
         Assets:Bank      150 USD\n  \
         Assets:Bank     -100 USD\n  \
         Income:Trading\n",
    )
    .unwrap();

    let raw = rustledger_loader::load_raw(&path).expect("load raw");
    let ledger = process(raw, &LoadOptions::default()).expect("process");

    let txn = ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            rustledger_core::Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .expect("transaction present");

    let income = txn
        .postings
        .iter()
        .find(|p| p.account.as_str() == "Income:Trading")
        .expect("Income:Trading should still be present (interpolated -50 USD)");
    let amount = income
        .units
        .as_ref()
        .and_then(|u| u.as_amount())
        .expect("filled");
    assert_eq!(amount.number, rust_decimal::Decimal::from(-50));
}

// (Test for the INTERPOLATED_MARKER side channel was deleted with the
// rest of that workaround when the validate-phase-split landed; the
// marker no longer exists.)

/// Regression for the booking-failure partition: when a transaction
/// fails booking (e.g. `NoMatchingLot`), the loader removes it from
/// the directive flow that regular plugins and Late validation see,
/// then re-merges it for the final `Ledger.directives` output.
/// Without partition, the failed txn's unresolved-cost state cascades
/// into misleading downstream validation errors (and the prior
/// `failed_bookings`-keyed-by-span workaround broke under plugins
/// that round-trip directives through the wrapper protocol).
#[test]
fn test_booking_failure_partitioned_from_late_validation() {
    use rustledger_core::Directive;
    use rustledger_loader::{LoadOptions, load};

    let path = fixtures_path("booking_failure_partition.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load");

    // Exactly one booking failure for the failed txn.
    let book_errors: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.is_booking_failure())
        .collect();
    assert_eq!(
        book_errors.len(),
        1,
        "expected exactly one booking failure on the failing txn; got: {book_errors:?}"
    );

    // No cascading validation errors — partition keeps the failed txn
    // out of Late's iteration. The booking failure itself carries an
    // E4xxx code (#2631), so it is excluded by origin, not by code.
    let cascading: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| !e.is_booking_failure())
        .filter(|e| e.code.starts_with('E') || e.code.starts_with('W'))
        .collect();
    assert!(
        cascading.is_empty(),
        "no validation errors expected after partition; got: {cascading:?}"
    );

    // The failed txn is still present in the output for the user to
    // see — we partition during processing, but re-merge for display.
    let txn_count = ledger
        .directives
        .iter()
        .filter(|d| matches!(d.value, Directive::Transaction(_)))
        .count();
    assert_eq!(
        txn_count, 3,
        "all three transactions should appear in final Ledger output (including the failed one); got {txn_count}"
    );
}

/// Account-rewriting regular plugins (e.g. `rename_accounts`, `split_expenses`)
/// run AFTER the early validation phase, so the open-existence check (E1001)
/// for *explicit* postings must be deferred to the late phase — otherwise the
/// pre-rewrite account name is falsely flagged "never opened". The genuine
/// unopened case must still be caught.
#[test]
fn test_open_check_deferred_past_account_rewriting_plugins() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().expect("tempdir");

    // rename_accounts: post to `Expenses:Old`, open only the target `Expenses:New`.
    let rename = dir.path().join("rename.beancount");
    std::fs::write(
        &rename,
        "plugin \"rename_accounts\" \"{'Expenses:Old': 'Expenses:New'}\"\n\
         2020-01-01 open Assets:Cash\n\
         2020-01-01 open Expenses:New\n\
         2020-01-02 * \"x\"\n  Assets:Cash  -10.00 USD\n  Expenses:Old  10.00 USD\n",
    )
    .expect("write rename ledger");
    let ledger = load(&rename, &LoadOptions::default()).expect("load rename ledger");
    let e1001: Vec<_> = ledger.errors.iter().filter(|e| e.code == "E1001").collect();
    assert!(
        e1001.is_empty(),
        "rename_accounts must not trip E1001 on the pre-rewrite account; got: {e1001:?}"
    );

    // Regression guard: a genuine explicit posting to an unopened account
    // (no plugin) is still reported.
    let unopened = dir.path().join("unopened.beancount");
    std::fs::write(
        &unopened,
        "2020-01-01 open Assets:Cash\n\
         2020-01-02 * \"x\"\n  Assets:Cash  -10.00 USD\n  Expenses:NeverOpened  10.00 USD\n",
    )
    .expect("write unopened ledger");
    let ledger2 = load(&unopened, &LoadOptions::default()).expect("load unopened ledger");
    assert!(
        ledger2.errors.iter().any(|e| e.code == "E1001"),
        "a genuine unopened account must still be flagged E1001; got: {:?}",
        ledger2.errors
    );
}

/// Load `source` from a temp file and return its diagnostics' codes and
/// messages, minus the advisory-only E1004 (close with a non-zero balance:
/// rledger-only, not shown by `rledger check`, and not a beancount error).
fn load_codes(source: &str) -> Vec<(String, String)> {
    use rustledger_loader::{LoadOptions, load};
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("ledger.beancount");
    std::fs::write(&path, source).expect("write ledger");
    let ledger = load(&path, &LoadOptions::default()).expect("load ledger");
    ledger
        .errors
        .iter()
        .filter(|e| e.code != "E1004")
        .map(|e| (e.code.clone(), e.message.clone()))
        .collect()
}

/// #2648: validation runs on what the regular plugins produced, as in
/// beancount (plugins, then validation). Each ledger below is what
/// `bean-check` reports for it.
#[test]
fn test_renaming_plugin_is_validated_under_the_new_names() {
    // A renamed pad + balance: the pad fills the renamed account. Was a
    // false E2001 + E2003 (the pad was registered under the old name).
    let errors = load_codes(
        "plugin \"rename_accounts\" \"{'Cash': 'Money'}\"\n\
         2020-01-01 open Assets:Cash\n\
         2020-01-01 open Equity:Opening\n\
         2020-01-02 pad Assets:Cash Equity:Opening\n\
         2020-01-05 balance Assets:Cash 100 USD\n",
    );
    assert!(errors.is_empty(), "renamed pad + balance: {errors:?}");

    // A balance and close on the old name, only the new name opened. Was a
    // false E1001 twice.
    let errors = load_codes(
        "plugin \"rename_accounts\" \"{'Assets:Cash': 'Assets:Money'}\"\n\
         2020-01-01 open Assets:Money\n\
         2020-01-01 open Equity:Opening\n\
         2020-01-03 * \"x\"\n  Assets:Cash 100 USD\n  Equity:Opening\n\
         2020-01-04 balance Assets:Cash 100 USD\n\
         2020-01-05 close Assets:Cash\n",
    );
    assert!(errors.is_empty(), "renamed balance + close: {errors:?}");

    // An ELIDED posting on the old name, only the new name opened. Was a
    // false E1001 (elided postings were judged before the plugin ran).
    let errors = load_codes(
        "plugin \"rename_accounts\" \"{'Expenses:Old': 'Expenses:New'}\"\n\
         2020-01-01 open Assets:Cash\n\
         2020-01-01 open Expenses:New\n\
         2020-01-02 * \"x\"\n  Assets:Cash  -10.00 USD\n  Expenses:Old\n",
    );
    assert!(errors.is_empty(), "renamed elided posting: {errors:?}");

    // Two opens renamed onto one account: a duplicate open. Was missed.
    let errors = load_codes(
        "plugin \"rename_accounts\" \"{'Expenses:Food:Groceries': 'Expenses:Dining'}\"\n\
         2020-01-01 open Assets:Cash\n\
         2020-01-01 open Expenses:Food:Groceries\n\
         2020-01-01 open Expenses:Dining\n\
         2020-01-01 open Equity:Opening\n\
         2020-01-02 pad Assets:Cash Equity:Opening\n\
         2020-01-05 balance Assets:Cash 100 USD\n\
         2020-01-06 * \"x\"\n  Expenses:Food:Groceries 10 USD\n  Assets:Cash\n\
         2020-01-07 note Expenses:Food:Groceries \"hi\"\n\
         2020-12-31 close Expenses:Food:Groceries\n",
    );
    let codes: Vec<&str> = errors.iter().map(|(c, _)| c.as_str()).collect();
    assert_eq!(codes, ["E1002"], "duplicate open from a rename: {errors:?}");
}

/// #2648: a `close` a plugin inserted (`close_tree` closing a sub-account
/// with its parent) closes that account for later postings, as in beancount
/// ("Invalid reference to inactive account").
#[test]
fn test_close_tree_inserted_close_is_validated() {
    let errors = load_codes(
        "plugin \"close_tree\"\n\
         2020-01-01 open Assets:Bank\n\
         2020-01-01 open Assets:Bank:Checking\n\
         2020-01-01 open Equity:Opening\n\
         2020-02-01 close Assets:Bank\n\
         2020-03-01 * \"after close\"\n  Assets:Bank:Checking 5 USD\n  Equity:Opening\n",
    );
    let closed = errors
        .iter()
        .filter(|(c, m)| c == "E1003" && m.contains("Assets:Bank:Checking"))
        .count();
    assert_eq!(
        closed, 1,
        "posting after a plugin-inserted close: {errors:?}"
    );
}

/// `close_tree` closing a tree by a parent that was never opened: the
/// opened sub-account is closed and the parent's own `close` dropped, so
/// the ledger is clean, as `bean-check` finds it. The kept `close` was
/// reported as closing an account that was never opened (`E1001`). A
/// posting to the closed sub-account afterwards is still caught.
#[test]
fn test_close_tree_closes_a_tree_by_an_unopened_parent() {
    let errors = load_codes(
        "plugin \"close_tree\"\n\
         2020-01-01 open Assets:Bank:Checking\n\
         2020-01-01 open Equity:Opening\n\
         2020-01-02 * \"in\"\n  Assets:Bank:Checking 5 USD\n  Equity:Opening\n\
         2020-01-03 * \"out\"\n  Assets:Bank:Checking -5 USD\n  Equity:Opening\n\
         2020-02-01 close Assets:Bank\n",
    );
    assert!(errors.is_empty(), "{errors:?}");
    let after = load_codes(
        "plugin \"close_tree\"\n\
         2020-01-01 open Assets:Bank:Checking\n\
         2020-01-01 open Equity:Opening\n\
         2020-02-01 close Assets:Bank\n\
         2020-03-01 * \"after close\"\n  Assets:Bank:Checking 5 USD\n  Equity:Opening\n",
    );
    let codes: Vec<&str> = after.iter().map(|(c, _)| c.as_str()).collect();
    assert_eq!(codes, ["E1003"], "{after:?}");
}

/// #2651: a `balance` a plugin inserted (`check_drained`) gets the open's
/// currency-constraint check a written one gets. beancount reports the
/// transaction's currency, the inserted balance's currency, and its failure.
#[test]
fn test_plugin_inserted_balance_gets_currency_check() {
    let errors = load_codes(
        "plugin \"check_drained\"\n\
         2020-01-01 open Assets:Cash USD\n\
         2020-01-01 open Equity:Opening\n\
         2020-01-03 * \"x\"\n  Assets:Cash 10 EUR\n  Equity:Opening\n\
         2020-01-05 close Assets:Cash\n",
    );
    assert!(
        errors
            .iter()
            .any(|(c, m)| c == "E5002" && m.contains("Balance directive")),
        "inserted balance in a disallowed currency: {errors:?}"
    );
    let codes: Vec<&str> = errors.iter().map(|(c, _)| c.as_str()).collect();
    assert_eq!(
        codes.iter().filter(|c| **c == "E5002").count(),
        2,
        "{errors:?}"
    );
    assert_eq!(
        codes.iter().filter(|c| **c == "E2001").count(),
        1,
        "{errors:?}"
    );
}

/// The rustledger#877 strictness (an incomplete posting to an unopened
/// account that booking interpolates to zero and drops is still reported;
/// beancount misses it) covers a bare-currency posting as well as a fully
/// elided one.
#[test]
fn test_zero_interpolated_posting_to_unopened_account_is_reported() {
    for leg in ["Expenses:Unopened", "Expenses:Unopened USD"] {
        let errors = load_codes(&format!(
            "2020-01-01 open Assets:Cash\n\
             2020-01-03 * \"zero\"\n  Assets:Cash 0 USD\n  {leg}\n"
        ));
        assert_eq!(
            errors
                .iter()
                .filter(|(c, m)| c == "E1001" && m.contains("Expenses:Unopened"))
                .count(),
            1,
            "{leg}: {errors:?}"
        );
    }
}

/// A transaction booking refused never reaches the late phase, but its
/// postings' account errors are still reported (from the early phase's
/// held judgment). Stricter than beancount, which drops the refused entry
/// and reports only the booking error; the unopened account is a real,
/// separate problem, and the posting-after-close half was already reported
/// this way before #2648.
#[test]
fn test_refused_transaction_keeps_its_account_errors() {
    let errors = load_codes(
        "2020-01-01 open Assets:Stock\n\
         2020-01-01 open Assets:Cash\n\
         2020-01-02 * \"buy\"\n  Assets:Stock 1 HOOL {10 USD}\n  Assets:Cash -10 USD\n\
         2020-01-03 * \"sell unmatched lot\"\n  Assets:Stock -1 HOOL {20 USD}\n  \
         Assets:Cash 20 USD\n  Expenses:NeverOpened -10 USD\n",
    );
    assert_eq!(
        errors
            .iter()
            .filter(|(c, m)| c == "E1001" && m.contains("Expenses:NeverOpened"))
            .count(),
        1,
        "{errors:?}"
    );
}

/// #2687 + #2686: `forecast` replaces a `#` template with copies, which
/// keep the template's location as beancount's copies keep its meta. An
/// unopened account is reported once per copy, at the template's line, as
/// `bean-check` reports it. The template itself, deleted by the plugin, is
/// not reported a third time from the early phase's held judgment.
#[test]
fn test_forecast_copies_report_at_the_template() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("ledger.beancount");
    std::fs::write(
        &path,
        "plugin \"forecast\"\n\
         2026-01-01 open Assets:Cash\n\
         2026-01-05 # \"Rent [MONTHLY REPEAT 2 TIMES]\"\n  \
         Expenses:Rent  100 USD\n  Assets:Cash\n",
    )
    .expect("write ledger");
    let ledger = load(&path, &LoadOptions::default()).expect("load ledger");
    let unopened: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.code == "E1001" && e.message.contains("Expenses:Rent"))
        .collect();
    assert_eq!(unopened.len(), 2, "{:?}", ledger.errors);
    for e in unopened {
        let loc = e
            .location
            .as_ref()
            .unwrap_or_else(|| panic!("a copy's error has a location: {e:?}"));
        assert_eq!(loc.line, 3, "at the template: {e:?}");
    }
}

/// The deferred E1001 dedup is keyed per-posting (`file_id`, span), not per
/// (account, date): two transactions on the SAME date posting to the SAME
/// unopened account — one elided (reported early), one explicit (reported
/// late) — must BOTH be flagged, not silently deduped to one.
#[test]
fn test_e1001_dedup_is_per_posting_not_account_date() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("samedate.beancount");
    std::fs::write(
        &path,
        "2020-01-01 open Assets:Cash\n\
         2020-01-01 * \"elided\"\n  Assets:Cash  -5.00 USD\n  Expenses:Same\n\
         2020-01-01 * \"explicit\"\n  Assets:Cash  -7.00 USD\n  Expenses:Same  7.00 USD\n",
    )
    .expect("write ledger");
    let ledger = load(&path, &LoadOptions::default()).expect("load ledger");
    let same_acct_e1001 = ledger
        .errors
        .iter()
        .filter(|e| e.code == "E1001" && e.message.contains("Expenses:Same"))
        .count();
    assert_eq!(
        same_acct_e1001, 2,
        "both same-date postings to the unopened account must be reported; got: {:?}",
        ledger.errors
    );
}

/// #1911 end-to-end: a units number elided next to a per-unit cost must be
/// solved from the COST currency's residual and booked as a real lot.
///
/// The unit tests in `rustledger-booking` pin `interpolate` itself; this pins
/// the whole pipeline (parse -> interpolate -> book -> validate), which is where
/// the bug was found. Before the fix the posting was registered under HOOL,
/// solved to `0 HOOL`, pruned, and the transaction was reported as unbalanced
/// by the full `-600.00 USD`.
#[test]
fn test_units_number_elided_with_cost_is_solved_and_booked() {
    use rustledger_loader::{LoadOptions, process};

    let tmp = tempfile::tempdir().expect("tempdir");
    let path = tmp.path().join("issue1911.beancount");
    std::fs::write(
        &path,
        "2010-01-01 open Assets:Account1\n\
         2010-01-01 open Assets:Account2\n\
         \n\
         2010-05-28 * \"units number elided beside a per-unit cost\"\n  \
         Assets:Account1            HOOL {300.00 USD}\n  \
         Assets:Account2    -600.00 USD\n",
    )
    .unwrap();

    let raw = rustledger_loader::load_raw(&path).expect("load raw");
    let ledger = process(raw, &LoadOptions::default()).expect("process");

    assert!(
        ledger.errors.is_empty(),
        "should balance once the units are solved, got {:?}",
        ledger.errors.iter().map(|e| &e.message).collect::<Vec<_>>()
    );

    let txn = ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            rustledger_core::Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .expect("the transaction survived booking");

    let stock = txn
        .postings
        .iter()
        .find(|p| p.account.as_str() == "Assets:Account1")
        .expect("the cost-carrying posting was not pruned");
    let units = stock.amount().expect("units were filled in");

    assert_eq!(
        units.number,
        rust_decimal_macros::dec!(2),
        "600.00 / 300.00"
    );
    assert_eq!(
        units.currency, "HOOL",
        "written in the posting's own commodity, not the cost currency"
    );
}

/// #1915 end-to-end: a bare `@` sigil asks for the price to be computed, and
/// the whole pipeline must answer it rather than treating the posting as
/// unpriced.
#[test]
fn test_bare_price_sigil_is_solved_from_the_residual() {
    use rustledger_loader::{LoadOptions, process};

    let tmp = tempfile::tempdir().expect("tempdir");
    let path = tmp.path().join("issue1915.beancount");
    std::fs::write(
        &path,
        "2010-01-01 open Assets:A\n\
         2010-01-01 open Assets:B\n\
         \n\
         2010-05-28 * \"bare price sigil\"\n  \
         Assets:A    100.00 USD @\n  \
         Assets:B    -50.00 EUR\n",
    )
    .unwrap();

    let raw = rustledger_loader::load_raw(&path).expect("load raw");
    let ledger = process(raw, &LoadOptions::default()).expect("process");

    assert!(
        ledger.errors.is_empty(),
        "should balance once the price is solved, got {:?}",
        ledger.errors.iter().map(|e| &e.message).collect::<Vec<_>>()
    );

    let txn = ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            rustledger_core::Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .expect("the transaction survived booking");

    let priced = txn
        .postings
        .iter()
        .find(|p| p.account.as_str() == "Assets:A")
        .expect("posting present");
    let price = priced
        .price
        .as_ref()
        .and_then(|p| p.amount.as_ref())
        .and_then(rustledger_core::IncompleteAmount::as_amount)
        .expect("the bare sigil was answered");

    assert_eq!(
        price.number,
        rust_decimal_macros::dec!(0.5),
        "50.00 / 100.00"
    );
    assert_eq!(price.currency, "EUR");
}

/// #1920 end-to-end: a units number written without a currency must keep its
/// number and get only its currency, and a resulting imbalance must be
/// REPORTED rather than papered over.
///
/// Before the fix this booked `999.00 USD` for a posting the author wrote as
/// `120.00`, and `check` reported success.
#[test]
fn test_units_number_without_currency_keeps_its_number_and_reports_imbalance() {
    use rustledger_loader::{LoadOptions, process};

    let tmp = tempfile::tempdir().expect("tempdir");
    let path = tmp.path().join("issue1920.beancount");
    std::fs::write(
        &path,
        "2010-01-01 open Assets:A\n\
         2010-01-01 open Assets:B\n\
         \n\
         2010-05-28 * \"currency omitted by typo\"\n  \
         Assets:A    120.00\n  \
         Assets:B   -999.00 USD\n",
    )
    .unwrap();

    let raw = rustledger_loader::load_raw(&path).expect("load raw");
    let ledger = process(raw, &LoadOptions::default()).expect("process");

    assert!(
        ledger.errors.iter().any(|e| e.code == "E3001"),
        "the 879.00 USD imbalance must be reported, got {:?}",
        ledger.errors.iter().map(|e| &e.message).collect::<Vec<_>>()
    );

    let txn = ledger
        .directives
        .iter()
        .find_map(|d| match &d.value {
            rustledger_core::Directive::Transaction(t) => Some(t),
            _ => None,
        })
        .expect("transaction present");
    let a = txn
        .postings
        .iter()
        .find(|p| p.account.as_str() == "Assets:A")
        .expect("posting present");
    let units = a.amount().expect("units filled");

    assert_eq!(
        units.number,
        rust_decimal_macros::dec!(120.00),
        "the author's number, not the residual"
    );
    assert_eq!(units.currency, "USD");
}

// ============================================================================
// `{{total}}` reductions, end to end (#2306, #2325, #2328)
// ============================================================================
//
// The booking rule these exercise had unit tests in `rustledger-booking` and
// nothing that loaded a ledger through parse -> book -> validate. The whole
// repository held one `{{total}}` reduction fixture, and it runs under
// `option "booking_method" "NONE"`, which skips reduction matching entirely --
// so no corpus, parity or compatibility test covered a total-cost reduction
// that actually matches a lot (#2328).
//
// Both fixtures were checked against Python beancount 3.2.3, which accepts the
// first (leaving `1 W {40.00 USD, 2026-01-01}` in Assets:Pick, with
// Assets:Precision and Assets:Short empty) and rejects the second with
// "No position matches".

/// Finds the per-unit cost and acquisition date a booked posting ended up with.
fn booked_cost(
    ledger: &rustledger_loader::Ledger,
    narration: &str,
    account: &str,
) -> (rustledger_core::Decimal, Option<rustledger_core::NaiveDate>) {
    for directive in &ledger.directives {
        let rustledger_core::Directive::Transaction(txn) = &directive.value else {
            continue;
        };
        if txn.narration.as_str() != narration {
            continue;
        }
        for posting in &txn.postings {
            if posting.account.as_str() != account {
                continue;
            }
            let cost = posting
                .cost
                .as_ref()
                .unwrap_or_else(|| panic!("{narration}: {account} posting has no cost"));
            let per_unit = cost
                .number
                .and_then(|n| n.per_unit())
                .unwrap_or_else(|| panic!("{narration}: cost carries no per-unit value"));
            return (per_unit, cost.date);
        }
    }
    panic!("no {account} posting in a transaction narrated {narration:?}");
}

/// A `{{total}}` sale books against the lot its total names, not the lot the
/// booking method would otherwise pick.
#[test]
fn test_total_cost_reduction_books_the_lot_its_total_names() {
    let path = fixtures_path("booking_total_cost_reduction.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load and process");

    assert!(
        ledger.errors.is_empty(),
        "beancount accepts every transaction in this fixture; got: {:?}",
        ledger.errors,
    );

    // Two lots, 40.00 on 01-01 and 60.00 on 01-02. Selling `{{60.00 USD}}`
    // must take the DEAR one: FIFO, the method that would otherwise decide,
    // would have taken the cheap lot bought first.
    let (per_unit, acquired) = booked_cost(&ledger, "sell the dear lot by total", "Assets:Pick");
    assert_eq!(
        per_unit,
        rust_decimal_macros::dec!(60.00),
        "the total named the 60.00 lot",
    );
    assert_eq!(
        acquired,
        Some(rustledger_core::naive_date(2026, 1, 2).expect("valid date")),
        "and it carries that lot's acquisition date, which drives the \
         short/long split in capgains",
    );
}

/// A total no lot has must not book. Before #2306 it booked silently against
/// whatever lot the method picked, reporting a basis the ledger never stated.
#[test]
fn test_total_cost_reduction_with_a_wrong_total_is_reported() {
    let path = fixtures_path("booking_total_cost_reduction_wrong_total.beancount");
    let ledger = load(&path, &LoadOptions::default()).expect("should load and process");

    assert!(
        ledger
            .errors
            .iter()
            .any(rustledger_loader::LedgerError::is_booking_failure),
        "two lots at 50.00 do not cost 90.00 together; beancount reports \
         \"No position matches\" and so must we -- got errors: {:?}",
        ledger.errors,
    );
}

/// A booking failure points at the posting that caused it (#2330).
///
/// Booking errors carried no location at all: `LedgerError::error("BOOK", ..)`
/// set neither `location` nor `source_span`, though the `Spanned<Directive>`
/// beside it had both. `rledger check --format json` therefore reported every
/// one of them at line 1, column 1, so an editor drew the squiggle on the
/// first line of the file. The text renderer hid it by appending the date and
/// narration to the message, which is why it went unnoticed.
///
/// The expected line is read out of the fixture rather than hardcoded, so
/// editing the fixture cannot leave this test asserting a stale number.
#[test]
fn test_booking_error_points_at_the_failing_posting() {
    let path = fixtures_path("booking_total_cost_reduction_wrong_total.beancount");
    let source = std::fs::read_to_string(&path).expect("fixture readable");
    let expected_line = source
        .lines()
        .position(|l| l.contains("{{90.00 USD}}"))
        .expect("the fixture still has the wrong-total posting")
        + 1;

    let ledger = load(&path, &LoadOptions::default()).expect("should load and process");
    let booking_error = ledger
        .errors
        .iter()
        .find(|e| e.is_booking_failure())
        .expect("the wrong total must be reported");

    let location = booking_error
        .location
        .as_ref()
        .expect("a booking error must carry a location");
    assert_eq!(
        location.line, expected_line,
        "the error must point at the posting that failed, not at line 1",
    );
    assert_eq!(location.file, path, "and name the file it is in");
    assert!(
        booking_error.source_span.is_some() && booking_error.file_id.is_some(),
        "and carry a span, so a rich renderer can draw a snippet around it",
    );
}

/// `native_plugins_only` skips WASM and Python plugins before resolution, so
/// the outcome is the same whichever plugin runtimes Cargo feature
/// unification compiled in (#2486). The LSP relies on it: built with the CLI
/// it gets `wasm-plugins` and `python-plugins` too, and ran their plugins on
/// every reload while telling the user (E8006) it skipped them.
///
/// Every reference shape: the WASM module is garbage and the other
/// references do not exist, so anything that resolved one would report an
/// error (a load failure where the runtime is compiled in, "requires the
/// ... feature" where it is not); no error means none was touched. A native
/// plugin still runs (`auto_accounts` opens `Expenses:Food`, so no E1001),
/// and a name that is neither native nor WASM/Python shaped -- a typo -- is
/// still E8001 "Plugin not found", the same in every build.
#[test]
fn native_plugins_only_skips_wasm_and_python_plugins_2486() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("bad.wasm"), b"not a wasm module").unwrap();
    std::fs::write(dir.path().join("bad_plugin.py"), "raise SystemExit(3)\n").unwrap();
    let path = dir.path().join("main.beancount");
    let mut source = String::from("plugin \"auto_accounts\"\nplugin \"autoaccounts\"\n");
    for name in [
        "bad.wasm",
        "missing.wasm",
        "/nonexistent/dir/plug.wasm",
        "bad_plugin.py",
        "missing.py",
        "/nonexistent/dir/plug.py",
        "./plugins/myplug",
        "pkg.module",
        "python:noduplicates",
        "python:some_mod",
    ] {
        source.push_str(&format!("plugin \"{name}\"\n"));
    }
    source.push_str(
        "2024-01-01 open Assets:Bank USD\n\
         2024-01-15 * \"Grocery\"\n  Expenses:Food  50.00 USD\n  Assets:Bank\n",
    );
    std::fs::write(&path, source).unwrap();

    let native_only = LoadOptions {
        native_plugins_only: true,
        ..LoadOptions::default()
    };
    let ledger = load(&path, &native_only).expect("load");
    let errors: Vec<_> = ledger
        .errors
        .iter()
        .map(|e| (e.code.as_str(), e.message.as_str()))
        .collect();
    assert_eq!(
        errors,
        [("E8001", "Plugin not found: \"autoaccounts\"")],
        "native-only must skip every WASM and Python reference without \
         resolving it, still run auto_accounts, and still report the typo"
    );

    // The control: by default the same ledger resolves `bad.wasm` and
    // reports it, so the assertion above is not vacuous.
    let ledger = load(&path, &LoadOptions::default()).expect("load");
    assert!(
        ledger
            .errors
            .iter()
            .any(|e| e.phase == "plugin" && e.message.contains("bad.wasm")),
        "by default the WASM plugin is resolved and reported: {:?}",
        ledger.errors
    );
}

/// #3230: `beancount.plugins.<name>` runs the native plugin only when
/// beancount 3.2.3 ships that module. `beancount.plugins.unrealized` and
/// `beancount.plugins.zerosum` fail to import in beancount, so they are E8001
/// here too, naming the bare name to use, the same in every build and with or
/// without `native_plugins_only` (the LSP's mode), and the plugin does not
/// run. A shipped module path (`beancount.plugins.leafonly`) still runs.
#[test]
fn test_load_unshipped_beancount_module_is_not_found_3230() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.beancount");
    let body = "plugin \"beancount.plugins.leafonly\"\n\
                2024-01-01 open Assets:Bank\n\
                2024-01-01 open Assets:Bank:Sub\n\
                2024-01-01 open Assets:Stock\n\
                2024-01-01 open Equity:Opening\n\
                2024-01-02 * \"x\"\n  Assets:Bank  1 USD\n  Assets:Bank:Sub  -1 USD\n\
                2024-01-03 * \"buy\"\n  Assets:Stock  1 HOOL {10 USD}\n  Equity:Opening\n\
                2024-01-04 price HOOL 12 USD\n";
    // The control: by their bare names both plugins run, and unrealized
    // reports the gain on the `HOOL` lot, so the assertion that it did not
    // run below is not vacuous.
    std::fs::write(
        &path,
        format!("plugin \"unrealized\" \"Unrealized\"\nplugin \"zerosum\"\n{body}"),
    )
    .unwrap();
    let ledger = load(&path, &LoadOptions::default()).expect("load");
    assert!(
        !ledger.errors.iter().any(|e| e.code == "E8001"),
        "{:?}",
        ledger.errors
    );
    let reports_gain = |errors: &[rustledger_loader::LedgerError]| {
        errors.iter().any(|e| e.message.contains("Unrealized gain"))
    };
    assert!(reports_gain(&ledger.errors), "{:?}", ledger.errors);

    std::fs::write(
        &path,
        format!(
            "plugin \"beancount.plugins.unrealized\" \"Unrealized\"\n\
             plugin \"beancount.plugins.zerosum\"\n{body}"
        ),
    )
    .unwrap();
    for native_plugins_only in [false, true] {
        let options = LoadOptions {
            native_plugins_only,
            ..LoadOptions::default()
        };
        let ledger = load(&path, &options).expect("load");
        let not_found: Vec<_> = ledger
            .errors
            .iter()
            .filter(|e| e.code == "E8001")
            .map(|e| e.message.as_str())
            .collect();
        assert_eq!(
            not_found,
            [
                "Plugin not found: \"beancount.plugins.unrealized\": beancount 3 ships no \
                 such module; name the native plugin by its bare name: plugin \"unrealized\"",
                "Plugin not found: \"beancount.plugins.zerosum\": beancount 3 ships no \
                 such module; name the native plugin by its bare name: plugin \"zerosum\"",
            ],
            "native_plugins_only = {native_plugins_only}: {:?}",
            ledger.errors
        );
        // leafonly ran: the posting to the parent account is reported.
        assert!(
            ledger
                .errors
                .iter()
                .any(|e| e.code != "E8001" && e.message.contains("Assets:Bank")),
            "native_plugins_only = {native_plugins_only}: leafonly must run: {:?}",
            ledger.errors
        );
        // unrealized did not run: no gain is reported.
        assert!(
            !reports_gain(&ledger.errors),
            "native_plugins_only = {native_plugins_only}: unrealized must not run"
        );
    }
}

// ============================================================================
// Relative paths in a file reached through a symlink (#2635)
// ============================================================================

/// `real/` holds the ledger, `view/main.beancount` links to it, and both
/// directories hold a `2024.beancount`, an `up.beancount`, a `docs/` tree and
/// (only `view/`) a `receipt.pdf`, each naming its own directory.
/// `view/plain.beancount` links to `real/plain.beancount`, whose `document`
/// names `receipt.pdf`.
#[cfg(unix)]
fn symlinked_entry_layout() -> (tempfile::TempDir, std::path::PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let files: &[(&str, &str)] = &[
        ("real/2024.beancount", "2024-01-01 open Assets:Real\n"),
        (
            "view/2024.beancount",
            "2024-01-01 open Assets:View\n2024-01-01 open Assets:Real\n",
        ),
        ("real/up.beancount", "2024-01-01 open Assets:RealUp\n"),
        ("view/up.beancount", "2024-01-01 open Assets:ViewUp\n"),
        (
            "real/elsewhere/up.beancount",
            "2024-01-01 open Assets:ElsewhereUp\n",
        ),
        ("real/docs/Assets/Real/2024-02-02.b.pdf", "x"),
        ("view/docs/Assets/View/2024-02-01.a.pdf", "x"),
        ("view/receipt.pdf", "x"),
        (
            "real/main.beancount",
            "option \"documents\" \"docs\"\n\
             include \"2024.beancount\"\n\
             include \"deep/../up.beancount\"\n",
        ),
        // Apart from the `documents` option, which (until #2650) changed how
        // a relative `document` path resolves.
        (
            "real/plain.beancount",
            "2020-01-01 open Assets:View\n\
             2024-03-01 document Assets:View \"receipt.pdf\"\n",
        ),
    ];
    for (path, text) in files {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    std::fs::create_dir_all(root.join("real/elsewhere/deeper")).unwrap();
    // `view/deep` links into `real/`, so `deep/../up.beancount` is
    // `view/up.beancount` read lexically and `real/elsewhere/up.beancount`
    // read physically. Beancount READS the lexical one (it `normpath`s the
    // include), but its `glob` checks that the physical one exists first, so
    // the physical file has to exist here for bean-check to load at all;
    // rledger does not repeat that existence check.
    std::os::unix::fs::symlink(root.join("real/elsewhere/deeper"), root.join("view/deep")).unwrap();
    std::os::unix::fs::symlink(
        root.join("real/plain.beancount"),
        root.join("view/plain.beancount"),
    )
    .unwrap();
    let link = root.join("view/main.beancount");
    std::os::unix::fs::symlink(root.join("real/main.beancount"), &link).unwrap();
    (dir, link)
}

/// #2635: an entry file reached through a symlink resolves its includes,
/// its relative `document` paths and its `option "documents"` roots next to
/// the LINK, as beancount does, and a `..` lexically. `bean-check
/// view/main.beancount` on this layout: exit 0, opens `Assets:View`,
/// `Assets:ViewUp` and `Assets:Real` (from `view/2024.beancount`), and
/// discovers `view/docs/.../2024-02-01.a.pdf`; `bean-check
/// view/plain.beancount`: exit 0, its document is `view/receipt.pdf`. rledger
/// used to read every one of them next to the link's target.
#[cfg(unix)]
#[test]
fn symlinked_entry_resolves_relative_paths_next_to_the_link() {
    use rustledger_core::Directive;
    use rustledger_loader::{LoadOptions, load};

    let (dir, link) = symlinked_entry_layout();
    let ledger = load(&link, &LoadOptions::default()).expect("load");
    let errors: Vec<_> = ledger
        .errors
        .iter()
        .map(|e| (&e.code, &e.message))
        .collect();
    assert!(errors.is_empty(), "bean-check reports nothing: {errors:?}");

    let mut opens: Vec<String> = Vec::new();
    let mut documents: Vec<std::path::PathBuf> = Vec::new();
    for d in &ledger.directives {
        match &d.value {
            Directive::Open(o) => opens.push(o.account.to_string()),
            Directive::Document(doc) => documents.push(doc.path.clone().into()),
            _ => {}
        }
    }
    opens.sort();
    assert_eq!(opens, ["Assets:Real", "Assets:View", "Assets:ViewUp"]);
    let discovered = dir.path().join("view/docs/Assets/View/2024-02-01.a.pdf");
    assert!(
        documents
            .iter()
            .any(|p| p.ends_with("view/docs/Assets/View/2024-02-01.a.pdf")),
        "discovered under view/docs ({}): {documents:?}",
        discovered.display()
    );
    assert!(
        !documents
            .iter()
            .any(|p| p.to_string_lossy().contains("real/docs")),
        "nothing discovered under the target's docs: {documents:?}"
    );

    // The source map keeps each file's identity normalized (the target) and
    // its opened spelling (the link).
    let main = &ledger.source_map.files()[0];
    assert_eq!(
        main.path,
        dir.path()
            .join("real/main.beancount")
            .canonicalize()
            .unwrap()
    );
    assert!(main.opened_path.ends_with("view/main.beancount"));

    let plain = load(
        &dir.path().join("view/plain.beancount"),
        &LoadOptions::default(),
    )
    .expect("load");
    let errors: Vec<_> = plain.errors.iter().map(|e| (&e.code, &e.message)).collect();
    assert!(
        errors.is_empty(),
        "receipt.pdf is next to the link: {errors:?}"
    );
}

/// Identity stays the normalized path (#2635 keeps it for cycle and
/// duplicate detection): a cycle closed through a symlink is still a cycle.
#[cfg(unix)]
#[test]
fn include_cycle_through_a_symlink_is_still_detected() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("a.beancount"), "include \"b.beancount\"\n").unwrap();
    std::fs::write(
        dir.path().join("b.beancount"),
        "include \"a-link.beancount\"\n",
    )
    .unwrap();
    std::os::unix::fs::symlink(
        dir.path().join("a.beancount"),
        dir.path().join("a-link.beancount"),
    )
    .unwrap();
    let cycle = match Loader::new().load(&dir.path().join("a.beancount")) {
        Err(e @ LoadError::IncludeCycle { .. }) => Some(e),
        Err(e) => panic!("expected a cycle, got {e}"),
        Ok(r) => r
            .errors
            .into_iter()
            .find(|e| matches!(e, LoadError::IncludeCycle { .. })),
    };
    assert!(
        cycle.is_some(),
        "the link back to a.beancount closes a cycle"
    );
}

/// Path security guards the directory the entry file was OPENED from: the
/// link's includes next to it load, and an include that is itself a symlink
/// out of that directory is still refused (#2635 must not open a way out).
#[cfg(unix)]
#[test]
fn path_security_follows_the_link_directory() {
    let (dir, link) = symlinked_entry_layout();
    let result = Loader::new()
        .with_path_security(true)
        .load(&link)
        .expect("load");
    assert!(
        !result
            .errors
            .iter()
            .any(|e| matches!(e, LoadError::PathTraversal { .. })),
        "includes next to the link are inside the root: {:?}",
        result.errors
    );

    std::fs::write(
        dir.path().join("secret.beancount"),
        "2024-01-01 open Assets:Secret\n",
    )
    .unwrap();
    std::os::unix::fs::symlink(
        dir.path().join("secret.beancount"),
        dir.path().join("view/escape.beancount"),
    )
    .unwrap();
    std::fs::write(
        dir.path().join("view/entry.beancount"),
        "include \"escape.beancount\"\n",
    )
    .unwrap();
    let result = Loader::new()
        .with_path_security(true)
        .load(&dir.path().join("view/entry.beancount"))
        .expect("load");
    assert!(
        result
            .errors
            .iter()
            .any(|e| matches!(e, LoadError::PathTraversal { .. })),
        "a symlinked include pointing out of the root is refused: {:?}",
        result.errors
    );
    // A glob's directory prefix is checked in the spelling the include is
    // read in, lexically: `deep/../` is `view/`, inside the root, although
    // `view/deep` links out of it. Beancount reads the same file: its glob
    // lists the physical directory, then `normpath` names
    // `view/up.beancount`.
    std::fs::write(
        dir.path().join("view/globber.beancount"),
        "include \"deep/../up*.beancount\"\n",
    )
    .unwrap();
    let result = Loader::new()
        .with_path_security(true)
        .load(&dir.path().join("view/globber.beancount"))
        .expect("load");
    assert!(
        result.errors.is_empty(),
        "the lexical prefix is inside the root: {:?}",
        result.errors
    );
    let opened: Vec<_> = result
        .source_map
        .files()
        .iter()
        .map(|f| f.opened_path.clone())
        .collect();
    assert!(
        opened.iter().any(|p| p.ends_with("view/up.beancount")),
        "{opened:?}"
    );
}

// ============================================================================
// `document` path resolution and discovery vs `option "documents"`
// ============================================================================

/// Messages of the errors of `code` in a processed ledger.
fn ledger_errors_with_code(ledger: &rustledger_loader::Ledger, code: &str) -> Vec<String> {
    ledger
        .errors
        .iter()
        .filter(|e| e.code == code)
        .map(|e| e.message.clone())
        .collect()
}

/// #2650: a relative `document` path resolves next to the file that holds
/// the directive, whether or not `option "documents"` is set. Beancount
/// joins it onto the directive's file directory at parse time and never
/// consults the documents roots (checked with bean-check, both ways: only
/// `only-in-docs.pdf`, which exists solely under the documents root, is
/// "File does not exist"). A documents root used to replace the file's
/// directory, so every path that resolved next to its file was a false
/// E8001 once the option was set.
#[test]
fn relative_document_resolves_next_to_its_file_with_or_without_documents_option() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for p in [
        "docs/only-in-docs.pdf",
        "sub/files/a.pdf",
        "sub/docs2/in-sub.pdf",
    ] {
        let p = root.join(p);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, "x").unwrap();
    }
    std::fs::write(
        root.join("sub/inc.beancount"),
        "2024-01-07 document Assets:Cash \"files/a.pdf\"\n\
         2024-01-08 document Assets:Cash \"docs2/in-sub.pdf\"\n",
    )
    .unwrap();
    let body = "2020-01-01 open Assets:Cash\n\
                2024-01-05 document Assets:Cash \"sub/files/a.pdf\"\n\
                2024-01-06 document Assets:Cash \"only-in-docs.pdf\"\n\
                include \"sub/inc.beancount\"\n";
    for (name, header) in [
        ("with.beancount", "option \"documents\" \"docs\"\n"),
        ("without.beancount", ""),
    ] {
        let path = root.join(name);
        std::fs::write(&path, format!("{header}{body}")).unwrap();
        let ledger = load(&path, &LoadOptions::default()).expect("load");
        assert_eq!(
            ledger_errors_with_code(&ledger, "E8001"),
            [format!(
                "Document file not found: {}",
                root.join("only-in-docs.pdf").display()
            )],
            "{name}: only the path that exists solely under the documents \
             root is missing, as in bean-check"
        );
    }
}

/// The ledger of the #2649 tests: `docs/` holds a file for `Expenses:Food`
/// (named only by a posting), one for `Expenses:Rent` (named by nothing) and
/// one for `Assets:Cash`.
fn discovery_ledger(header: &str) -> (tempfile::TempDir, std::path::PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    for p in [
        "docs/Expenses/Food/2024-01-01.receipt.pdf",
        "docs/Expenses/Rent/2024-01-02.lease.pdf",
        "docs/Assets/Cash/2024-03-01.stmt.pdf",
    ] {
        let p = dir.path().join(p);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, "x").unwrap();
    }
    let path = dir.path().join("main.beancount");
    std::fs::write(
        &path,
        format!(
            "option \"documents\" \"docs\"\n{header}\
             2024-02-01 * \"x\"\n  Expenses:Food  10 USD\n  Assets:Cash  -10 USD\n"
        ),
    )
    .unwrap();
    (dir, path)
}

/// `(date, kind, account)` of every `open` and `document`, in order.
fn opens_and_documents(ledger: &rustledger_loader::Ledger) -> Vec<(String, &'static str, String)> {
    use rustledger_core::Directive;
    ledger
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            Directive::Open(o) => Some((o.date.to_string(), "open", o.account.to_string())),
            Directive::Document(doc) => {
                Some((doc.date.to_string(), "document", doc.account.to_string()))
            }
            _ => None,
        })
        .collect()
}

/// #2649: beancount discovers documents (`PLUGINS_PRE`) for every account
/// the ledger names, then `auto_accounts` opens each account on its first
/// use, a discovered document included. `bean-check` on this ledger: no
/// errors, `Expenses:Food` opened 2024-01-01 (the receipt's date, before the
/// posting), `Expenses:Rent` (named by nothing) not discovered. The
/// discovery used to keep only accounts with an `open`, so the receipt was
/// dropped and the account opened at the posting.
#[test]
fn discovered_document_counts_for_auto_accounts() {
    use rustledger_loader::{LoadOptions, load};

    let expected = vec![
        (
            "2024-01-01".to_string(),
            "open",
            "Expenses:Food".to_string(),
        ),
        (
            "2024-01-01".to_string(),
            "document",
            "Expenses:Food".to_string(),
        ),
        ("2024-02-01".to_string(), "open", "Assets:Cash".to_string()),
        (
            "2024-03-01".to_string(),
            "document",
            "Assets:Cash".to_string(),
        ),
    ];

    // Declared in the file, and enabled by the caller (`check --auto`):
    // both run after discovery, as beancount's `PLUGINS_AUTO` does.
    let (_dir, declared) = discovery_ledger("plugin \"beancount.plugins.auto_accounts\"\n");
    let (_dir2, plain) = discovery_ledger("");
    let auto = LoadOptions {
        auto_accounts: true,
        ..LoadOptions::default()
    };
    for (what, path, options) in [
        ("declared", &declared, LoadOptions::default()),
        ("--auto", &plain, auto),
    ] {
        let ledger = load(path, &options).expect("load");
        assert_eq!(opens_and_documents(&ledger), expected, "{what}");
        let errors: Vec<_> = ledger
            .errors
            .iter()
            .filter(|e| matches!(e.severity, rustledger_loader::ErrorSeverity::Error))
            .map(|e| (&e.code, &e.message))
            .collect();
        assert!(errors.is_empty(), "{what}: {errors:?}");
    }
}

/// #2649, without `auto_accounts`: a document for an account that only a
/// posting names is still discovered, and reported as an unknown account
/// next to the posting. `bean-check` reports exactly these two errors (the
/// document's and the posting's).
#[test]
fn discovered_document_on_unopened_named_account_is_reported_like_beancount() {
    use rustledger_loader::{LoadOptions, load};

    let (_dir, path) = discovery_ledger("2020-01-01 open Assets:Cash\n");
    let ledger = load(&path, &LoadOptions::default()).expect("load");
    let unknown: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.code == "E1001")
        .map(|e| e.message.as_str())
        .collect();
    assert_eq!(
        unknown.len(),
        2,
        "the discovered document and the posting: {unknown:?}"
    );
    assert!(
        opens_and_documents(&ledger)
            .iter()
            .any(|(_, kind, account)| *kind == "document" && account == "Expenses:Food"),
        "the receipt is discovered"
    );
}

// ============================================================================
// E8001's documents-folder hint (#2650, robcohen's decision)
// ============================================================================

/// The E8001 errors of loading `path`, as `(message, hint)`.
fn document_not_found(path: &std::path::Path) -> Vec<(String, Option<String>)> {
    let ledger =
        rustledger_loader::load(path, &rustledger_loader::LoadOptions::default()).expect("load");
    ledger
        .errors
        .iter()
        .filter(|e| e.code == "E8001")
        .map(|e| (e.message.clone(), e.hint.clone()))
        .collect()
}

/// Write `files` (path, text) under `root`.
fn write_tree(root: &std::path::Path, files: &[(&str, &str)]) {
    for (path, text) in files {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

/// E8001's message for the document at `path`: the path the loader stored,
/// resolved next to the directive's file, as beancount stores it (#3482).
fn not_found_message(path: &std::path::Path) -> String {
    format!("Document file not found: {}", path.display())
}

fn hint_for(suggested: &str) -> String {
    format!(
        "a file with that name is in {suggested}; document paths are relative to the file \
         they are written in, not to the documents folder, so write \"{suggested}\""
    )
}

/// The #889 layout: the statement is only under `documents/`. Beancount and
/// rledger both report it missing next to the ledger; rledger's error also
/// says the path to write.
#[test]
fn e8001_hints_the_documents_folder_path() {
    let dir = tempfile::tempdir().unwrap();
    write_tree(
        dir.path(),
        &[
            ("documents/credit-card-statement.pdf", "x"),
            (
                "main.beancount",
                "option \"documents\" \"documents\"\n\
                 1970-01-01 open Assets:Bank:BofA USD\n\
                 2026-04-22 document Assets:Bank:BofA \"./credit-card-statement.pdf\"\n",
            ),
        ],
    );
    assert_eq!(
        document_not_found(&dir.path().join("main.beancount")),
        [(
            not_found_message(&dir.path().join("credit-card-statement.pdf")),
            Some(hint_for("documents/credit-card-statement.pdf"))
        )]
    );
}

/// A file next to the ledger resolves and gets no error, with a documents
/// root set that does not hold it (before #2650 the root replaced the
/// ledger's directory, and this was a false E8001).
#[test]
fn e8001_not_raised_for_a_file_next_to_the_ledger() {
    let dir = tempfile::tempdir().unwrap();
    write_tree(
        dir.path(),
        &[
            ("stmt.pdf", "x"),
            ("documents/other.pdf", "x"),
            (
                "main.beancount",
                "option \"documents\" \"documents\"\n\
                 2020-01-01 open Assets:Bank\n\
                 2024-01-01 document Assets:Bank \"stmt.pdf\"\n",
            ),
        ],
    );
    assert_eq!(document_not_found(&dir.path().join("main.beancount")), []);
}

/// A file in neither place is E8001 with no hint.
#[test]
fn e8001_without_a_documents_folder_match_has_no_hint() {
    let dir = tempfile::tempdir().unwrap();
    write_tree(
        dir.path(),
        &[
            ("documents/other.pdf", "x"),
            (
                "main.beancount",
                "option \"documents\" \"documents\"\n\
                 2020-01-01 open Assets:Bank\n\
                 2024-01-01 document Assets:Bank \"stmt.pdf\"\n",
            ),
        ],
    );
    assert_eq!(
        document_not_found(&dir.path().join("main.beancount")),
        [(not_found_message(&dir.path().join("stmt.pdf")), None)]
    );
}

/// A documents root given as an absolute path beside the ledger's folder:
/// the suggestion climbs out with `../`, relative to the ledger file.
#[test]
fn e8001_hint_for_an_absolute_documents_root() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("receipts");
    write_tree(
        dir.path(),
        &[
            ("receipts/2024/stmt.pdf", "x"),
            (
                "books/main.beancount",
                &format!(
                    "option \"documents\" \"{}\"\n\
                     2020-01-01 open Assets:Bank\n\
                     2024-01-01 document Assets:Bank \"2024/stmt.pdf\"\n",
                    root.display()
                ),
            ),
        ],
    );
    assert_eq!(
        document_not_found(&dir.path().join("books/main.beancount")),
        [(
            not_found_message(&dir.path().join("books/2024/stmt.pdf")),
            Some(hint_for("../receipts/2024/stmt.pdf"))
        )]
    );
}

/// A directive in an included file in a subdirectory: the suggestion is
/// relative to THAT file, since that is what its path resolves against.
#[test]
fn e8001_hint_is_relative_to_the_including_file() {
    let dir = tempfile::tempdir().unwrap();
    write_tree(
        dir.path(),
        &[
            ("documents/stmt.pdf", "x"),
            (
                "main.beancount",
                "option \"documents\" \"documents\"\n\
                 2020-01-01 open Assets:Bank\n\
                 include \"years/2024.beancount\"\n",
            ),
            (
                "years/2024.beancount",
                "2024-01-01 document Assets:Bank \"stmt.pdf\"\n",
            ),
        ],
    );
    assert_eq!(
        document_not_found(&dir.path().join("main.beancount")),
        [(
            not_found_message(&dir.path().join("years/stmt.pdf")),
            Some(hint_for("../documents/stmt.pdf"))
        )]
    );
}

/// #2713: the directives `check_closing`, `close_tree` and document
/// discovery create have beancount's placeholder locations, so their errors
/// are located there (line 0, no column) instead of nowhere.
#[test]
fn test_plugin_created_directives_have_placeholder_locations() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().canonicalize().expect("canonical tempdir");
    std::fs::create_dir_all(root.join("docs/Assets/Cash")).expect("docs dir");
    std::fs::write(root.join("docs/Assets/Cash/2023-06-01.stmt.pdf"), "").expect("doc");
    let path = root.join("ledger.beancount");
    std::fs::write(
        &path,
        "option \"documents\" \"docs\"\n\
         plugin \"beancount.plugins.check_closing\"\n\
         plugin \"beancount.plugins.close_tree\"\n\
         2024-01-01 open Assets:Bank\n\
         2024-01-01 open Assets:Cash\n\
         2024-01-01 open Assets:Brokerage\n\
         2024-03-01 open Assets:Bank:Sub\n\
         2024-01-15 * \"close out\"\n  \
           Assets:Brokerage  -5 USD\n    \
             closing: TRUE\n  \
           Assets:Bank  5 USD\n\
         2024-02-01 close Assets:Bank\n",
    )
    .expect("write ledger");
    let ledger = load(&path, &LoadOptions::default()).expect("load ledger");
    let located = |needle: &str| {
        let e = ledger
            .errors
            .iter()
            .find(|e| e.message.contains(needle))
            .unwrap_or_else(|| panic!("an error names {needle}: {:?}", ledger.errors));
        let loc = e
            .location
            .as_ref()
            .unwrap_or_else(|| panic!("it has a location: {e:?}"));
        (loc.file.clone(), loc.line, loc.column)
    };
    assert_eq!(
        located("Assets:Brokerage"),
        ("<check_closing>".into(), 0, 0)
    );
    assert_eq!(
        located("Assets:Bank:Sub"),
        ("<beancount.plugins.close_tree>".into(), 0, 0)
    );
    // Dated before the account opens.
    assert_eq!(located("Assets:Cash"), (path, 0, 0));
}

/// A plugin that cannot run is a plugin failure; a plugin's own finding is
/// not, though both are `PLUGIN`-phase errors.
#[cfg(feature = "plugins")]
#[test]
fn test_is_plugin_failure_tells_a_failed_plugin_from_its_findings() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("ledger.beancount");
    std::fs::write(
        &path,
        "plugin \"no.such.plugin_xyz\"\n\
         plugin \"beancount.plugins.check_commodity\"\n\
         2024-01-01 open Assets:Cash\n\
         2024-01-01 open Equity:Opening\n\
         2024-01-02 * \"deposit\"\n  Assets:Cash  1 USD\n  Equity:Opening\n",
    )
    .unwrap();
    let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
        .expect("should load");
    let not_found: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.message.contains("no.such.plugin_xyz"))
        .collect();
    assert_eq!(not_found.len(), 1, "{:?}", ledger.errors);
    assert!(not_found[0].is_plugin_failure(), "{not_found:?}");
    let finding: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.message.contains("Missing Commodity"))
        .collect();
    assert!(!finding.is_empty(), "{:?}", ledger.errors);
    assert!(
        finding.iter().all(|e| !e.is_plugin_failure()),
        "{finding:?}"
    );
}

/// A WASM plugin that fails to run is a plugin failure (the run-error site).
#[cfg(feature = "wasm-plugins")]
#[test]
fn test_is_plugin_failure_marks_a_plugin_that_fails_to_run() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("broken.wasm"), b"not a wasm module").unwrap();
    let path = dir.path().join("ledger.beancount");
    std::fs::write(
        &path,
        "plugin \"broken.wasm\"\n2024-01-01 open Assets:Cash\n",
    )
    .unwrap();
    let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
        .expect("should load");
    let failed: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.phase == "plugin")
        .collect();
    assert!(!failed.is_empty(), "{:?}", ledger.errors);
    assert!(failed.iter().all(|e| e.is_plugin_failure()), "{failed:?}");
}

/// #3624: a WASM plugin that cannot be loaded is reported at the `plugin`
/// line that declared it, not at no location (rendered `<unknown>:`).
#[cfg(feature = "wasm-plugins")]
#[test]
fn test_wasm_plugin_load_error_located_at_plugin_directive() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("broken.wasm"), b"not a wasm module").unwrap();
    let path = dir.path().join("ledger.beancount");
    std::fs::write(
        &path,
        "2024-01-01 open Assets:Cash\n\nplugin \"broken.wasm\"\n",
    )
    .unwrap();
    let ledger = rustledger_loader::load(&path, &rustledger_loader::LoadOptions::default())
        .expect("should load");
    let failed: Vec<_> = ledger
        .errors
        .iter()
        .filter(|e| e.phase == "plugin" && e.message.contains("broken.wasm"))
        .collect();
    assert_eq!(failed.len(), 1, "{:?}", ledger.errors);
    let location = failed[0]
        .location
        .as_ref()
        .unwrap_or_else(|| panic!("no location: {:?}", failed[0]));
    assert_eq!(location.line, 3, "{location:?}");
    assert_eq!(
        location.file.file_name().and_then(|n| n.to_str()),
        Some("ledger.beancount"),
        "{location:?}"
    );
}

/// #2906: document discovery takes a directory only when its NFKC-normalized
/// path is a valid account by beancount's STRICT rule (`account.walk`
/// normalizes, then checks `account.is_valid`), and skips every other one in
/// silence. bean-check 3.2.3 on this ledger: no errors or warnings, and
/// Documents for `Assets:Ok`, `Expenses:Ok` (a fullwidth `Ｏｋ` directory) and
/// `Liabilities:Ünï` (a decomposed directory, as macOS stores it), although
/// the ledger opens the first three accounts too (each a valid ledger
/// account) and `Assets/misc` holds a dated file.
#[test]
fn document_discovery_takes_only_strictly_valid_account_directories() {
    use rustledger_loader::{LoadOptions, load};
    let discovered = |dirs: &[&str], opens: &[&str]| {
        let dir = tempfile::tempdir().unwrap();
        for account_dir in dirs {
            let p = dir.path().join("docs").join(account_dir);
            std::fs::create_dir_all(&p).unwrap();
            std::fs::write(p.join("2024-01-02.stmt.pdf"), "x").unwrap();
        }
        let mut source = "option \"documents\" \"docs\"\n".to_string();
        for account in opens {
            source.push_str(&format!("2024-01-01 open {account}\n"));
        }
        let path = dir.path().join("main.beancount");
        std::fs::write(&path, source).unwrap();
        let ledger = load(&path, &LoadOptions::default()).expect("load");
        let mut documents: Vec<String> = opens_and_documents(&ledger)
            .into_iter()
            .filter(|(_, kind, _)| *kind == "document")
            .map(|(_, _, account)| account)
            .collect();
        documents.sort();
        let diagnostics: Vec<String> = ledger.errors.iter().map(|e| e.message.clone()).collect();
        (documents, diagnostics)
    };
    let (documents, diagnostics) = discovered(
        &[
            "Assets/A/\u{e9}clair",
            "Assets/A/B\u{1F600}",
            "Assets/\u{663}/\u{e9}",
            "Assets/Ok",
            "Assets/misc",
            "Expenses/\u{ff2f}\u{ff4b}",     // fullwidth Ｏｋ
            "Liabilities/U\u{308}ni\u{308}", // NFD Ünï
        ],
        &[
            "Assets:A:\u{e9}clair",
            "Assets:A:B\u{1F600}",
            "Assets:\u{663}:\u{e9}",
            "Assets:Ok",
            "Expenses:Ok",
            "Liabilities:\u{dc}n\u{ef}", // NFC Ünï
        ],
    );
    assert_eq!(
        documents,
        ["Assets:Ok", "Expenses:Ok", "Liabilities:\u{dc}n\u{ef}"]
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    // The `\p{Lo}` extension (#816): `Assets:日本` is a valid account here, so
    // its directory is discovered; beancount rejects the name and skips it.
    let (documents, diagnostics) =
        discovered(&["Assets/\u{65e5}\u{672c}"], &["Assets:\u{65e5}\u{672c}"]);
    assert_eq!(documents, ["Assets:\u{65e5}\u{672c}"]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

/// `LoadResult::take_parse_errors` takes exactly the parse errors out of
/// `errors` and leaves every other load error (#2949), so a surface reports
/// them one by one and `process` still sees the rest.
#[test]
fn test_take_parse_errors_leaves_the_other_load_errors() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("main.beancount");
    std::fs::write(
        &path,
        "include \"missing.beancount\"\n2024-01-01 open Assets:Bank\ngarbage\n",
    )
    .expect("write");
    let mut result = load_raw(&path).expect("load");
    assert_eq!(result.errors.len(), 2, "{:?}", result.errors);

    let parse_errors = result.take_parse_errors();
    assert_eq!(parse_errors.len(), 1, "{parse_errors:?}");
    assert!(matches!(
        &parse_errors[0],
        LoadError::ParseErrors { errors, .. } if errors.len() == 1
    ));
    assert_eq!(result.errors.len(), 1, "{:?}", result.errors);
    assert!(
        !matches!(result.errors[0], LoadError::ParseErrors { .. }),
        "{:?}",
        result.errors
    );
    // What did parse is still loaded.
    assert_eq!(result.directives.len(), 1);
    assert!(result.take_parse_errors().is_empty());
}

/// #2998: two elided postings are one E3002, on the posting beancount 3.2.3
/// names (the last fully elided one), with no booking failure beside it. With
/// validation off nothing reports the E3002, so the booking failure stays.
#[test]
fn test_ambiguous_elision_is_one_error_and_booking_failure_only_without_validation() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("ledger.beancount");
    std::fs::write(
        &path,
        "2024-01-01 open Assets:A\n2024-01-01 open Assets:B\n2024-01-01 open Assets:C\n\
         2024-01-02 *\n  Assets:A 1 USD\n  Assets:B\n  Assets:C\n",
    )
    .unwrap();

    let ledger = load(&path, &LoadOptions::default()).expect("should load");
    let found: Vec<_> = ledger
        .errors
        .iter()
        .map(|e| (e.code.as_str(), e.location.as_ref().map(|l| l.line)))
        .collect();
    assert_eq!(found, vec![("E3002", Some(7))], "{:?}", ledger.errors);

    let ledger = load(
        &path,
        &LoadOptions {
            validate: false,
            ..Default::default()
        },
    )
    .expect("should load");
    assert_eq!(
        ledger
            .errors
            .iter()
            .filter(|e| e.is_booking_failure())
            .count(),
        1,
        "{:?}",
        ledger.errors
    );
}

/// #3045: E5004 (duplicate `commodity`) is checked after the regular
/// plugins, as beancount checks it, so a plugin that synthesizes a
/// `commodity` must not trip it. `valuation` is the one native plugin that
/// inserts `commodity` directives: it declares its synthetic currency only
/// when the ledger does not, so a ledger that declares `FUND_USD` itself
/// still has exactly one declaration, and one that does not gets exactly
/// the plugin's.
#[test]
fn test_valuation_plugin_commodity_is_not_a_duplicate_commodity() {
    let body = r#"
1970-01-01 open Assets:Fund:Total "FIFO"
1970-01-01 open Income:Fund:PnL
1970-01-01 open Assets:Cash

1970-01-01 custom "valuation" "config"
  account: "Assets:Fund:Total"
  currency: "FUND_USD"
  pnlAccount: "Income:Fund:PnL"

2024-01-01 * "buy"
  Assets:Fund:Total  1000 USD
  Assets:Cash

2024-01-05 custom "valuation" Assets:Fund:Total 1100 USD
"#;
    let dir = tempfile::tempdir().unwrap();
    for declared in [true, false] {
        let path = dir.path().join(format!("valuation_{declared}.beancount"));
        let declaration = if declared {
            "1970-01-01 commodity FUND_USD\n"
        } else {
            ""
        };
        std::fs::write(&path, format!("plugin \"valuation\"\n{declaration}{body}")).unwrap();
        let ledger = load(&path, &LoadOptions::default()).expect("load");
        let declarations = ledger
            .directives
            .iter()
            .filter(|d| {
                matches!(&d.value, rustledger_core::Directive::Commodity(c) if c.currency == "FUND_USD")
            })
            .count();
        assert_eq!(
            declarations, 1,
            "declared={declared}: exactly one FUND_USD commodity after the plugin"
        );
        let duplicates: Vec<_> = ledger.errors.iter().filter(|e| e.code == "E5004").collect();
        assert!(
            duplicates.is_empty(),
            "declared={declared}: no E5004 expected, got {duplicates:?}"
        );
    }
}

/// A STRICT sale of every matching lot books one posting per lot, in the
/// order the lots were bought, as bean-check books it: the lot bought first
/// but dated later comes first. The postings came out by lot date.
#[test]
fn test_strict_total_sale_books_lots_in_purchase_order() {
    use rustledger_core::Directive;
    use rustledger_loader::{LoadOptions, load};
    for method in ["STRICT", "STRICT_WITH_SIZE"] {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("ledger.beancount");
        std::fs::write(
            &path,
            format!(
                "2024-01-01 open Assets:Cash\n\
                 2024-01-01 open Income:Gains\n\
                 2024-01-02 open Assets:B \"{method}\"\n\
                 2024-01-02 *\n  Assets:B  14 VTI {{{{2898.00 USD}}}}\n  Assets:B  4 VTI {{75.14 USD, 2023-09-08}}\n  Assets:Cash\n\
                 2024-01-12 *\n  Assets:B  -18 VTI {{}} @ 177.23 USD\n  Assets:Cash  3190.14 USD\n  Income:Gains\n"
            ),
        )
        .expect("write ledger");
        let ledger = load(&path, &LoadOptions::default()).expect("load ledger");
        assert!(ledger.errors.is_empty(), "{method}: {:?}", ledger.errors);
        let sale = ledger
            .directives
            .iter()
            .filter_map(|s| match &s.value {
                Directive::Transaction(t) => Some(t),
                _ => None,
            })
            .next_back()
            .expect("the sale");
        let units: Vec<String> = sale
            .postings
            .iter()
            .filter(|p| p.value.account.as_str() == "Assets:B")
            .map(|p| p.value.units.as_ref().expect("booked").to_string())
            .collect();
        assert_eq!(units, ["-14 VTI", "-4 VTI"], "{method}");
    }
}

/// Each file's directives, and every posting in them, carry that file's id,
/// in load order, whether the loader takes the parse's vector whole (nothing
/// loaded before it: the include-only root's first include, and a root whose
/// includes are empty) or appends it (a root after its includes).
#[test]
fn test_load_raw_file_ids_on_directives_and_postings() {
    let dir = tempfile::tempdir().unwrap();
    let txn = |n: u32| format!("2020-01-0{n} * \"t{n}\"\n  Assets:A  1 USD\n  Assets:B  -1 USD\n");
    std::fs::write(dir.path().join("a.beancount"), txn(1)).unwrap();
    std::fs::write(dir.path().join("empty.beancount"), "").unwrap();
    let root = dir.path().join("root.beancount");
    std::fs::write(
        &root,
        format!(
            "include \"empty.beancount\"\ninclude \"a.beancount\"\n{}",
            txn(2)
        ),
    )
    .unwrap();

    let result = load_raw(&root).expect("should load");
    let files: Vec<String> = result
        .source_map
        .files()
        .iter()
        .map(|f| f.path.file_name().unwrap().to_string_lossy().into_owned())
        .collect();
    let seen: Vec<(String, String, Vec<String>)> = result
        .directives
        .iter()
        .map(|d| {
            let rustledger_core::Directive::Transaction(t) = &d.value else {
                panic!("expected only transactions: {:?}", d.value);
            };
            let file = |id: u16| files[usize::from(id)].clone();
            (
                t.narration.to_string(),
                file(d.file_id),
                t.postings.iter().map(|p| file(p.file_id)).collect(),
            )
        })
        .collect();
    let a = "a.beancount".to_string();
    let r = "root.beancount".to_string();
    assert_eq!(
        seen,
        vec![
            ("t1".to_string(), a.clone(), vec![a.clone(), a]),
            ("t2".to_string(), r.clone(), vec![r.clone(), r]),
        ]
    );
}

// ============================================================================
// Paths shown for a file reached through a symlink (#3494)
// ============================================================================

/// #3494: every path the loader shows names a file by the path it was opened
/// by, as beancount names it, never by the symlink's target that is its
/// identity. `main.beancount` links to `real/main.beancount`, and `d` links to
/// `realdir`: the entry file includes `d/inc.beancount` (a parse error, an
/// option only the top-level file may set, and an include back to the entry
/// file through `..`, a cycle), then `realdir/inc.beancount`, the same file
/// again by its physical path (a duplicate).
///
/// Identity still decides what is the same file: the cycle and the duplicate
/// are both found through the symlinks.
#[cfg(unix)]
#[test]
fn test_load_errors_name_files_by_the_path_they_were_opened_by() {
    use rustledger_loader::{LoadOptions, load};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    std::fs::create_dir_all(root.join("real")).unwrap();
    std::fs::create_dir_all(root.join("realdir")).unwrap();
    std::fs::write(
        root.join("real/main.beancount"),
        "include \"d/inc.beancount\"\n\
         include \"realdir/inc.beancount\"\n\
         2024-01-01 open Assets:A\n",
    )
    .unwrap();
    std::fs::write(
        root.join("realdir/inc.beancount"),
        "option \"title\" \"T\"\n\
         include \"../main.beancount\"\n\
         2024-01-02 bogus\n",
    )
    .unwrap();
    let link = root.join("main.beancount");
    std::os::unix::fs::symlink(root.join("real/main.beancount"), &link).unwrap();
    std::os::unix::fs::symlink(root.join("realdir"), root.join("d")).unwrap();
    let inc = root.join("d/inc.beancount");
    let shown = |p: &Path| p.display().to_string();

    let raw = Loader::new().load(&link).expect("load");
    let parse_path = raw.errors.iter().find_map(|e| match e {
        LoadError::ParseErrors { path, .. } => Some(path.clone()),
        _ => None,
    });
    assert_eq!(parse_path.as_deref(), Some(inc.as_path()));
    let parse_failure = raw
        .errors
        .iter()
        .find(|e| matches!(e, LoadError::ParseErrors { .. }))
        .expect("a parse error");
    let parse_at: Vec<_> =
        rustledger_loader::parse_errors_to_ledger_errors(parse_failure, &raw.source_map)
            .into_iter()
            .map(|e| e.location.map(|at| (at.file, at.line)))
            .collect();
    assert_eq!(
        parse_at,
        [Some((inc.clone(), 3))],
        "the parse error is at d/inc.beancount:3"
    );
    let cycle = raw.errors.iter().find_map(|e| match e {
        LoadError::IncludeCycle { cycle, .. } => Some(cycle.clone()),
        _ => None,
    });
    assert_eq!(
        cycle,
        Some(vec![shown(&link), shown(&inc), shown(&link)]),
        "the cycle is found through the symlinks and named as opened"
    );
    let duplicate = raw.errors.iter().find_map(|e| match e {
        LoadError::DuplicateInclude { path } => Some(path.clone()),
        _ => None,
    });
    assert_eq!(
        duplicate,
        Some(shown(&root.join("realdir/inc.beancount"))),
        "the duplicate is found through the symlink and named as reached"
    );

    let ledger = load(&link, &LoadOptions::default()).expect("load");
    let mut located: Vec<(String, std::path::PathBuf, usize)> = ledger
        .errors
        .iter()
        .filter_map(|e| {
            let at = e.location.as_ref()?;
            Some((e.code.clone(), at.file.clone(), at.line))
        })
        .chain(ledger.options.warnings.iter().filter_map(|w| {
            let site = w.site.as_ref()?;
            Some((w.code.to_string(), site.file.clone().into(), site.line))
        }))
        .collect();
    located.sort();
    located.dedup();
    assert!(
        located.iter().any(|(code, file, line)| code == "E0004"
            && *file == root.join("realdir/inc.beancount")
            && *line == 1),
        "the duplicate is at the file as reached: {located:?}"
    );
    assert!(
        located
            .iter()
            .any(|(code, file, line)| code == "E7009" && *file == inc && *line == 1),
        "the option is at d/inc.beancount:1: {located:?}"
    );
    assert!(
        located
            .iter()
            .any(|(code, file, line)| code == "E0002" && *file == inc && *line == 2),
        "the cycle is at its include in d/inc.beancount: {located:?}"
    );
    for (code, file, _) in &located {
        assert!(
            *file == link || *file == inc || *file == root.join("realdir/inc.beancount"),
            "{code} is located by a path the ledger was not opened by: {}",
            file.display()
        );
    }
}

/// Compatibility row L-12 (docs/reference/compatibility.md): a file included
/// by its real path and again through a symlink to it is the same file, so the
/// second include is a duplicate (`Duplicate filename parsed`) and the file's
/// transaction is loaded once. Beancount compares the path text, so it reads
/// the file twice and, when the file opens no account, silently counts its
/// transaction twice.
#[cfg(unix)]
#[test]
fn test_load_file_included_by_real_path_and_symlink_is_loaded_once() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    std::fs::create_dir_all(root.join("real")).unwrap();
    std::fs::write(
        root.join("real/txn.beancount"),
        "2020-01-02 * \"deposit\"\n  Assets:Cash  10 USD\n  Equity:Open\n",
    )
    .unwrap();
    let link = root.join("link.beancount");
    std::os::unix::fs::symlink(root.join("real/txn.beancount"), &link).unwrap();
    let main = root.join("main.beancount");
    std::fs::write(
        &main,
        "2020-01-01 open Equity:Open\n\
         2020-01-01 open Assets:Cash\n\
         include \"real/txn.beancount\"\n\
         include \"link.beancount\"\n",
    )
    .unwrap();

    let result = Loader::new().load(&main).expect("load");
    let duplicates: Vec<_> = result
        .errors
        .iter()
        .filter_map(|e| match e {
            LoadError::DuplicateInclude { path } => Some(path.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(
        duplicates,
        [link.display().to_string()],
        "one duplicate, named by the symlink that reached it: {:?}",
        result.errors
    );
    let txns = result
        .directives
        .iter()
        .filter(|d| matches!(d.value, rustledger_core::Directive::Transaction(_)))
        .count();
    assert_eq!(txns, 1, "the file's transaction is loaded once");
}
