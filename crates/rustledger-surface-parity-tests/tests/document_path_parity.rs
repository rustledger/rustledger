//! A relative `document` path is stored resolved next to its file, as
//! beancount stores it, and every surface reports that one path (#3482).
//!
//! Beancount's grammar stores `abspath(join(dirname(filename), path))` on the
//! `Document` entry. rledger stored the path as written, so `check` (which
//! resolved it next to its file since #2676) found the file while BQL's
//! `#documents`, the FFI component (and so rustfava), plugins and the load
//! cache all handed out `../../Docs/receipt.pdf` with no base. The loader now
//! resolves it once (`rustledger_loader::resolve_document_path`); this pins
//! that `check`, `rledger query`, the FFI component's file surfaces, a
//! plugin's input and the LSP all see the same absolute path, on the issue's
//! layout and through a symlink.
//!
//! Each expected path was checked with beancount 3.2.3 / beanquery 0.2.0
//! (`SELECT date, account, filename FROM #documents`) on the same layouts.

#![allow(missing_docs)]

use std::path::{Path, PathBuf};

use clap::Parser as _;

/// The issue's layout under `root`: `main.beancount` includes
/// `ledger/2026/m.beancount`, whose `document` names
/// `../../Docs/receipt.pdf`, which exists at `root/Docs/receipt.pdf`.
/// `header` goes at the top of `main.beancount`.
fn issue_layout(root: &Path, header: &str) -> PathBuf {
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
        format!(
            "{header}option \"operating_currency\" \"USD\"\ninclude \"ledger/2026/m.beancount\"\n"
        ),
    )
    .unwrap();
    main
}

/// `rledger check --format json`'s diagnostics, as `(code, message)`.
fn check(path: &Path) -> Vec<(String, String)> {
    let args = rustledger::cmd::check::Args::parse_from([
        "check".as_ref(),
        "--no-cache".as_ref(),
        "--format".as_ref(),
        "json".as_ref(),
        path.as_os_str(),
    ]);
    let mut out = Vec::new();
    let mut err = Vec::new();
    let _exit =
        rustledger::cmd::check::run_with_writer(&args, &mut out, &mut err).expect("rledger check");
    let value: serde_json::Value = serde_json::from_slice(&out).expect("check json");
    value["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .map(|d| {
            (
                d["code"].as_str().unwrap_or_default().to_string(),
                d["message"].as_str().unwrap_or_default().to_string(),
            )
        })
        .collect()
}

const QUERY: &str = "SELECT account, filename FROM #documents";

/// `rledger query --format json`: each row's cells as strings.
fn cli_query(path: &Path) -> Vec<Vec<String>> {
    let args = rustledger::cmd::query::Args::parse_from([
        "query".as_ref(),
        "--no-cache".as_ref(),
        "--format".as_ref(),
        "json".as_ref(),
        path.as_os_str(),
        QUERY.as_ref(),
    ]);
    let mut out = Vec::new();
    let mut err = Vec::new();
    rustledger::cmd::query::run_with_writer(&args, &mut out, None, &mut err)
        .expect("rledger query");
    let value: serde_json::Value = serde_json::from_slice(&out).expect("query json");
    value["rows"]
        .as_array()
        .expect("rows")
        .iter()
        .map(|row| {
            row.as_array()
                .expect("row")
                .iter()
                .map(|cell| {
                    cell.as_str()
                        .map_or_else(|| cell.to_string(), str::to_string)
                })
                .collect()
        })
        .collect()
}

/// The FFI component's `query-file` answer: each row's cells as strings.
fn ffi_query_file(path: &Path) -> Vec<Vec<String>> {
    use rustledger_ffi_component::surface_probe::QueryValue as V;
    rustledger_ffi_component::surface_probe::query_file(path.to_str().expect("utf-8"), QUERY)
        .rows
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| match cell {
                    V::Text(s) | V::Number(s) | V::Date(s) => s.clone(),
                    other => format!("{other:?}"),
                })
                .collect()
        })
        .collect()
}

/// The `(account, path)` of every `document` the FFI component's
/// `load-file` returns: what rustfava serves a document from.
fn ffi_load_file_documents(path: &Path) -> Vec<Vec<String>> {
    use rustledger_ffi_component::surface_probe::Directive as D;
    let loaded = rustledger_ffi_component::surface_probe::load_file(
        path.to_str().expect("utf-8"),
        true,
        &[],
        false,
    );
    assert!(loaded.errors.is_empty(), "load-file: {:?}", loaded.errors);
    loaded
        .entries
        .iter()
        .filter_map(|d| match d {
            D::Document(d) => Some(vec![d.account.clone(), d.path.clone()]),
            _ => None,
        })
        .collect()
}

/// The FFI component's `validate-file` findings, as `(code, message)`.
fn ffi_validate_file(path: &Path) -> Vec<(String, String)> {
    rustledger_ffi_component::surface_probe::validate_file(path.to_str().expect("utf-8"))
        .errors
        .iter()
        .map(|e| (e.code.clone().unwrap_or_default(), e.message.clone()))
        .collect()
}

/// What the LSP publishes for `file` opened on its own (no ledger loaded),
/// as `(code, message)`.
fn lsp_single_file(file: &Path) -> Vec<(String, String)> {
    let source = std::fs::read_to_string(file).unwrap();
    let parsed = rustledger_parser::parse(&source);
    rustledger_lsp::handlers::diagnostics::all_diagnostics(
        &parsed,
        &source,
        None,
        None,
        Some(file),
        &[],
        rustledger_lsp::handlers::utils::PositionEncoding::Utf16,
    )
    .into_iter()
    .map(|d| {
        let code = match d.code {
            Some(lsp_types::NumberOrString::String(s)) => s,
            Some(lsp_types::NumberOrString::Number(n)) => n.to_string(),
            None => String::new(),
        };
        (code, d.message)
    })
    .collect()
}

/// Every surface on the ledger at `main`, whose one `document` must be the
/// account `account` at `expected`.
fn assert_every_surface_reports(main: &Path, account: &str, expected: &Path) {
    let expected = expected.to_str().expect("utf-8").to_string();
    let row = vec![vec![account.to_string(), expected]];

    assert_eq!(check(main), [], "check: the document is found");
    assert_eq!(ffi_validate_file(main), [], "ffi validate-file");
    assert_eq!(cli_query(main), row, "rledger query #documents");
    assert_eq!(ffi_query_file(main), row, "ffi query-file #documents");
    assert_eq!(ffi_load_file_documents(main), row, "ffi load-file entries");
}

/// The issue's layout: every surface reports `<root>/Docs/receipt.pdf`, the
/// path bean-query reports, and `check` finds it.
#[test]
fn test_document_path_is_resolved_on_every_surface() {
    let dir = tempfile::tempdir().unwrap();
    let main = issue_layout(dir.path(), "");
    assert_every_surface_reports(
        &main,
        "Assets:Cash",
        &dir.path().join("Docs").join("receipt.pdf"),
    );

    // The LSP, on the included file alone: the path resolves next to it,
    // not next to the server's working directory.
    let included = dir.path().join("ledger/2026/m.beancount");
    assert_eq!(lsp_single_file(&included), [], "lsp single file");

    // The FFI component's `load`, given the included file's text and name:
    // the entry carries the path `load-file` of that file carries.
    let loaded = rustledger_ffi_component::surface_probe::load(
        &std::fs::read_to_string(&included).unwrap(),
        included.to_str().expect("utf-8"),
        false,
    );
    assert!(loaded.errors.is_empty(), "ffi load: {:?}", loaded.errors);
    let documents: Vec<String> = loaded
        .entries
        .iter()
        .filter_map(|d| match d {
            rustledger_ffi_component::surface_probe::Directive::Document(d) => Some(d.path.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(
        documents,
        [dir.path()
            .join("Docs")
            .join("receipt.pdf")
            .display()
            .to_string()],
        "ffi load"
    );
}

/// What a plugin is given: `rename_accounts` hands back every entry it was
/// given with the account renamed, so the path on its output is the one on
/// its input. It must be the resolved one (a Python or WASM plugin is given
/// the same conversion of the same entries).
#[test]
fn test_document_path_given_to_a_plugin_is_resolved() {
    let dir = tempfile::tempdir().unwrap();
    let main = issue_layout(
        dir.path(),
        "plugin \"beancount_reds_plugins.rename_accounts.rename_accounts\" \
         \"{'Assets:Cash': 'Assets:Wallet'}\"\n",
    );
    assert_every_surface_reports(
        &main,
        "Assets:Wallet",
        &dir.path().join("Docs").join("receipt.pdf"),
    );
}

/// A file reached through a symlink resolves its document next to the LINK,
/// symlinks kept, as beancount resolves it (`abspath`, never `realpath`) and
/// as its includes resolve (#2681). bean-query reports `<root>/Docs/...`
/// here, not next to the target.
#[cfg(unix)]
#[test]
fn test_document_path_through_a_symlink_resolves_next_to_the_link() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    std::fs::create_dir_all(root.join("store")).unwrap();
    // The included file lives in `store/`, reached as `ledger/2026/m.beancount`.
    let main = issue_layout(root, "");
    std::fs::rename(
        root.join("ledger/2026/m.beancount"),
        root.join("store/m.beancount"),
    )
    .unwrap();
    std::os::unix::fs::symlink(
        "../../store/m.beancount",
        root.join("ledger/2026/m.beancount"),
    )
    .unwrap();
    assert_every_surface_reports(&main, "Assets:Cash", &root.join("Docs").join("receipt.pdf"));
}

/// An absolute path is stored exactly as written, as beancount stores it
/// (it joins only a relative one): `.` and `..` stay. (Unix: a Windows path
/// written in a beancount string would need its backslashes escaped.)
#[cfg(unix)]
#[test]
fn test_absolute_document_path_is_kept_as_written() {
    let dir = tempfile::tempdir().unwrap();
    let main = issue_layout(dir.path(), "");
    std::fs::create_dir_all(dir.path().join("Docs/x")).unwrap();
    let written = dir.path().join("Docs/./x/../receipt.pdf");
    std::fs::write(
        dir.path().join("ledger/2026/m.beancount"),
        format!(
            "2026-01-01 open Assets:Cash\n\
             2026-11-04 document Assets:Cash \"{}\"\n",
            written.display()
        ),
    )
    .unwrap();
    assert_every_surface_reports(&main, "Assets:Cash", &written);
}

/// The resolvers outside the loader (#3519): the `document_discovery`
/// plugin's view of an existing document and the LSP's document link resolve
/// a relative path by the loader's rule, onto the directory the file was
/// opened from, `..` collapsed textually.
///
/// `root/ledger/view` links to `root/real/sub`, and `m.beancount` (in
/// `real/sub`, opened as `ledger/view/m.beancount`) names
/// `../Docs/Assets/Cash/2026-11-04.r.pdf`. Beancount and the loader resolve it
/// to `root/ledger/Docs/...`, which exists; the OS, following the link before
/// `..`, lands on `root/real/Docs/...`, which does not. `symlinked` false is
/// the same layout with no link (a plain relative path).
fn resolver_layout(root: &Path, symlinked: bool) -> (PathBuf, PathBuf) {
    let docs = root.join("ledger/Docs/Assets/Cash");
    std::fs::create_dir_all(&docs).unwrap();
    std::fs::write(docs.join("2026-11-04.r.pdf"), "%PDF").unwrap();
    let ledger_dir = if symlinked {
        std::fs::create_dir_all(root.join("real/sub")).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("../real/sub", root.join("ledger/view")).unwrap();
        root.join("ledger/view")
    } else {
        std::fs::create_dir_all(root.join("ledger/view")).unwrap();
        root.join("ledger/view")
    };
    let file = ledger_dir.join("m.beancount");
    std::fs::write(
        &file,
        "2026-01-01 open Assets:Cash\n\
         2026-11-04 document Assets:Cash \"../Docs/Assets/Cash/2026-11-04.r.pdf\"\n",
    )
    .unwrap();
    let main = root.join("main.beancount");
    std::fs::write(&main, "include \"ledger/view/m.beancount\"\n").unwrap();
    (main, file)
}

/// The loader's path for the one `document` of the ledger at `main`.
fn loaded_document_path(main: &Path) -> PathBuf {
    let loaded = rustledger_loader::Loader::new().load(main).expect("load");
    let paths: Vec<PathBuf> = loaded
        .directives
        .iter()
        .filter_map(|d| match &d.value {
            rustledger_core::Directive::Document(doc) => Some(PathBuf::from(&doc.path)),
            _ => None,
        })
        .collect();
    assert_eq!(paths.len(), 1, "{paths:?}");
    paths.into_iter().next().unwrap()
}

fn check_resolvers_agree_with_the_loader(symlinked: bool) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (main, file) = resolver_layout(root, symlinked);
    let loaded = loaded_document_path(&main);
    assert_eq!(
        loaded,
        root.join("ledger/Docs/Assets/Cash/2026-11-04.r.pdf"),
        "the loader resolves as beancount does"
    );
    assert!(loaded.exists());

    // The plugin, given the file's entries as parsed (path as written) at the
    // path the file was opened by, and the documents root: the document the
    // file names is the one the scan finds, so nothing is added. A plugin
    // that resolved elsewhere would add it a second time.
    let source = std::fs::read_to_string(&file).unwrap();
    let wrappers: Vec<_> = rustledger_parser::parse(&source)
        .directives
        .iter()
        .map(|d| {
            rustledger_plugin::directive_to_wrapper_with_location(
                &d.value,
                Some(file.display().to_string()),
                Some(1),
            )
        })
        .collect();
    let docs_root = root.join("ledger/Docs");
    let input = rustledger_plugin::PluginInput {
        directives: wrappers,
        options: rustledger_plugin::PluginOptions::default(),
        config: Some(rustledger_plugin::document_discovery_config(
            root,
            &[docs_root.display().to_string()],
        )),
    };
    use rustledger_plugin::NativePlugin as _;
    let output = rustledger_plugin::native::DocumentDiscoveryPlugin.process(input);
    assert!(output.errors.is_empty(), "{:?}", output.errors);
    let inserted: Vec<_> = output
        .ops
        .iter()
        .filter(|op| matches!(op, rustledger_plugin::PluginOp::Insert(_)))
        .collect();
    assert!(
        inserted.is_empty(),
        "the plugin re-discovered the loader's document {}: {inserted:?}",
        loaded.display()
    );

    // The LSP's link on the file as the editor opened it: it targets the
    // loader's file and finds it.
    let uri = rustledger_lsp::path_to_uri(&file).unwrap();
    let params = lsp_types::DocumentLinkParams {
        text_document: lsp_types::TextDocumentIdentifier { uri },
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    };
    let links = rustledger_lsp::handlers::document_links::handle_document_links(
        &params,
        &source,
        &rustledger_parser::parse(&source),
        rustledger_lsp::handlers::utils::PositionEncoding::Utf16,
    )
    .expect("links");
    assert_eq!(links.len(), 1, "{links:?}");
    let resolved = rustledger_lsp::handlers::document_links::handle_document_link_resolve(
        links.into_iter().next().unwrap(),
    );
    assert_eq!(
        resolved.target,
        Some(rustledger_lsp::path_to_uri(&loaded.canonicalize().unwrap()).unwrap()),
        "the LSP link targets the loader's document"
    );
    assert_eq!(
        resolved.tooltip.as_deref(),
        Some("Open document: ../Docs/Assets/Cash/2026-11-04.r.pdf")
    );
}

#[test]
fn test_resolvers_agree_with_the_loader_on_a_relative_path() {
    check_resolvers_agree_with_the_loader(false);
}

#[cfg(unix)]
#[test]
fn test_resolvers_agree_with_the_loader_through_a_symlinked_include() {
    check_resolvers_agree_with_the_loader(true);
}
