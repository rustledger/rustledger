//! A `document` directive's file is looked for on the filesystem the surface
//! has, on the real wasm32 build (#3621).
//!
//! The validator asked `std::path::Path::exists`, which on
//! `wasm32-unknown-unknown` answers "no" to every path, so every existing
//! document was E8001 in `@rustledger/wasm`, and `validateWithHost` never
//! asked its host. The native drift guard (`rustledger-surface-parity-tests`)
//! calls these surfaces as Rust with a real `std::fs`, so it could not see
//! that: these tests run under `wasm-pack test --node`, where it shows.
//!
//! What each surface does:
//!
//! - `validateWithHost` asks its host (`exists`, else `readFile`);
//! - `validateMultiFile` asks its file map;
//! - `validateSource` and `ParsedLedger` have no filesystem at all, and do not
//!   look for documents.

#![cfg(target_arch = "wasm32")]

use wasm_bindgen::JsValue;
use wasm_bindgen_test::*;

const LEDGER: &str = "2024-01-01 open Assets:Bank\n\
                      2024-01-15 document Assets:Bank \"docs/stmt.pdf\"\n";

fn get_field(obj: &JsValue, field: &str) -> JsValue {
    js_sys::Reflect::get(obj, &JsValue::from_str(field)).unwrap_or(JsValue::UNDEFINED)
}

/// The codes of a validation result's errors.
fn codes(result: &JsValue) -> Vec<String> {
    js_sys::Array::from(&get_field(result, "errors"))
        .iter()
        .map(|e| get_field(&e, "code").as_string().unwrap_or_default())
        .collect()
}

/// A JS object from `{ path: contents }` pairs.
fn object(files: &[(&str, &str)]) -> js_sys::Object {
    let obj = js_sys::Object::new();
    for (path, text) in files {
        js_sys::Reflect::set(&obj, &JsValue::from_str(path), &JsValue::from_str(text))
            .expect("set");
    }
    obj
}

/// A host serving `files`, recording every path it is asked about in
/// `asked`. With `exists`, it answers `exists(path)` from the same files.
fn host(files: &[(&str, &str)], exists: bool) -> js_sys::Object {
    let make = js_sys::Function::new_with_args(
        "files, withExists",
        "const host = {\
           files, asked: [],\
           readFile(p) { this.asked.push(p); \
             return Object.prototype.hasOwnProperty.call(this.files, p) ? this.files[p] : null; },\
         };\
         if (withExists) { host.exists = function (p) { this.asked.push('exists:' + p); \
           return Object.prototype.hasOwnProperty.call(this.files, p); }; }\
         return host;",
    );
    make.call2(&JsValue::NULL, &object(files), &JsValue::from_bool(exists))
        .expect("host")
        .into()
}

fn asked(host: &js_sys::Object) -> Vec<String> {
    js_sys::Array::from(&get_field(host, "asked"))
        .iter()
        .filter_map(|v| v.as_string())
        .collect()
}

fn validate_with_host(host: &js_sys::Object, entry: &str) -> JsValue {
    rustledger_wasm::validate_with_host(host, entry).expect("validateWithHost")
}

#[wasm_bindgen_test]
fn validate_with_host_asks_the_hosts_exists_for_a_document() {
    let h = host(
        &[("main.beancount", LEDGER), ("docs/stmt.pdf", "%PDF")],
        true,
    );
    let result = validate_with_host(&h, "main.beancount");
    assert_eq!(codes(&result), Vec::<String>::new(), "{:?}", asked(&h));
    assert_eq!(get_field(&result, "valid"), JsValue::TRUE);
    let asked = asked(&h);
    assert!(
        asked.iter().any(|p| p == "exists:docs/stmt.pdf"),
        "the host was asked {asked:?}"
    );
    // `exists` answers it: the statement is not read to find it.
    assert!(!asked.iter().any(|p| p == "docs/stmt.pdf"), "{asked:?}");
}

#[wasm_bindgen_test]
fn validate_with_host_reports_a_document_the_host_does_not_have() {
    let h = host(&[("main.beancount", LEDGER)], true);
    let result = validate_with_host(&h, "main.beancount");
    assert_eq!(codes(&result), vec!["E8001"]);
    assert_eq!(get_field(&result, "valid"), JsValue::FALSE);
}

#[wasm_bindgen_test]
fn validate_with_host_without_exists_finds_a_document_by_reading_it() {
    let h = host(
        &[("main.beancount", LEDGER), ("docs/stmt.pdf", "%PDF")],
        false,
    );
    assert_eq!(
        codes(&validate_with_host(&h, "main.beancount")),
        Vec::<String>::new()
    );

    let h = host(&[("main.beancount", LEDGER)], false);
    assert_eq!(
        codes(&validate_with_host(&h, "main.beancount")),
        vec!["E8001"]
    );
}

#[wasm_bindgen_test]
fn validate_with_host_resolves_a_document_next_to_its_file() {
    // In a file under `books/`, `docs/stmt.pdf` is `books/docs/stmt.pdf`, as
    // beancount and `rledger check` resolve it; the same name at the root
    // is not it.
    let h = host(
        &[
            ("main.beancount", "include \"books/bank.beancount\"\n"),
            ("books/bank.beancount", LEDGER),
            ("books/docs/stmt.pdf", "%PDF"),
        ],
        true,
    );
    assert_eq!(
        codes(&validate_with_host(&h, "main.beancount")),
        Vec::<String>::new()
    );

    let h = host(
        &[
            ("main.beancount", "include \"books/bank.beancount\"\n"),
            ("books/bank.beancount", LEDGER),
            ("docs/stmt.pdf", "%PDF"),
        ],
        true,
    );
    assert_eq!(
        codes(&validate_with_host(&h, "main.beancount")),
        vec!["E8001"]
    );
}

#[wasm_bindgen_test]
fn validate_multi_file_asks_its_file_map_for_a_document() {
    let files = object(&[("main.beancount", LEDGER), ("docs/stmt.pdf", "%PDF")]);
    let result = rustledger_wasm::validate_multi_file(files.into(), "main.beancount")
        .expect("validateMultiFile");
    assert_eq!(codes(&result), Vec::<String>::new());

    let files = object(&[("main.beancount", LEDGER)]);
    let result = rustledger_wasm::validate_multi_file(files.into(), "main.beancount")
        .expect("validateMultiFile");
    assert_eq!(codes(&result), vec!["E8001"]);
}

#[wasm_bindgen_test]
fn a_source_string_does_not_look_for_documents() {
    // No filesystem to ask, for a relative path or an absolute one, whether
    // the file is there or not: nothing is reported rather than a guess.
    for source in [
        LEDGER.to_string(),
        LEDGER.replace("docs/stmt.pdf", "/no/such/dir/stmt.pdf"),
    ] {
        let result = rustledger_wasm::validate_source(&source).expect("validateSource");
        assert_eq!(codes(&result), Vec::<String>::new(), "{source}");
        assert_eq!(get_field(&result, "valid"), JsValue::TRUE, "{source}");

        let ledger = rustledger_wasm::ParsedLedger::new(&source);
        assert!(ledger.is_valid(), "ParsedLedger: {source}");
    }
}

/// The corpus ledger whose E8001 the native drift guard allowed on the
/// file-map surfaces: its document is in the map, and is found.
#[wasm_bindgen_test]
fn the_explicit_document_fixture_validates_over_a_file_map_and_a_host() {
    let ledger = include_str!(
        "../../rustledger-loader/tests/fixtures/doc_discovery_with_explicit.beancount"
    );
    let doc = "documents/Assets/Bank/Checking/2024-01-15.statement.pdf";
    let files = [("ledger.beancount", ledger), (doc, "%PDF")];

    let result = rustledger_wasm::validate_multi_file(object(&files).into(), "ledger.beancount")
        .expect("validateMultiFile");
    assert_eq!(codes(&result), Vec::<String>::new());

    let h = host(&files, true);
    assert_eq!(
        codes(&validate_with_host(&h, "ledger.beancount")),
        Vec::<String>::new()
    );
}
