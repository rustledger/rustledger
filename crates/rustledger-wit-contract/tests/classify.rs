//! The classifier on fixture WIT pairs, the version rule, and the real
//! contract. Every fixture also asserts the Component Model validator's own
//! verdict, so a rule here that disagrees with the spec fails.

use rustledger_wit_contract::{Report, Severity, WitFile, compare, is_breaking_bump, read_dir};
use semver::Version;

/// A small contract with one exported and one imported interface.
fn base_body() -> String {
    "interface api {
  record rec { a: u32, b: string }
  variant var { x, y(string) }
  enum en { p, q }
  flags fl { r, w }
  get: func(a: u32) -> string;
  put: func(r: rec) -> result<var, en>;
}

interface host {
  /// Provided by the embedder.
  cb: func(x: list<u8>) -> result<string, string>;
}

world w {
  import host;
  export api;
}
"
    .to_string()
}

fn wit(version: &str, body: &str) -> Vec<WitFile> {
    vec![WitFile::new(
        "world.wit",
        format!("package t:contract@{version};\n\n{body}"),
    )]
}

/// Compares `base_body()` at 1.0.0 with `edit(base_body())` at `version`.
fn run(version: &str, edit: impl FnOnce(String) -> String) -> Report {
    let base = wit("1.0.0", &base_body());
    let current = wit(version, &edit(base_body()));
    compare(&base, &current).expect("compare")
}

fn breaking(r: &Report) -> Vec<String> {
    r.breaking()
        .map(|c| format!("{}: {}", c.item, c.what))
        .collect()
}

fn compatible(r: &Report) -> Vec<String> {
    r.compatible()
        .map(|c| format!("{}: {}", c.item, c.what))
        .collect()
}

/// Asserts a change is breaking, that the validator agrees, and that the
/// breaking items are exactly `items` (by prefix).
fn assert_breaking(r: &Report, items: &[&str]) {
    let got = breaking(r);
    assert!(r.validator_error.is_some(), "validator accepted: {got:?}");
    assert_eq!(got.len(), items.len(), "{got:?}");
    for (g, want) in got.iter().zip(items) {
        assert!(g.starts_with(want), "{g:?} does not start with {want:?}");
    }
}

fn assert_compatible(r: &Report) {
    assert!(
        r.validator_error.is_none(),
        "validator rejected: {:?}",
        r.validator_error
    );
    assert_eq!(breaking(r), Vec::<String>::new());
}

#[test]
fn test_compare_identical_has_no_changes() {
    let r = run("1.0.0", |s| s);
    assert!(r.changes.is_empty(), "{:?}", r.changes);
    assert_compatible(&r);
    assert_eq!(r.version_violation(), None);
    assert_eq!(r.to_markdown(), "");
}

#[test]
fn test_compare_doc_only_edit_is_no_change() {
    let r = run("1.0.0", |s| {
        s.replace(
            "/// Provided by the embedder.",
            "/// Reworded docs.\n  // and a comment",
        )
    });
    assert!(r.changes.is_empty(), "{:?}", r.changes);
    assert_compatible(&r);
}

#[test]
fn test_compare_added_export_function_is_compatible() {
    let r = run("1.0.0", |s| {
        s.replace("  get: func", "  extra: func() -> u32;\n  get: func")
    });
    assert_compatible(&r);
    assert_eq!(
        compatible(&r),
        ["api.extra: function added: `func() -> u32`"]
    );
    // A compatible change needs no breaking bump (the per-PR `WIT version
    // gate` ratchet separately requires *a* bump for any interface change).
    assert_eq!(r.version_violation(), None);
}

#[test]
fn test_compare_added_type_and_export_interface_are_compatible() {
    let r = run("1.0.0", |s| {
        s.replace("  enum en", "  record fresh { z: bool }\n  enum en")
            .replace(
                "interface host",
                "interface more {\n  m: func();\n}\n\ninterface host",
            )
            .replace("  export api;", "  export api;\n  export more;")
    });
    assert_compatible(&r);
    assert_eq!(
        compatible(&r),
        ["api.fresh: record added", "t:contract/more: export added"]
    );
}

#[test]
fn test_compare_removed_export_function_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace("  get: func(a: u32) -> string;\n", "")
    });
    assert_breaking(&r, &["api.get: function removed"]);
}

#[test]
fn test_compare_changed_param_type_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace("get: func(a: u32)", "get: func(a: u64)")
    });
    assert_breaking(
        &r,
        &["api.get: signature changed: `func(a: u32) -> string` -> `func(a: u64) -> string`"],
    );
}

#[test]
fn test_compare_added_param_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace("get: func(a: u32)", "get: func(a: u32, b: bool)")
    });
    assert_breaking(&r, &["api.get: signature changed"]);
}

#[test]
fn test_compare_renamed_param_is_breaking() {
    // Parameter names are part of a component function type.
    let r = run("1.0.0", |s| {
        s.replace("get: func(a: u32)", "get: func(n: u32)")
    });
    assert_breaking(&r, &["api.get: signature changed"]);
}

#[test]
fn test_compare_changed_result_is_breaking() {
    let r = run("1.0.0", |s| s.replace("-> string;", "-> option<string>;"));
    assert_breaking(&r, &["api.get: signature changed"]);
}

#[test]
fn test_compare_removed_record_field_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace("record rec { a: u32, b: string }", "record rec { a: u32 }")
    });
    assert_breaking(&r, &["api.rec.b: field removed"]);
}

#[test]
fn test_compare_added_record_field_is_breaking() {
    // No record-width subtyping in the Component Model: even an `option`
    // field changes the type (the shape of #2588's note-dir tags/links).
    let r = run("1.0.0", |s| {
        s.replace(
            "record rec { a: u32, b: string }",
            "record rec { a: u32, b: string, c: option<u32> }",
        )
    });
    assert_breaking(&r, &["api.rec.c: field added: `option<u32>`"]);
}

#[test]
fn test_compare_changed_record_field_type_is_breaking() {
    let r = run("1.0.0", |s| s.replace("b: string }", "b: list<string> }"));
    assert_breaking(
        &r,
        &["api.rec.b: field type changed: `string` -> `list<string>`"],
    );
}

#[test]
fn test_compare_reordered_record_fields_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace("{ a: u32, b: string }", "{ b: string, a: u32 }")
    });
    assert_breaking(&r, &["api.rec: fields reordered"]);
}

#[test]
fn test_compare_added_variant_case_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace(
            "variant var { x, y(string) }",
            "variant var { x, y(string), z }",
        )
    });
    assert_breaking(&r, &["api.var.z: case added"]);
}

#[test]
fn test_compare_changed_variant_payload_is_breaking() {
    let r = run("1.0.0", |s| s.replace("y(string)", "y(u32)"));
    assert_breaking(&r, &["api.var.y: case type changed: `string` -> `u32`"]);
}

#[test]
fn test_compare_added_enum_case_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace("enum en { p, q }", "enum en { p, q, s }")
    });
    assert_breaking(&r, &["api.en.s: case added"]);
}

#[test]
fn test_compare_added_flag_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace("flags fl { r, w }", "flags fl { r, w, x }")
    });
    assert_breaking(&r, &["api.fl.x: flag added"]);
}

#[test]
fn test_compare_removed_export_type_is_breaking() {
    let r = run("1.0.0", |s| s.replace("  flags fl { r, w }\n", ""));
    assert_breaking(&r, &["api.fl: flags removed"]);
}

#[test]
fn test_compare_removed_export_interface_is_breaking() {
    let r = run("1.0.0", |s| s.replace("  export api;\n", ""));
    assert_breaking(&r, &["t:contract/api: export removed"]);
}

#[test]
fn test_compare_added_import_function_is_breaking() {
    // The embedder provides imports: a new one is a new requirement on it.
    let r = run("1.0.0", |s| {
        s.replace("interface host {", "interface host {\n  more: func();")
    });
    assert_breaking(&r, &["host.more: function added"]);
}

#[test]
fn test_compare_removed_import_function_is_compatible() {
    let r = run("1.0.0", |s| {
        s.replace("  cb: func(x: list<u8>) -> result<string, string>;\n", "")
    });
    assert_compatible(&r);
    assert_eq!(compatible(&r), ["host.cb: function removed"]);
}

#[test]
fn test_compare_changed_import_signature_is_breaking() {
    // The shape of a `host.decrypt` change an embedder reports as "has the
    // wrong type".
    let r = run("1.0.0", |s| {
        s.replace("cb: func(x: list<u8>)", "cb: func(x: string)")
    });
    assert_breaking(&r, &["host.cb: signature changed"]);
}

#[test]
fn test_compare_added_import_interface_is_breaking() {
    let r = run("1.0.0", |s| {
        s.replace(
            "interface host",
            "interface clock {\n  now: func() -> u64;\n}\n\ninterface host",
        )
        .replace("  import host;", "  import host;\n  import clock;")
    });
    assert_breaking(&r, &["t:contract/clock: import added"]);
}

#[test]
fn test_version_violation_breaking_needs_major_bump() {
    let edit = |s: String| s.replace("enum en { p, q }", "enum en { p, q, s }");
    let r = run("1.1.0", edit);
    let msg = r
        .version_violation()
        .expect("1.0.0 -> 1.1.0 is not a breaking bump");
    assert!(msg.contains("needs at least 2.0.0"), "{msg}");
    assert!(r.to_text().contains("FAIL:"));
    assert_eq!(run("2.0.0", edit).version_violation(), None);
    assert_eq!(run("3.0.0", edit).version_violation(), None);
}

#[test]
fn test_version_violation_backwards_fails() {
    let r = run("0.9.0", |s| s);
    assert!(
        r.version_violation()
            .expect("went backwards")
            .contains("backwards")
    );
}

#[test]
fn test_version_violation_pre_1_0_needs_minor_bump() {
    let body = base_body();
    let edited = body.replace("enum en { p, q }", "enum en { p, q, s }");
    let r = compare(&wit("0.3.0", &body), &wit("0.3.1", &edited)).unwrap();
    assert!(
        r.version_violation()
            .expect("0.3.0 -> 0.3.1")
            .contains("0.4.0")
    );
    let r = compare(&wit("0.3.0", &body), &wit("0.4.0", &edited)).unwrap();
    assert_eq!(r.version_violation(), None);
}

#[test]
fn test_is_breaking_bump_follows_cargo_semver() {
    let v = |s: &str| Version::parse(s).unwrap();
    assert!(is_breaking_bump(&v("5.0.0"), &v("6.0.0")));
    assert!(!is_breaking_bump(&v("5.0.0"), &v("5.1.0")));
    assert!(!is_breaking_bump(&v("5.0.0"), &v("5.0.0")));
    assert!(is_breaking_bump(&v("0.3.0"), &v("0.4.0")));
    assert!(is_breaking_bump(&v("0.3.0"), &v("1.0.0")));
    assert!(!is_breaking_bump(&v("0.3.0"), &v("0.3.9")));
    assert!(is_breaking_bump(&v("0.0.3"), &v("0.0.4")));
    assert!(!is_breaking_bump(&v("6.0.0"), &v("5.0.0")));
}

#[test]
fn test_to_markdown_lists_breaking_then_folds_additions() {
    let r = run("2.0.0", |s| {
        s.replace("enum en { p, q }", "enum en { p, q, s }")
            .replace("  get: func", "  extra: func();\n  get: func")
    });
    let md = r.to_markdown();
    assert!(md.starts_with("## Breaking WIT contract changes (`t:contract@1.0.0` -> `@2.0.0`)"));
    assert!(md.contains("\n- `api.en.s`: case added\n"), "{md}");
    assert!(md.contains("<details><summary>Compatible WIT additions (1)</summary>"));
    assert!(md.contains("- `api.extra`: function added: `func()`"));
}

// --- The real contract ---------------------------------------------------

fn real_contract() -> Vec<WitFile> {
    let dir =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../rustledger-ffi-component/wit");
    read_dir(&dir).expect("the component's WIT")
}

/// Applies `edit` to the real contract's single file and returns it.
fn edited(files: &[WitFile], edit: impl FnOnce(&str) -> String) -> Vec<WitFile> {
    assert_eq!(files.len(), 1, "the edits below assume one world.wit");
    let new = edit(&files[0].contents);
    assert_ne!(new, files[0].contents, "the edit did not apply");
    vec![WitFile::new(files[0].path.clone(), new)]
}

#[test]
fn test_real_contract_against_itself_is_unchanged() {
    let files = real_contract();
    let r = compare(&files, &files).unwrap();
    assert!(r.changes.is_empty(), "{:?}", r.changes);
    assert_compatible(&r);
}

#[test]
fn test_real_contract_note_fields_without_major_bump_fail() {
    // #2588 added `tags` and `links` to `note-dir` under a minor bump
    // (3.13.0 -> 3.14.0); this check fails that shape.
    let current = real_contract();
    let base = edited(&current, |s| {
        let start = s.find("record note-dir {").expect("note-dir");
        let end = start + s[start..].find('}').unwrap();
        let body = s[start..end].replace("    tags: list<string>,\n    links: list<string>,\n", "");
        format!("{}{}{}", &s[..start], body, &s[end..])
    });
    let r = compare(&base, &current).unwrap();
    assert_breaking(
        &r,
        &[
            "types.note-dir.links: field added",
            "types.note-dir.tags: field added",
        ],
    );
    assert!(r.version_violation().is_some());
}

#[test]
fn test_real_contract_decrypt_signature_change_fails() {
    let current = real_contract();
    let base = edited(&current, |s| {
        s.replace(
            "decrypt: func(ciphertext: list<u8>) -> result<string, string>;",
            "decrypt: func(ciphertext: list<u8>) -> string;",
        )
    });
    let r = compare(&base, &current).unwrap();
    assert_breaking(&r, &["host.decrypt: signature changed"]);
    assert!(r.version_violation().is_some());
}

#[test]
fn test_real_contract_removed_host_function_is_compatible() {
    // The component needing one host function fewer breaks no embedder.
    let current = real_contract();
    let base = edited(&current, |s| {
        s.replace("  decrypt: func", "  gone: func();\n  decrypt: func")
    });
    let r = compare(&base, &current).unwrap();
    assert_eq!(
        r.changes.first().map(|c| c.severity),
        Some(Severity::Compatible)
    );
    assert_compatible(&r);
}

#[test]
fn test_compare_added_type_in_used_interface_is_compatible() {
    // A types-only interface an export `use`s is an implicit *import* of the
    // world (the real contract's `types`); a new type there requires nothing
    // of the embedder.
    let world = |extra: &str| {
        wit(
            "1.0.0",
            &format!(
                "interface types {{ record a {{ x: u32 }} {extra} }}\n\
                 interface api {{ use types.{{a}}; f: func(v: a); }}\n\
                 world w {{ export api; }}\n"
            ),
        )
    };
    let r = compare(&world(""), &world("record b { y: u32 }")).unwrap();
    assert_compatible(&r);
    assert_eq!(compatible(&r), ["types.b: record added"]);
}
