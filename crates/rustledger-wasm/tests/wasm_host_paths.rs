//! `validateWithHost` opens an include written with a leading `..` at the
//! path it names (#3525).
//!
//! `HostFs` normalized a path with its own copy of the loader's textual
//! normalization, and that copy popped an empty stack on `..`: a
//! `../shared/accounts.beancount` reaching the root of a relative path lost
//! its `..` and was opened as `shared/accounts.beancount`, a different file
//! or a missing one. It now calls the loader's `normalize_path_text`, which
//! keeps a `..` above a relative root.

#![cfg(target_arch = "wasm32")]

use wasm_bindgen::JsValue;
use wasm_bindgen_test::*;

fn get_field(obj: &JsValue, field: &str) -> JsValue {
    js_sys::Reflect::get(obj, &JsValue::from_str(field)).unwrap_or(JsValue::UNDEFINED)
}

/// A host serving `entry` (which includes `include`), the accounts file at
/// `../shared/accounts.beancount`, and a decoy at `shared/accounts.beancount`
/// that opens a different account. Returns the validation result and every
/// path the host was asked for.
fn validate(entry: &str, include: &str) -> (JsValue, Vec<String>) {
    let read_file = js_sys::Function::new_with_args(
        "p",
        &format!(
            "this.asked.push(p);\
             if (p === '{entry}') {{ return 'include \"{include}\"\\n\
             2024-01-02 * \"pay\"\\n  Assets:Cash  100 USD\\n  Income:Salary\\n'; }}\
             if (p === '../shared/accounts.beancount') {{ return \
             '2024-01-01 open Assets:Cash\\n2024-01-01 open Income:Salary\\n'; }}\
             if (p === 'shared/accounts.beancount') {{ return \
             '2024-01-01 open Assets:Decoy\\n'; }}\
             return null;"
        ),
    );
    let host = js_sys::Object::new();
    let asked = js_sys::Array::new();
    js_sys::Reflect::set(&host, &JsValue::from_str("readFile"), &read_file).expect("set");
    js_sys::Reflect::set(&host, &JsValue::from_str("asked"), &asked).expect("set");
    let result = rustledger_wasm::validate_with_host(&host.into(), entry).expect("validate");
    let asked = asked.iter().filter_map(|v| v.as_string()).collect();
    (result, asked)
}

#[wasm_bindgen_test]
fn validate_with_host_keeps_a_leading_dotdot_in_an_include() {
    for (entry, include) in [
        ("main.beancount", "../shared/accounts.beancount"),
        ("sub/main.beancount", "../../shared/accounts.beancount"),
        ("main.beancount", "./../shared/./accounts.beancount"),
    ] {
        let (result, asked) = validate(entry, include);
        assert!(
            asked.iter().any(|p| p == "../shared/accounts.beancount"),
            "{entry} including {include}: the host was asked for {asked:?}"
        );
        assert!(
            !asked.iter().any(|p| p == "shared/accounts.beancount"),
            "{entry} including {include}: the decoy was opened ({asked:?})"
        );
        let errors = js_sys::Array::from(&get_field(&result, "errors"));
        assert_eq!(
            errors.length(),
            0,
            "{entry} including {include}: {:?}",
            errors.iter().collect::<Vec<_>>()
        );
        assert_eq!(get_field(&result, "valid"), JsValue::TRUE, "{entry}");
    }
}
