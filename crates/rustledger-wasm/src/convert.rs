//! Conversion functions between Beancount types and JSON DTOs.

use std::collections::HashMap;

use rustledger_core::{Directive, MetaValue, Metadata};

use crate::types::{
    AmountValue, CellValue, CostNumberJson, CostValue, DirectiveJson, MetaValueJson, PositionValue,
    PostingCostJson, PostingJson, TypedValueJson,
};

/// The wire form of an amount: its number (`Decimal`'s `Display`, which keeps
/// the scale, so `1.50` stays `1.50`) and its currency.
///
/// Every amount this module puts on the wire goes through here: directive
/// amounts (balance, price, a posting's units and price), a metadata amount,
/// and the `Amount`, `Position` and `Inventory` query cells. They used to be
/// built by hand at each site, which is how the inventory cell once lost its
/// cost (#2402, #2520).
fn amount_value(a: &rustledger_core::Amount) -> AmountValue {
    AmountValue {
        number: a.number.to_string(),
        currency: a.currency.to_string(),
    }
}

/// The wire form of a posting's units, which may be incomplete.
///
/// A complete amount goes through [`amount_value`]; a missing number or
/// currency becomes an empty string, as before.
fn incomplete_amount_value(u: &rustledger_core::IncompleteAmount) -> AmountValue {
    u.as_amount().map_or_else(
        || AmountValue {
            number: u.number().map(|n| n.to_string()).unwrap_or_default(),
            currency: u.currency().map(ToString::to_string).unwrap_or_default(),
        },
        amount_value,
    )
}

/// Lower a host [`MetaValue`] to the wire [`MetaValueJson`].
///
/// Mirrors `rustledger-ffi-wasi::meta_value_to_json` so the two
/// bindings emit identical metadata across wire surfaces (issue
/// #1168). The host's strong newtypes — `Account`, `Currency`, `Tag`,
/// `Link`, `Date`, `Number` — all flatten to JSON strings; JS
/// consumers that need the strong type info should query a typed API
/// rather than rely on the wire shape.
fn meta_value_to_json(value: &MetaValue) -> MetaValueJson {
    match value {
        MetaValue::String(s) => MetaValueJson::String(s.clone()),
        MetaValue::Account(a) => MetaValueJson::String(a.to_string()),
        MetaValue::Currency(c) => MetaValueJson::String(c.to_string()),
        MetaValue::Tag(t) => MetaValueJson::String(t.to_string()),
        MetaValue::Link(l) => MetaValueJson::String(l.to_string()),
        MetaValue::Date(d) => MetaValueJson::String(d.to_string()),
        // Numbers go through `to_string` to preserve precision — JSON
        // numbers can't represent `rust_decimal::Decimal` losslessly,
        // and matching FFI-WASI's behavior keeps the wire shape
        // portable.
        MetaValue::Number(n) => MetaValueJson::String(n.to_string()),
        MetaValue::Bool(b) => MetaValueJson::Bool(*b),
        MetaValue::Amount(a) => {
            let AmountValue { number, currency } = amount_value(a);
            MetaValueJson::Amount { number, currency }
        }
        MetaValue::None => MetaValueJson::Null,
        // Stringified like `Number` (MetaValueJson has no numeric case); the
        // typed variant below carries the "int" type tag.
        MetaValue::Int(i) => MetaValueJson::String(i.to_string()),
    }
}

/// Build the wire `meta` map from a host [`Metadata`].
fn metadata_to_json(meta: &Metadata) -> HashMap<String, MetaValueJson> {
    meta.iter()
        .map(|(k, v)| (k.to_string(), meta_value_to_json(v)))
        .collect()
}

/// Lower a host [`MetaValue`] to the tagged-union wire shape
/// [`TypedValueJson`].
///
/// Used **only** for `Custom.values` — the positional values list
/// where preserving the host variant tag matters (a `Date` must be
/// distinguishable from a `String` or an `Account`). Mirrors
/// `rustledger-ffi-wasi`'s `TypedValue::from_meta_value` so the two
/// bindings emit identical tagged-union envelopes.
///
/// Stringified-decimal handling matches [`meta_value_to_json`] — JSON
/// numbers can't represent `rust_decimal::Decimal` losslessly.
fn meta_value_to_typed_json(value: &MetaValue) -> TypedValueJson {
    // The type tag is single-sourced in core (`serde_json`-free, so this crate
    // can share it); the typed `value` reuses this crate's own `meta_value_to_json`
    // (the WASM binding keeps `serde_json` a dev-only dep, so it emits the typed
    // `MetaValueJson` enum rather than `serde_json::Value`).
    TypedValueJson {
        value_type: rustledger_core::meta_value_type_tag(value).into(),
        value: meta_value_to_json(value),
    }
}

/// Convert a Directive to its JSON representation.
pub fn directive_to_json(directive: &Directive) -> DirectiveJson {
    use rustledger_core::PriceAnnotation;

    fn price_annotation_to_amount(pr: &PriceAnnotation) -> Option<AmountValue> {
        // JSON only emits the amount when it's complete; `kind` is
        // encoded separately by callers that care.
        pr.amount
            .as_ref()
            .and_then(rustledger_core::IncompleteAmount::as_amount)
            .map(amount_value)
    }

    match directive {
        Directive::Transaction(txn) => DirectiveJson::Transaction {
            date: txn.date.to_string(),
            flag: txn.flag.to_string(),
            payee: txn.payee.as_ref().map(ToString::to_string),
            // Empty narration normalizes to `None` so it gets elided
            // by `skip_serializing_if`, matching FFI-WASI's shape
            // (closes #1221). Pre-#1221 this unconditionally wrapped
            // in `Some(...)`, so an empty narration always emitted
            // `"narration": ""` on the wire while FFI-WASI omitted
            // the field entirely.
            narration: if txn.narration.is_empty() {
                None
            } else {
                Some(txn.narration.to_string())
            },
            tags: txn.tags().iter().map(ToString::to_string).collect(),
            links: txn.links().iter().map(ToString::to_string).collect(),
            postings: txn
                .postings
                .iter()
                .map(|p| PostingJson {
                    account: p.account.to_string(),
                    units: p.units.as_ref().map(incomplete_amount_value),
                    cost: p.cost.as_deref().map(|c| PostingCostJson {
                        // The wire `CostNumberJson` is a tagged enum
                        // mirroring `CostNumber`; JS branches on `kind`.
                        number: c.number.map(|n| match n {
                            rustledger_core::CostNumber::PerUnit { value: d } => {
                                CostNumberJson::PerUnit {
                                    value: d.to_string(),
                                }
                            }
                            rustledger_core::CostNumber::Total { value: d } => {
                                CostNumberJson::Total {
                                    value: d.to_string(),
                                }
                            }
                            rustledger_core::CostNumber::PerUnitFromTotal(b) => {
                                CostNumberJson::PerUnitFromTotal {
                                    per_unit: b.per_unit.to_string(),
                                    total: b.total.to_string(),
                                }
                            }
                            rustledger_core::CostNumber::Compound { per_unit, total } => {
                                CostNumberJson::Compound {
                                    per_unit: per_unit.to_string(),
                                    total: total.to_string(),
                                }
                            }
                        }),
                        currency: c.currency.as_ref().map(ToString::to_string),
                        date: c.date.map(|d| d.to_string()),
                        label: c.label.clone(),
                    }),
                    price: p.price.as_deref().and_then(price_annotation_to_amount),
                    flag: p.flag.map(|c| c.to_string()),
                    meta: metadata_to_json(&p.meta),
                })
                .collect(),
            meta: metadata_to_json(&txn.meta),
        },
        Directive::Balance(bal) => DirectiveJson::Balance {
            date: bal.date.to_string(),
            account: bal.account.to_string(),
            amount: amount_value(&bal.amount),
            tolerance: bal.tolerance().map(|t| t.to_string()),
            meta: metadata_to_json(&bal.meta),
        },
        Directive::Open(open) => DirectiveJson::Open {
            date: open.date.to_string(),
            account: open.account.to_string(),
            currencies: open.currencies.iter().map(ToString::to_string).collect(),
            // Pre-fix this Debug-formatted the inner String, which
            // adds quotes — JS consumers saw `booking: "\"STRICT\""`
            // instead of `"STRICT"`. Matches the FFI-WASI shape now
            // (no quote-wrapping). Issue #1200 audit caught it; the
            // glaring-bug-in-same-crate gets fixed alongside #1168.
            booking: open.booking.as_deref().map(String::from),
            meta: metadata_to_json(&open.meta),
        },
        Directive::Close(close) => DirectiveJson::Close {
            date: close.date.to_string(),
            account: close.account.to_string(),
            meta: metadata_to_json(&close.meta),
        },
        Directive::Commodity(comm) => DirectiveJson::Commodity {
            date: comm.date.to_string(),
            currency: comm.currency.to_string(),
            meta: metadata_to_json(&comm.meta),
        },
        Directive::Pad(pad) => DirectiveJson::Pad {
            date: pad.date.to_string(),
            account: pad.account.to_string(),
            source_account: pad.source_account.to_string(),
            meta: metadata_to_json(&pad.meta),
        },
        Directive::Event(event) => DirectiveJson::Event {
            date: event.date.to_string(),
            event_type: event.event_type.clone(),
            value: event.value.clone(),
            meta: metadata_to_json(&event.meta),
        },
        Directive::Note(note) => DirectiveJson::Note {
            date: note.date.to_string(),
            account: note.account.to_string(),
            comment: note.comment.clone(),
            tags: note.tags.iter().map(ToString::to_string).collect(),
            links: note.links.iter().map(ToString::to_string).collect(),
            meta: metadata_to_json(&note.meta),
        },
        Directive::Document(doc) => DirectiveJson::Document {
            date: doc.date.to_string(),
            account: doc.account.to_string(),
            path: doc.path.clone(),
            tags: doc.tags.iter().map(ToString::to_string).collect(),
            links: doc.links.iter().map(ToString::to_string).collect(),
            meta: metadata_to_json(&doc.meta),
        },
        Directive::Price(price) => DirectiveJson::Price {
            date: price.date.to_string(),
            currency: price.currency.to_string(),
            amount: amount_value(&price.amount),
            meta: metadata_to_json(&price.meta),
        },
        Directive::Query(query) => DirectiveJson::Query {
            date: query.date.to_string(),
            name: query.name.clone(),
            query_string: query.query.clone(),
            meta: metadata_to_json(&query.meta),
        },
        Directive::Custom(custom) => DirectiveJson::Custom {
            date: custom.date.to_string(),
            custom_type: custom.custom_type.clone(),
            values: custom.values.iter().map(meta_value_to_typed_json).collect(),
            meta: metadata_to_json(&custom.meta),
        },
    }
}

/// The wire form of one position: units, and the cost when it has one.
///
/// Shared by the `Position` and `Inventory` cells of [`value_to_cell`].
fn position_value(p: &rustledger_core::Position) -> PositionValue {
    PositionValue {
        units: amount_value(&p.units),
        cost: p.cost.as_ref().map(|c| CostValue {
            number: c.number.to_string(),
            currency: c.currency.to_string(),
            date: c.date.map(|d| d.to_string()),
            label: c.label.clone(),
        }),
    }
}

/// Convert a query Value to a `CellValue` for JSON serialization.
pub fn value_to_cell(value: &rustledger_query::Value) -> CellValue {
    use rustledger_query::Value;

    match value {
        Value::String(s) => CellValue::String(s.clone()),
        Value::Number(n) => CellValue::String(n.to_string()),
        Value::Integer(i) => CellValue::Integer(*i),
        Value::Date(d) => CellValue::String(d.to_string()),
        Value::Boolean(b) => CellValue::Boolean(*b),
        Value::Amount(a) => {
            let AmountValue { number, currency } = amount_value(a);
            CellValue::Amount { number, currency }
        }
        Value::Position(p) => {
            let PositionValue { units, cost } = position_value(p);
            CellValue::Position { units, cost }
        }
        // Each position carries its cost, exactly as a single position cell
        // does: both arms go through `position_value`, so they cannot drift.
        // An inventory of lots at different costs is otherwise bare units
        // side by side, with no basis (#2402). The positions are the ones the
        // CLI prints for the same cell, `output_positions`: same-key lots
        // netted, a lot sold down to zero dropped, in display order (#3261).
        Value::Inventory(inv) => CellValue::Inventory {
            positions: rustledger_query::output_positions(inv)
                .iter()
                .map(|p| position_value(&p.to_position()))
                .collect(),
        },
        // `other_accounts`, a list in bean-query, goes out as the set its
        // registry types it (#3592), as it always has. `open.currencies`,
        // a list there typed `list`, goes out as the same JSON array, its
        // members in the order the directive declares them (#3609).
        Value::StringSet(set) | Value::StringList(set) | Value::List(set) => {
            CellValue::StringSet(set.clone())
        }
        Value::Set(values) => {
            CellValue::Set(values.iter().map(|v| Box::new(value_to_cell(v))).collect())
        }
        Value::Metadata(meta) => {
            // Render values via `Display`, matching the canonical CLI
            // (`cmd/query/output.rs`), not `Debug` (which leaked the Rust
            // wrapper, e.g. `String("foo")`).
            let repr = meta
                .iter()
                .map(|(k, v)| format!("{k}: {v}"))
                .collect::<Vec<_>>()
                .join(", ");
            CellValue::String(repr)
        }
        Value::Interval(interval) => CellValue::String(interval.to_string()),
        // A per-type `meta` without its location keys, as the CLI prints it
        // (#3517).
        Value::Object(_) | Value::TableMeta(_) => CellValue::Object(
            value
                .rendered_object()
                .into_iter()
                .flatten()
                .map(|(k, v)| (k.clone(), Box::new(value_to_cell(v))))
                .collect(),
        ),
        Value::Null => CellValue::Null,
    }
}

// The convert.rs test module runs on the host only: the new #1168
// tests use `serde_json`, which is gated as a host-only dev-dep to
// keep the wasm32 test build lean (see
// `crates/rustledger-wasm/Cargo.toml`). The shape under test is
// target-independent, so the host coverage is sufficient.
#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use rustledger_parser::parse as parse_beancount;

    #[test]
    fn test_directive_to_json() {
        let source = r#"
2024-01-01 open Assets:Bank USD
2024-01-15 * "Coffee Shop" "Morning coffee"
  Expenses:Food:Coffee  5.00 USD
  Assets:Bank          -5.00 USD
2024-01-20 balance Assets:Bank 100.00 USD
"#;

        let result = parse_beancount(source);
        assert!(result.errors.is_empty());

        // Convert to JSON
        for spanned in &result.directives {
            let json = directive_to_json(&spanned.value);

            // Verify JSON structure
            match (&spanned.value, &json) {
                (Directive::Open(a), DirectiveJson::Open { date, account, .. }) => {
                    assert_eq!(&a.date.to_string(), date);
                    assert_eq!(&a.account.to_string(), account);
                }
                (
                    Directive::Transaction(a),
                    DirectiveJson::Transaction {
                        date, narration, ..
                    },
                ) => {
                    assert_eq!(&a.date.to_string(), date);
                    assert_eq!(&a.narration, narration.as_ref().unwrap_or(&String::new()));
                }
                (
                    Directive::Balance(a),
                    DirectiveJson::Balance {
                        date,
                        account,
                        amount,
                        ..
                    },
                ) => {
                    assert_eq!(&a.date.to_string(), date);
                    assert_eq!(&a.account.to_string(), account);
                    assert_eq!(&a.amount.number.to_string(), &amount.number);
                    assert_eq!(&a.amount.currency.to_string(), &amount.currency);
                }
                _ => panic!("directive type mismatch"),
            }
        }
    }

    /// Regression for #1168: metadata on every directive type must
    /// survive the conversion. Pre-fix all `meta` fields were dropped
    /// and JS consumers had no way to read user-defined key/value
    /// data.
    #[test]
    fn directive_to_json_preserves_metadata_1168() {
        let source = r#"
2024-01-01 open Assets:Bank USD
  description: "Main checking account"
  source: "Bank XYZ"
2024-01-01 commodity USD
  precision: 2
2024-01-15 * "Coffee Shop" "Morning coffee"
  trip: "vacation-2024"
  category: "food"
  Expenses:Food:Coffee  5.00 USD
    posting_note: "espresso"
  Assets:Bank          -5.00 USD
2024-01-20 balance Assets:Bank 100.00 USD
  reconciled: TRUE
"#;
        let result = parse_beancount(source);
        assert!(
            result.errors.is_empty(),
            "fixture must parse cleanly: {:?}",
            result.errors
        );

        for spanned in &result.directives {
            let json = directive_to_json(&spanned.value);
            let meta = json.meta();

            match &spanned.value {
                Directive::Open(_) => {
                    assert_eq!(
                        meta.get("description"),
                        Some(&MetaValueJson::String("Main checking account".into())),
                        "open metadata `description` missing — got {meta:?}",
                    );
                    assert_eq!(
                        meta.get("source"),
                        Some(&MetaValueJson::String("Bank XYZ".into())),
                    );
                }
                Directive::Commodity(_) => {
                    // Numbers stringify (matches FFI-WASI; JSON
                    // numbers can't represent Decimal losslessly).
                    assert_eq!(
                        meta.get("precision"),
                        Some(&MetaValueJson::String("2".into())),
                    );
                }
                Directive::Transaction(_) => {
                    assert_eq!(
                        meta.get("trip"),
                        Some(&MetaValueJson::String("vacation-2024".into())),
                    );
                    assert_eq!(
                        meta.get("category"),
                        Some(&MetaValueJson::String("food".into())),
                    );

                    // Posting-level metadata too.
                    let DirectiveJson::Transaction { postings, .. } = &json else {
                        unreachable!()
                    };
                    let coffee = postings
                        .iter()
                        .find(|p| p.account.contains("Coffee"))
                        .expect("Coffee posting present");
                    assert_eq!(
                        coffee.meta.get("posting_note"),
                        Some(&MetaValueJson::String("espresso".into())),
                    );
                }
                Directive::Balance(_) => {
                    assert_eq!(
                        meta.get("reconciled"),
                        Some(&MetaValueJson::Bool(true)),
                        "boolean metadata must serialize as Bool, not String",
                    );
                }
                _ => {}
            }
        }
    }

    #[test]
    fn directive_to_json_omits_meta_when_empty_1168() {
        // The wire shape skips `meta` when empty so existing
        // consumers don't see a new field on directives that didn't
        // have metadata. Pin via the serialized JSON to guard
        // against accidental `serialize_if_none` drift.
        let source = "2024-01-01 open Assets:Bank USD\n";
        let result = parse_beancount(source);
        assert!(result.errors.is_empty());

        let json = directive_to_json(&result.directives[0].value);
        let serialized = serde_json::to_string(&json).expect("serializes");
        assert!(
            !serialized.contains("\"meta\""),
            "empty meta must be omitted from JSON output; got: {serialized}",
        );
    }

    /// Regression for #1221: WASM previously emitted `"payee": null`
    /// when the transaction had no payee, and `"narration": ""` when
    /// empty, while FFI-WASI omitted both fields via
    /// `skip_serializing_if`. Post-fix both fields are absent on the
    /// wire in their respective empty cases, matching FFI-WASI.
    #[test]
    fn transaction_omits_payee_and_empty_narration_1221() {
        // No payee, empty narration -- both fields must be absent.
        let source = "2024-01-01 *\n  Assets:Bank  10.00 USD\n  Income:Salary\n";
        let result = parse_beancount(source);
        assert!(result.errors.is_empty(), "{:?}", result.errors);

        let json = directive_to_json(&result.directives[0].value);
        let serialized = serde_json::to_string(&json).expect("serializes");
        assert!(
            !serialized.contains("\"payee\""),
            "absent payee must be omitted from JSON; got: {serialized}",
        );
        assert!(
            !serialized.contains("\"narration\""),
            "empty narration must be omitted from JSON; got: {serialized}",
        );
    }

    /// Regression for #1221: non-empty narration still emits.
    /// Counterpoint to `transaction_omits_payee_and_empty_narration_1221`
    /// so a future regression that elides the field unconditionally
    /// also fails CI.
    #[test]
    fn transaction_emits_payee_and_nonempty_narration_1221() {
        let source =
            "2024-01-01 * \"Acme\" \"Coffee\"\n  Assets:Bank  -5.00 USD\n  Expenses:Food\n";
        let result = parse_beancount(source);
        assert!(result.errors.is_empty(), "{:?}", result.errors);

        let json = directive_to_json(&result.directives[0].value);
        let serialized = serde_json::to_string(&json).expect("serializes");
        assert!(
            serialized.contains("\"payee\":\"Acme\""),
            "present payee must be on the wire; got: {serialized}",
        );
        assert!(
            serialized.contains("\"narration\":\"Coffee\""),
            "non-empty narration must be on the wire; got: {serialized}",
        );
    }

    #[test]
    fn custom_directive_carries_values_1168() {
        // Pre-#1168 the Custom variant dropped both `values` AND
        // `meta`. Pre-#1207 the values were emitted raw (lossy).
        // Pin the tagged-union round-trip here.
        let source = r#"2024-01-01 custom "budget" "monthly" 100.00 USD TRUE
"#;
        let result = parse_beancount(source);
        assert!(
            result.errors.is_empty(),
            "fixture must parse cleanly: {:?}",
            result.errors
        );

        let json = directive_to_json(&result.directives[0].value);
        let DirectiveJson::Custom { values, .. } = json else {
            panic!("expected Custom directive");
        };

        // The fixture has 4 positional values: "monthly", 100.00,
        // USD, TRUE — each emitted as a `TypedValueJson` so the
        // variant tag survives the wire crossing.
        assert!(!values.is_empty(), "Custom values must not be empty");
        assert!(
            values.iter().any(|v| v.value_type == "string"
                && matches!(v.value, MetaValueJson::String(ref s) if s == "monthly")),
            "values should include `monthly` string: {values:?}",
        );
        assert!(
            values
                .iter()
                .any(|v| v.value_type == "bool" && matches!(v.value, MetaValueJson::Bool(true))),
            "values should include `TRUE` bool: {values:?}",
        );
    }

    /// A per-type table's `meta` (#3517) is the object the CLI prints,
    /// without its location and `__*` keys.
    #[test]
    fn table_meta_cell_hides_location_keys_3517() {
        use rustledger_query::Value;
        let map = [
            ("__automatic__", Value::Boolean(true)),
            ("filename", Value::String("a.beancount".into())),
            ("kind", Value::String("k".into())),
            ("lineno", Value::Integer(2)),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
        let CellValue::Object(cell) = value_to_cell(&Value::TableMeta(Box::new(map))) else {
            panic!("a per-type meta is an object cell");
        };
        assert_eq!(cell.keys().collect::<Vec<_>>(), ["kind"]);
    }

    #[test]
    fn meta_value_to_json_covers_all_variants() {
        use rustledger_core::{Amount, Decimal};

        // Pin the wire mapping for every MetaValue variant. Without
        // this, a future variant added upstream (e.g. a new typed
        // metadata kind) silently maps via the `_` default and
        // confuses JS consumers. The match in `meta_value_to_json`
        // is exhaustive, so this is a behavioral spot-check —
        // adding a variant breaks compilation in both places.
        assert!(matches!(
            meta_value_to_json(&MetaValue::String("hi".into())),
            MetaValueJson::String(s) if s == "hi",
        ));
        assert!(matches!(
            meta_value_to_json(&MetaValue::Account("Assets:Bank".into())),
            MetaValueJson::String(s) if s == "Assets:Bank",
        ));
        assert!(matches!(
            meta_value_to_json(&MetaValue::Currency("USD".into())),
            MetaValueJson::String(s) if s == "USD",
        ));
        assert!(matches!(
            meta_value_to_json(&MetaValue::Tag("food".into())),
            MetaValueJson::String(s) if s == "food",
        ));
        assert!(matches!(
            meta_value_to_json(&MetaValue::Link("receipt-1".into())),
            MetaValueJson::String(s) if s == "receipt-1",
        ));
        // 4250 * 10^-2 = 42.50
        let forty_two_fifty = Decimal::new(4250, 2);
        assert!(matches!(
            meta_value_to_json(&MetaValue::Number(forty_two_fifty)),
            MetaValueJson::String(s) if s == "42.50",
        ));
        assert!(matches!(
            meta_value_to_json(&MetaValue::Bool(true)),
            MetaValueJson::Bool(true),
        ));
        let amount_value =
            meta_value_to_json(&MetaValue::Amount(Amount::new(Decimal::from(100), "USD")));
        match amount_value {
            MetaValueJson::Amount { number, currency } => {
                assert_eq!(number, "100");
                assert_eq!(currency, "USD");
            }
            other => panic!("Amount must map to Amount variant, got {other:?}"),
        }

        // Scale preservation: user-written `100.00 USD` (scale 2)
        // round-trips trailing zeros. `Decimal::Display` preserves
        // scale; `Decimal::from(100)` above is scale 0 (`"100"`).
        // Pin both so a future tweak to either side is caught.
        let scaled = meta_value_to_json(&MetaValue::Amount(Amount::new(
            Decimal::new(10000, 2), // 100.00
            "USD",
        )));
        match scaled {
            MetaValueJson::Amount { number, .. } => {
                assert_eq!(
                    number, "100.00",
                    "Decimal scale must survive the wire — trailing zeros lost: {number}",
                );
            }
            other => panic!("Amount must map to Amount variant, got {other:?}"),
        }

        assert!(matches!(
            meta_value_to_json(&MetaValue::None),
            MetaValueJson::Null,
        ));
    }

    /// The wire contract on `MetaValue::Number` is "stringify to
    /// preserve `Decimal` precision" — a JS client sending raw JSON
    /// `42` (number, not string) must NOT silently deserialize as
    /// some `MetaValueJson` variant. There's intentionally no numeric
    /// arm; the four variants (`String`/`Bool`/`Amount`/`Null`) only
    /// match string/bool/object/null JSON shapes. Pin the rejection
    /// so a future "helpful" addition of a numeric arm doesn't
    /// silently erode precision on the round-trip.
    #[test]
    fn meta_value_json_rejects_raw_json_number() {
        let err = serde_json::from_str::<MetaValueJson>("42");
        assert!(
            err.is_err(),
            "raw JSON number must fail deserialize (wire contract: numbers \
             are strings to preserve Decimal precision), got {err:?}",
        );

        // Negative + fractional just for thoroughness — same rule.
        assert!(serde_json::from_str::<MetaValueJson>("-1.5").is_err());
    }

    /// `Custom.values` is a positional list — a `MetaValue::None` in
    /// the middle of the list must keep its position so JS consumers
    /// see `[..., {type:"null", value:null}, ...]` rather than the
    /// position silently collapsing. The plugin-types side of this is
    /// filed in #1200's audit; pin the WASM wire shape here
    /// independently.
    ///
    /// Post-#1207: values are emitted as tagged unions so the variant
    /// tag (`string` vs `number` vs `null`) is preserved, not just the
    /// presence of a value.
    #[test]
    fn custom_values_preserve_null_position_1168() {
        use rustledger_core::{Custom, Decimal};

        let date = rustledger_core::naive_date(2024, 1, 1).unwrap();
        let custom = Custom {
            date,
            custom_type: "budget".into(),
            values: vec![
                MetaValue::String("monthly".into()),
                MetaValue::None,
                MetaValue::Number(Decimal::new(10000, 2)),
            ],
            meta: Default::default(),
        };

        let json = directive_to_json(&Directive::Custom(custom));
        let DirectiveJson::Custom { values, .. } = json else {
            panic!("expected Custom directive");
        };

        assert_eq!(values.len(), 3, "all three values must survive: {values:?}");
        assert_eq!(values[0].value_type, "string");
        assert!(matches!(values[0].value, MetaValueJson::String(ref s) if s == "monthly"));
        assert_eq!(
            values[1].value_type, "null",
            "middle Null must keep position {values:?}",
        );
        assert!(matches!(values[1].value, MetaValueJson::Null));
        assert_eq!(values[2].value_type, "number");
        assert!(matches!(values[2].value, MetaValueJson::String(ref s) if s == "100.00"));
    }

    /// An inventory cell carries each position's cost, in the same shape a
    /// single position cell does (#2402). It used to carry units only, so
    /// two lots of X at different costs were indistinguishable on the wire.
    #[test]
    fn inventory_cell_keeps_each_position_cost_2402() {
        use rustledger_core::{Amount, Cost, Decimal, Inventory, Position};
        use rustledger_query::Value;

        let lot = |units: i64, cost: i64, day: u32| {
            Position::with_cost(
                Amount::new(Decimal::from(units), "X"),
                Cost::new(Decimal::from(cost), "USD")
                    .with_date(rustledger_core::naive_date(2020, 1, day).unwrap()),
            )
        };
        let mut inv = Inventory::new();
        inv.add(lot(5, 100, 2)).unwrap();
        inv.add(lot(-2, 90, 3)).unwrap();
        inv.add(Position::simple(Amount::new(Decimal::from(7), "USD")))
            .unwrap();

        let cell = value_to_cell(&Value::Inventory(std::sync::Arc::new(inv)));
        let json = serde_json::to_value(&cell).unwrap();
        let positions = json["positions"].as_array().expect("positions array");
        let x_lots: Vec<_> = positions
            .iter()
            .filter(|p| p["units"]["currency"] == "X")
            .collect();
        assert_eq!(
            x_lots,
            [
                &serde_json::json!({
                    "units": {"number": "5", "currency": "X"},
                    "cost": {"number": "100", "currency": "USD", "date": "2020-01-02"},
                }),
                &serde_json::json!({
                    "units": {"number": "-2", "currency": "X"},
                    "cost": {"number": "90", "currency": "USD", "date": "2020-01-03"},
                }),
            ],
            "{json}"
        );
        // A position held without a cost omits the key, as a single
        // position cell does, rather than sending `"cost": null`.
        let cash = positions
            .iter()
            .find(|p| p["units"]["currency"] == "USD")
            .expect("cash position");
        assert_eq!(
            cash,
            &serde_json::json!({"units": {"number": "7", "currency": "USD"}})
        );

        // And each inventory element is exactly what that position alone
        // would serialize to as a `Position` cell.
        let single =
            serde_json::to_value(value_to_cell(&Value::Position(Box::new(lot(5, 100, 2)))))
                .unwrap();
        assert_eq!(x_lots[0], &single);
    }

    /// An inventory cell lists the positions `rledger query` prints for it
    /// (#3261): a lot sold down to zero is left out, and the rest come in
    /// display order (currency, then quantity, largest first). It listed
    /// every raw lot, the emptied one included, in the order they were
    /// acquired.
    #[test]
    fn inventory_cell_lists_the_positions_the_cli_prints_3261() {
        use rustledger_core::{Amount, Cost, Decimal, Inventory, Position};
        use rustledger_query::Value;

        let lot = |units: i64, cost: i64| {
            Position::with_cost(
                Amount::new(Decimal::from(units), "X"),
                Cost::new(Decimal::from(cost), "USD"),
            )
        };
        let mut inv = Inventory::new();
        inv.add(lot(1, 90)).unwrap();
        inv.add(lot(2, 100)).unwrap();
        inv.add(lot(5, 120)).unwrap();
        inv.add(lot(-2, 100)).unwrap();

        let cell = value_to_cell(&Value::Inventory(std::sync::Arc::new(inv)));
        assert_eq!(
            serde_json::to_value(&cell).unwrap(),
            serde_json::json!({"positions": [
                {"units": {"number": "5", "currency": "X"}, "cost": {"number": "120", "currency": "USD"}},
                {"units": {"number": "1", "currency": "X"}, "cost": {"number": "90", "currency": "USD"}},
            ]})
        );
    }
    /// Every amount on the wire keeps its number, currency and scale (#2520):
    /// each query cell built from an amount (`Amount`, a `Position`'s units,
    /// each `Inventory` position's units) and each directive amount (balance,
    /// price, a posting's units and price, a metadata amount). All of them go
    /// through `amount_value`; this pins the observable, so a site that is
    /// built by hand again and drops the scale or the currency fails here.
    #[test]
    fn every_amount_on_the_wire_keeps_number_currency_and_scale_2520() {
        use rustledger_core::{Amount, Cost, Decimal, Inventory, Position};
        use rustledger_query::Value;

        let dec = |s: &str| s.parse::<Decimal>().unwrap();
        let amount = |n: &str, c: &str| Amount::new(dec(n), c);
        let wire = |n: &str, c: &str| serde_json::json!({"number": n, "currency": c});

        // Query cells.
        let cell = |v: Value| serde_json::to_value(value_to_cell(&v)).unwrap();

        let a = cell(Value::Amount(amount("1.50", "USD")));
        assert_eq!(a, serde_json::json!({"number": "1.50", "currency": "USD"}));

        let lot = Position::with_cost(
            amount("2.000", "X"),
            Cost::new(dec("10.50"), "USD")
                .with_date(rustledger_core::naive_date(2020, 1, 2).unwrap()),
        );
        let p = cell(Value::Position(Box::new(lot.clone())));
        assert_eq!(p["units"], wire("2.000", "X"), "{p}");

        let mut inv = Inventory::new();
        inv.add(lot).unwrap();
        inv.add(Position::simple(amount("-0.0100", "EUR"))).unwrap();
        let i = cell(Value::Inventory(std::sync::Arc::new(inv)));
        let mut units: Vec<_> = i["positions"]
            .as_array()
            .expect("positions array")
            .iter()
            .map(|p| p["units"].clone())
            .collect();
        units.sort_by_key(ToString::to_string);
        assert_eq!(units, [wire("-0.0100", "EUR"), wire("2.000", "X")], "{i}");

        // Directive amounts.
        let source = r#"
2024-01-01 open Assets:Bank
2024-01-01 open Assets:Broker
2024-01-15 * "Buy"
  amt: 3.10 USD
  Assets:Broker   5.00 X @ 1.250 EUR
  Assets:Bank    -6.250 EUR
2024-01-20 balance Assets:Bank -6.250 EUR
2024-01-21 price X 1.2300 EUR
"#;
        let result = parse_beancount(source);
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let jsons: Vec<_> = result
            .directives
            .iter()
            .map(|d| serde_json::to_value(directive_to_json(&d.value)).unwrap())
            .collect();
        let of = |kind: &str| {
            jsons
                .iter()
                .find(|j| j["type"] == kind)
                .unwrap_or_else(|| panic!("no {kind} in {jsons:?}"))
        };

        let txn = of("transaction");
        assert_eq!(txn["meta"]["amt"], wire("3.10", "USD"), "{txn}");
        assert_eq!(txn["postings"][0]["units"], wire("5.00", "X"), "{txn}");
        assert_eq!(txn["postings"][0]["price"], wire("1.250", "EUR"), "{txn}");
        assert_eq!(txn["postings"][1]["units"], wire("-6.250", "EUR"), "{txn}");
        assert_eq!(of("balance")["amount"], wire("-6.250", "EUR"));
        assert_eq!(of("price")["amount"], wire("1.2300", "EUR"));
    }

    /// `open.currencies` reaches JS as an array in the order the directive
    /// declares them, as the CLI's JSON has it (#3609): it was sorted.
    #[test]
    fn test_open_currencies_cell_keeps_declared_order() {
        let result = parse_beancount("2024-01-01 open Assets:Cash USD,EUR,CAD\n");
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let directives: Vec<Directive> =
            result.directives.iter().map(|d| d.value.clone()).collect();
        let rows = rustledger_query::Executor::new(&directives)
            .execute(
                &rustledger_query::parse("SELECT open.currencies, currencies FROM #accounts")
                    .expect("parses"),
            )
            .expect("runs")
            .rows;
        let cells: Vec<serde_json::Value> = rows[0]
            .iter()
            .map(|v| serde_json::to_value(value_to_cell(v)).unwrap())
            .collect();
        assert_eq!(
            cells,
            [
                serde_json::json!(["USD", "EUR", "CAD"]),
                serde_json::json!(["USD", "EUR", "CAD"])
            ]
        );
    }
}
