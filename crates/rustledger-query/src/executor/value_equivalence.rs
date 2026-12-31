//! Drift guard for the one value equivalence DISTINCT, GROUP BY, PIVOT and
//! PARTITION BY share (#3512): `Value::same_value` and `Value::hash_value`
//! must agree, so two values counted the same land in the same hash bucket
//! and are never kept apart by their hash alone.
//!
//! Each case draws a value and a "twin" built to be the same value in
//! Python's sense (a number at another scale, an integer for a whole number,
//! a set or inventory or dictionary in another order, `12 MONTH` for
//! `1 YEAR`), and asserts the two are the same and hash the same. Unrelated
//! pairs are checked the other way round: the same implies an equal hash.

use std::collections::BTreeMap;
use std::sync::Arc;

use proptest::prelude::*;
use rust_decimal::Decimal;
use rustledger_core::{Amount, Cost, Inventory, MetaValue, Metadata, Position};

use super::types::{Interval, IntervalUnit, Value, hash_single_value};

/// Every variant, by name. A variant added to `Value` without a case here
/// fails to compile, so the guard cannot silently stop covering one.
const fn variant(value: &Value) -> &'static str {
    match value {
        Value::String(_) => "String",
        Value::Number(_) => "Number",
        Value::Integer(_) => "Integer",
        Value::Date(_) => "Date",
        Value::Boolean(_) => "Boolean",
        Value::Amount(_) => "Amount",
        Value::Position(_) => "Position",
        Value::Inventory(_) => "Inventory",
        Value::StringSet(_) => "StringSet",
        Value::StringList(_) => "StringList",
        Value::List(_) => "List",
        Value::Set(_) => "Set",
        Value::Metadata(_) => "Metadata",
        Value::Interval(_) => "Interval",
        Value::Object(_) => "Object",
        Value::TableMeta(_) => "TableMeta",
        Value::Null => "Null",
    }
}

/// A decimal drawn as a mantissa and a scale: small, so twins and unrelated
/// draws collide often.
fn decimal() -> impl Strategy<Value = Decimal> {
    (-30i64..30, 0u32..4).prop_map(|(m, s)| Decimal::new(m, s))
}

/// The same number at a larger scale (`1.0` -> `1.000`).
fn rescale(d: Decimal, extra: u32) -> Decimal {
    let mut r = d;
    r.rescale(d.scale() + extra);
    r
}

fn currency() -> impl Strategy<Value = &'static str> {
    prop_oneof![Just("USD"), Just("EUR")]
}

fn amount() -> impl Strategy<Value = Amount> {
    (decimal(), currency()).prop_map(|(n, c)| Amount::new(n, c))
}

fn position() -> impl Strategy<Value = Position> {
    let cost = (
        1i64..4,
        currency(),
        prop::option::of(1u32..3),
        prop::option::of(prop_oneof![Just("a"), Just("b")]),
    )
        .prop_map(|(n, c, day, label)| {
            let mut cost = Cost::new(Decimal::from(n * 10), c);
            cost.date = day.map(|d| rustledger_core::naive_date(2024, 1, d).expect("valid"));
            cost.label = label.map(str::to_string);
            cost
        });
    (1i64..4, 0u32..3, prop::option::of(cost)).prop_map(|(n, s, cost)| {
        let units = Amount::new(Decimal::new(n, 0) + Decimal::new(0, s), "HOOL");
        Position { units, cost }
    })
}

fn rescale_position(p: &Position, extra: u32) -> Position {
    let mut p = p.clone();
    p.units.number = rescale(p.units.number, extra);
    if let Some(cost) = &mut p.cost {
        cost.number = rescale(cost.number, extra);
    }
    p
}

fn inventory(positions: &[Position]) -> Inventory {
    let mut inv = Inventory::new();
    for p in positions {
        inv.add(p.clone()).expect("small fixture fits");
    }
    inv
}

fn meta_value() -> impl Strategy<Value = MetaValue> {
    prop_oneof![
        decimal().prop_map(MetaValue::Number),
        (-3i64..3).prop_map(MetaValue::Int),
        prop_oneof![Just("x"), Just("y")].prop_map(|s| MetaValue::String(s.to_string())),
        amount().prop_map(MetaValue::Amount),
        Just(MetaValue::None),
    ]
}

/// The same metadata value as Python compares it: a number at another
/// scale, an integer as the number it names.
fn meta_twin(v: &MetaValue, extra: u32) -> MetaValue {
    match v {
        MetaValue::Number(d) => MetaValue::Number(rescale(*d, extra)),
        MetaValue::Int(i) => MetaValue::Number(rescale(Decimal::from(*i), extra)),
        MetaValue::Amount(a) => {
            MetaValue::Amount(Amount::new(rescale(a.number, extra), a.currency.as_str()))
        }
        other => other.clone(),
    }
}

fn interval() -> impl Strategy<Value = Interval> {
    let unit = prop_oneof![
        Just(IntervalUnit::Day),
        Just(IntervalUnit::Week),
        Just(IntervalUnit::Month),
        Just(IntervalUnit::Quarter),
        Just(IntervalUnit::Year),
    ];
    (-3i64..4, unit, -2i64..3).prop_map(|(count, unit, days)| {
        let of = Interval::of(count, unit).expect("a small interval");
        of.checked_add(&Interval::of(days, IntervalUnit::Day).expect("a small interval"))
            .expect("a small interval")
    })
}

/// The same interval built another way, as `relativedelta` folds them: its
/// years as months, its days as weeks and days. (`interval()` never mixes
/// signs of years and months, where `1 year -1 month` is not `11 months`.)
fn interval_twin(i: &Interval) -> Interval {
    let months = i.total_months().expect("a small interval");
    let (weeks, days) = (i.days().div_euclid(7), i.days().rem_euclid(7));
    [
        Interval::of(months, IntervalUnit::Month),
        Interval::of(weeks, IntervalUnit::Week),
        Interval::of(days, IntervalUnit::Day),
    ]
    .into_iter()
    .map(|part| part.expect("a small interval"))
    .try_fold(
        Interval::of(0, IntervalUnit::Day).expect("zero"),
        |sum, part| sum.checked_add(&part),
    )
    .expect("a small interval")
}

/// A value of any variant, and a twin that is the same value.
fn value_and_twin() -> impl Strategy<Value = (Value, Value)> {
    let tags = || prop::collection::vec(prop_oneof![Just("a"), Just("b"), Just("c")], 0..4);
    prop_oneof![
        prop_oneof![Just("x"), Just("y")]
            .prop_map(|s| (Value::String(s.to_string()), Value::String(s.to_string()))),
        (decimal(), 0u32..3).prop_map(|(d, k)| (Value::Number(d), Value::Number(rescale(d, k)))),
        (-30i64..30, 0u32..3).prop_map(|(i, k)| {
            (
                Value::Integer(i),
                Value::Number(rescale(Decimal::from(i), k)),
            )
        }),
        (1u32..3).prop_map(|d| {
            let d = rustledger_core::naive_date(2024, 1, d).expect("valid");
            (Value::Date(d), Value::Date(d))
        }),
        any::<bool>().prop_map(|b| (Value::Boolean(b), Value::Boolean(b))),
        Just((Value::Null, Value::Null)),
        (amount(), 0u32..3).prop_map(|(a, k)| {
            let twin = Amount::new(rescale(a.number, k), a.currency.as_str());
            (Value::Amount(a), Value::Amount(twin))
        }),
        (position(), 0u32..3).prop_map(|(p, k)| {
            let twin = rescale_position(&p, k);
            (
                Value::Position(Box::new(p)),
                Value::Position(Box::new(twin)),
            )
        }),
        (prop::collection::vec(position(), 0..4), 0u32..3).prop_map(|(ps, k)| {
            // The twin adds the same lots in reverse, at another scale.
            let twin: Vec<Position> = ps.iter().rev().map(|p| rescale_position(p, k)).collect();
            (
                Value::Inventory(Arc::new(inventory(&ps))),
                Value::Inventory(Arc::new(inventory(&twin))),
            )
        }),
        tags().prop_map(|ts| {
            let set: Vec<String> = ts.iter().map(|t| (*t).to_string()).collect();
            // Reversed, with the first member repeated: a frozenset's equality.
            let mut twin: Vec<String> = set.iter().rev().cloned().collect();
            twin.extend(set.first().cloned());
            (Value::StringSet(set), Value::StringSet(twin))
        }),
        // `other_accounts`: sorted and unique, so its only twin is itself.
        tags().prop_map(|ts| {
            let mut list: Vec<String> = ts.iter().map(|t| (*t).to_string()).collect();
            list.sort_unstable();
            list.dedup();
            (Value::StringList(list.clone()), Value::StringList(list))
        }),
        // `open.currencies`: a list in declared order, so its only twin is
        // itself, the same members in another order being another value.
        tags().prop_map(|ts| {
            let list: Vec<String> = ts.iter().map(|t| (*t).to_string()).collect();
            (Value::List(list.clone()), Value::List(list))
        }),
        (prop::collection::vec(decimal(), 0..3), 0u32..3).prop_map(|(ds, k)| {
            let set = ds.iter().copied().map(Value::Number).collect();
            let twin = ds.iter().map(|d| Value::Number(rescale(*d, k))).collect();
            (Value::Set(set), Value::Set(twin))
        }),
        (
            prop::collection::btree_map(
                prop_oneof![Just("k1"), Just("k2"), Just("k3")],
                meta_value(),
                0..3
            ),
            0u32..3,
        )
            .prop_map(|(entries, k)| {
                let mut meta = Metadata::default();
                let mut twin = Metadata::default();
                for (key, v) in &entries {
                    meta.insert(*key, v.clone());
                }
                for (key, v) in entries.iter().rev() {
                    twin.insert(*key, meta_twin(v, k));
                }
                (
                    Value::Metadata(Box::new(meta)),
                    Value::Metadata(Box::new(twin)),
                )
            }),
        interval().prop_map(|i| {
            let twin = interval_twin(&i);
            (Value::Interval(i), Value::Interval(twin))
        }),
        (
            prop::collection::btree_map(prop_oneof![Just("a"), Just("b")], decimal(), 0..3),
            0u32..3,
        )
            .prop_map(|(entries, k)| {
                let obj: BTreeMap<String, Value> = entries
                    .iter()
                    .map(|(key, d)| ((*key).to_string(), Value::Number(*d)))
                    .collect();
                let twin: BTreeMap<String, Value> = entries
                    .iter()
                    .map(|(key, d)| ((*key).to_string(), Value::Number(rescale(*d, k))))
                    .collect();
                (Value::Object(Box::new(obj)), Value::Object(Box::new(twin)))
            }),
        // A per-type `meta`, its location keys included: they take part in
        // the equivalence (#3517), so two maps that differ only in a hidden
        // key are drawn here as unrelated values.
        (
            prop::collection::btree_map(
                prop_oneof![Just("filename"), Just("lineno"), Just("__k"), Just("a")],
                decimal(),
                0..4
            ),
            0u32..3,
        )
            .prop_map(|(entries, k)| {
                let obj: BTreeMap<String, Value> = entries
                    .iter()
                    .map(|(key, d)| ((*key).to_string(), Value::Number(*d)))
                    .collect();
                let twin: BTreeMap<String, Value> = entries
                    .iter()
                    .map(|(key, d)| ((*key).to_string(), Value::Number(rescale(*d, k))))
                    .collect();
                (
                    Value::TableMeta(Box::new(obj)),
                    Value::TableMeta(Box::new(twin)),
                )
            }),
    ]
}

proptest! {
    #![proptest_config(rustledger_proptest::config!(1024))]

    /// A value and its twin are the same, both ways, and hash the same.
    #[test]
    fn test_same_value_twins_hash_equal((value, twin) in value_and_twin()) {
        prop_assert!(value.same_value(&value), "{} not the same as itself: {value:?}", variant(&value));
        prop_assert!(value.same_value(&twin), "{value:?} vs {twin:?}");
        prop_assert!(twin.same_value(&value), "{twin:?} vs {value:?}");
        prop_assert_eq!(hash_single_value(&value), hash_single_value(&twin), "{:?} vs {:?}", value, twin);
    }

    /// Of two unrelated values, the same implies an equal hash, and the
    /// derived (structural) equality implies the same.
    #[test]
    fn test_same_value_implies_equal_hash(
        (a, _) in value_and_twin(),
        (b, _) in value_and_twin(),
    ) {
        prop_assert_eq!(a.same_value(&b), b.same_value(&a));
        if a == b {
            prop_assert!(a.same_value(&b), "{a:?} == {b:?} but not the same");
        }
        if a.same_value(&b) {
            prop_assert_eq!(hash_single_value(&a), hash_single_value(&b), "{:?} vs {:?}", a, b);
        }
    }
}

/// The differences Python sees are differences here too: a lot's cost date
/// and label (#3512), a different number, a different currency.
#[test]
fn test_same_value_tells_apart_what_python_does() {
    let lot = |day: u32, label: Option<&str>| {
        let mut cost = Cost::new(Decimal::from(10), "USD");
        cost.date = Some(rustledger_core::naive_date(2024, 1, day).expect("valid"));
        cost.label = label.map(str::to_string);
        Value::Position(Box::new(Position::with_cost(
            Amount::new(Decimal::ONE, "HOOL"),
            cost,
        )))
    };
    assert!(!lot(4, None).same_value(&lot(5, None)));
    assert!(!lot(4, None).same_value(&lot(4, Some("a"))));
    assert!(lot(4, Some("a")).same_value(&lot(4, Some("a"))));
    assert_ne!(
        hash_single_value(&lot(4, None)),
        hash_single_value(&lot(5, None))
    );
    // An inventory's hash reads less than its equality does; the equality
    // still tells the two lots apart.
    let holding = |day: u32| {
        let Value::Position(p) = lot(day, None) else {
            unreachable!()
        };
        Value::Inventory(Arc::new(inventory(&[*p])))
    };
    assert!(!holding(4).same_value(&holding(5)));
    assert!(holding(4).same_value(&holding(4)));

    let n = |m: i64, s: u32| Value::Number(Decimal::new(m, s));
    assert!(n(10, 1).same_value(&n(100, 2)));
    assert!(!n(10, 1).same_value(&n(11, 1)));
    assert!(Value::Number(Decimal::new(-0, 2)).same_value(&Value::Integer(0)));
    assert!(
        !Value::Amount(Amount::new(Decimal::ONE, "USD"))
            .same_value(&Value::Amount(Amount::new(Decimal::ONE, "EUR")))
    );
    // A boolean is not an integer, though Python's `True == 1`: no BQL
    // column holds both.
    assert!(!Value::Boolean(true).same_value(&Value::Integer(1)));

    // A per-type `meta` is its whole dict, hidden keys included, as
    // bean-query's DISTINCT compares it: two entries without keys of their
    // own on different lines are two values, though both print `{}` (#3517).
    let table_meta = |lineno: i64| {
        Value::TableMeta(Box::new(BTreeMap::from([
            ("filename".to_string(), Value::String("a.beancount".into())),
            ("lineno".to_string(), Value::Integer(lineno)),
        ])))
    };
    assert!(!table_meta(2).same_value(&table_meta(3)));
    assert!(table_meta(2).same_value(&table_meta(2)));
    assert_ne!(
        hash_single_value(&table_meta(2)),
        hash_single_value(&table_meta(3))
    );
    // Never the same as an object holding the same map: no column holds both.
    let Value::TableMeta(map) = table_meta(2) else {
        unreachable!()
    };
    assert!(!table_meta(2).same_value(&Value::Object(map)));
}

/// Numbers hash by value at the edges too: negative zero is zero (`Decimal`
/// compares them equal; a raw `serialize()` differs in the sign bit), and a
/// mantissa past 64 bits hashes as its normalized form.
#[test]
fn test_hash_value_number_edges() {
    let same_hash = |a: Decimal, b: Decimal| {
        assert!(Value::Number(a).same_value(&Value::Number(b)), "{a} vs {b}");
        assert_eq!(
            hash_single_value(&Value::Number(a)),
            hash_single_value(&Value::Number(b)),
            "{a} vs {b}"
        );
    };
    same_hash(-Decimal::new(0, 2), Decimal::ZERO);
    // 10^27 at scale 27 is 1; 10^20 + 10 at scale 1 is 10^19 + 1.
    let pow = |e: u32| 10i128.pow(e);
    same_hash(Decimal::from_i128_with_scale(pow(27), 27), Decimal::ONE);
    same_hash(
        Decimal::from_i128_with_scale(pow(20) + 10, 1),
        Decimal::from_i128_with_scale(pow(19) + 1, 0),
    );
    same_hash(
        Decimal::from_i128_with_scale(-(pow(25) + 30), 3),
        Decimal::from_i128_with_scale(-(pow(24) + 3), 2),
    );
    // Not a multiple of ten, past 64 bits: already normalized, and not the
    // same as its neighbor.
    let odd = Decimal::from_i128_with_scale(pow(20) + 7, 2);
    assert_eq!(odd.normalize().scale(), 2);
    assert!(!Value::Number(odd).same_value(&Value::Number(odd + Decimal::new(1, 2))));
}
