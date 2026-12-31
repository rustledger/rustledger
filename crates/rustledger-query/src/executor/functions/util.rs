//! Utility function implementations for the BQL executor.
//!
//! This module includes metadata, conversion, casting, and helper functions.

use rust_decimal::Decimal;
use rustledger_core::{MetaValue, Metadata};

use crate::ast::FunctionCall;
use crate::error::QueryError;

use super::super::Executor;
use super::super::types::{PostingContext, SourceLocation, Value};
use rustledger_core::{python_inventory_str, python_position_str};

impl Executor<'_> {
    /// Evaluate metadata functions: `META`, `ENTRY_META`, `ANY_META`.
    ///
    /// - `META(key)` - Get metadata value from the posting
    /// - `ENTRY_META(key)` - Get metadata value from the transaction
    /// - `ANY_META(key)` - Get metadata value from posting, falling back to transaction
    pub(crate) fn eval_meta_function(
        &self,
        name: &str,
        func: &FunctionCall,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        Self::require_args(name, func, 1)?;

        let key = match self.evaluate_expr(&func.args[0], ctx)? {
            Value::String(s) => s,
            // A NULL key reads nothing, as bean-query answers NULL (#2820).
            Value::Null => return Ok(Value::Null),
            _ => {
                return Err(QueryError::Type(format!(
                    "{name}: argument must be a string key"
                )));
            }
        };

        // A transaction without postings has no posting metadata to read
        // (see `evaluate_column`).
        let placeholder;
        let posting = if let Some(posting) = ctx.transaction.postings.get(ctx.posting_index) {
            posting
        } else {
            placeholder = rustledger_core::Posting::auto("");
            &placeholder
        };

        // beanquery exposes `filename`/`lineno` as members of a posting's /
        // entry's metadata. Resolve them per scope: posting metadata carries
        // the POSTING's location, entry metadata the enclosing directive's.
        // Only those two keys read a location, so no other key resolves one
        // (#3548).
        let reads_location = Self::is_location_meta_key(&key);
        let posting_loc = || {
            if reads_location {
                self.resolved_source_location(ctx)
            } else {
                None
            }
        };
        let entry_loc = if reads_location {
            ctx.directive_index
                .and_then(|i| self.get_source_location(i))
        } else {
            None
        };

        let meta_value = match name {
            "META" | "POSTING_META" => {
                Self::meta_lookup(&posting.meta, posting_loc().as_ref(), &key)
            }
            "ENTRY_META" => Self::meta_lookup(&ctx.transaction.meta, entry_loc, &key),
            "ANY_META" => Self::meta_lookup(&posting.meta, posting_loc().as_ref(), &key)
                .or_else(|| Self::meta_lookup(&ctx.transaction.meta, entry_loc, &key)),
            _ => unreachable!(),
        };

        Ok(Self::meta_value_to_value(meta_value.as_ref()))
    }

    /// beanquery's parser injects `filename` and `lineno` into every posting's
    /// and entry's metadata dict. rledger keeps source location in spans, not in
    /// the meta map, so synthesize those two keys at the BQL boundary from the
    /// resolved location. A user-defined key of the same name wins (callers
    /// consult the raw map first).
    fn source_location_meta_key(loc: Option<&SourceLocation>, key: &str) -> Option<MetaValue> {
        let loc = loc?;
        match key {
            "filename" => Some(MetaValue::String(loc.filename.to_string())),
            // beanquery's lineno is an integer; emit a true `Int` (the `lineno`
            // column is also `Integer`). Falls back to `Number` only on the
            // practically-impossible case of a line number exceeding i64.
            "lineno" => Some(i64::try_from(loc.lineno).map_or_else(
                |_| MetaValue::Number(Decimal::from(loc.lineno as u64)),
                MetaValue::Int,
            )),
            _ => None,
        }
    }

    /// Whether `key` is one of the metadata keys
    /// [`Self::source_location_meta_key`] answers from a location.
    fn is_location_meta_key(key: &str) -> bool {
        matches!(key, "filename" | "lineno")
    }

    /// The synthetic `filename` source-location column value.
    pub(crate) fn source_filename_value(loc: Option<&SourceLocation>) -> Value {
        loc.map_or(Value::Null, |l| Value::String(l.filename.to_string()))
    }

    /// The line number as an `i64`, saturating to `i64::MAX` only on the
    /// practically-impossible case of a line number exceeding `i64` — the single,
    /// overflow-checked replacement for the unchecked `loc.lineno as i64` casts
    /// (bug #4). Shared by the `lineno` and `location` columns so they can never
    /// disagree on the same posting.
    fn lineno_i64(loc: &SourceLocation) -> i64 {
        i64::try_from(loc.lineno).unwrap_or(i64::MAX)
    }

    /// The synthetic `lineno` source-location column value, as an `Integer`.
    /// Reads the `SourceLocation`, never the directive's metadata.
    ///
    /// bean-query stores the location in the same dict users write to, so a
    /// directive carrying `lineno: 999` makes its `lineno` COLUMN report 999
    /// instead of the real line. We do not match that: a column named
    /// `lineno` should say where the directive is, not what someone typed.
    /// Immune by construction rather than by a guard (#2168).
    ///
    /// The `meta` map itself does let the user's value win, which DOES match
    /// bean-query -- `augmented_meta` only fills keys that are absent.
    pub(crate) fn source_lineno_value(loc: Option<&SourceLocation>) -> Value {
        loc.map_or(Value::Null, |l| Value::Integer(Self::lineno_i64(l)))
    }

    /// The synthetic `location` source-location column value, `filename:lineno:`
    /// with a trailing colon as bean-query prints it (its `location` column is
    /// `"{}:{:d}:".format(filename, lineno)`, #2825), using the same saturated
    /// line number as [`Self::source_lineno_value`].
    pub(crate) fn source_location_value(loc: Option<&SourceLocation>) -> Value {
        loc.map_or(Value::Null, |l| {
            Value::String(format!("{}:{}:", l.filename, Self::lineno_i64(l)))
        })
    }

    /// Look up a single metadata key, falling back to the synthetic
    /// source-location keys (`filename`/`lineno`) when absent from `raw`.
    fn meta_lookup(raw: &Metadata, loc: Option<&SourceLocation>, key: &str) -> Option<MetaValue> {
        raw.get(key)
            .cloned()
            .or_else(|| Self::source_location_meta_key(loc, key))
    }

    /// Return `raw` extended with beanquery's synthetic `filename`/`lineno`
    /// metadata keys resolved from `loc` (existing user keys win). Used to
    /// materialize the full `meta` column value.
    ///
    /// The location keys come FIRST, then the directive's own keys in source
    /// order: that is beancount's order, whose parser builds every `meta` dict
    /// from `filename` and `lineno` before adding the written keys. Since
    /// #2835 `Metadata` keeps insertion order, so this order is what a `meta`
    /// cell renders (it was the hash map's order before). A key the directive
    /// writes itself, a `lineno` say, keeps the location key's place and its
    /// own value, as the dict update in beancount does.
    pub(crate) fn augmented_meta(raw: &Metadata, loc: Option<&SourceLocation>) -> Metadata {
        if loc.is_none() {
            return raw.clone();
        }
        // Extend, not a loop of inserts, so a directive with many keys stays
        // near-linear; a repeated key keeps its first place and last value.
        let mut meta = Metadata::with_capacity(raw.len() + 2);
        meta.extend(
            ["filename", "lineno"]
                .into_iter()
                .filter_map(|key| Some((key, Self::source_location_meta_key(loc, key)?))),
        );
        meta.extend(raw.iter().map(|(key, value)| (key.clone(), value.clone())));
        meta
    }

    /// [`Self::augmented_meta`] as the key-ordered map a `meta` cell holds,
    /// built without the intermediate copy of `raw` (a per-type table's
    /// `meta`, #3517): the same keys and values, a key the directive writes
    /// itself winning over the location, as there and in
    /// [`Self::meta_lookup`].
    pub(crate) fn augmented_meta_map(
        raw: &Metadata,
        loc: Option<&SourceLocation>,
    ) -> std::collections::BTreeMap<String, Value> {
        let mut map = Self::metadata_map(raw);
        for key in ["filename", "lineno"] {
            if !map.contains_key(key)
                && let Some(value) = Self::source_location_meta_key(loc, key)
            {
                map.insert(key.to_string(), Self::meta_value_to_value(Some(&value)));
            }
        }
        map
    }

    /// Convert a `MetaValue` to a `Value`.
    pub(crate) fn meta_value_to_value(mv: Option<&MetaValue>) -> Value {
        match mv {
            None => Value::Null,
            Some(MetaValue::String(s)) => Value::String(s.clone()),
            Some(MetaValue::Number(n)) => Value::Number(*n),
            Some(MetaValue::Int(i)) => Value::Integer(*i),
            Some(MetaValue::Date(d)) => Value::Date(*d),
            Some(MetaValue::Bool(b)) => Value::Boolean(*b),
            Some(MetaValue::Amount(a)) => Value::Amount(a.clone()),
            // Lower typed meta values to BQL String at the query boundary
            // (matches bean-query semantics — no first-class Account/Currency
            // type in the SQL surface).
            Some(MetaValue::Account(a)) => Value::String(a.to_string()),
            Some(MetaValue::Currency(c)) => Value::String(c.to_string()),
            Some(MetaValue::Tag(t)) => Value::String(t.to_string()),
            Some(MetaValue::Link(l)) => Value::String(l.to_string()),
            Some(MetaValue::None) => Value::Null,
        }
    }

    // =========================================================================
    // Value conversion helpers (shared between eval_* and evaluate_function_on_values)
    // =========================================================================

    /// Convert a Value to string.
    pub(crate) fn value_to_str(val: &Value) -> Result<Value, QueryError> {
        match val {
            Value::String(s) => Ok(Value::String(s.clone())),
            Value::Integer(i) => Ok(Value::String(i.to_string())),
            // Python's `str(Decimal)`: `1E-7`, `1.0E-7`, `0E-7` (#3543).
            Value::Number(n) => Ok(Value::String(rustledger_core::decimal::python_str(*n))),
            Value::Boolean(b) => Ok(Value::String(if *b { "TRUE" } else { "FALSE" }.to_string())),
            Value::Date(d) => Ok(Value::String(d.to_string())),
            Value::Amount(a) => Ok(Value::String(format!("{} {}", a.number, a.currency))),
            // Python's `str()` of a position or inventory, as bean-query
            // gives: `10 USD`, `(10 USD)`, `()` for an empty one (#2822).
            Value::Position(p) => Ok(Value::String(python_position_str(p))),
            Value::Inventory(inv) => Ok(Value::String(python_inventory_str(Self::held_positions(
                inv,
            )))),
            // `other_accounts`, a Python list in bean-query (#3592): its
            // `str()` is its repr, `['Income:Bonus', 'Income:Job']`, as
            // there. No Python type is named and the order is sorted, so
            // nothing argues for the cell form here.
            Value::StringList(items) => Ok(Value::String(python_str_list(items))),
            // Deliberately NOT Python's repr for the rest: bean-query writes
            // `frozenset({'t1'})`, a metadata `dict` or a `Transaction(...)`
            // dump, which name Python types rather than ledger values.
            //
            // A set reads as its elements, sorted and joined with `,`:
            // `t1,t2`, the same string as `joinstr()` and the CSV cell
            // (#3598). The `JOINSTR` arm in `executor/mod.rs` and
            // `write_csv` in the CLI's `query/output.rs` join the same way;
            // `test_str_of_a_set_is_its_joinstr` pins the agreement.
            Value::StringSet(items) => {
                let mut items: Vec<&str> = items.iter().map(String::as_str).collect();
                items.sort_unstable();
                Ok(Value::String(items.join(",")))
            }
            Value::Set(items) => {
                let mut items: Vec<String> = items.iter().map(Self::value_to_string).collect();
                items.sort_unstable();
                Ok(Value::String(items.join(",")))
            }
            // Metadata and entries render as ledger text, `{key: value}`
            // (#2822); an interval as `1 day` (#3593).
            Value::Metadata(_) | Value::Object(_) | Value::TableMeta(_) | Value::Interval(_) => {
                Ok(Value::String(Self::value_to_string(val)))
            }
            Value::Null => Ok(Value::Null),
        }
    }

    /// BQL's `repr(x)`: Python's `repr()` of the value, as bean-query 0.2.0
    /// gives it (#3583). NULL for NULL, as there.
    ///
    /// `Decimal('10')`, `'Assets:Cash'`, `datetime.date(2024, 1, 2)`, `1`,
    /// `True`, `frozenset({'t1'})`, `relativedelta(months=+1)`; an amount, a
    /// position and an inventory are what `str()` gives, as beancount's
    /// classes repr as they print (`10 USD`, `(10 USD)`).
    ///
    /// `other_accounts` is a list, `['Income:Bonus', 'Income:Job']`, as
    /// there: bean-query's column returns a sorted list though it types it
    /// `set`, and rledger's value is one too ([`Value::StringList`], #3592),
    /// through an alias or a subquery as well.
    ///
    /// A whole-number metadata value (`nn: 12`) is `Decimal('12')`, as
    /// there: the parser reads every metadata number as a decimal, as
    /// beancount 3 does (#3591). An `Integer` (`lineno`, `count(*)`) is `12`.
    ///
    /// Two deliberate differences (Q-32 too): a set's elements
    /// are in sorted order, where Python's is its hash order, which differs
    /// from run to run; and a metadata map or an entry reads as its cell
    /// does, as `str()` gives it (Q-11), where bean-query dumps the Python
    /// object, `{'filename': ..., 'lineno': 8, ...}` and `Transaction(meta=...,
    /// postings=[...])`, with keys beancount adds for itself.
    pub(crate) fn value_to_repr(val: &Value) -> Value {
        let repr = match val {
            Value::Null => return Value::Null,
            Value::String(s) => python_str_repr(s),
            Value::Number(n) => format!("Decimal('{}')", rustledger_core::decimal::python_str(*n)),
            Value::Integer(i) => i.to_string(),
            Value::Boolean(b) => if *b { "True" } else { "False" }.to_string(),
            Value::Date(d) => format!("datetime.date({}, {}, {})", d.year(), d.month(), d.day()),
            Value::StringSet(items) => {
                let mut items: Vec<&str> = items.iter().map(String::as_str).collect();
                items.sort_unstable();
                python_frozenset(items.into_iter().map(python_str_repr))
            }
            Value::StringList(items) => python_str_list(items),
            // A literal list, `('a', 'b')`, which only `IN` takes here, is a
            // Python list in bean-query, in the order written.
            Value::Set(items) => {
                let items: Vec<String> = items
                    .iter()
                    .map(|item| match Self::value_to_repr(item) {
                        Value::String(s) => s,
                        _ => "None".to_string(),
                    })
                    .collect();
                format!("[{}]", items.join(", "))
            }
            Value::Interval(interval) => python_relativedelta(interval),
            Value::Amount(_)
            | Value::Position(_)
            | Value::Inventory(_)
            | Value::Metadata(_)
            | Value::Object(_)
            | Value::TableMeta(_) => {
                return Self::value_to_str(val).unwrap_or(Value::Null);
            }
        };
        Value::String(repr)
    }

    /// Convert a Value to integer.
    pub(crate) fn value_to_int(val: &Value) -> Result<Value, QueryError> {
        use rust_decimal::prelude::ToPrimitive;
        match val {
            Value::Integer(i) => Ok(Value::Integer(*i)),
            Value::Number(n) => {
                let truncated = n.trunc();
                truncated.to_i64().map(Value::Integer).ok_or_else(|| {
                    QueryError::Type(format!("INT: cannot convert '{n}' to integer"))
                })
            }
            Value::Boolean(b) => Ok(Value::Integer(i64::from(*b))),
            Value::String(s) => s
                .parse::<i64>()
                .map(Value::Integer)
                .map_err(|_| QueryError::Type(format!("INT: cannot parse '{s}' as integer"))),
            Value::Null => Ok(Value::Null),
            _ => Err(QueryError::Type(
                "INT expects a number, integer, boolean, or string".to_string(),
            )),
        }
    }

    /// Convert a Value to decimal.
    pub(crate) fn value_to_decimal(val: &Value) -> Result<Value, QueryError> {
        match val {
            Value::Number(n) => Ok(Value::Number(*n)),
            Value::Integer(i) => Ok(Value::Number(Decimal::from(*i))),
            Value::Boolean(b) => Ok(Value::Number(if *b { Decimal::ONE } else { Decimal::ZERO })),
            Value::String(s) => s
                .parse::<Decimal>()
                .map(Value::Number)
                .map_err(|_| QueryError::Type(format!("DECIMAL: cannot parse '{s}' as decimal"))),
            Value::Null => Ok(Value::Null),
            _ => Err(QueryError::Type(
                "DECIMAL expects a number, integer, boolean, or string".to_string(),
            )),
        }
    }

    /// Convert a Value to boolean.
    pub(crate) fn value_to_bool(val: &Value) -> Result<Value, QueryError> {
        match val {
            Value::Boolean(b) => Ok(Value::Boolean(*b)),
            Value::Integer(i) => Ok(Value::Boolean(*i != 0)),
            Value::Number(n) => Ok(Value::Boolean(!n.is_zero())),
            Value::String(s) => {
                let s_upper = s.to_uppercase();
                match s_upper.as_str() {
                    "TRUE" | "YES" | "1" | "T" | "Y" => Ok(Value::Boolean(true)),
                    "FALSE" | "NO" | "0" | "F" | "N" | "" => Ok(Value::Boolean(false)),
                    _ => Err(QueryError::Type(format!(
                        "BOOL: cannot parse '{s}' as boolean"
                    ))),
                }
            }
            Value::Null => Ok(Value::Null),
            _ => Err(QueryError::Type(
                "BOOL expects a boolean, number, integer, or string".to_string(),
            )),
        }
    }

    /// Evaluate COALESCE function.
    pub(crate) fn eval_coalesce(
        &self,
        func: &FunctionCall,
        ctx: &PostingContext,
    ) -> Result<Value, QueryError> {
        for arg in &func.args {
            let val = self.evaluate_expr(arg, ctx)?;
            if !matches!(val, Value::Null) {
                return Ok(val);
            }
        }
        Ok(Value::Null)
    }
}

/// Python's `repr()` of a `str`: in single quotes, or in double quotes
/// when it holds a single quote and no double one, with backslash escapes
/// for the backslash, the quote, `\t`, `\n`, `\r` and any character Python
/// does not print (`\x07`, `\u200b`).
///
/// Which non-ASCII characters Python prints is its Unicode database's
/// call (`str.isprintable`); this takes the control characters, the
/// separators other than a space, and the invisible format characters as
/// unprintable, which covers what a ledger string holds.
fn python_str_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(s.len() + 2);
    out.push(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if !python_printable(c) => {
                let code = u32::from(c);
                if code < 0x100 {
                    out.push_str(&format!("\\x{code:02x}"));
                } else if code < 0x1_0000 {
                    out.push_str(&format!("\\u{code:04x}"));
                } else {
                    out.push_str(&format!("\\U{code:08x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Whether Python's `repr()` writes `c` as itself: see [`python_str_repr`].
const fn python_printable(c: char) -> bool {
    if c == ' ' {
        return true;
    }
    !(c.is_control()
        || c.is_whitespace()
        || matches!(
            c,
            '\u{00ad}'
                | '\u{200b}'..='\u{200f}'
                | '\u{202a}'..='\u{202e}'
                | '\u{2060}'..='\u{2064}'
                | '\u{feff}'
        ))
}

/// Python's `repr()` (and `str()`) of a list of strings, in the order
/// given: `['Income:Bonus', 'Income:Job']`, `[]`.
fn python_str_list(items: &[String]) -> String {
    let items: Vec<String> = items.iter().map(|s| python_str_repr(s)).collect();
    format!("[{}]", items.join(", "))
}

/// Python's `repr()` of a `frozenset` whose elements' reprs are `items`.
fn python_frozenset(items: impl Iterator<Item = String>) -> String {
    let items: Vec<String> = items.collect();
    if items.is_empty() {
        "frozenset()".to_string()
    } else {
        format!("frozenset({{{}}})", items.join(", "))
    }
}

/// Python's `repr()` of the `dateutil.relativedelta` bean-query's
/// `interval()` builds for `interval`: `relativedelta(days=+1)`, a week as
/// seven days, a quarter (an rledger unit) as three months, and twelve
/// months or more carried into years, as `relativedelta` normalizes them
/// (`relativedelta(years=+1, months=+2)`). `relativedelta()` for zero.
fn python_relativedelta(interval: &super::super::types::Interval) -> String {
    use super::super::types::IntervalUnit;
    let count = i128::from(interval.count);
    let (years, months, days) = match interval.unit {
        IntervalUnit::Day => (0, 0, count),
        IntervalUnit::Week => (0, 0, count * 7),
        IntervalUnit::Month => (count / 12, count % 12, 0),
        IntervalUnit::Quarter => ((count * 3) / 12, (count * 3) % 12, 0),
        IntervalUnit::Year => (count, 0, 0),
    };
    let fields: Vec<String> = [("years", years), ("months", months), ("days", days)]
        .into_iter()
        .filter(|(_, n)| *n != 0)
        .map(|(name, n)| format!("{name}={n:+}"))
        .collect();
    format!("relativedelta({})", fields.join(", "))
}

#[cfg(test)]
mod tests {
    use super::super::super::Executor;
    use super::super::super::types::{SourceLocation, Value};

    fn loc(lineno: usize) -> SourceLocation {
        SourceLocation {
            filename: "f.bean".into(),
            lineno,
        }
    }

    #[test]
    fn source_lineno_value_basics() {
        assert_eq!(
            Executor::source_lineno_value(Some(&loc(42))),
            Value::Integer(42)
        );
        assert_eq!(Executor::source_lineno_value(None), Value::Null);
    }

    // bug #4: a line number exceeding `i64` must saturate to `i64::MAX`, not wrap
    // negative as the old unchecked `loc.lineno as i64` cast did. Only reachable
    // where `usize` is wider than `i64`.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn source_lineno_value_saturates_on_overflow() {
        assert_eq!(
            Executor::source_lineno_value(Some(&loc(usize::MAX))),
            Value::Integer(i64::MAX)
        );
        // `location` must use the same saturated value so the two columns agree.
        assert_eq!(
            Executor::source_location_value(Some(&loc(usize::MAX))),
            Value::String(format!("f.bean:{}:", i64::MAX))
        );
    }

    #[test]
    fn source_filename_and_location_values() {
        assert_eq!(
            Executor::source_filename_value(Some(&loc(7))),
            Value::String("f.bean".to_string())
        );
        assert_eq!(
            Executor::source_location_value(Some(&loc(7))),
            Value::String("f.bean:7:".to_string())
        );
        assert_eq!(Executor::source_filename_value(None), Value::Null);
        assert_eq!(Executor::source_location_value(None), Value::Null);
    }

    #[test]
    fn test_augmented_meta_location_keys_first_then_source_order() {
        // beancount builds every `meta` dict from `filename` and `lineno` and
        // then adds the written keys, so a `meta` cell lists them in that
        // order. `Metadata` keeps insertion order since #2835, so this order
        // is what renders; a hash map gave an arbitrary one.
        use rustledger_core::{MetaValue, Metadata};
        let mut raw = Metadata::new();
        raw.insert("zeta", MetaValue::Int(1));
        raw.insert("alpha", MetaValue::Int(2));
        let meta = Executor::augmented_meta(&raw, Some(&loc(7)));
        let keys: Vec<&str> = meta
            .keys()
            .map(rustledger_core::InternedStr::as_str)
            .collect();
        assert_eq!(keys, ["filename", "lineno", "zeta", "alpha"]);

        // A written `lineno` wins with its own value, in the place beancount
        // gives it: its dict starts with `lineno`, and updating a key keeps
        // its position.
        raw.insert("lineno", MetaValue::Int(99));
        let meta = Executor::augmented_meta(&raw, Some(&loc(7)));
        let keys: Vec<&str> = meta
            .keys()
            .map(rustledger_core::InternedStr::as_str)
            .collect();
        assert_eq!(keys, ["filename", "lineno", "zeta", "alpha"]);
        assert_eq!(meta.get("lineno"), Some(&MetaValue::Int(99)));
    }
}
