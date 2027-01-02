//! Types used by the BQL query executor.

// ratchet: fxhash-only — hot path; use FxHashMap/FxHashSet, not std SipHash collections (#1237).
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

use rust_decimal::Decimal;
use rustledger_core::{Amount, Inventory, MetaValue, Metadata, NaiveDate, Position, Transaction};

/// Source location information for a directive.
///
/// Cheap to clone: the filename is shared by every location in the same
/// source file (built once per file, #3548), not copied per directive.
#[derive(Debug, Clone)]
pub struct SourceLocation {
    /// File path, as the source map displays it.
    pub filename: std::sync::Arc<str>,
    /// Line number (1-based).
    pub lineno: usize,
}

/// An interval unit for date arithmetic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntervalUnit {
    /// Days.
    Day,
    /// Weeks.
    Week,
    /// Months.
    Month,
    /// Quarters.
    Quarter,
    /// Years.
    Year,
}

impl IntervalUnit {
    /// Parse an interval unit from a string.
    pub fn parse_unit(s: &str) -> Option<Self> {
        match s.to_uppercase().as_str() {
            "DAY" | "DAYS" | "D" => Some(Self::Day),
            "WEEK" | "WEEKS" | "W" => Some(Self::Week),
            "MONTH" | "MONTHS" | "M" => Some(Self::Month),
            "QUARTER" | "QUARTERS" | "Q" => Some(Self::Quarter),
            "YEAR" | "YEARS" | "Y" => Some(Self::Year),
            _ => None,
        }
    }
}

/// An interval value for date arithmetic: dateutil's `relativedelta`, the
/// type bean-query's intervals are (#3602).
///
/// It holds years, months and days as separate fields, normalized as
/// `relativedelta` normalizes them: a count of months past eleven either
/// way folds into years, keeping its sign (`13 months` is `1 year 1 month`,
/// `-13 months` is `-1 year -1 month`), and a week is seven days. Nothing
/// else folds: days never become months, and `1 year -1 month` stays as it
/// is, so it is a different value from `11 months`, as it is there.
/// Equality and hashing are field by field, `relativedelta.__eq__`.
///
/// The fields are private so that every interval is normalized; build one
/// with [`Interval::new`] or [`Interval::of`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Interval {
    years: i64,
    months: i64,
    days: i64,
}

impl Interval {
    /// The interval of `years`, `months` and `days`, normalized as
    /// `relativedelta(years=, months=, days=)` normalizes it: months past
    /// eleven either way fold into years. `None` where the years overflow.
    #[must_use]
    pub const fn new(years: i64, months: i64, days: i64) -> Option<Self> {
        // Rust's `/` and `%` truncate toward zero, which is `_fix`'s
        // `divmod` of the magnitude with the sign put back.
        let Some(years) = years.checked_add(months / 12) else {
            return None;
        };
        Some(Self {
            years,
            months: months % 12,
            days,
        })
    }

    /// `count` of `unit`: a week is seven days, a quarter three months.
    /// `None` where that overflows.
    #[must_use]
    pub const fn of(count: i64, unit: IntervalUnit) -> Option<Self> {
        match unit {
            IntervalUnit::Day => Self::new(0, 0, count),
            IntervalUnit::Week => match count.checked_mul(7) {
                Some(days) => Self::new(0, 0, days),
                None => None,
            },
            IntervalUnit::Month => Self::new(0, count, 0),
            IntervalUnit::Quarter => match count.checked_mul(3) {
                Some(months) => Self::new(0, months, 0),
                None => None,
            },
            IntervalUnit::Year => Self::new(count, 0, 0),
        }
    }

    /// The years.
    #[must_use]
    pub const fn years(&self) -> i64 {
        self.years
    }

    /// The months, between -11 and 11.
    #[must_use]
    pub const fn months(&self) -> i64 {
        self.months
    }

    /// The days.
    #[must_use]
    pub const fn days(&self) -> i64 {
        self.days
    }

    /// Whether it has years or months, the test bean-query's `date_bin`
    /// makes (`stride.months or stride.years`) to step by it rather than
    /// divide by its days.
    #[must_use]
    pub const fn has_months(&self) -> bool {
        self.years != 0 || self.months != 0
    }

    /// Its years and months as a count of months. `None` where that
    /// overflows.
    #[must_use]
    pub const fn total_months(&self) -> Option<i64> {
        match self.years.checked_mul(12) {
            Some(months) => months.checked_add(self.months),
            None => None,
        }
    }

    /// `self + other`, `relativedelta.__add__`: field by field, then
    /// normalized. `None` where a field overflows.
    #[must_use]
    pub const fn checked_add(&self, other: &Self) -> Option<Self> {
        match (
            self.years.checked_add(other.years),
            self.months.checked_add(other.months),
            self.days.checked_add(other.days),
        ) {
            (Some(years), Some(months), Some(days)) => Self::new(years, months, days),
            _ => None,
        }
    }

    /// `-self`, `relativedelta.__neg__`. `None` where a field is `i64::MIN`.
    #[must_use]
    pub const fn checked_neg(&self) -> Option<Self> {
        match (
            self.years.checked_neg(),
            self.months.checked_neg(),
            self.days.checked_neg(),
        ) {
            (Some(years), Some(months), Some(days)) => Some(Self {
                years,
                months,
                days,
            }),
            _ => None,
        }
    }

    /// The `ORDER BY` key of an interval, which bean-query cannot sort at
    /// all (`relativedelta` has no `<`): roughly by length first (a month
    /// as 30 days, a year as 365), then field by field, so two intervals
    /// tie only where they are the same value. `1 month` and `30 days` do
    /// not tie, and so are separate `RANK`s and window peers.
    pub(crate) fn sort_key(&self) -> (i128, i64, i64, i64) {
        let approx_days =
            i128::from(self.years) * 365 + i128::from(self.months) * 30 + i128::from(self.days);
        (approx_days, self.years, self.months, self.days)
    }

    /// Add this interval to a date, as `date + relativedelta` does: the
    /// years and months first, the day clamped to the end of the month
    /// reached (`2024-01-31 + 1 month` is `2024-02-29`), then the days
    /// (`2024-01-31 + 1 month 1 day` is `2024-03-01`).
    ///
    /// `None` where the result, or the date the months reach, is no date
    /// (past year 9999, or a count too large for a span at all:
    /// `jiff::ToSpan` would panic on that, so the span is built fallibly).
    ///
    /// Before year 1 is no date either, as in Python (#3626):
    /// `relativedelta` raises `year must be in 1..9999` on the months it
    /// reaches, and the days on the result (`python_date`).
    #[must_use]
    pub fn add_to_date(&self, date: NaiveDate) -> Option<NaiveDate> {
        let months = jiff::Span::new().try_months(self.total_months()?).ok()?;
        let date = python_date(date.checked_add(months).ok()?)?;
        let days = jiff::Span::new().try_days(self.days).ok()?;
        python_date(date.checked_add(days).ok()?)
    }
}

/// `date` when Python's `datetime.date` can hold it, years 1 through 9999;
/// `None` before year 1.
///
/// jiff's civil dates reach back to the year -9999, so date arithmetic
/// that left Python's range at the top failed (jiff stops at 9999 too)
/// while at the bottom it went on to `0000-12-31` and negative years,
/// where bean-query raises `date value out of range` or `year must be in
/// 1..9999` (#3626). Every BQL computation that makes a date from another
/// (`date ± n`, `date ± interval`, `date_add`, `date_bin`) passes its
/// result through this, so the two ends are refused alike.
#[must_use]
pub fn python_date(date: NaiveDate) -> Option<NaiveDate> {
    (date.year() >= 1).then_some(date)
}

/// The date `year-month-day` as Python's `datetime.date(year, month, day)`
/// makes it, or the `ValueError` message it raises: `year must be in
/// 1..9999, not 0`, `month must be in 1..12, not 13`, `day 30 must be in
/// range 1..29 for month 2 in year 2024`.
///
/// Every BQL date built from its parts goes through this (the date literal,
/// `date(y, m, d)`, `date(str)`), so the year range is [`python_date`]'s
/// and the rest is the calendar's.
///
/// # Errors
///
/// Python's message for the first part out of range, year, month, then day.
pub fn python_ymd(year: i64, month: i64, day: i64) -> Result<NaiveDate, String> {
    let first_of_year = i16::try_from(year)
        .ok()
        .and_then(|y| NaiveDate::new(y, 1, 1).ok())
        .and_then(python_date)
        .ok_or_else(|| format!("year must be in 1..9999, not {year}"))?;
    let first_of_month = i8::try_from(month)
        .ok()
        .filter(|m| (1..=12).contains(m))
        .and_then(|m| NaiveDate::new(first_of_year.year(), m, 1).ok())
        .ok_or_else(|| format!("month must be in 1..12, not {month}"))?;
    let days = first_of_month.days_in_month();
    i8::try_from(day)
        .ok()
        .filter(|d| (1..=days).contains(d))
        .and_then(|d| NaiveDate::new(first_of_month.year(), first_of_month.month(), d).ok())
        .ok_or_else(|| {
            format!("day {day} must be in range 1..{days} for month {month} in year {year}")
        })
}

/// An interval's cell text, the one every text surface prints (the CLI's
/// text and CSV cells, WASM, `str()`): its non-zero fields, largest first,
/// `1 day`, `-2 months`, `1 year 1 month 1 day`; `0 days` for none.
///
/// Not bean-query's: its cells print the Python `repr()` of the
/// `relativedelta` (`relativedelta(days=+1)`), which names a Python type
/// rather than a ledger value; `repr()` gives that form here
/// (compatibility.md Q-34). A week prints as its days and a quarter as its
/// months, as the `relativedelta` holds them.
impl std::fmt::Display for Interval {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let fields = [
            (self.years, "year"),
            (self.months, "month"),
            (self.days, "day"),
        ];
        let mut first = true;
        for (count, unit) in fields {
            if count == 0 {
                continue;
            }
            if !first {
                f.write_str(" ")?;
            }
            first = false;
            let plural = if count.unsigned_abs() == 1 { "" } else { "s" };
            write!(f, "{count} {unit}{plural}")?;
        }
        if first {
            f.write_str("0 days")?;
        }
        Ok(())
    }
}

/// How a value reads as a count of days in date arithmetic.
///
/// One rule, shared by the `date ± n` operators and `DATE_ADD`, so the two
/// cannot answer the same number differently (#2324).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DayCount {
    /// A whole number of days.
    Whole(i64),
    /// Numeric, but carrying a fraction. A date has day resolution, so
    /// `date + 0.5` has no answer to give and must not be guessed at.
    Fraction,
    /// Whole, but outside the range a date can be shifted by.
    OutOfRange,
    /// Not a number; date arithmetic does not apply.
    NotNumeric,
}

/// A value that can result from evaluating a BQL expression.
///
/// Heavy variants (Inventory, Position, Metadata, Object) are boxed to reduce
/// the size of the enum from 120 bytes to 32 bytes, improving cache efficiency
/// when processing large result sets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    /// String value.
    String(String),
    /// Numeric value.
    Number(Decimal),
    /// Integer value.
    Integer(i64),
    /// Date value.
    Date(NaiveDate),
    /// Boolean value.
    Boolean(bool),
    /// Amount (number + currency).
    Amount(Amount),
    /// Position (amount + optional cost). Boxed to reduce enum size.
    Position(Box<Position>),
    /// Inventory (aggregated positions).
    ///
    /// `Arc`, not `Box`: this keeps the enum small like the other boxed
    /// variants, and additionally makes the value cheap to clone. Reading
    /// `account_balance` used to deep-copy every lot each time the column was
    /// evaluated, on top of the copy the posting context already held (#2086).
    /// Nothing mutates an inventory through a `Value`, so sharing is safe.
    Inventory(std::sync::Arc<Inventory>),
    /// Set of strings (tags, links).
    StringSet(Vec<String>),
    /// A sorted list of strings: the `other_accounts` column, which
    /// bean-query 0.2.0 computes as `sorted({...})`, a Python `list`, though
    /// its registry types the column `set` (#3592). So `repr()` and `str()`
    /// read `['Income:Bonus', 'Income:Job']` and `ORDER BY` compares two
    /// lists element by element, as Python does, where a [`Self::StringSet`]
    /// reads as the frozenset it is. The list-ness is the value's, so it
    /// holds through an alias or a subquery.
    ///
    /// Everything else reads it as a [`Self::StringSet`]: its type is `set`,
    /// `IN` searches it, and every renderer (text, CSV, JSON, WASM, the FFI
    /// component) prints it as one. The members are sorted and unique, as
    /// `sorted()` of a set leaves them.
    StringList(Vec<String>),
    /// A list of strings bean-query types `list`, in its own order: an
    /// `open` directive's currencies (`open.currencies`, and `#accounts`'s
    /// own `currencies` column), in the order the directive declares them
    /// (#3609). It is a Python `list` there, so every surface reads it as
    /// one: its text in a cell (text and CSV), `str()` and `repr()` are
    /// `['USD', 'EUR']` ([`Self::list_text`]), two compare element by element,
    /// and the JSON, WASM and FFI surfaces give its members in that order.
    /// `IN`, `length` and truthiness read its members; bean-query's
    /// `joinstr` and `findfirst` take no list (rledger's `joinstr` extension
    /// joins its members in order, compatibility.md Q-40).
    ///
    /// Unlike a [`Self::StringList`], whose column is typed `set` and prints
    /// as one, this one's type is `list`.
    List(Vec<String>),
    /// Generic set of values for IN operator (supports mixed types).
    Set(Vec<Self>),
    /// Metadata dictionary. Boxed to reduce enum size.
    Metadata(Box<Metadata>),
    /// Interval for date arithmetic.
    Interval(Interval),
    /// Structured object (for entry, meta columns). Boxed to reduce enum size.
    Object(Box<BTreeMap<String, Self>>),
    /// The `meta` column of a per-type table (`#transactions`, `#balances`,
    /// `#notes`, `#events`, `#documents`, `#commodities`, `#prices`): the
    /// entry's full metadata, location keys included, of which rendering
    /// prints only the keys [`is_hidden_meta_key`] does not hide.
    ///
    /// bean-query 0.2.0 types that column `Metadata`, a plain `dict` whose
    /// renderer (`MetadataRenderer` in `beanquery/sources/beancount.py`)
    /// leaves out `filename`, `lineno` and every `__*` key. Only the printed
    /// cell hides them: `meta['lineno']`, `'lineno' IN meta`, `str(meta)`
    /// and DISTINCT read the whole dict (#3517). The `entry` column's
    /// `entry.meta` is the same `Metadata` type there, and so one of these
    /// too (#3626). `#entries.meta` and the
    /// `#postings` `meta` are typed `dict` there and print every key, so
    /// they stay [`Value::Object`] / [`Value::Metadata`].
    ///
    /// Everything but a renderer reads it as the object it holds; a
    /// renderer reads it through [`Value::rendered_object`].
    TableMeta(Box<BTreeMap<String, Self>>),
    /// NULL value.
    Null,
}

/// Whether rendering a [`Value::TableMeta`] leaves out the key `key`.
///
/// `filename`, `lineno` and every key starting `__`: the keys bean-query's
/// `MetadataRenderer` drops by name, whatever their source (the location, a
/// key the directive writes itself, a plugin's `__*` bookkeeping key).
///
/// The one definition of "hidden on render": every output (the CLI's text,
/// CSV and JSON, WASM, the FFI component) reads a per-type `meta` cell
/// through [`Value::rendered_object`], which applies it.
#[must_use]
pub fn is_hidden_meta_key(key: &str) -> bool {
    matches!(key, "filename" | "lineno") || key.starts_with("__")
}

impl Value {
    /// The text of a [`Value::List`]'s members, Python's `str()` of the
    /// list bean-query holds: `['USD', 'EUR']`, `[]`. What a text or CSV
    /// cell, `str()` and `repr()` give for one (#3609).
    #[must_use]
    pub fn list_text(items: &[String]) -> String {
        super::functions::util::python_str_list(items)
    }

    /// The entries a renderer prints for an object value: every entry of a
    /// [`Value::Object`], and those of a [`Value::TableMeta`] whose key
    /// [`is_hidden_meta_key`] does not hide. `None` for any other variant.
    ///
    /// Renderers only: evaluation (subscripts, `IN`, `str()`, equality)
    /// reads the whole map.
    #[must_use]
    pub fn rendered_object(&self) -> Option<impl Iterator<Item = (&String, &Self)>> {
        let (map, hides) = match self {
            Self::Object(map) => (map, false),
            Self::TableMeta(map) => (map, true),
            _ => return None,
        };
        Some(
            map.iter()
                .filter(move |(key, _)| !(hides && is_hidden_meta_key(key))),
        )
    }

    /// The value's type in the names bean-query's `.describe` gives column
    /// types (`POSTING_COLUMNS` uses the same ones). `Null` has no type of
    /// its own and answers `object`, bean-query's name for an untyped column.
    pub(super) const fn type_name(&self) -> &'static str {
        match self {
            Self::String(_) => "str",
            Self::Number(_) => "decimal",
            Self::Integer(_) => "int",
            Self::Date(_) => "date",
            Self::Boolean(_) => "bool",
            Self::Amount(_) => "amount",
            Self::Position(_) => "position",
            Self::Inventory(_) => "inventory",
            Self::StringSet(_) | Self::StringList(_) | Self::Set(_) => "set",
            Self::List(_) => "list",
            Self::Metadata(_) | Self::TableMeta(_) => "dict",
            Self::Interval(_) => "relativedelta",
            Self::Object(_) | Self::Null => "object",
        }
    }

    /// Read this value as a count of days.
    ///
    /// bean-query accepts only its `int` type on either side of a date:
    /// `date + 1.0` is `operator "add(date, decimal)" not supported` there.
    /// This accepts any value that names a whole number of days, so
    /// `date + 30.0` works as well as `date + 30` -- the meaning is
    /// unambiguous and refusing it buys nothing. A genuine fraction is still
    /// refused rather than truncated, which is what `DATE_ADD` used to do
    /// silently: `date_add(d, 0.5)` added no days at all and `1.9` added one.
    pub(crate) fn as_day_count(&self) -> DayCount {
        use rust_decimal::prelude::ToPrimitive;

        match self {
            Self::Integer(n) => DayCount::Whole(*n),
            Self::Number(n) => {
                if n.fract() == Decimal::ZERO {
                    n.to_i64().map_or(DayCount::OutOfRange, DayCount::Whole)
                } else {
                    DayCount::Fraction
                }
            }
            _ => DayCount::NotNumeric,
        }
    }

    /// Whether BQL counts `self` and `other` as the same value: the one
    /// equivalence DISTINCT, GROUP BY, PIVOT and PARTITION BY all use (#3512),
    /// and the one [`Self::hash_value`] is consistent with (equal values hash
    /// equally).
    ///
    /// It is Python's `==` on the values beancount and bean-query hold:
    ///
    /// * Numbers compare by value, not by scale (`Decimal('1.0') ==
    ///   Decimal('1.00')`), and an integer equals the number it names
    ///   (`1 == Decimal('1')`). The same holds for an amount's number, a
    ///   position's units and cost number, and a metadata value.
    /// * A position is its units and its whole cost: number, currency, date
    ///   and label (beancount's `Position` and `Cost` are named tuples), so
    ///   two lots that differ only by cost date are two values.
    /// * An inventory, a metadata dictionary and a tag set compare as the
    ///   dict / dict / frozenset they are in Python: order does not count.
    /// * An interval compares as dateutil's `relativedelta`, which folds
    ///   weeks into days and years into months: `12 MONTH` is `1 YEAR`.
    ///
    /// Differs from bean-query 0.2.0 in two places, deliberately
    /// (compatibility.md Q-27, Q-28):
    ///
    /// * A bug of its, not copied: its DISTINCT hashes an amount, position
    ///   or inventory column with `pickle.dumps` (`beanquery/hashable.py`),
    ///   whose bytes carry each number's scale, while comparing those values
    ///   with `==`. Its hash and its equality disagree, so it keeps
    ///   `1.0 USD` and `1.00 USD` apart under DISTINCT and merges them under
    ///   GROUP BY (which hashes with `Amount.__hash__`). Here both follow
    ///   `==`, as its GROUP BY and its DISTINCT on a decimal column already
    ///   do. Pinned by `test_distinct_amount_merges_scales_unlike_bean_query`.
    /// * A boolean is never the same value as a number. Python's `True == 1`
    ///   (and `True == Decimal(1)`), so bean-query's GROUP BY over a column
    ///   holding both, such as `meta('kk')` over a `kk: TRUE` and a `kk: 1`,
    ///   makes one group of them (its DISTINCT, through `pickle.dumps`,
    ///   keeps them apart). `TRUE` and `1` are different BQL values, of
    ///   different types, so they stay apart in both (the fallback arm
    ///   below). Pinned by
    ///   `test_true_and_one_stay_apart_unlike_bean_query_group_by`.
    ///
    /// The derived `PartialEq` stays structural (an integer is not a number,
    /// order counts): tests and the evaluator rely on telling those apart.
    pub(crate) fn same_value(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Number(a), Self::Number(b)) => a == b,
            (Self::Integer(a), Self::Integer(b)) => a == b,
            (Self::Number(a), Self::Integer(b)) | (Self::Integer(b), Self::Number(a)) => {
                *a == Decimal::from(*b)
            }
            (Self::Inventory(a), Self::Inventory(b)) => {
                std::sync::Arc::ptr_eq(a, b) || same_inventory(a, b)
            }
            (Self::StringSet(a), Self::StringSet(b)) => sorted_set(a) == sorted_set(b),
            // Python's list equality: element by element, in order. A list
            // is never the same value as a frozenset.
            (Self::StringList(a), Self::StringList(b)) | (Self::List(a), Self::List(b)) => a == b,
            (Self::Set(a), Self::Set(b)) => same_values(a, b),
            (Self::Metadata(a), Self::Metadata(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .all(|(k, v)| b.get(k).is_some_and(|w| same_meta_value(v, w)))
            }
            (Self::Interval(a), Self::Interval(b)) => a == b,
            // Hidden keys count, as in bean-query, whose DISTINCT compares
            // the whole dict: two `{}` cells of different lines are two
            // values there (#3517). An object and a per-type `meta` are never
            // the same value: no column holds both.
            (Self::Object(a), Self::Object(b)) | (Self::TableMeta(a), Self::TableMeta(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|((k, v), (l, w))| k == l && v.same_value(w))
            }
            // Strings, dates, booleans, amounts, positions and NULL: the
            // derived equality is already Python's (`Decimal` compares by
            // value, `Position` and `Cost` field by field).
            _ => self == other,
        }
    }

    /// Feed this value into `state`, consistently with [`Self::same_value`]:
    /// values it counts as the same feed the same input.
    ///
    /// Not the standard `Hash` trait: that would have to agree with the
    /// derived, structural `PartialEq`.
    pub(crate) fn hash_value<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::String(s) => {
                0u8.hash(state);
                s.hash(state);
            }
            // One tag for both: `Integer(1)` and `Number(1.00)` are the same.
            Self::Number(d) => {
                1u8.hash(state);
                hash_decimal(*d, state);
            }
            Self::Integer(i) => {
                1u8.hash(state);
                hash_decimal(Decimal::from(*i), state);
            }
            Self::Date(d) => {
                2u8.hash(state);
                d.year().hash(state);
                d.month().hash(state);
                d.day().hash(state);
            }
            Self::Boolean(b) => {
                3u8.hash(state);
                b.hash(state);
            }
            Self::Amount(a) => {
                4u8.hash(state);
                hash_amount(a, state);
            }
            Self::Position(p) => {
                5u8.hash(state);
                hash_position(p, state);
            }
            Self::Inventory(inv) => {
                6u8.hash(state);
                // Order-independent: a wrapping sum of each lot's own hash,
                // so equal inventories in any order agree. A lot's hash reads
                // its units and cost number only, coarser than equality and
                // so consistent with it: the lots of two inventories seldom
                // differ in nothing else, and reading the rest made DISTINCT
                // over a running balance measurably slower.
                let mut sum = 0u64;
                let mut count = 0usize;
                for pos in inv.positions() {
                    let mut h = rustc_hash::FxHasher::default();
                    hash_amount(&pos.units, &mut h);
                    if let Some(cost) = &pos.cost {
                        hash_decimal(cost.number, &mut h);
                    }
                    sum = sum.wrapping_add(h.finish());
                    count += 1;
                }
                count.hash(state);
                sum.hash(state);
            }
            Self::StringSet(ss) => {
                7u8.hash(state);
                for s in sorted_set(ss) {
                    s.hash(state);
                }
            }
            Self::StringList(items) => {
                14u8.hash(state);
                items.hash(state);
            }
            Self::List(items) => {
                15u8.hash(state);
                items.hash(state);
            }
            Self::Set(values) => {
                8u8.hash(state);
                values.len().hash(state);
                for v in values {
                    v.hash_value(state);
                }
            }
            Self::Metadata(meta) => {
                9u8.hash(state);
                let mut entries: Vec<_> = meta.iter().collect();
                entries.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
                for (key, value) in entries {
                    key.as_str().hash(state);
                    hash_meta_value(value, state);
                }
            }
            Self::Interval(interval) => {
                10u8.hash(state);
                interval.hash(state);
            }
            Self::Object(obj) => {
                11u8.hash(state);
                hash_object(obj, state);
            }
            Self::Null => 12u8.hash(state),
            // Hidden keys included, as `same_value` counts them.
            Self::TableMeta(obj) => {
                13u8.hash(state);
                hash_object(obj, state);
            }
        }
    }
}

/// Feed an object's entries: a `BTreeMap`, so already in key order.
fn hash_object<H: Hasher>(obj: &BTreeMap<String, Value>, state: &mut H) {
    obj.len().hash(state);
    for (k, v) in obj {
        k.hash(state);
        v.hash_value(state);
    }
}

/// Feed a number by value: the normalized form (no trailing zeros, and no
/// negative zero) is the same for every scale of one value, so `1.0` and
/// `1.00` feed the same bytes (#3512).
fn hash_decimal<H: Hasher>(d: Decimal, state: &mut H) {
    let n = if d.is_zero() {
        Decimal::ZERO
    } else {
        d.normalize()
    };
    n.serialize().hash(state);
}

fn hash_amount<H: Hasher>(a: &Amount, state: &mut H) {
    hash_decimal(a.number, state);
    a.currency.as_str().hash(state);
}

/// Feed a position as beancount compares it: units and the whole cost,
/// date and label included (#3512).
fn hash_position<H: Hasher>(p: &Position, state: &mut H) {
    hash_amount(&p.units, state);
    match &p.cost {
        None => 0u8.hash(state),
        Some(cost) => {
            1u8.hash(state);
            hash_decimal(cost.number, state);
            cost.currency.as_str().hash(state);
            cost.date
                .map(|d| (d.year(), d.month(), d.day()))
                .hash(state);
            cost.label.hash(state);
        }
    }
}

/// Two inventories hold the same lots, in any order: beancount's
/// `Inventory` is a dict keyed by lot. The lots of one inventory are
/// distinct, so equal counts and every lot of `a` found in `b` is enough.
fn same_inventory(a: &Inventory, b: &Inventory) -> bool {
    if a.len() != b.len() {
        return false;
    }
    // Usually in the same order: the in-order comparison settles it in one
    // pass, and only an inventory built in a different order pays the scan.
    a.positions().eq(b.positions()) || a.positions().all(|p| b.positions().any(|q| p == q))
}

fn same_values(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same_value(y))
}

/// A tag set's members, sorted and without repeats: a frozenset's
/// equality.
fn sorted_set(set: &[String]) -> smallvec::SmallVec<[&str; 4]> {
    let mut sorted: smallvec::SmallVec<[&str; 4]> = set.iter().map(String::as_str).collect();
    sorted.sort_unstable();
    sorted.dedup();
    sorted
}

/// Python's `==` on two metadata values: a number equals an integer of the
/// same value, anything else compares as the derived equality does.
fn same_meta_value(a: &MetaValue, b: &MetaValue) -> bool {
    match (a, b) {
        (MetaValue::Number(x), MetaValue::Int(y)) | (MetaValue::Int(y), MetaValue::Number(x)) => {
            *x == Decimal::from(*y)
        }
        _ => a == b,
    }
}

/// Feed a metadata value, consistently with [`same_meta_value`].
fn hash_meta_value<H: Hasher>(value: &MetaValue, state: &mut H) {
    match value {
        MetaValue::String(s) => (0u8, s.as_str()).hash(state),
        MetaValue::Account(s) => (1u8, s.as_str()).hash(state),
        MetaValue::Currency(s) => (2u8, s.as_str()).hash(state),
        MetaValue::Tag(s) => (3u8, s.as_str()).hash(state),
        MetaValue::Link(s) => (4u8, s.as_str()).hash(state),
        MetaValue::Date(d) => (5u8, d.year(), d.month(), d.day()).hash(state),
        MetaValue::Number(d) => {
            6u8.hash(state);
            hash_decimal(*d, state);
        }
        MetaValue::Int(i) => {
            6u8.hash(state);
            hash_decimal(Decimal::from(*i), state);
        }
        MetaValue::Bool(b) => (7u8, b).hash(state),
        MetaValue::Amount(a) => {
            8u8.hash(state);
            hash_amount(a, state);
        }
        MetaValue::None => 9u8.hash(state),
    }
}

/// A row of query results.
pub type Row = Vec<Value>;

/// The posting a table row was read from, kept beside the row (#2442).
///
/// `weight`, `cost` and `sum` of the posting column need the POSTING, and a
/// row holds only values: a `Position` has no price, which `weight` ranks
/// second, and not the exact total a `{{T}}` cost carries. So a row built
/// from a posting (a row of `#postings`, of a subquery over postings, or of a
/// table `CREATE TABLE ... AS SELECT` or `INSERT ... SELECT` filled) keeps
/// that posting, and which of its columns hold the posting's `position`
/// unchanged. The row evaluator then calls the same functions the default
/// FROM does on the posting, lazily: once per value, only for the rows and
/// columns a query reads, so an error is raised only by a query that reads
/// it.
///
/// A row with no single posting behind it (grouped, DISTINCT, from `VALUES`)
/// has no origin, and a column that is any other expression is not one of its
/// `columns`: both answer from the value, as the default FROM does for an
/// expression other than the bare `position`.
#[derive(Debug, Clone)]
pub struct RowOrigin {
    /// The posting.
    pub posting: PostingSource,
    /// The row's columns holding the posting's `position` as it is, by
    /// index. Shared by the rows a query produces with the same layout.
    pub columns: std::sync::Arc<[usize]>,
}

impl RowOrigin {
    /// Whether the row's column `index` holds the posting's `position`.
    pub fn holds_position(&self, index: usize) -> bool {
        self.columns.contains(&index)
    }
}

/// Where a [`RowOrigin`]'s posting lives.
#[derive(Debug, Clone)]
pub enum PostingSource {
    /// Posting `posting` of the transaction at index `directive` of the
    /// executor's ledger. Only for rows that never leave the executor that
    /// read them (`#postings`, a subquery): a table that outlives it keeps
    /// [`Self::Detached`] instead (see `CreatedTables`).
    Ledger {
        /// The directive's index in the executor's ledger.
        directive: usize,
        /// The posting's index in the transaction.
        posting: usize,
    },
    /// Posting `posting` of a transaction the query synthesized (`OPEN ON`,
    /// `CLOSE`, `CLEAR`), which has no place in the ledger.
    Shared {
        /// The transaction.
        transaction: std::sync::Arc<Transaction>,
        /// The posting's index in the transaction.
        posting: usize,
    },
    /// A copy of a ledger posting, kept by a table that outlives the
    /// executor that read it. It keeps what `weight`, `cost` and `sum` read
    /// (units, cost, price) and drops the metadata and comments, which none
    /// of them reads (see `Executor::detach_source`).
    Detached(std::sync::Arc<rustledger_core::Posting>),
}

/// A table row and the posting it was read from, if any (see [`RowOrigin`]):
/// what the table-row evaluators take. Dereferences to the row's values.
#[derive(Debug, Clone, Copy)]
pub struct TableRow<'r> {
    /// The row's values.
    pub values: &'r [Value],
    /// The posting the row was read from.
    pub origin: Option<&'r RowOrigin>,
}

impl<'r> TableRow<'r> {
    /// A row with no posting behind it.
    pub const fn plain(values: &'r [Value]) -> Self {
        Self {
            values,
            origin: None,
        }
    }

    /// Row `i` of `rows`, with its origin from `origins`: the sidecar
    /// [`QueryResult::row_origins`] and [`Table::origins`] keep, empty when
    /// no row has one.
    pub fn at(rows: &'r [Row], origins: &'r [Option<RowOrigin>], i: usize) -> Self {
        Self {
            values: &rows[i],
            origin: origins.get(i).and_then(Option::as_ref),
        }
    }
}

impl std::ops::Deref for TableRow<'_> {
    type Target = [Value];

    fn deref(&self) -> &[Value] {
        self.values
    }
}

/// Compute a hash for a row: [`Value::hash_value`] of each value, so rows
/// [`same_row`] counts as one hash equally.
///
/// Uses `FxHasher` (the same non-cryptographic hash backing every
/// `FxHashMap` in the workspace). DISTINCT / GROUP BY keys are internal
/// dedup tokens — they need speed, not DoS-resistance.
pub fn hash_row(row: &[Value]) -> u64 {
    let mut hasher = rustc_hash::FxHasher::default();
    for value in row {
        value.hash_value(&mut hasher);
    }
    hasher.finish()
}

/// Whether two rows (or GROUP BY / PARTITION BY keys) are the same:
/// [`Value::same_value`] column by column.
fn same_row(a: &[Value], b: &[Value]) -> bool {
    same_values(a, b)
}

/// Compute a hash for a single value (for PIVOT lookups).
pub fn hash_single_value(value: &Value) -> u64 {
    let mut hasher = rustc_hash::FxHasher::default();
    value.hash_value(&mut hasher);
    hasher.finish()
}

/// Finds rows (or keys) by [`same_row`], the equivalence DISTINCT, GROUP
/// BY, PIVOT and PARTITION BY share (#3512).
///
/// Holds only indices: the caller keeps the keys, in whatever it already
/// stores them in, and hands a way to read key `i` back. A hash hit is
/// confirmed with [`same_row`], so two keys whose 64-bit hashes merely
/// collide stay apart.
#[derive(Debug, Default)]
pub struct KeyIndex {
    buckets: rustc_hash::FxHashMap<u64, smallvec::SmallVec<[usize; 1]>>,
}

impl KeyIndex {
    /// The index of the key already recorded that is the same as `key`, or,
    /// when there is none, `None` after recording `key` as index `next`.
    /// `key_at(i)` reads recorded key `i`.
    pub fn find_or_insert<'k>(
        &mut self,
        key: &[Value],
        next: usize,
        key_at: impl Fn(usize) -> &'k [Value],
    ) -> Option<usize> {
        let bucket = self.buckets.entry(hash_row(key)).or_default();
        let found = bucket.iter().copied().find(|&i| same_row(key_at(i), key));
        if found.is_none() {
            bucket.push(next);
        }
        found
    }
}

/// Query result containing column names and rows.
///
/// **Invariant**: `rows.len() == row_group_keys.len()`. Always. Mutating
/// either field directly will violate this; use the helper methods
/// (`add_row`, `add_aggregate_row`, `truncate`, `sort_by`, etc.) that
/// keep both vectors in lockstep. The invariant is enforced at runtime
/// with `assert_eq!` inside `sort_by`.
#[derive(Debug, Clone)]
pub struct QueryResult {
    /// Column names.
    pub columns: Vec<String>,
    /// Result rows.
    pub rows: Vec<Row>,
    /// Per-row GROUP BY key values, parallel to `rows`. `None` for rows
    /// produced outside aggregation. Populated by the aggregate execution
    /// path; used by the text renderer to recover the per-row currency
    /// context for `Value::Number` cells emitted by `SUM` / `AVG` (issue
    /// #988 — display-precision fix that stays lossless for JSON/CSV).
    ///
    /// `pub(crate)` so external consumers can't accidentally violate the
    /// parallel-vector invariant; reach in directly only inside this crate
    /// and only with extreme care. External access goes through
    /// [`Self::group_key`].
    pub(crate) row_group_keys: Vec<Option<Vec<Value>>>,
    /// Per-row [`RowOrigin`]s, parallel to `rows`, or empty when no row has
    /// one: only a query asked to keep them does (#2442). Kept in lockstep
    /// by the same helpers as `row_group_keys`.
    pub(crate) row_origins: Vec<Option<RowOrigin>>,
    /// Each column's static type, as bean-query's compiler gives it
    /// (`object` for a metadata value, `inventory`, `int`, ...), or empty
    /// when the columns are not typed: see [`Self::column_type`].
    pub(crate) column_types: Vec<Option<&'static str>>,
}

impl QueryResult {
    /// Create a new empty result.
    pub const fn new(columns: Vec<String>) -> Self {
        Self {
            columns,
            rows: Vec::new(),
            row_group_keys: Vec::new(),
            row_origins: Vec::new(),
            column_types: Vec::new(),
        }
    }

    /// The static type of column `index`, as bean-query's compiler gives
    /// it before any row is read: `object` for a metadata value
    /// (`meta('x')`, `entry_meta('x')`), `inventory` for
    /// `convert(sum(position), 'USD')`, `int`, `decimal`, `amount`, ...
    ///
    /// Known for the targets of a `SELECT` whose columns are its targets
    /// one for one (no `*`, no `PIVOT BY`), as far as the typing knows them;
    /// `None` otherwise, and for any column once `columns` no longer has the
    /// width the types were given for. bean-query picks each column's text
    /// and CSV renderer by this type, not by its first value's (#3622).
    #[must_use]
    pub fn column_type(&self, index: usize) -> Option<&'static str> {
        if self.column_types.len() != self.columns.len() {
            return None;
        }
        self.column_types.get(index).copied().flatten()
    }

    /// Add a row with no GROUP BY context, read from the posting `origin`
    /// names (see [`RowOrigin`]).
    pub(crate) fn add_row_with_origin(&mut self, row: Row, origin: Option<RowOrigin>) {
        if origin.is_some() && self.row_origins.len() < self.rows.len() {
            self.row_origins.resize(self.rows.len(), None);
        }
        if origin.is_some() || !self.row_origins.is_empty() {
            self.row_origins.push(origin);
        }
        self.rows.push(row);
        self.row_group_keys.push(None);
    }

    /// Add a row to the result with no GROUP BY context (non-aggregate path).
    /// The sidecar (`row_group_keys`) records `None` for this row, so the
    /// text renderer applies no per-currency quantization (issue #988).
    /// Aggregate paths must use [`Self::add_aggregate_row`] instead.
    pub fn add_row(&mut self, row: Row) {
        self.add_row_with_origin(row, None);
    }

    /// Add a row produced by aggregation, recording the GROUP BY key values
    /// alongside it. The renderer consults the key to quantize numeric
    /// aggregates against the per-currency display precision (issue #988).
    ///
    /// Multi-column GROUP BY note: when several columns are grouped (e.g.
    /// `GROUP BY account, currency`), the entire key is preserved here.
    /// The renderer's currency-hint extraction (`currency_hint_for_row`
    /// in `rustledger/src/cmd/query/output.rs`) takes the *first*
    /// currency-shaped string in iteration order — so put the currency
    /// column first if both are currency-shaped, which is rare in
    /// practice but possible.
    pub fn add_aggregate_row(&mut self, row: Row, group_key: Vec<Value>) {
        if !self.row_origins.is_empty() {
            self.row_origins.push(None);
        }
        self.rows.push(row);
        self.row_group_keys.push(if group_key.is_empty() {
            None
        } else {
            Some(group_key)
        });
    }

    /// Get the GROUP BY key for a given row, if it was produced by
    /// aggregation. Returns `None` for non-aggregate rows or when the
    /// row index is out of range. This is the public read-side of the
    /// `row_group_keys` sidecar — prefer it over reaching into the
    /// field directly.
    ///
    /// Returns `&[Value]` rather than `&Vec<Value>` so callers aren't
    /// tied to the specific container type.
    #[must_use]
    /// No production consumer as of the #988/#1023 hint removal.
    ///
    /// The sidecar existed so the text renderer could quantize a `SUM` cell
    /// by its GROUP BY currency. bean-query does not quantize a Decimal
    /// column at all, so that renderer path is gone and only tests read this
    /// now. It is kept rather than removed because dropping it is a public
    /// API change to `QueryResult` and would rewrite the sidecar-survival
    /// assertions in `pipeline_invariants.rs` — worth doing, worth doing on
    /// its own. Flagged here so the next reader knows it is unused rather
    /// than load-bearing.
    pub fn group_key(&self, row_idx: usize) -> Option<&[Value]> {
        self.row_group_keys.get(row_idx).and_then(|k| k.as_deref())
    }

    /// Whether any row in the result was produced by aggregation. Lets
    /// downstream renderers short-circuit per-row hint lookups when
    /// the cache would be all `None` anyway (issue #988 follow-up).
    #[must_use]
    pub fn has_aggregate_rows(&self) -> bool {
        self.row_group_keys.iter().any(Option::is_some)
    }

    /// Truncate to the first `len` rows, keeping `row_group_keys` in
    /// lockstep so the parallel-vector invariant survives LIMIT.
    pub fn truncate(&mut self, len: usize) {
        self.rows.truncate(len);
        self.row_group_keys.truncate(len);
        self.row_origins.truncate(len);
    }

    /// SELECT DISTINCT: drop every row equal to an earlier one, keeping the
    /// first of each in the current order and `row_group_keys` and
    /// `row_origins` in lockstep.
    ///
    /// Called on the visible columns only, after ORDER BY, as bean-query does
    /// (`query_execute.py`: sort, project to the selected columns, `Unique`,
    /// then LIMIT). Deduplicating while the rows were built kept the first in
    /// iteration order instead, so the surviving duplicate's unselected sort
    /// value decided where the row landed (#3475).
    ///
    /// "Equal" is [`Value::same_value`], the equivalence GROUP BY uses too,
    /// so of `1.0` and `1.00` the first in that order is kept (#3512).
    pub(crate) fn dedup_rows(&mut self) {
        self.assert_lockstep();
        let mut seen = KeyIndex::default();
        let rows = &self.rows;
        let keep: Vec<bool> = rows
            .iter()
            .enumerate()
            .map(|(i, row)| seen.find_or_insert(row, i, |j| &rows[j]).is_none())
            .collect();
        if keep.iter().all(|&k| k) {
            return;
        }
        // `retain` visits elements in order, so each vector reads `keep` in
        // the same sequence.
        let mut flags = keep.iter();
        self.rows
            .retain(|_| *flags.next().expect("one flag per row"));
        let mut flags = keep.iter();
        self.row_group_keys
            .retain(|_| *flags.next().expect("one flag per row"));
        if !self.row_origins.is_empty() {
            let mut flags = keep.iter();
            self.row_origins
                .retain(|_| *flags.next().expect("one flag per row"));
        }
    }

    /// Sort rows by a comparator, keeping `row_group_keys` and
    /// `row_origins` in lockstep.
    /// Pair-sort prevents the sidecar from desynchronizing after ORDER BY
    /// (otherwise text rendering would apply the wrong currency hint to
    /// a row, and a row would read another row's posting).
    pub fn sort_by<F>(&mut self, mut compare: F)
    where
        F: FnMut(&Row, &Row) -> std::cmp::Ordering,
    {
        self.assert_lockstep();
        let n = self.rows.len();
        let has_origins = !self.row_origins.is_empty();
        let origins = std::mem::take(&mut self.row_origins)
            .into_iter()
            .chain(std::iter::repeat_with(|| None));
        let mut paired: Vec<(Row, Option<Vec<Value>>, Option<RowOrigin>)> =
            std::mem::take(&mut self.rows)
                .into_iter()
                .zip(std::mem::take(&mut self.row_group_keys))
                .zip(origins)
                .map(|((row, key), origin)| (row, key, origin))
                .collect();
        paired.sort_by(|(a, _, _), (b, _, _)| compare(a, b));
        // Pre-allocate the now-empty Vecs back to known capacity to skip
        // the incremental-grow allocations during push-back.
        self.rows.reserve_exact(n);
        self.row_group_keys.reserve_exact(n);
        if has_origins {
            self.row_origins.reserve_exact(n);
        }
        for (row, key, origin) in paired {
            self.rows.push(row);
            self.row_group_keys.push(key);
            if has_origins {
                self.row_origins.push(origin);
            }
        }
    }

    /// Hard assert (not `debug_assert!`): the invariant is load-bearing
    /// for correctness; a release-mode mismatch would silently apply the
    /// wrong currency hint, or the wrong posting, to rows after a sort.
    fn assert_lockstep(&self) {
        assert_eq!(
            self.rows.len(),
            self.row_group_keys.len(),
            "QueryResult invariant violated: rows.len() must equal row_group_keys.len()"
        );
        assert!(
            self.row_origins.is_empty() || self.row_origins.len() == self.rows.len(),
            "QueryResult invariant violated: row_origins must be empty or as long as rows"
        );
    }

    /// Sort the rows by comparing their indices, keeping `row_group_keys`
    /// and `row_origins` in lockstep as [`Self::sort_by`] does. For a
    /// comparison that reads keys prepared per row ahead of the sort rather
    /// than the rows themselves.
    pub(crate) fn sort_by_row_index<F>(&mut self, mut compare: F)
    where
        F: FnMut(usize, usize) -> std::cmp::Ordering,
    {
        self.assert_lockstep();
        let mut order: Vec<usize> = (0..self.rows.len()).collect();
        order.sort_by(|&i, &j| compare(i, j));
        let mut rows: Vec<Option<Row>> = std::mem::take(&mut self.rows)
            .into_iter()
            .map(Some)
            .collect();
        let mut keys: Vec<Option<Option<Vec<Value>>>> = std::mem::take(&mut self.row_group_keys)
            .into_iter()
            .map(Some)
            .collect();
        let mut origins = std::mem::take(&mut self.row_origins);
        self.rows.reserve_exact(order.len());
        self.row_group_keys.reserve_exact(order.len());
        self.row_origins.reserve_exact(origins.len());
        for i in order {
            // `order` is a permutation of `0..n`, so each slot is taken once.
            self.rows
                .push(rows[i].take().expect("each row is taken once"));
            self.row_group_keys
                .push(keys[i].take().expect("each key is taken once"));
            if !origins.is_empty() {
                self.row_origins.push(origins[i].take());
            }
        }
    }

    /// Number of rows.
    pub const fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether the result is empty.
    pub const fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
}

/// An entry of the stream a `FROM` clause gives: a directive in the ledger,
/// or a transaction the query synthesized (an `OPEN ON` summary, a `CLOSE`
/// conversions entry, a `CLEAR` transfer).
///
/// `PRINT` prints this stream; the posting sources iterate its transactions
/// (#2411).
#[derive(Debug, Clone)]
pub(super) enum EntryRef<'a> {
    /// A directive in the ledger.
    Ledger(&'a rustledger_core::Directive),
    /// A transaction the query synthesized, with no source in the ledger.
    Synthesized(std::sync::Arc<Transaction>),
}

impl<'a> EntryRef<'a> {
    /// The entry's transaction, if it is one.
    pub(super) fn transaction(&self) -> Option<TransactionRef<'a>> {
        match self {
            Self::Ledger(rustledger_core::Directive::Transaction(txn)) => {
                Some(TransactionRef::Ledger(txn))
            }
            Self::Ledger(_) => None,
            Self::Synthesized(txn) => Some(TransactionRef::Synthesized(std::sync::Arc::clone(txn))),
        }
    }
}

/// The transaction a posting row belongs to: one in the ledger, or one the
/// query synthesized.
///
/// `FROM ... OPEN ON` replaces the transactions before the date with opening
/// balance summaries, as beanquery does (#2401). Those summaries exist only
/// for the query, so a row cannot borrow them from the ledger; they are
/// shared instead. Both forms dereference to the [`Transaction`], so a row
/// reads its transaction the same way whichever it holds.
#[derive(Debug, Clone)]
pub enum TransactionRef<'a> {
    /// A transaction in the ledger.
    Ledger(&'a Transaction),
    /// A transaction the query synthesized, with no source in the ledger.
    Synthesized(std::sync::Arc<Transaction>),
}

impl std::ops::Deref for TransactionRef<'_> {
    type Target = Transaction;

    fn deref(&self) -> &Transaction {
        match self {
            Self::Ledger(txn) => txn,
            Self::Synthesized(txn) => txn,
        }
    }
}

impl<'a> From<&'a Transaction> for TransactionRef<'a> {
    fn from(txn: &'a Transaction) -> Self {
        Self::Ledger(txn)
    }
}

/// Context for a single posting being evaluated.
#[derive(Debug)]
pub struct PostingContext<'a> {
    /// The transaction this posting belongs to.
    pub transaction: TransactionRef<'a>,
    /// The posting index within the transaction.
    pub posting_index: usize,
    /// Cumulative running balance across all WHERE-filtered postings up to and
    /// including this one, in iteration order. This is what bean-query exposes
    /// as the `balance` column — a single Inventory that grows as the result
    /// set is built, regardless of which account each posting belongs to.
    pub balance: Option<Inventory>,
    /// Per-account running balance for this posting's account. Exposed as the
    /// `account_balance` column. Updated for every posting, independent of the
    /// WHERE filter, so it always reflects the true ledger balance for the
    /// account at this point in time.
    pub account_balance: Option<std::sync::Arc<Inventory>>,
    /// The directive index (for source location lookup).
    pub directive_index: Option<usize>,
    /// The transaction's `accounts` set, built once per transaction by the
    /// posting scan and shared by its rows, when the query reads `accounts`
    /// or `other_accounts`. `None` means "build it from the transaction";
    /// the columns read the same either way. Rebuilding it for every row
    /// made a transaction of n postings cost O(n^2) on the default table
    /// (#2504), where `#postings` already built it once per transaction.
    pub(super) txn_accounts: Option<std::sync::Arc<super::system_tables::TxnAccounts<String>>>,
}

/// Context for window function evaluation: one row's window function
/// values, precomputed over the whole result.
#[derive(Debug, Clone, Default)]
pub struct WindowContext {
    /// The value of each window function among the row's targets, in target
    /// order. Each is computed over its own `OVER` clause.
    pub values: Vec<Value>,
}

/// Account information cached from Open/Close directives.
#[derive(Debug, Clone, Default)]
pub struct AccountInfo {
    /// Date the account was opened.
    pub open_date: Option<NaiveDate>,
    /// Date the account was closed (if any).
    pub close_date: Option<NaiveDate>,
    /// Metadata from the Open directive.
    pub open_meta: Metadata,
    /// Booking method string from the Open directive (e.g. `"AVERAGE"`), if any.
    /// Stored raw to avoid coupling the query crate to the booking-method enum;
    /// used to realize AVERAGE accounts as one weighted-average pool per side.
    pub booking: Option<String>,
}

/// An in-memory table created by CREATE TABLE.
#[derive(Debug, Clone)]
pub struct Table {
    /// Column names.
    pub columns: Vec<String>,
    /// Rows of data.
    pub rows: Vec<Vec<Value>>,
    /// Columns this table omits from `SELECT *`, though they stay
    /// addressable by explicit name.
    ///
    /// Per-table because bean-query's own wildcard is per-table: `meta` is
    /// excluded from `SELECT *` on `#balances`, `#notes`, `#events` and
    /// `#documents`, yet included (first) on `#commodities`. A name-only
    /// rule cannot express that split. Empty for every table that hides
    /// nothing beyond the name-based rule in `Executor::wildcard_hidden`.
    pub hidden: Vec<String>,
    /// Per-row [`RowOrigin`]s, parallel to `rows`, or empty when no row has
    /// one (#2442). A table that outlives its executor (`CreatedTables`)
    /// keeps no [`PostingSource::Ledger`] ones.
    pub(crate) origins: Vec<Option<RowOrigin>>,
}

impl Table {
    /// Create a new empty table with the given column names.
    #[allow(clippy::missing_const_for_fn)] // Vec::new() isn't const with owned columns
    pub fn new(columns: Vec<String>) -> Self {
        Self {
            columns,
            rows: Vec::new(),
            hidden: Vec::new(),
            origins: Vec::new(),
        }
    }

    /// The `i`th row, with its origin.
    pub(crate) fn row(&self, i: usize) -> TableRow<'_> {
        self.assert_lockstep();
        TableRow::at(&self.rows, &self.origins, i)
    }

    /// Add a row read from the posting `origin` names.
    pub(crate) fn add_row_with_origin(&mut self, row: Vec<Value>, origin: Option<RowOrigin>) {
        if origin.is_some() && self.origins.len() < self.rows.len() {
            self.origins.resize(self.rows.len(), None);
        }
        if origin.is_some() || !self.origins.is_empty() {
            self.origins.push(origin);
        }
        self.rows.push(row);
        self.assert_lockstep();
    }

    /// Hard assert (not `debug_assert!`): the invariant is load-bearing
    /// for correctness; a release-mode mismatch would silently hand a row
    /// the wrong posting's origin, or none at all. Mirrors
    /// [`QueryResult::assert_lockstep`], for the table half of the same
    /// sidecar (#2442).
    fn assert_lockstep(&self) {
        assert!(
            self.origins.is_empty() || self.origins.len() == self.rows.len(),
            "Table invariant violated: origins must be empty or as long as rows"
        );
    }

    /// Mark columns as omitted from `SELECT *` expansion.
    ///
    /// The columns stay selectable by explicit name -- exactly bean-query's
    /// behavior, which answers `SELECT meta FROM #notes` while leaving
    /// `meta` out of `SELECT *` on that table.
    ///
    /// # Panics
    ///
    /// In debug builds, if a named column is not in `columns`. Hiding is a
    /// no-op for a name that does not exist, so a typo would silently leave
    /// the column in `SELECT *` -- the exact failure this mechanism exists
    /// to prevent, and one no test would catch except by asserting the full
    /// wildcard set of that one table.
    #[must_use]
    pub fn with_hidden(mut self, hidden: &[&str]) -> Self {
        debug_assert!(
            hidden
                .iter()
                .all(|h| self.columns.iter().any(|c| c.eq_ignore_ascii_case(h))),
            "with_hidden named a column this table does not have: {hidden:?} not all in {:?}",
            self.columns
        );
        self.hidden = hidden.iter().map(|s| (*s).to_string()).collect();
        self
    }

    /// Make `SELECT *` expand to exactly `wildcard`, hiding every other
    /// column (still selectable by name). For a table whose bean-query
    /// wildcard is a short explicit list rather than "everything but a few":
    /// `#postings`, whose wildcard is `PostingsTable.wildcard_columns`.
    ///
    /// # Panics
    ///
    /// In debug builds, if `wildcard` names a column this table does not
    /// have, or lists them in another order than the table's: the expansion
    /// keeps table order, so a list out of order would silently show its
    /// columns in a different order than written.
    #[must_use]
    pub fn with_wildcard(self, wildcard: &[&str]) -> Self {
        let positions: Vec<Option<usize>> = wildcard
            .iter()
            .map(|w| self.columns.iter().position(|c| c.eq_ignore_ascii_case(w)))
            .collect();
        debug_assert!(
            positions.iter().all(Option::is_some) && positions.windows(2).all(|p| p[0] < p[1]),
            "with_wildcard: {wildcard:?} must be columns of {:?}, in table order",
            self.columns
        );
        let hidden = self
            .columns
            .iter()
            .filter(|c| !wildcard.iter().any(|w| w.eq_ignore_ascii_case(c)))
            .cloned()
            .collect();
        Self { hidden, ..self }
    }

    /// Add a row to the table.
    pub fn add_row(&mut self, row: Vec<Value>) {
        self.add_row_with_origin(row, None);
    }
}

/// The tables `CREATE TABLE` made, by name.
///
/// An [`Executor`](super::Executor) holds them for the queries it runs.
/// [`Executor::take_created_tables`](super::Executor::take_created_tables)
/// and [`Executor::set_created_tables`](super::Executor::set_created_tables)
/// carry them from one executor to the next over the same ledger, so a
/// session that builds an executor per query (the WASM `ParsedLedger`, the
/// component's `session`) keeps a table one query made for the next (#2579).
/// A table holds values, not references into the ledger, so it outlives the
/// executor that made it: the postings its rows were read from are kept as
/// copies, never as indices into the ledger.
#[derive(Debug, Clone, Default)]
pub struct CreatedTables {
    /// By upper-cased name: table names are case-insensitive.
    tables: rustc_hash::FxHashMap<String, CreatedTable>,
}

/// One table `CREATE TABLE` made.
#[derive(Debug, Clone)]
pub(super) struct CreatedTable {
    /// The name, as the statement gave it (an unquoted one is already folded
    /// to lower case by the parser).
    name: String,
    /// Its columns and rows.
    pub(super) table: Table,
    /// The type each column was declared with, by lower-cased column name:
    /// `CREATE TABLE t (x int)`. Empty for `CREATE TABLE ... AS SELECT`.
    declared: rustc_hash::FxHashMap<String, String>,
}

impl CreatedTables {
    /// Whether no table has been created.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.tables.is_empty()
    }

    /// The tables' names, sorted, as `CREATE TABLE` gave them.
    #[must_use]
    pub fn names(&self) -> Vec<&str> {
        let mut names: Vec<&str> = self.tables.values().map(|t| t.name.as_str()).collect();
        names.sort_unstable();
        names
    }

    /// The table named `name`, in any case.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Table> {
        self.tables.get(&name.to_uppercase()).map(|t| &t.table)
    }

    /// The columns of the table named `name` (in any case), each with its
    /// type, for `.describe`: the type it was declared with, else the type
    /// of its first non-NULL value, in the names bean-query's `.describe`
    /// uses (`str`, `decimal`, `amount`, ...), `object` when every value is
    /// NULL.
    #[must_use]
    pub fn describe(&self, name: &str) -> Option<Vec<(&str, String)>> {
        let created = self.tables.get(&name.to_uppercase())?;
        let table = &created.table;
        Some(
            table
                .columns
                .iter()
                .enumerate()
                .map(|(i, column)| {
                    let type_name = created
                        .declared
                        .get(&column.to_lowercase())
                        .cloned()
                        .unwrap_or_else(|| {
                            table
                                .rows
                                .iter()
                                .filter_map(|row| row.get(i))
                                .find(|v| !matches!(v, Value::Null))
                                .map_or("object", Value::type_name)
                                .to_string()
                        });
                    (column.as_str(), type_name)
                })
                .collect(),
        )
    }

    /// Whether a table named `name` (any case) exists.
    pub(super) fn contains(&self, name: &str) -> bool {
        self.tables.contains_key(&name.to_uppercase())
    }

    /// The table named `name` (any case), to insert into.
    pub(super) fn get_mut(&mut self, name: &str) -> Option<&mut Table> {
        self.tables
            .get_mut(&name.to_uppercase())
            .map(|t| &mut t.table)
    }

    /// Add `table` as `name`, with the types its columns were declared with.
    pub(super) fn insert(&mut self, name: &str, table: Table, declared: Vec<(String, String)>) {
        self.tables.insert(
            name.to_uppercase(),
            CreatedTable {
                name: name.to_string(),
                table,
                declared: declared
                    .into_iter()
                    .map(|(column, ty)| (column.to_lowercase(), ty))
                    .collect(),
            },
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify Value enum size is reasonable after boxing heavy variants.
    /// Previously 120 bytes, now 40 bytes (67% reduction).
    #[test]
    fn test_value_size() {
        use std::mem::size_of;
        // Value should be ~40 bytes with boxed variants (vs 120 unboxed)
        assert!(
            size_of::<Value>() <= 48,
            "Value enum too large: {} bytes",
            size_of::<Value>()
        );
    }

    // ─── QueryResult parallel-vector invariant (issue #988) ───────────
    //
    // The `row_group_keys` sidecar must stay aligned with `rows` across
    // every mutation. These tests pin the contract for the helpers that
    // mutate both vectors. A failure here means future renderer logic
    // would apply the wrong currency hint to a row.

    fn make_keyed_result() -> QueryResult {
        let mut r = QueryResult::new(vec!["currency".into(), "sum".into()]);
        r.add_aggregate_row(
            vec![Value::String("USD".into()), Value::Integer(100)],
            vec![Value::String("USD".into())],
        );
        r.add_aggregate_row(
            vec![Value::String("EUR".into()), Value::Integer(50)],
            vec![Value::String("EUR".into())],
        );
        r.add_aggregate_row(
            vec![Value::String("GBP".into()), Value::Integer(75)],
            vec![Value::String("GBP".into())],
        );
        r
    }

    /// `sort_by` reorders rows AND `row_group_keys` together.
    #[test]
    fn test_sort_by_keeps_row_group_keys_in_lockstep() {
        let mut r = make_keyed_result();
        // Sort by the integer column ascending: 50 (EUR), 75 (GBP), 100 (USD).
        r.sort_by(|a, b| match (&a[1], &b[1]) {
            (Value::Integer(x), Value::Integer(y)) => x.cmp(y),
            _ => std::cmp::Ordering::Equal,
        });

        // After sort, row[0] is EUR, row[1] is GBP, row[2] is USD.
        // The sidecar MUST have followed.
        assert_eq!(r.group_key(0), Some(&[Value::String("EUR".into())][..]));
        assert_eq!(r.group_key(1), Some(&[Value::String("GBP".into())][..]));
        assert_eq!(r.group_key(2), Some(&[Value::String("USD".into())][..]));
    }

    /// `sort_by_row_index` reorders rows AND `row_group_keys` together, as
    /// `sort_by` does (#2445). Keys differ per row here, so a row paired with
    /// another's key would show.
    #[test]
    fn test_sort_by_row_index_keeps_row_group_keys_in_lockstep() {
        let mut r = make_keyed_result();
        let amounts: Vec<i64> = r
            .rows
            .iter()
            .map(|row| match row[1] {
                Value::Integer(n) => n,
                _ => panic!("the fixture's second column is an integer"),
            })
            .collect();
        r.sort_by_row_index(|i, j| amounts[i].cmp(&amounts[j]));
        assert_eq!(r.group_key(0), Some(&[Value::String("EUR".into())][..]));
        assert_eq!(r.group_key(1), Some(&[Value::String("GBP".into())][..]));
        assert_eq!(r.group_key(2), Some(&[Value::String("USD".into())][..]));
        assert_eq!(r.rows[0][0], Value::String("EUR".into()));
        assert_eq!(r.rows[2][0], Value::String("USD".into()));
    }

    /// `sort_by_row_index` refuses a result whose sidecar is out of step,
    /// as `sort_by` does.
    #[test]
    #[should_panic(expected = "QueryResult invariant violated")]
    fn test_sort_by_row_index_panics_on_lockstep_violation() {
        let mut r = QueryResult::new(vec!["x".into()]);
        r.rows.push(vec![Value::Integer(1)]);
        r.sort_by_row_index(|_, _| std::cmp::Ordering::Equal);
    }

    /// `truncate` drops the same suffix from rows AND `row_group_keys`.
    #[test]
    fn test_truncate_keeps_row_group_keys_in_lockstep() {
        let mut r = make_keyed_result();
        r.truncate(2);

        assert_eq!(r.rows.len(), 2);
        assert_eq!(r.row_group_keys.len(), 2);
        // Surviving keys are the first two: USD, EUR.
        assert_eq!(r.group_key(0), Some(&[Value::String("USD".into())][..]));
        assert_eq!(r.group_key(1), Some(&[Value::String("EUR".into())][..]));
        // Out-of-range index returns None gracefully.
        assert_eq!(r.group_key(2), None);
    }

    /// Mixed aggregate / non-aggregate rows: `add_row` writes `None` to
    /// the sidecar so the invariant is preserved when the two paths
    /// interleave (e.g. a synthetic explanatory row appended after an
    /// aggregate).
    #[test]
    fn test_add_row_and_add_aggregate_row_mixed() {
        let mut r = QueryResult::new(vec!["x".into()]);
        r.add_aggregate_row(vec![Value::Integer(1)], vec![Value::String("USD".into())]);
        r.add_row(vec![Value::Integer(2)]);
        r.add_aggregate_row(vec![Value::Integer(3)], vec![Value::String("EUR".into())]);

        assert_eq!(r.rows.len(), 3);
        assert_eq!(r.row_group_keys.len(), 3);
        assert_eq!(r.group_key(0), Some(&[Value::String("USD".into())][..]));
        assert_eq!(r.group_key(1), None);
        assert_eq!(r.group_key(2), Some(&[Value::String("EUR".into())][..]));
    }

    /// Empty `group_key` arg means "no GROUP BY context" — sidecar
    /// records `None` so callers don't see a misleading `Some(vec![])`.
    #[test]
    fn test_add_aggregate_row_empty_key_records_none() {
        let mut r = QueryResult::new(vec!["count".into()]);
        // Pure aggregate (e.g. SELECT COUNT(*)) has no GROUP BY at all.
        r.add_aggregate_row(vec![Value::Integer(42)], vec![]);

        assert_eq!(r.group_key(0), None);
    }

    /// `sort_by`'s lockstep invariant is enforced by an unconditional
    /// `assert_eq!`. This test deliberately corrupts the sidecar (by
    /// pushing to `rows` without a matching push to `row_group_keys`)
    /// then calls `sort_by`, expecting a panic. Pins the safety net
    /// against accidental removal of the assert.
    #[test]
    #[should_panic(expected = "QueryResult invariant violated")]
    fn test_sort_by_panics_on_lockstep_violation() {
        let mut r = QueryResult::new(vec!["x".into()]);
        // Reach in directly to corrupt the sidecar — the only way to
        // hit the assert without going through the helpers (which are
        // designed to make it impossible). Available because tests live
        // inside `rustledger-query` and `row_group_keys` is `pub(crate)`.
        r.rows.push(vec![Value::Integer(1)]);
        // Deliberately skip pushing to `row_group_keys`.
        r.sort_by(|_, _| std::cmp::Ordering::Equal);
    }

    /// A row's origin follows it through `sort_by`, `sort_by_row_index` and
    /// `truncate` (#2442): ORDER BY and LIMIT must not hand one row
    /// another's posting.
    #[test]
    fn row_origins_stay_with_their_rows() {
        let origin = |posting: usize| RowOrigin {
            posting: PostingSource::Ledger {
                directive: 0,
                posting,
            },
            columns: std::sync::Arc::from(vec![0]),
        };
        let posting_of = |r: &QueryResult, i: usize| match &r.row_origins[i] {
            Some(RowOrigin {
                posting: PostingSource::Ledger { posting, .. },
                ..
            }) => Some(*posting),
            _ => None,
        };
        let mut r = QueryResult::new(vec!["x".into()]);
        r.add_row(vec![Value::Integer(5)]);
        r.add_row_with_origin(vec![Value::Integer(3)], Some(origin(3)));
        r.add_row_with_origin(vec![Value::Integer(9)], Some(origin(9)));
        r.add_row(vec![Value::Integer(1)]);
        // The row added before any origin is backfilled with none.
        assert_eq!(r.row_origins.len(), 4);
        assert_eq!(posting_of(&r, 0), None);

        r.sort_by(|a, b| match (&a[0], &b[0]) {
            (Value::Integer(a), Value::Integer(b)) => a.cmp(b),
            _ => std::cmp::Ordering::Equal,
        });
        let order: Vec<Value> = r.rows.iter().map(|row| row[0].clone()).collect();
        assert_eq!(
            order,
            [1, 3, 5, 9].map(Value::Integer).to_vec(),
            "sorted ascending"
        );
        assert_eq!(
            (0..4).map(|i| posting_of(&r, i)).collect::<Vec<_>>(),
            [None, Some(3), None, Some(9)]
        );

        r.sort_by_row_index(|i, j| j.cmp(&i));
        assert_eq!(
            (0..4).map(|i| posting_of(&r, i)).collect::<Vec<_>>(),
            [Some(9), None, Some(3), None]
        );

        r.truncate(1);
        assert_eq!(r.row_origins.len(), 1);
        assert_eq!(posting_of(&r, 0), Some(9));
    }

    /// Direct test for `add_row`: the non-aggregate path records `None`
    /// in the sidecar, keeping the parallel-vector invariant. Covered
    /// indirectly by `test_add_row_and_add_aggregate_row_mixed` but
    /// pinned standalone here so the contract is unambiguous.
    #[test]
    fn test_add_row_records_none_in_sidecar() {
        let mut r = QueryResult::new(vec!["x".into()]);
        r.add_row(vec![Value::Integer(1)]);

        assert_eq!(r.rows.len(), 1);
        assert_eq!(r.row_group_keys.len(), 1);
        assert_eq!(r.group_key(0), None);
    }
}
