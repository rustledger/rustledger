//! Date function implementations for the BQL executor.

use rustledger_core::NaiveDate;

use crate::error::QueryError;

use super::super::Executor;
use super::super::types::{DayCount, Interval, IntervalUnit, Value};

/// strftime formats the one-arg `PARSE_DATE` tries (after ISO `FromStr`),
/// covering numeric and month-name shapes — `%m-%d-%Y` first so ambiguous
/// `MM-DD-YYYY` matches dateutil's month-first default.
const PARSE_DATE_FORMATS: &[&str] = &[
    "%m-%d-%Y", "%m/%d/%Y", "%B %d %Y", "%b %d %Y", "%d %B %Y", "%d %b %Y",
];

/// The full year a one- or two-digit `year` means when read in `this_year`:
/// dateutil's `parserinfo.convertyear`, the same two digits within 50 years
/// (49 ahead, 50 back).
const fn expand_short_year(year: i16, this_year: i16) -> i16 {
    let full = year + this_year / 100 * 100;
    if full >= this_year + 50 {
        full - 100
    } else if full < this_year - 50 {
        full + 100
    } else {
        full
    }
}

/// `datetime.strptime(s, '%Y-%m-%d').date()`, bean-query's `date(str)`:
/// `None` where that raises `ValueError`.
///
/// `CPython`'s `_strptime` reads `%Y` as four digits, `%m` as
/// `1[0-2]|0[1-9]|[1-9]` and `%d` as `3[01]|[12]\d|0[1-9]|[1-9]| [1-9]`, and
/// refuses text left over; so `2024-1-5` and `2024-01- 5` are dates, and
/// `24-01-05`, ` 2024-01-05` and `2024-01-05T00:00` are not. The date then
/// has to exist ([`python_ymd`](crate::executor::python_ymd)): not year 0,
/// not February 30.
fn strptime_ymd(s: &str) -> Option<NaiveDate> {
    let mut parts = s.splitn(3, '-');
    let (year, month, day) = (parts.next()?, parts.next()?, parts.next()?);
    let number = |text: &str, widths: std::ops::RangeInclusive<usize>| {
        (widths.contains(&text.len()) && text.bytes().all(|b| b.is_ascii_digit()))
            .then(|| text.parse::<i64>().ok())
            .flatten()
    };
    let year = number(year, 4..=4)?;
    let month = number(month, 1..=2).filter(|m| (1..=12).contains(m))?;
    let day = match day.strip_prefix(' ') {
        Some(digit) => number(digit, 1..=1).filter(|d| *d >= 1)?,
        None => number(day, 1..=2).filter(|d| (1..=31).contains(d))?,
    };
    crate::executor::python_ymd(year, month, day).ok()
}

/// The one-arg `PARSE_DATE`, read in `this_year`; `None` when no shape fits.
fn parse_flexible_date(string: &str, this_year: i16) -> Option<NaiveDate> {
    if let Ok(date) = string.parse::<NaiveDate>() {
        return Some(date);
    }
    let parse = |format: &str| {
        jiff::fmt::strtime::parse(format, string)
            .and_then(|tm| tm.to_date())
            .ok()
    };
    // Year first only when a year is written there: `%Y` also reads the `4`
    // of `4/7/26`, which is April 7.
    let leading_digits = string.bytes().take_while(u8::is_ascii_digit).count();
    if leading_digits > 2
        && let Some(date) = parse("%Y/%m/%d")
    {
        return Some(date);
    }
    let date = PARSE_DATE_FORMATS.iter().find_map(|format| parse(format))?;
    // Every remaining shape ends with the year. `%Y` reads a short one as
    // written (`25` is the year 25); dateutil puts it near today.
    let year_digits = string
        .trim_end()
        .bytes()
        .rev()
        .take_while(u8::is_ascii_digit)
        .count();
    if year_digits > 2 {
        return Some(date);
    }
    NaiveDate::new(
        expand_short_year(date.year(), this_year),
        date.month(),
        date.day(),
    )
    .ok()
}

impl Executor<'_> {
    /// Value-core for `INTERVAL` function (construct an interval).
    ///
    /// bean-query's one form is `interval(str)` (`query_env.py`,
    /// `interval`): the string must be all of `([-+]?[0-9]+)\s+(day|month|year)s?`,
    /// read as Python's `re.fullmatch` reads it (case-sensitive, `\s` as
    /// `str.isspace()`), and any other string is NULL, not an error
    /// (#3593). bean-query's code also has week, decade, century and
    /// millennium branches its regex never reaches; rledger reads those
    /// units (`BEANQUERY_INTERVAL`, compatibility.md Q-35), so
    /// `interval('3 weeks')` is 21 days here and NULL there.
    ///
    /// Two forms are rledger's own, kept from before #3593 and not in
    /// bean-query (compatibility.md Q-33): `interval(unit)`, one of a unit
    /// [`IntervalUnit::parse_unit`] reads (`'day'`, `'week'`, `'Q'`, ...),
    /// which bean-query answers NULL, and `interval(count, unit)`, which it
    /// refuses (`no function matches "interval(int, str)"`). A string in
    /// bean-query's grammar is read by bean-query's rule before the unit
    /// form is tried, so the two cannot disagree on one.
    pub(crate) fn interval_on_values(args: &[Value]) -> Result<Value, QueryError> {
        match args.len() {
            1 => {
                let text = match &args[0] {
                    Value::String(s) => s,
                    _ => {
                        return Err(QueryError::Type(
                            "interval() takes a string, such as '1 day'".to_string(),
                        ));
                    }
                };
                if let Some(interval) = beanquery_interval(text)? {
                    return Ok(Value::Interval(interval));
                }
                // rledger's own `interval(unit)` (Q-33): one unit.
                Ok(IntervalUnit::parse_unit(text)
                    .and_then(|unit| Interval::of(1, unit))
                    .map_or(Value::Null, Value::Interval))
            }
            // rledger's own `interval(count, unit)` (Q-33).
            2 => {
                let count = match args[0].clone() {
                    Value::Integer(n) => n,
                    Value::Number(d) => {
                        use rust_decimal::prelude::ToPrimitive;
                        // Reject decimals with fractional parts
                        if !d.fract().is_zero() {
                            return Err(QueryError::Type(
                                "interval() count must be an integer".to_string(),
                            ));
                        }
                        d.to_i64().ok_or_else(|| {
                            QueryError::Type("interval() count must be an integer".to_string())
                        })?
                    }
                    _ => {
                        return Err(QueryError::Type(
                            "interval() count must be a number".to_string(),
                        ));
                    }
                };
                let unit_str = match args[1].clone() {
                    Value::String(s) => s,
                    _ => {
                        return Err(QueryError::Type(
                            "interval() unit must be a string".to_string(),
                        ));
                    }
                };
                let unit = IntervalUnit::parse_unit(&unit_str).ok_or_else(|| {
                    QueryError::InvalidArguments(
                        "INTERVAL".to_string(),
                        format!("invalid interval unit: {unit_str}"),
                    )
                })?;
                Interval::of(count, unit)
                    .map(Value::Interval)
                    .ok_or_else(|| {
                        QueryError::Evaluation(format!(
                            "interval(): count out of range in {count} {unit_str}"
                        ))
                    })
            }
            _ => Err(QueryError::InvalidArguments(
                "INTERVAL".to_string(),
                "expected 1 or 2 arguments".to_string(),
            )),
        }
    }

    /// Value-core for `DATE` function (construct a date).
    ///
    /// bean-query's `date(str)` and `date(int, int, int)` (`query_env.py`)
    /// catch the `ValueError` of a date that does not exist and return
    /// `NULL`, so here `date(0, 1, 1)`, `date(2024, 2, 30)`,
    /// `date('0000-01-01')` and `date('abc')` are `NULL` too. They used to
    /// be the year-0 date, or an error.
    pub(crate) fn date_construct_on_values(args: &[Value]) -> Result<Value, QueryError> {
        match args.len() {
            1 => match &args[0] {
                Value::String(s) => Ok(strptime_ymd(s).map_or(Value::Null, Value::Date)),
                Value::Date(d) => Ok(Value::Date(*d)),
                Value::Null => Ok(Value::Null),
                _ => Err(QueryError::Type(
                    "DATE: argument must be a string or date".to_string(),
                )),
            },
            3 => {
                // DATE(year, month, day), integers only, as bean-query's
                // `date(int, int, int)`: a decimal was truncated, so
                // `date(2024, 1.9, 2.9)` was 2024-01-02 (#3606).
                let mut parts = [0_i64; 3];
                for (part, (arg, name)) in parts
                    .iter_mut()
                    .zip(args.iter().zip(["year", "month", "day"]))
                {
                    let Value::Integer(i) = arg else {
                        return Err(QueryError::Type(format!("DATE: {name} must be an integer")));
                    };
                    // Past a C int, `datetime.date` raises `OverflowError`,
                    // which `date()` does not catch.
                    if i32::try_from(*i).is_err() {
                        return Err(QueryError::Evaluation(format!("DATE: {name} out of range")));
                    }
                    *part = *i;
                }
                let [year, month, day] = parts;
                Ok(crate::executor::python_ymd(year, month, day).map_or(Value::Null, Value::Date))
            }
            _ => Err(QueryError::InvalidArguments(
                "DATE".to_string(),
                "expected 1 or 3 arguments".to_string(),
            )),
        }
    }

    /// Value-core for `DATE_ADD` function (add days or interval to a date).
    pub(crate) fn date_add_on_values(args: &[Value]) -> Result<Value, QueryError> {
        Self::require_args_count("DATE_ADD", args, 2)?;

        let date = match args[0].clone() {
            Value::Date(d) => d,
            _ => {
                return Err(QueryError::Type(
                    "DATE_ADD: first argument must be a date".to_string(),
                ));
            }
        };

        let result = match &args[1] {
            Value::Interval(interval) => interval
                .add_to_date(date)
                .ok_or_else(|| QueryError::Evaluation("DATE_ADD: interval overflow".to_string()))?,
            // Same day-count rule as the `date + n` operator, so the function
            // and the operator cannot answer one number two ways (#2324).
            other => match other.as_day_count() {
                DayCount::Whole(days) => add_days(date, days)?,
                // This used to run `Decimal::to_i64`, which TRUNCATES: a call
                // written `date_add(d, 0.5)` silently added no days at all,
                // and `1.9` added one. bean-query refuses the call outright;
                // saying why beats guessing which day the caller meant.
                DayCount::Fraction => {
                    return Err(QueryError::Type(
                        "DATE_ADD: days must be a whole number of days".to_string(),
                    ));
                }
                DayCount::OutOfRange => {
                    return Err(QueryError::Evaluation(
                        "DATE_ADD: day offset out of range".to_string(),
                    ));
                }
                DayCount::NotNumeric => {
                    return Err(QueryError::Type(
                        "DATE_ADD: second argument must be an integer or interval".to_string(),
                    ));
                }
            },
        };

        Ok(Value::Date(result))
    }

    /// Value-core for `DATE_TRUNC` function (truncate date to field).
    pub(crate) fn date_trunc_on_values(args: &[Value]) -> Result<Value, QueryError> {
        Self::require_args_count("DATE_TRUNC", args, 2)?;

        let field = match args[0].clone() {
            Value::String(s) => s.to_uppercase(),
            _ => {
                return Err(QueryError::Type(
                    "DATE_TRUNC: first argument must be a string".to_string(),
                ));
            }
        };
        let date = match args[1].clone() {
            Value::Date(d) => d,
            _ => {
                return Err(QueryError::Type(
                    "DATE_TRUNC: second argument must be a date".to_string(),
                ));
            }
        };

        let result = match field.as_str() {
            // Truncation delegates to the shared canonical
            // (`rustledger_core::CalendarPeriod`) so BQL period grouping and the
            // budget report's interval accrual cannot drift apart.
            "YEAR" => Some(rustledger_core::CalendarPeriod::Year.start_of(date)),
            "QUARTER" => Some(rustledger_core::CalendarPeriod::Quarter.start_of(date)),
            "MONTH" => Some(rustledger_core::CalendarPeriod::Month.start_of(date)),
            "WEEK" => Some(rustledger_core::CalendarPeriod::Week.start_of(date)),
            "DAY" => Some(rustledger_core::CalendarPeriod::Day.start_of(date)),
            _ => {
                return Err(QueryError::Type(format!(
                    "DATE_TRUNC: unknown field '{field}', expected YEAR, QUARTER, MONTH, WEEK, or DAY"
                )));
            }
        };

        result
            .map(Value::Date)
            .ok_or_else(|| QueryError::Type("DATE_TRUNC: invalid date result".to_string()))
    }

    /// Value-core for `DATE_PART` function (extract date component).
    pub(crate) fn date_part_on_values(args: &[Value]) -> Result<Value, QueryError> {
        Self::require_args_count("DATE_PART", args, 2)?;

        let field = match args[0].clone() {
            Value::String(s) => s.to_uppercase(),
            _ => {
                return Err(QueryError::Type(
                    "DATE_PART: first argument must be a string".to_string(),
                ));
            }
        };
        let date = match args[1].clone() {
            Value::Date(d) => d,
            _ => {
                return Err(QueryError::Type(
                    "DATE_PART: second argument must be a date".to_string(),
                ));
            }
        };

        let result = match field.as_str() {
            "YEAR" => i64::from(date.year()),
            "MONTH" => i64::from(date.month()),
            "DAY" => i64::from(date.day()),
            "QUARTER" => i64::from(rustledger_core::quarter_index0(date.month() as u32) + 1),
            // Typed accessor, not a `%V` format-then-parse round trip: that
            // spelling carried `unwrap_or_default()` + `unwrap_or(0)`, so any
            // failure silently reported week 0 rather than erroring (#1864).
            //
            // NOTE for callers: this is the ISO week NUMBER alone. Pairing it
            // with `DATE_PART(date, 'YEAR')` to build a label is wrong at a year
            // boundary — 2024-12-31 is week 1 of ISO year 2025, not 2024. BQL
            // exposes no ISO-week-year field; use `DATE_TRUNC('WEEK', date)`,
            // which returns the week's Monday and cannot be mismatched.
            "WEEK" => i64::from(date.iso_week_date().week()),
            "WEEKDAY" | "DOW" => i64::from(date.weekday().to_monday_zero_offset()),
            "DOY" => {
                let jan1 = jiff::civil::date(date.year(), 1, 1);
                i64::from(date.since(jan1).unwrap().get_days() + 1)
            }
            _ => {
                return Err(QueryError::Type(format!(
                    "DATE_PART: unknown field '{field}', expected YEAR, MONTH, DAY, QUARTER, WEEK, WEEKDAY, DOW, or DOY"
                )));
            }
        };

        Ok(Value::Integer(result))
    }

    /// Value-core for `PARSE_DATE` function (parse date with format).
    pub(crate) fn parse_date_on_values(args: &[Value]) -> Result<Value, QueryError> {
        // beanquery accepts `parse_date(str)` (dateutil) and
        // `parse_date(str, format)`.
        if args.is_empty() || args.len() > 2 {
            return Err(QueryError::InvalidArguments(
                "PARSE_DATE".to_string(),
                "expected 1 or 2 arguments".to_string(),
            ));
        }

        let string = match args[0].clone() {
            Value::String(s) => s,
            _ => {
                return Err(QueryError::Type(
                    "PARSE_DATE: first argument must be a string".to_string(),
                ));
            }
        };

        // Two-arg form: explicit strftime format.
        if args.len() == 2 {
            let format = match args[1].clone() {
                Value::String(s) => s,
                _ => {
                    return Err(QueryError::Type(
                        "PARSE_DATE: second argument must be a format string".to_string(),
                    ));
                }
            };
            // jiff reads years down to -9999; `strptime` raises `year must
            // be in 1..9999` before year 1, as the date literal does.
            let date = jiff::fmt::strtime::parse(&format, &string)
                .and_then(|tm| tm.to_date())
                .map_err(|e| e.to_string())
                .and_then(|date| {
                    crate::executor::types::python_date(date)
                        .ok_or_else(|| format!("year must be in 1..9999, not {}", date.year()))
                });
            return date.map(Value::Date).map_err(|e| {
                QueryError::Type(format!(
                    "PARSE_DATE: cannot parse '{string}' with format '{format}': {e}"
                ))
            });
        }

        // One-arg form: beanquery uses dateutil's flexible parser. We cover the
        // common ISO / numeric / month-name shapes (including dateutil's
        // month-first default for ambiguous `MM-DD-YYYY`); full natural-language
        // parsing is not replicated.
        let this_year = jiff::ZonedDateTime::now().date().year();
        // dateutil raises `year must be in 1..9999` before year 1.
        parse_flexible_date(&string, this_year)
            .and_then(crate::executor::types::python_date)
            .map(Value::Date)
            .ok_or_else(|| {
                QueryError::Type(format!(
                    "PARSE_DATE: cannot parse '{string}' (one-arg parse_date covers ISO/numeric/month-name formats)"
                ))
            })
    }

    /// Value-core for `DATE_BIN`: the start of the bin of `stride` that
    /// `source` falls in, bins laid out from `origin`.
    ///
    /// bean-query's `date_bin` (`query_env.py:710`), #3596:
    ///
    /// * A stride of days or weeks bins by the floor of `(source - origin)`
    ///   over the stride, so a source before the origin falls in a bin that
    ///   starts before it too.
    /// * A stride of months, quarters or years steps from the origin, one
    ///   stride at a time, until it passes the source (backwards when the
    ///   source is before the origin). Each step is `relativedelta`'s clamped
    ///   addition, so an origin on the 31st steps 2024-01-31, 2024-02-29,
    ///   2024-03-29: the bins drift to the shortest month passed, as there.
    ///   The bins are computed directly, not stepped, by
    ///   [`month_stride_bin`].
    /// * A negative stride is `NULL`, as there.
    ///
    /// Two deliberate differences (compatibility.md Q-36):
    ///
    /// * Stricter than Python: bean-query's forward loop stops on
    ///   `n >= source`, so a source exactly on a bin boundary
    ///   (`date_bin('1 month', 2024-02-01, 2024-01-01)`) is put in the bin
    ///   before it (`2024-01-01`). A bin starts on its boundary here
    ///   (`2024-02-01`), as its day strides and its own backward loop
    ///   (`n <= source`) already have it.
    /// * A zero stride is an error. bean-query raises `ZeroDivisionError`
    ///   on one (its day branch divides by the stride).
    ///
    /// The stride is an interval, a string read as `interval(str)` reads
    /// one, or rledger's integer count of days.
    pub(crate) fn date_bin_on_values(args: &[Value]) -> Result<Value, QueryError> {
        Self::require_args_count("DATE_BIN", args, 3)?;

        let out_of_range =
            || QueryError::Evaluation("DATE_BIN: resulting date out of range".to_string());
        let stride = match &args[0] {
            Value::Interval(interval) => *interval,
            Value::Integer(days) => {
                Interval::of(*days, IntervalUnit::Day).ok_or_else(out_of_range)?
            }
            Value::String(text) => date_bin_stride(text)?,
            _ => {
                return Err(QueryError::Type(
                    "DATE_BIN: first argument must be an interval, a stride string or integer days"
                        .to_string(),
                ));
            }
        };

        let Value::Date(source) = args[1] else {
            return Err(QueryError::Type(
                "DATE_BIN: second argument must be a date".to_string(),
            ));
        };
        let Value::Date(origin) = args[2] else {
            return Err(QueryError::Type(
                "DATE_BIN: third argument must be a date".to_string(),
            ));
        };

        if !stride.has_months() {
            let count = stride.days();
            if count == 0 {
                return Err(QueryError::Evaluation(
                    "DATE_BIN: stride must not be zero".to_string(),
                ));
            }
            if count < 0 {
                // bean-query: `NULL` ("FIXME: this should raise an error").
                return Ok(Value::Null);
            }
            let diff = i64::from(source.since(origin).unwrap_or_default().get_days());
            let bin = diff.div_euclid(count) * count;
            // Its own error, not `DATE_ADD`'s, for a bin outside years
            // 1 through 9999.
            return add_days(origin, bin)
                .map(Value::Date)
                .map_err(|_| out_of_range());
        }
        if stride.days() == 0 {
            let months = stride.total_months().ok_or_else(out_of_range)?;
            if months < 0 {
                // bean-query: `NULL` ("FIXME: this should raise an error").
                return Ok(Value::Null);
            }
            return month_stride_bin(months, source, origin)
                .map(Value::Date)
                .ok_or_else(out_of_range);
        }
        // Months and days together (#3602): bean-query's `origin + stride
        // <= origin` test, then its stepping, one stride at a time.
        let first = stride.add_to_date(origin).ok_or_else(out_of_range)?;
        if first <= origin {
            return Ok(Value::Null);
        }
        mixed_stride_bin(stride, source, origin).map(Value::Date)
    }
}

/// The most strides [`mixed_stride_bin`] steps from the origin, forwards or
/// back, before it gives up with an error. bean-query has no limit (it just
/// takes the time); here a query can come from an untrusted editor buffer
/// (the LSP) or web page (WASM), and a stride of a few days stepped across
/// the calendar would otherwise take millions of steps per row
/// (compatibility.md Q-36). 100,000 strides of `1 month 1 day` are more
/// than 8,000 years.
const MIXED_STRIDE_MAX_STEPS: u32 = 100_000;

/// `DATE_BIN` for a stride of months and days together
/// (`interval('1 month') + interval('1 day')`), which steps forward from
/// `origin`: bean-query's loops, a `relativedelta` addition at a time
/// (months first, clamped, then days). There is no closed form, the days
/// shifting the day of the month at every step, so the steps are capped at
/// [`MIXED_STRIDE_MAX_STEPS`]: a bin further from the origin than that is
/// an error, where bean-query steps on.
///
/// The boundary is Q-36's, as in [`month_stride_bin`]: forwards, a source
/// on a step starts that bin. A stride whose step stops advancing
/// (`1 month -29 days` takes 2024-01-30 to 2024-01-31 and then 2024-01-31
/// to itself) is an error where bean-query's loop never ends
/// (compatibility.md Q-36).
fn mixed_stride_bin(
    stride: Interval,
    source: NaiveDate,
    origin: NaiveDate,
) -> Result<NaiveDate, QueryError> {
    let out_of_range =
        || QueryError::Evaluation("DATE_BIN: resulting date out of range".to_string());
    let stalled = |at: NaiveDate| {
        QueryError::Evaluation(format!("DATE_BIN: stride {stride} does not move past {at}"))
    };
    let too_far = || {
        QueryError::Evaluation(format!(
            "DATE_BIN: stride {stride} takes more than {MIXED_STRIDE_MAX_STEPS} steps \
             from {origin} to {source}"
        ))
    };
    let back = stride.checked_neg().ok_or_else(out_of_range)?;
    let forwards = source >= origin;
    let mut bin = origin;
    // `steps` strides taken so far: `bin` is that many from the origin.
    for steps in 0..=MIXED_STRIDE_MAX_STEPS {
        if forwards {
            let next = stride.add_to_date(bin).ok_or_else(out_of_range)?;
            if next <= bin {
                return Err(stalled(bin));
            }
            if next > source {
                return Ok(bin);
            }
            if steps == MIXED_STRIDE_MAX_STEPS {
                break;
            }
            bin = next;
        } else {
            if steps == MIXED_STRIDE_MAX_STEPS {
                break;
            }
            let previous = back.add_to_date(bin).ok_or_else(out_of_range)?;
            if previous >= bin {
                return Err(stalled(bin));
            }
            if previous <= source {
                return Ok(previous);
            }
            bin = previous;
        }
    }
    Err(too_far())
}

/// A `DATE_BIN` stride string read as bean-query's `date_bin(str, ...)`
/// reads it, `interval(str)` (`'1 month'`), then rledger's own forms kept
/// from before #3593: one unit (`'month'`) and a count with any unit
/// [`IntervalUnit::parse_unit`] reads (`'2 quarters'`, `'1 Month'`), as
/// `interval()` takes them (compatibility.md Q-33).
fn date_bin_stride(text: &str) -> Result<Interval, QueryError> {
    if let Some(interval) = beanquery_interval(text)? {
        return Ok(interval);
    }
    let parts: Vec<&str> = text.split_whitespace().collect();
    let (count, unit) = match parts.as_slice() {
        [count, unit] => (
            count.parse::<i64>().map_err(|_| {
                QueryError::Type(format!("DATE_BIN: invalid stride number '{count}'"))
            })?,
            *unit,
        ),
        [unit] => (1, *unit),
        _ => {
            return Err(QueryError::Type(format!(
                "DATE_BIN: invalid stride format '{text}'"
            )));
        }
    };
    let unit = IntervalUnit::parse_unit(unit).ok_or_else(|| {
        QueryError::Type(format!(
            "DATE_BIN: unknown unit '{unit}', expected day(s), week(s), month(s), quarter(s), or year(s)"
        ))
    })?;
    Interval::of(count, unit)
        .ok_or_else(|| QueryError::Type(format!("DATE_BIN: stride out of range '{text}'")))
}

/// Days in `month` (1-12) of the proleptic Gregorian `year`.
const fn days_in_month(year: i64, month: i64) -> i64 {
    match month {
        2 if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/// The date bean-query's `date_bin` reaches after `k` steps of `stride`
/// months from `origin` (`step` +1 forwards, -1 backwards), each step a
/// clamped `relativedelta` addition: `(month index, day)`, the month index
/// being `year * 12 + month - 1`. `None` past `i64`.
///
/// Stepping clamps the day to each month passed and never restores it, so
/// the day is the origin's, lowered to the shortest month among the `k`
/// reached. That month sequence repeats every 400 years (4800 months), so
/// at most one period of it is scanned, however large `k` is.
fn stepped_month(origin: NaiveDate, stride: i64, step: i64, k: i64) -> Option<(i64, i64)> {
    let start = month_index(origin);
    let target = start.checked_add(step.checked_mul(k)?.checked_mul(stride)?)?;
    let period = 4800 / gcd(stride, 4800);
    let mut day = i64::from(origin.day());
    for j in 1..=k.min(period) {
        // `j * stride` is at most `k * stride`, which did not overflow.
        let index = start + step * j * stride;
        day = day.min(days_in_month(
            index.div_euclid(12),
            index.rem_euclid(12) + 1,
        ));
        if day == 28 {
            break;
        }
    }
    Some((target, day))
}

/// `year * 12 + month - 1`: months counted from year 0.
fn month_index(date: NaiveDate) -> i64 {
    i64::from(date.year()) * 12 + i64::from(date.month()) - 1
}

const fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// `DATE_BIN` for a positive stride of `stride` months: the last date the
/// stepping from `origin` reaches at or before `source` (forwards), or the
/// first at or before it (backwards), as bean-query's loops find it, but in
/// closed form. `None` where that date is out of range.
///
/// Stricter than Python: bean-query's forward loop tests `n >= source`,
/// which puts a source on a boundary in the bin before it; this one keeps
/// it in the bin it starts (compatibility.md Q-36).
fn month_stride_bin(stride: i64, source: NaiveDate, origin: NaiveDate) -> Option<NaiveDate> {
    let (source_index, source_day) = (month_index(source), i64::from(source.day()));
    let after = |(i, d): (i64, i64)| i > source_index || (i == source_index && d > source_day);
    // Both indices are within a few hundred thousand: no overflow below.
    let (month, day) = if source >= origin {
        // The last step not past the source.
        let k = (source_index - month_index(origin)) / stride;
        let reached = stepped_month(origin, stride, 1, k)?;
        if after(reached) {
            stepped_month(origin, stride, 1, k - 1)?
        } else {
            reached
        }
    } else {
        // The first step back at or before the source.
        let distance = month_index(origin) - source_index;
        let k = distance / stride + i64::from(distance % stride != 0);
        let reached = stepped_month(origin, stride, -1, k)?;
        if after(reached) {
            stepped_month(origin, stride, -1, k + 1)?
        } else {
            reached
        }
    };
    let year = i32::try_from(month.div_euclid(12)).ok()?;
    let month = u32::try_from(month.rem_euclid(12) + 1).ok()?;
    // Before year 1 as past 9999 (`python_date`, #3626).
    rustledger_core::naive_date(year, month, u32::try_from(day).ok()?)
        .and_then(crate::executor::types::python_date)
}

/// bean-query's `interval(str)` pattern, with the units its code takes.
///
/// Stricter than Python: bean-query's `interval()` (`query_env.py:685`ff)
/// has branches for `week`, `decade`, `century` and `millennium`, but its
/// regex, `([-+]?[0-9]+)\s+(day|month|year)s?`, admits only `day`, `month`
/// and `year`, so those branches are unreachable and `'3 weeks'` is NULL
/// there. They are read here as its branches mean them (compatibility.md
/// Q-35): a week is seven days, a decade, century and millennium 10, 100
/// and 1000 years. The plural is still an optional `s`, as that regex
/// writes it, so `centuries` and `millennia` do not match.
const BEANQUERY_INTERVAL: &str =
    r"([-+]?[0-9]+)\s+(day|week|month|year|decade|century|millennium)s?";

/// [`BEANQUERY_INTERVAL`] for `re.fullmatch`: translated by
/// [`rustledger_core::py_regex`], so `\s` is Python's `str.isspace()` and
/// `[0-9]` the ASCII digits only (`int()` would read `١`, the regex does not).
static BEANQUERY_INTERVAL_FULL: std::sync::LazyLock<regex::Regex> =
    std::sync::LazyLock::new(|| {
        let translated = rustledger_core::py_regex::translate(BEANQUERY_INTERVAL)
            .expect("bean-query's interval pattern is a valid Python regex");
        regex::Regex::new(&format!(r"\A(?:{translated})\z"))
            .expect("the translated interval pattern compiles")
    });

/// `text` read as bean-query's `interval(str)` reads it: `None` where its
/// `re.fullmatch` fails (bean-query's NULL), else the interval.
///
/// # Errors
///
/// A count past `i64`, which Python's `int` holds and rledger's interval
/// does not; no date is that many days, months or years from another.
fn beanquery_interval(text: &str) -> Result<Option<Interval>, QueryError> {
    let Some(caps) = BEANQUERY_INTERVAL_FULL.captures(text) else {
        return Ok(None);
    };
    let (Some(count), Some(unit)) = (caps.get(1), caps.get(2)) else {
        return Ok(None);
    };
    let out_of_range =
        || QueryError::Evaluation(format!("interval(): count out of range in '{text}'"));
    let count: i64 = count.as_str().parse().map_err(|_| out_of_range())?;
    let (unit, factor) = match unit.as_str() {
        "day" => (IntervalUnit::Day, 1),
        "week" => (IntervalUnit::Week, 1),
        "month" => (IntervalUnit::Month, 1),
        "year" => (IntervalUnit::Year, 1),
        "decade" => (IntervalUnit::Year, 10),
        "century" => (IntervalUnit::Year, 100),
        _ => (IntervalUnit::Year, 1000),
    };
    let count = count.checked_mul(factor).ok_or_else(out_of_range)?;
    Interval::of(count, unit).map(Some).ok_or_else(out_of_range)
}

/// Add `days` to `date`, returning a graceful error instead of panicking when
/// `days` is out of range.
///
/// `jiff::ToSpan::days` panics while *constructing* the span if the count is
/// outside jiff's representable range (≈ ±7.3M days), so the previous
/// `date.checked_add(jiff::ToSpan::days(days)).unwrap()` aborted the process on
/// a large offset. Build the span fallibly and propagate overflow as a
/// `QueryError` (beanquery raises a catchable `OverflowError` here).
fn add_days(date: NaiveDate, days: i64) -> Result<NaiveDate, QueryError> {
    let span = jiff::Span::new()
        .try_days(days)
        .map_err(|_| QueryError::Evaluation(format!("DATE_ADD: day offset {days} out of range")))?;
    // Before year 1 as past 9999 (`python_date`, #3626).
    date.checked_add(span)
        .ok()
        .and_then(crate::executor::types::python_date)
        .ok_or_else(|| {
            QueryError::Evaluation(format!(
                "DATE_ADD: resulting date out of range (adding {days} days)"
            ))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(string: &str) -> Option<String> {
        parse_flexible_date(string, 2026).map(|date| date.to_string())
    }

    /// Each expected date is `dateutil.parser.parse(string)`'s in 2026.
    #[test]
    fn a_short_year_is_the_one_nearest_today() {
        for (string, expected) in [
            ("12/31/25", "2025-12-31"),
            ("4/7/26", "2026-04-07"),
            ("04-07-26", "2026-04-07"),
            ("Dec 31 25", "2025-12-31"),
            ("31 December 25", "2025-12-31"),
            ("1/1/75", "2075-01-01"),
            ("1/1/76", "1976-01-01"),
            ("1/1/99", "1999-01-01"),
            ("2/29/24", "2024-02-29"),
        ] {
            assert_eq!(read(string).as_deref(), Some(expected), "{string}");
        }
    }

    #[test]
    fn a_year_written_in_full_is_kept() {
        for (string, expected) in [
            ("2021-07-01", "2021-07-01"),
            ("2021/07/01", "2021-07-01"),
            ("01-07-2021", "2021-01-07"),
            ("July 1 2021", "2021-07-01"),
            ("0025-12-31", "0025-12-31"),
            ("12/31/0025", "0025-12-31"),
        ] {
            assert_eq!(read(string).as_deref(), Some(expected), "{string}");
        }
    }

    #[test]
    fn a_shape_that_does_not_fit_is_refused() {
        for string in ["", "hello", "2/30/24", "13/45/24"] {
            assert_eq!(read(string), None, "{string}");
        }
    }

    /// `convertyear`'s window: 49 years ahead, 50 back.
    #[test]
    fn the_window_moves_with_the_year() {
        assert_eq!(expand_short_year(49, 2000), 2049);
        assert_eq!(expand_short_year(50, 2000), 1950);
        assert_eq!(expand_short_year(20, 2080), 2120);
        assert_eq!(expand_short_year(30, 2080), 2030);
    }
}
