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
                    .map_or(Value::Null, |unit| Value::Interval(Interval::new(1, unit))))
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
                Ok(Value::Interval(Interval::new(count, unit)))
            }
            _ => Err(QueryError::InvalidArguments(
                "INTERVAL".to_string(),
                "expected 1 or 2 arguments".to_string(),
            )),
        }
    }

    /// Value-core for `DATE` function (construct a date).
    pub(crate) fn date_construct_on_values(args: &[Value]) -> Result<Value, QueryError> {
        match args.len() {
            1 => {
                // DATE(string) - parse ISO date
                let val = args[0].clone();
                match val {
                    Value::String(s) => s
                        .parse::<NaiveDate>()
                        .map(Value::Date)
                        .map_err(|_| QueryError::Type(format!("DATE: cannot parse '{s}' as date"))),
                    Value::Date(d) => Ok(Value::Date(d)),
                    _ => Err(QueryError::Type(
                        "DATE: argument must be a string or date".to_string(),
                    )),
                }
            }
            3 => {
                // DATE(year, month, day)
                let year = match args[0].clone() {
                    Value::Integer(i) => i32::try_from(i)
                        .map_err(|_| QueryError::Type("DATE: year out of range".to_string()))?,
                    Value::Number(n) => {
                        use rust_decimal::prelude::ToPrimitive;
                        n.to_i32().ok_or_else(|| {
                            QueryError::Type("DATE: year must be an integer".to_string())
                        })?
                    }
                    _ => {
                        return Err(QueryError::Type(
                            "DATE: year must be an integer".to_string(),
                        ));
                    }
                };
                let month = match args[1].clone() {
                    Value::Integer(i) => u32::try_from(i).map_err(|_| {
                        QueryError::Type("DATE: month must be a non-negative integer".to_string())
                    })?,
                    Value::Number(n) => {
                        use rust_decimal::prelude::ToPrimitive;
                        n.to_u32().ok_or_else(|| {
                            QueryError::Type("DATE: month must be an integer".to_string())
                        })?
                    }
                    _ => {
                        return Err(QueryError::Type(
                            "DATE: month must be an integer".to_string(),
                        ));
                    }
                };
                let day = match args[2].clone() {
                    Value::Integer(i) => u32::try_from(i).map_err(|_| {
                        QueryError::Type("DATE: day must be a non-negative integer".to_string())
                    })?,
                    Value::Number(n) => {
                        use rust_decimal::prelude::ToPrimitive;
                        n.to_u32().ok_or_else(|| {
                            QueryError::Type("DATE: day must be an integer".to_string())
                        })?
                    }
                    _ => return Err(QueryError::Type("DATE: day must be an integer".to_string())),
                };
                rustledger_core::naive_date(year, month, day)
                    .map(Value::Date)
                    .ok_or_else(|| {
                        QueryError::Type(format!("DATE: invalid date {year}-{month}-{day}"))
                    })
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
            return jiff::fmt::strtime::parse(&format, &string)
                .and_then(|tm| tm.to_date())
                .map(Value::Date)
                .map_err(|e| {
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
        parse_flexible_date(&string, this_year)
            .map(Value::Date)
            .ok_or_else(|| {
                QueryError::Type(format!(
                    "PARSE_DATE: cannot parse '{string}' (one-arg parse_date covers ISO/numeric/month-name formats)"
                ))
            })
    }

    /// Value-core for `DATE_BIN` function (bin dates into buckets).
    pub(crate) fn date_bin_on_values(args: &[Value]) -> Result<Value, QueryError> {
        Self::require_args_count("DATE_BIN", args, 3)?;

        let stride = match args[0].clone() {
            Value::String(s) => s,
            Value::Integer(days) => format!("{days} days"),
            // bean-query's `date_bin(relativedelta, date, date)`: an
            // `interval()` reads as the stride its cell text spells (#3593).
            Value::Interval(interval) => interval.to_string(),
            _ => {
                return Err(QueryError::Type(
                    "DATE_BIN: first argument must be an interval, a stride string or integer days"
                        .to_string(),
                ));
            }
        };

        let source = match args[1].clone() {
            Value::Date(d) => d,
            _ => {
                return Err(QueryError::Type(
                    "DATE_BIN: second argument must be a date".to_string(),
                ));
            }
        };

        let origin = match args[2].clone() {
            Value::Date(d) => d,
            _ => {
                return Err(QueryError::Type(
                    "DATE_BIN: third argument must be a date".to_string(),
                ));
            }
        };

        // Parse stride string
        let stride_lower = stride.to_lowercase();
        let parts: Vec<&str> = stride_lower.split_whitespace().collect();

        let (amount, unit) = match parts.as_slice() {
            [num, unit] => {
                let n: i64 = num.parse().map_err(|_| {
                    QueryError::Type(format!("DATE_BIN: invalid stride number '{num}'"))
                })?;
                (n, *unit)
            }
            [unit] => (1, *unit),
            _ => {
                return Err(QueryError::Type(format!(
                    "DATE_BIN: invalid stride format '{stride}'"
                )));
            }
        };

        // A non-positive stride amount would divide-by-zero in the bucket math
        // below; reject it rather than panic (reachable now via eager #postings).
        if amount <= 0 {
            return Err(QueryError::Type(format!(
                "DATE_BIN: stride amount must be positive, got {amount}"
            )));
        }

        // Calculate days from origin to source
        let days_diff = i64::from(source.since(origin).unwrap_or_default().get_days());

        let sy = i32::from(source.year());
        let sm = i32::from(source.month());
        let oy = i32::from(origin.year());
        let om = i32::from(origin.month());
        let od = origin.day() as u32;
        let amt = i32::try_from(amount)
            .map_err(|_| QueryError::Type("DATE_BIN: stride amount too large".to_string()))?;

        // Calculate binned date based on unit
        let binned = match unit.trim_end_matches('s') {
            "day" => {
                let bucket = days_diff / amount;
                add_days(origin, bucket * amount)?
            }
            "week" => {
                let days_per_stride = amount * 7;
                let bucket = days_diff / days_per_stride;
                add_days(origin, bucket * days_per_stride)?
            }
            "month" => {
                let months_diff = (sy - oy) * 12 + sm - om;
                let bucket = months_diff / amt;
                let total_months = om - 1 + bucket * amt;
                let year = oy + total_months / 12;
                let month = (total_months % 12 + 1) as u32;
                rustledger_core::naive_date(year, month, 1).unwrap_or(origin)
            }
            "quarter" => {
                let months_diff = (sy - oy) * 12 + sm - om;
                let quarters = months_diff / (3 * amt);
                let total_months = om - 1 + quarters * 3 * amt;
                let year = oy + total_months / 12;
                let month = (total_months % 12 + 1) as u32;
                rustledger_core::naive_date(year, month, 1).unwrap_or(origin)
            }
            "year" => {
                let years_diff = sy - oy;
                let bucket = years_diff / amt;
                let year = oy + bucket * amt;
                rustledger_core::naive_date(year, om as u32, od).unwrap_or(origin)
            }
            _ => {
                return Err(QueryError::Type(format!(
                    "DATE_BIN: unknown unit '{unit}', expected day(s), week(s), month(s), quarter(s), or year(s)"
                )));
            }
        };

        Ok(Value::Date(binned))
    }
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
    Ok(Some(Interval::new(count, unit)))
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
    date.checked_add(span).map_err(|_| {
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
