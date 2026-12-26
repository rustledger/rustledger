//! Strict RFC 3339 instants: the one reading of the `time` / `end_time`
//! metadata convention (`docs/guides/importing.md`, "Time of day").
//!
//! The CSV importer reads `date_format = "rfc3339"` cells with it, and a
//! consumer that checks `time` metadata reads the value with it, so a string
//! one accepts the other cannot reject.

use std::fmt;

use jiff::Timestamp;

/// Why [`parse_rfc3339_instant`] rejected a value.
#[derive(Debug)]
pub enum Rfc3339Error {
    /// The text is not shaped as an RFC 3339 date-time with an offset.
    Shape,
    /// The shape is right but the date, time or instant is not valid
    /// (`2024-02-30`, `25:00:00`, more than nine fraction digits, …).
    Invalid(jiff::Error),
}

impl fmt::Display for Rfc3339Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape => f.write_str(
                "not an RFC 3339 date-time with an offset (`2024-01-15T09:31:07+01:00`)",
            ),
            Self::Invalid(e) => fmt::Display::fmt(e, f),
        }
    }
}

impl std::error::Error for Rfc3339Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Shape => None,
            Self::Invalid(e) => Some(e),
        }
    }
}

/// Read a strict RFC 3339 date-time with an offset as an instant.
///
/// Accepted: `YYYY-MM-DD`, `T` or `t`, `hh:mm:ss`, an optional `.` and one or
/// more digits, then `Z`, `z` or `±hh:mm` with hours up to 23
/// (`2024-01-15T09:31:07Z`, `2024-01-15t09:31:07.5-05:00`,
/// `2024-01-15T09:31:07+23:59`).
///
/// `jiff` alone is too lax for this: it also reads forms RFC 3339 does not
/// (no seconds, a `[zone]` annotation such as RFC 9557's
/// `[America/New_York]`, comma fractions, `+0100`, `+01`, compact forms like
/// `20240115T093107Z`). So the shape is checked first, on bytes (never
/// indexing past the end or into a char), and `jiff` then judges the date,
/// time and instant.
///
/// A leap second (`23:59:60`) is accepted, and the instant returned is the
/// second before it (`23:59:59`), as `jiff` clamps it; the source text is the
/// caller's to keep if it needs the `:60`.
///
/// # Errors
///
/// [`Rfc3339Error::Shape`] if the text is not shaped as above;
/// [`Rfc3339Error::Invalid`] if it is but `jiff` rejects the date, time or
/// instant (`2024-02-30T09:31:07Z`, more than nine fraction digits).
pub fn parse_rfc3339_instant(value: &str) -> Result<Timestamp, Rfc3339Error> {
    if !is_rfc3339_shape(value) {
        return Err(Rfc3339Error::Shape);
    }
    value.parse().map_err(Rfc3339Error::Invalid)
}

fn is_rfc3339_shape(value: &str) -> bool {
    let b = value.as_bytes();
    let digits =
        |r: std::ops::Range<usize>| b.get(r).is_some_and(|s| s.iter().all(u8::is_ascii_digit));
    let at = |i: usize, c: &[u8]| b.get(i).is_some_and(|x| c.contains(x));
    if !(digits(0..4)
        && at(4, b"-")
        && digits(5..7)
        && at(7, b"-")
        && digits(8..10)
        && at(10, b"Tt")
        && digits(11..13)
        && at(13, b":")
        && digits(14..16)
        && at(16, b":")
        && digits(17..19))
    {
        return false;
    }
    let mut i = 19;
    if at(i, b".") {
        i += 1;
        let start = i;
        while digits(i..i + 1) {
            i += 1;
        }
        if i == start {
            return false;
        }
    }
    match b.get(i..) {
        Some(b"Z" | b"z") => true,
        Some(o) if o.len() == 6 && matches!(o[0], b'+' | b'-') && o[3] == b':' => {
            digits(i + 1..i + 3)
                && digits(i + 4..i + 6)
                && o[1..3] <= b"23"[..]
                && o[4..6] <= b"59"[..]
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn instant(s: &str) -> String {
        parse_rfc3339_instant(s)
            .unwrap_or_else(|e| panic!("{s}: {e}"))
            .to_string()
    }

    #[test]
    fn test_parse_rfc3339_instant_accepts_strict_forms() {
        assert_eq!(instant("2024-01-15T09:31:07Z"), "2024-01-15T09:31:07Z");
        assert_eq!(instant("2024-01-15t09:31:07z"), "2024-01-15T09:31:07Z");
        assert_eq!(instant("2024-01-15T09:31:07+01:00"), "2024-01-15T08:31:07Z");
        assert_eq!(
            instant("2024-01-15T09:31:07.123456789-05:00"),
            "2024-01-15T14:31:07.123456789Z"
        );
        assert_eq!(instant("2024-01-15T09:31:07.5Z"), "2024-01-15T09:31:07.5Z");
        assert_eq!(instant("2024-01-15T09:31:07+23:59"), "2024-01-14T09:32:07Z");
        assert_eq!(instant("2024-01-15T09:31:07-00:00"), "2024-01-15T09:31:07Z");
    }

    #[test]
    fn test_parse_rfc3339_instant_leap_second_is_clamped() {
        assert_eq!(instant("2016-12-31T23:59:60Z"), "2016-12-31T23:59:59Z");
    }

    #[test]
    fn test_parse_rfc3339_instant_rejects_shapes_jiff_would_take() {
        for bad in [
            "2024-01-15T09:31:07+01:00[America/New_York]",
            "2024-01-15T09:31:07Z[!Europe/Paris]",
            "20240115T093107Z",
            "2024-01-15T09:31:07+0100",
            "2024-01-15T09:31:07+01",
            "2024-01-15T09:31Z",
            "2024-01-15T09:31:07,5Z",
            "2024-01-15 09:31:07Z",
            "2024-01-15T09:31:07.Z",
            "2024-01-15T09:31:07+24:00",
            "2024-01-15T09:31:07+01:60",
            "2024-01-15T09:31:07",
            "2024-01-15",
            "+01:00",
            "",
            "2024-01-15T09:31:07Zé",
            "é024-01-15T09:31:07Z",
        ] {
            assert!(
                matches!(parse_rfc3339_instant(bad), Err(Rfc3339Error::Shape)),
                "{bad}"
            );
        }
    }

    #[test]
    fn test_parse_rfc3339_instant_rejects_invalid_values() {
        for bad in [
            "2024-02-30T09:31:07Z",
            "2024-13-01T09:31:07Z",
            "2024-01-15T25:31:07Z",
            "2024-01-15T09:61:07Z",
            "2024-01-15T09:31:07.1234567890Z",
        ] {
            assert!(
                matches!(parse_rfc3339_instant(bad), Err(Rfc3339Error::Invalid(_))),
                "{bad}"
            );
        }
    }

    #[test]
    fn test_parse_rfc3339_instant_shape_error_message() {
        assert_eq!(
            parse_rfc3339_instant("2024-01-15").unwrap_err().to_string(),
            "not an RFC 3339 date-time with an offset (`2024-01-15T09:31:07+01:00`)"
        );
    }
}
