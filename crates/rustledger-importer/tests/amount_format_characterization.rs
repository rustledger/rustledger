//! Characterization of CSV amount parsing and formatting (#3295).
//!
//! Pins what `CsvConfig::compile_amount_format` + `AmountFormat::parse` /
//! `AmountFormat::apply` do for every locale, `amount_format` pattern and
//! cell shape users put in `importers.toml`, so a change to the number
//! formatting dependency (`format_num_pattern`) shows up as a reviewed
//! snapshot diff instead of a silent change in imported amounts.
//!
//! One snapshot line per case: `locale | pattern | input => result`, where
//! the result is the parsed `Decimal` (its `Display`, so the scale shows) or
//! `ERR(<root cause>)`.

use format_num_pattern::Locale;
use rust_decimal::Decimal;
use rustledger_importer::config::CsvConfig;
use std::fmt::Write as _;
use std::str::FromStr;

/// Locales the importer is configured with in docs, tests and the issue
/// tracker, plus the ones with unusual separators (apostrophe, narrow NBSP,
/// Indian grouping).
const LOCALES: &[&str] = &[
    "POSIX", "en_US", "en_GB", "en_IN", "de_DE", "de_CH", "fr_FR", "fr_CH", "da_DK", "nl_NL",
    "it_IT", "es_ES", "pt_BR", "sv_SE", "nb_NO", "pl_PL", "ru_RU", "ja_JP",
];

/// Locales crossed with `amount_format` patterns. `None` is the
/// `amount_format`-without-locale arm of `compile_amount_format`.
const FORMAT_LOCALES: &[Option<&str>] = &[
    None,
    Some("POSIX"),
    Some("en_US"),
    Some("de_DE"),
    Some("de_CH"),
    Some("fr_FR"),
    Some("en_IN"),
];

/// `amount_format` patterns: the documented `#.##0,00`, the importer's own
/// `0,0,0,0.0` test pattern, the usual grouped / ungrouped money shapes,
/// sign and currency positions, and invalid patterns.
const PATTERNS: &[&str] = &[
    "#,##0.00",
    "###,##0.00",
    "#,###,##0.00",
    "####0.00",
    "0.00",
    "0,0,0,0.0",
    "#.##0,00",
    "-#,##0.00",
    "$#,##0.00",
    "#,##0.00$",
    "#,##0.00\\",
    "abc",
    "",
];

/// CSV cells: plain, grouped with every separator in use, decimal comma,
/// every negative convention the importer supports, currency symbols before
/// and after, more and fewer decimals than a pattern, fixed-width padded
/// cells, very long numbers, and junk.
const INPUTS: &[&str] = &[
    "1234.56",
    "1,234.56",
    "1.234,56",
    "1 234,56",
    "1'234.56",
    "1\u{2019}234.56",
    "1\u{202F}234,56",
    "1\u{A0}234,56",
    "12,34,567.89",
    "-1,234.56",
    "(1,234.56)",
    "1,234.56-",
    "-1.234,56",
    "\u{2212}1.234,56",
    "$1,234.56",
    "1.234,56 \u{20AC}",
    "\u{20AC} -1.234,56",
    "CHF 1'234.50",
    "\u{20B9}1,23,456.78",
    "0.01",
    "0,01",
    "0.00",
    "5",
    "5.",
    ".5",
    ",5",
    "5.00",
    "5,00",
    "    5.00",
    "  1,234.56",
    " -1,234.56",
    "1,234.5",
    "1,234",
    "1,234.567",
    "12,345.67",
    "1e3",
    "1E-2",
    "1.2.3",
    "1,2,3",
    "1,2,3,4.0",
    "5.00 DR",
    "5,00 CR",
    "100 XDR",
    "--5",
    "-50.00-",
    "9999999999999999999999999999",
    "99999999999999999999999999999999999999999",
    "0.00000000000000000000000000001",
    "",
    "   ",
    "abc",
    "N/A",
];

/// Values run through `AmountFormat::apply` (the formatting path).
const VALUES: &[&str] = &[
    "0",
    "0.01",
    "-0.01",
    "5",
    "1234.56",
    "-1234.56",
    "1234567.891",
    "100000000000000000000",
    "0.0000001",
    "79228162514264337593543950335",
    "-79228162514264337593543950335",
];

fn compile(
    locale: Option<&str>,
    pattern: Option<&str>,
) -> Result<rustledger_importer::config::AmountFormat, String> {
    let config = CsvConfig {
        amount_locale: locale.map(|l| Locale::from_str(l).expect("known locale")),
        amount_format: pattern.map(str::to_string),
        ..CsvConfig::default()
    };
    config
        .compile_amount_format()
        .map_err(|e| format!("{:#}", e))
}

fn parse_result(format: &rustledger_importer::config::AmountFormat, input: &str) -> String {
    match format.parse(input) {
        Ok(v) => v.to_string(),
        Err(e) => format!("ERR({})", e.root_cause()),
    }
}

fn label(locale: Option<&str>) -> &str {
    locale.unwrap_or("-")
}

#[test]
fn test_amount_parse_with_locale_symbols() {
    let mut out = String::new();
    for &locale in LOCALES {
        let format = compile(Some(locale), None).expect("symbols never fail");
        for &input in INPUTS {
            let _ = writeln!(
                out,
                "{locale} | {input:?} => {}",
                parse_result(&format, input)
            );
        }
    }
    insta::assert_snapshot!(out);
}

#[test]
fn test_amount_parse_with_format_pattern() {
    let mut out = String::new();
    for &pattern in PATTERNS {
        for &locale in FORMAT_LOCALES {
            match compile(locale, Some(pattern)) {
                Err(e) => {
                    let _ = writeln!(out, "{} | {pattern:?} => COMPILE ERR({e})", label(locale));
                }
                Ok(format) => {
                    for &input in INPUTS {
                        let _ = writeln!(
                            out,
                            "{} | {pattern:?} | {input:?} => {}",
                            label(locale),
                            parse_result(&format, input)
                        );
                    }
                }
            }
        }
    }
    insta::assert_snapshot!(out);
}

#[test]
fn test_amount_apply_formatting() {
    let mut out = String::new();
    let mut cases: Vec<(Option<&str>, Option<&str>)> =
        LOCALES.iter().map(|l| (Some(*l), None)).collect();
    for &pattern in PATTERNS {
        for &locale in FORMAT_LOCALES {
            cases.push((locale, Some(pattern)));
        }
    }
    for (locale, pattern) in cases {
        let Ok(format) = compile(locale, pattern) else {
            continue;
        };
        for &value in VALUES {
            let value = Decimal::from_str(value).expect("valid decimal");
            let rendered = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                format.apply(value).to_string()
            }))
            .map_or_else(|_| "PANIC".to_string(), |s| format!("{s:?}"));
            let _ = writeln!(
                out,
                "{} | {:?} | {value} => {rendered}",
                label(locale),
                pattern.unwrap_or("-"),
            );
        }
    }
    insta::assert_snapshot!(out);
}
