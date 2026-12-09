//! Shared helper functions for formatting.

use crate::MetaValue;

/// Format a metadata value.
pub fn format_meta_value(value: &MetaValue, config: &super::FormatConfig) -> String {
    match value {
        MetaValue::String(s) => format!("\"{}\"", escape_string(s)),
        MetaValue::Account(a) => a.to_string(),
        MetaValue::Currency(c) => c.to_string(),
        MetaValue::Tag(t) => format!("#{t}"),
        MetaValue::Link(l) => format!("^{l}"),
        MetaValue::Date(d) => d.to_string(),
        // Bare numbers have no currency to look precision up under —
        // they keep their own scale (same rule as interpolation
        // targets in posting rendering, #1766).
        MetaValue::Number(n) => n.to_string(),
        MetaValue::Amount(a) => super::format_amount_with(a, config),
        MetaValue::Bool(b) => if *b { "TRUE" } else { "FALSE" }.to_string(),
        MetaValue::None => String::new(),
        MetaValue::Int(i) => i.to_string(),
    }
}

/// Append a `custom` directive's values to `out`, each after one space, with
/// `render` writing each value's text.
///
/// beancount's grammar reads a custom value list with `number_expr`, so a
/// negative number written straight after a number is a SUBTRACTION, not a
/// second value. Under beancount 3.2.3:
///
/// ```text
///   custom "" 0 -1        ->  [-1]                 one value, 0 - 1
///   custom "" 0 -1 USD    ->  [-1 USD]             one value
///   custom "" 0 (-1)      ->  [0, -1]
///   custom "" 0 (-1) USD  ->  [0, -1 USD]
///   custom "" 1 USD -1    ->  [1 USD, -1]          a currency ends the expression
/// ```
///
/// rustledger's parser reads all five the same way. So a negative number or
/// amount that follows a bare number (`Number`/`Int`) has its number
/// parenthesized, `(-1)` / `(-1) USD`, the one form both parsers read back as
/// the same two values. Nothing else ends in a bare number: an amount ends in
/// its currency, and a date is not a `number_expr`. A `None` value renders
/// nothing in the ledger formatter, so it does not separate the two either.
///
/// The one implementation behind every custom-value printer (the ledger
/// formatter's `format_custom_lines` and `Custom`'s `Display`).
pub fn push_custom_values(
    out: &mut String,
    values: &[MetaValue],
    mut render: impl FnMut(&MetaValue) -> String,
) {
    let mut after_number = false;
    for value in values {
        let text = render(value);
        // The text, not the sign: a signed zero renders `-0.00` and merges
        // just the same.
        let negative = matches!(
            value,
            MetaValue::Number(_) | MetaValue::Int(_) | MetaValue::Amount(_)
        ) && text.starts_with('-');
        out.push(' ');
        if after_number && negative {
            // The number is the text up to the first blank: the whole of a
            // bare number, the part before the currency of an amount.
            let end = text.find(' ').unwrap_or(text.len());
            out.push('(');
            out.push_str(&text[..end]);
            out.push(')');
            out.push_str(&text[end..]);
        } else {
            out.push_str(&text);
        }
        if !matches!(value, MetaValue::None) {
            after_number = matches!(value, MetaValue::Number(_) | MetaValue::Int(_));
        }
    }
}

/// Whether a currency (or flag) `text` is a lone capital letter, beancount's
/// `CAPITAL`.
///
/// Beancount's lexer reads a lone capital as a token only before a space, a
/// tab or a `\n` (`[A-Z]/[ \t\n]`). Glued to anything else it starts an
/// invalid token that runs to the next blank: `{1 G}` holds `G}`, `G,H`
/// holds `G,H`, and `G\r\n` holds `G\r`. So every printer that writes ledger
/// text follows such a currency with a blank before `,`, `}` or a CRLF:
/// `{1 G }`, `{1 G , 2024-01-01}`, `open A G ,H`.
///
/// The one definition: rustledger-parser's lexer (its
/// `is_lone_capital_text`) reads lone capitals through it, so the printers
/// and the lexer cannot disagree on which text is one.
#[must_use]
pub const fn is_lone_capital(text: &str) -> bool {
    matches!(text.as_bytes(), [b'A'..=b'Z'])
}

/// Escape a string for CSV output (RFC-4180 style).
///
/// Values containing a comma, double quote, or line feed (`\n` — carriage
/// returns do NOT trigger quoting, matching the prior copies
/// byte-for-byte) are wrapped in double quotes with inner quotes doubled;
/// everything else passes through unchanged.
///
/// The single implementation behind every CSV surface (`rledger report
/// --format csv`, BQL CSV output) — these previously carried byte-identical
/// private copies.
#[must_use]
pub fn escape_csv(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    push_escaped_csv(s, &mut out);
    out
}

/// Append `s` to `out` escaped as [`escape_csv`] escapes it, without
/// allocating: for a writer that assembles a CSV row in one buffer.
/// [`escape_csv`] is implemented through it, so the two cannot drift.
pub fn push_escaped_csv(s: &str, out: &mut String) {
    // Bytes, not chars: the three are ASCII, so no byte of a multi-byte
    // character can be mistaken for one, and the scan skips UTF-8 decoding.
    if !s.bytes().any(|b| matches!(b, b',' | b'"' | b'\n')) {
        out.push_str(s);
        return;
    }
    out.push('"');
    for (i, part) in s.split('"').enumerate() {
        if i > 0 {
            out.push_str("\"\"");
        }
        out.push_str(part);
    }
    out.push('"');
}

/// Whether `c` can change how the text around it is shown.
///
/// That is a control character (C0, DEL, C1), a bidirectional embedding,
/// override or isolate (U+202A–U+202E, U+2066–U+2069), or a Unicode line or
/// paragraph separator (U+2028, U+2029).
///
/// The one definition behind every surface that keeps such characters off a
/// reader's terminal: `rustledger_plugin::untrusted` escapes them as
/// `\u{..}` on human-readable output, [`escape_json`] as `\uXXXX` (#2538).
#[must_use]
pub const fn is_display_unsafe(c: char) -> bool {
    c.is_control()
        || matches!(c, '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}' | '\u{2028}' | '\u{2029}')
}

/// Escape a string as a JSON string body (RFC 8259).
///
/// Handles the required escapes (`"`, `\`, and every C0 control character —
/// `\n`/`\t`/`\r`/`\b`/`\f` by name, the rest as `\uXXXX`), so the result is
/// always valid between JSON double quotes. DEL, the C1 controls, and the
/// other characters [`is_display_unsafe`] names are escaped as `\uXXXX` too:
/// JSON allows them raw, but raw they reach the terminal of whoever reads
/// the output (#2538), and escaped they decode to the same string. Unlike [`escape_string`] (which
/// targets beancount source and leaves control bytes other than `\n`/`\t`/`\r`
/// raw), this never emits a bare control character — use it for JSON egress of
/// user-controlled text (e.g. metadata-derived labels), which may carry an
/// arbitrary control byte the parser preserved.
#[must_use]
pub fn escape_json(s: &str) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if is_display_unsafe(c) => {
                // Every such character is in the Basic Multilingual Plane, so
                // one `\uXXXX` holds it.
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

/// Escape a string for output (handle quotes and backslashes).
pub fn escape_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            // The parser decodes `\t`/`\r` into literal tab/CR, so re-escape
            // them here rather than emitting raw control bytes inside quotes
            // (hostile to terminals/logs, and not round-trippable).
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            _ => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{escape_json, escape_string};

    #[test]
    fn escape_json_produces_valid_json_for_control_chars() {
        // The named escapes.
        assert_eq!(escape_json("a\"\\b"), "a\\\"\\\\b");
        assert_eq!(escape_json("x\ny\tz\r"), "x\\ny\\tz\\r");
        assert_eq!(escape_json("\u{08}\u{0c}"), "\\b\\f");
        // Other C0 control chars must become \uXXXX (escape_string leaves these
        // raw, which is invalid JSON) — this is the bug escape_json fixes.
        assert_eq!(escape_json("A\u{1b}B"), "A\\u001bB");
        assert_eq!(escape_json("\u{00}"), "\\u0000");
        // DEL, C1, bidi controls and line separators too (#2538): legal raw
        // in JSON, but a terminal acts on them.
        assert_eq!(
            escape_json("a\u{7f}b\u{9b}c\u{202e}d\u{2028}"),
            "a\\u007fb\\u009bc\\u202ed\\u2028"
        );
        // Plain text (incl. non-control unicode) is untouched.
        assert_eq!(escape_json("投資 123"), "投資 123");
    }

    #[test]
    fn escapes_quote_backslash_and_controls() {
        assert_eq!(escape_string("a\"b"), "a\\\"b");
        assert_eq!(escape_string("a\\b"), "a\\\\b");
        assert_eq!(escape_string("a\nb"), "a\\nb");
        // The parser decodes `\t`/`\r` to literal tab/CR; Display must re-escape
        // them rather than emit raw control bytes inside the quotes.
        assert_eq!(escape_string("a\tb"), "a\\tb");
        assert_eq!(escape_string("a\rb"), "a\\rb");
    }

    #[test]
    fn leaves_plain_text_untouched() {
        assert_eq!(escape_string("plain text 123"), "plain text 123");
    }
}
