//! Command implementations for CLI tools.
//!
//! Each module contains the full implementation for a command,
//! which can be invoked by thin wrapper binaries.

pub mod add_cmd;
pub mod check;
pub mod compat;
pub mod completions;
pub mod config_cmd;
pub mod doctor;
pub mod explain;
pub mod extract_cmd;
pub mod format;
pub mod lint;
pub mod loadcache;
pub mod messages;
pub mod price;
pub mod price_cmd;
pub mod query;
pub mod report_cmd;
pub mod restructure;
pub mod settle;
pub(crate) mod swap;
pub mod verify;

/// The file a command was given to read does not exist.
///
/// Every command reports it the same way, `file not found: <path>`, and
/// `rledger` exits 2 for it whatever the command, the code for a command that
/// could not run on its input (`docs/commands/index.md`). Before #3240 the
/// code was each command's own error code, so `check` and `format` exited 2
/// and `query`, `report`, `doctor` and `price` exited 1.
#[derive(Debug)]
pub struct InputNotFound(pub std::path::PathBuf);

impl InputNotFound {
    /// The exit code `rledger` gives this error.
    pub const EXIT_CODE: u8 = 2;

    /// `Ok` if `path` exists, else this error for it.
    ///
    /// # Errors
    ///
    /// [`InputNotFound`] when `path` does not exist.
    pub fn check(path: &std::path::Path) -> Result<(), Self> {
        if path.exists() {
            Ok(())
        } else {
            Err(Self(path.to_path_buf()))
        }
    }

    /// Whether `error`, or anything in its chain, is this error.
    #[must_use]
    pub fn is_in(error: &anyhow::Error) -> bool {
        error.chain().any(<dyn std::error::Error>::is::<Self>)
    }
}

impl std::fmt::Display for InputNotFound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "file not found: {}", self.0.display())
    }
}

impl std::error::Error for InputNotFound {}

/// `value` as pretty-printed JSON, with DEL, the C1 controls, and the other
/// characters [`rustledger_core::format::is_display_unsafe`] names escaped as
/// `\uXXXX` (#2538).
///
/// `serde_json` escapes only what JSON requires (`"`, `\` and C0), so a
/// ledger string carrying a C1 control or a bidi override would otherwise
/// reach the terminal of whoever reads the output raw. Escaped, it decodes
/// to the same string: the output stays faithful data.
pub(crate) fn to_json_pretty<T: serde::Serialize + ?Sized>(
    value: &T,
) -> serde_json::Result<String> {
    let mut buf = Vec::with_capacity(128);
    serialize_json_pretty(&mut buf, value)?;
    String::from_utf8(buf).map_err(<serde_json::Error as serde::ser::Error>::custom)
}

/// [`to_json_pretty`]'s output written straight to `writer`, byte for byte,
/// without building the document in memory first.
///
/// What a surface whose JSON can be large should use: `to_json_pretty` holds
/// the whole document as one `String` (and its caller usually a
/// `serde_json::Value` tree several times that size) before the first byte is
/// written. A query's running `balance` column over a lot-heavy account is
/// quadratic in the ledger, and its JSON ran out of memory where the same
/// query's text and CSV streamed out (#3261). Write the trailing newline
/// yourself, as `writeln!(w, "{}", to_json_pretty(..)?)` did.
///
/// # Errors
///
/// An I/O error from `writer` (a broken pipe keeps its
/// [`std::io::ErrorKind`]), or a serialization error from `value`.
pub(crate) fn write_json_pretty<W: std::io::Write, T: serde::Serialize + ?Sized>(
    writer: &mut W,
    value: &T,
) -> std::io::Result<()> {
    // `serde_json` writes in small pieces, a few per line of pretty output.
    // Buffered here, so a caller holding a line-buffered stdout does not pay
    // a `write` per line where it used to make one for the whole document.
    let mut buffered = std::io::BufWriter::with_capacity(64 * 1024, writer);
    serialize_json_pretty(&mut buffered, value).map_err(std::io::Error::from)?;
    std::io::Write::flush(&mut buffered)
}

/// The one serializer behind [`to_json_pretty`] and [`write_json_pretty`].
fn serialize_json_pretty<W: std::io::Write, T: serde::Serialize + ?Sized>(
    writer: W,
    value: &T,
) -> serde_json::Result<()> {
    let mut ser = serde_json::Serializer::with_formatter(
        writer,
        DisplaySafeFormatter(serde_json::ser::PrettyFormatter::new()),
    );
    value.serialize(&mut ser)
}

/// Whether `c`, inside a JSON string, is written as `\uXXXX` rather than raw.
///
/// A raw C0 character in `serde_json`'s output is the pretty-printer's own
/// line break (it escapes every C0 inside a string), and outside strings JSON
/// is ASCII, so what is left to escape is inside a string.
const fn needs_display_escape(c: char) -> bool {
    c >= '\u{7f}' && rustledger_core::format::is_display_unsafe(c)
}

/// Write `c`, a [`needs_display_escape`] character, as its `\uXXXX` escape.
fn push_display_escape(out: &mut String, c: char) {
    use std::fmt::Write as _;
    // Every such character is in the Basic Multilingual Plane. Writing to a
    // `String` cannot fail.
    let _ = write!(out, "\\u{:04x}", u32::from(c));
}

/// `serde_json`'s pretty printer, with every string fragment passed through
/// the display-unsafe escaping of [`escape_display_unsafe_in_json`] as it is
/// written, so the streamed output is the one `to_json_pretty` produced by
/// escaping the finished string (#2538).
///
/// `serde_json` hands every unescaped run of a string or key to
/// `write_string_fragment`; the characters it escapes itself (`"`, `\`, C0)
/// go through `write_char_escape` and never reach it. Everything else is
/// [`serde_json::ser::PrettyFormatter`]'s, which overrides exactly the
/// methods delegated here.
struct DisplaySafeFormatter<'a>(serde_json::ser::PrettyFormatter<'a>);

impl serde_json::ser::Formatter for DisplaySafeFormatter<'_> {
    fn write_string_fragment<W: ?Sized + std::io::Write>(
        &mut self,
        writer: &mut W,
        fragment: &str,
    ) -> std::io::Result<()> {
        // Every character `needs_display_escape` names is DEL (0x7f) or above,
        // so a fragment of bytes below it (all of an ordinary ledger's) is
        // written as it is. Not `is_ascii`: DEL is ASCII.
        if fragment.bytes().all(|b| b < 0x7f) || !fragment.chars().any(needs_display_escape) {
            return writer.write_all(fragment.as_bytes());
        }
        let mut escaped = String::with_capacity(fragment.len() + 16);
        for c in fragment.chars() {
            if needs_display_escape(c) {
                push_display_escape(&mut escaped, c);
            } else {
                escaped.push(c);
            }
        }
        writer.write_all(escaped.as_bytes())
    }

    fn begin_array<W: ?Sized + std::io::Write>(&mut self, writer: &mut W) -> std::io::Result<()> {
        self.0.begin_array(writer)
    }

    fn end_array<W: ?Sized + std::io::Write>(&mut self, writer: &mut W) -> std::io::Result<()> {
        self.0.end_array(writer)
    }

    fn begin_array_value<W: ?Sized + std::io::Write>(
        &mut self,
        writer: &mut W,
        first: bool,
    ) -> std::io::Result<()> {
        self.0.begin_array_value(writer, first)
    }

    fn end_array_value<W: ?Sized + std::io::Write>(
        &mut self,
        writer: &mut W,
    ) -> std::io::Result<()> {
        self.0.end_array_value(writer)
    }

    fn begin_object<W: ?Sized + std::io::Write>(&mut self, writer: &mut W) -> std::io::Result<()> {
        self.0.begin_object(writer)
    }

    fn end_object<W: ?Sized + std::io::Write>(&mut self, writer: &mut W) -> std::io::Result<()> {
        self.0.end_object(writer)
    }

    fn begin_object_key<W: ?Sized + std::io::Write>(
        &mut self,
        writer: &mut W,
        first: bool,
    ) -> std::io::Result<()> {
        self.0.begin_object_key(writer, first)
    }

    fn begin_object_value<W: ?Sized + std::io::Write>(
        &mut self,
        writer: &mut W,
    ) -> std::io::Result<()> {
        self.0.begin_object_value(writer)
    }

    fn end_object_value<W: ?Sized + std::io::Write>(
        &mut self,
        writer: &mut W,
    ) -> std::io::Result<()> {
        self.0.end_object_value(writer)
    }
}

/// `json` with the display-unsafe characters escaped as `\uXXXX`.
///
/// DEL, the C1 controls and the other characters
/// [`rustledger_core::format::is_display_unsafe`] names are written as
/// `\uXXXX`: the same JSON value, safe to show on a terminal. The one rule
/// `to_json_pretty` and the `ag-rledger` envelope escape by (#2538, #2714);
/// `to_json_pretty` applies it fragment by fragment as it serializes.
#[must_use]
pub fn escape_display_unsafe_in_json(json: &str) -> std::borrow::Cow<'_, str> {
    if !json.chars().any(needs_display_escape) {
        return std::borrow::Cow::Borrowed(json);
    }
    let mut out = String::with_capacity(json.len() + 16);
    for c in json.chars() {
        if needs_display_escape(c) {
            push_display_escape(&mut out, c);
        } else {
            out.push(c);
        }
    }
    std::borrow::Cow::Owned(out)
}

#[cfg(test)]
mod tests {
    #[test]
    fn json_output_escapes_terminal_controls_and_keeps_the_value() {
        let value = serde_json::json!({ "narration": "a\u{1b}[2Jb\u{7f}c\u{9b}d\u{202e}e\n" });
        let json = super::to_json_pretty(&value).unwrap();
        for raw in ['\u{1b}', '\u{7f}', '\u{9b}', '\u{202e}'] {
            assert!(!json.contains(raw), "{raw:?} raw in {json:?}");
        }
        assert!(
            json.contains("\\u007f") && json.contains("\\u009b"),
            "{json}"
        );
        // The same value when read back.
        let back: serde_json::Value = serde_json::from_str(&json).unwrap();
        assert_eq!(back, value);
    }

    /// The streamed writer escapes fragment by fragment; the old path escaped
    /// the finished string. They must agree byte for byte, on keys and values,
    /// on unsafe characters next to serde's own escapes, on empty containers
    /// and nesting, or the switch to streaming changed the output.
    #[test]
    fn test_write_json_pretty_matches_escaping_the_finished_string() {
        let value = serde_json::json!({
            "k\u{9b}ey\u{202e}": ["a\u{1b}[2Jb\u{7f}c\"\\\u{9b}d\u{202e}e\n", "", "plain"],
            "empty_array": [],
            "empty_object": {},
            "nested": { "n": [1, 2.5, null, true, { "x": "\u{85}é\u{200f}" }] },
            "unicode": "naïve café 日本 \u{1F600}",
        });
        let whole =
            super::escape_display_unsafe_in_json(&serde_json::to_string_pretty(&value).unwrap())
                .into_owned();
        assert!(
            whole.contains("\\u009b") && whole.contains("\\u202e"),
            "{whole}"
        );
        let mut streamed = Vec::new();
        super::write_json_pretty(&mut streamed, &value).unwrap();
        assert_eq!(String::from_utf8(streamed).unwrap(), whole);
        assert_eq!(super::to_json_pretty(&value).unwrap(), whole);
    }
}
