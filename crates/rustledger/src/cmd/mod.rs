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
    let json = serde_json::to_string_pretty(value)?;
    Ok(escape_display_unsafe_in_json(&json).into_owned())
}

/// `json` with the display-unsafe characters escaped as `\uXXXX`.
///
/// DEL, the C1 controls and the other characters
/// [`rustledger_core::format::is_display_unsafe`] names are written as
/// `\uXXXX`: the same JSON value, safe to show on a terminal. The one rule
/// `to_json_pretty` and the `ag-rledger` envelope escape by (#2538, #2714).
#[must_use]
pub fn escape_display_unsafe_in_json(json: &str) -> std::borrow::Cow<'_, str> {
    // A raw C0 character in `serde_json`'s output is the pretty-printer's
    // own line break (it escapes every C0 inside a string), and outside
    // strings JSON is ASCII, so what is left to escape is inside a string.
    let needs_escape = |c: char| c >= '\u{7f}' && rustledger_core::format::is_display_unsafe(c);
    if !json.chars().any(needs_escape) {
        return std::borrow::Cow::Borrowed(json);
    }
    let mut out = String::with_capacity(json.len() + 16);
    for c in json.chars() {
        if needs_escape(c) {
            // Every such character is in the Basic Multilingual Plane.
            out.push_str(&format!("\\u{:04x}", u32::from(c)));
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
}
