//! Byte-range text edits and the splice that applies one.

use std::ops::Range;

/// Replace the bytes `range` of a source with `insert`.
///
/// An insertion is an empty `range`; a deletion is an empty `insert`. Ranges
/// are byte offsets into the source as given (a leading BOM included).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TextEdit {
    /// The bytes replaced.
    pub range: Range<usize>,
    /// What replaces them.
    pub insert: String,
}

impl TextEdit {
    /// Replace `range` with `insert`.
    #[must_use]
    pub fn replace(range: Range<usize>, insert: impl Into<String>) -> Self {
        Self {
            range,
            insert: insert.into(),
        }
    }

    /// Insert `text` at `at`.
    #[must_use]
    pub fn insert(at: usize, text: impl Into<String>) -> Self {
        Self::replace(at..at, text)
    }

    /// Delete `range`.
    #[must_use]
    pub fn delete(range: Range<usize>) -> Self {
        Self::replace(range, String::new())
    }
}

/// The line ending a source uses: the first line break's, `\n` when there is
/// none.
#[must_use]
pub fn line_ending(source: &str) -> &'static str {
    match source.find('\n') {
        Some(i) if i > 0 && source.as_bytes()[i - 1] == b'\r' => "\r\n",
        _ => "\n",
    }
}

/// The start of the line holding byte `at`.
#[must_use]
pub fn line_start(source: &str, at: usize) -> usize {
    source[..at].rfind('\n').map_or(0, |i| i + 1)
}
