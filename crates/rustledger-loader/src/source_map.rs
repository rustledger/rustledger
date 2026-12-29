//! Source map for tracking file locations.

use rustledger_parser::Span;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Owned file contents, shared cheaply.
///
/// A newtype over `Arc<String>` rather than `Arc<str>`: `Arc<str>::from(String)`
/// always copies the bytes into a fresh allocation (std has no zero-copy
/// `String -> Arc<str>`), so every file read paid a second full-file buffer
/// plus a `memcpy`. `Arc<String>` takes the `String`'s allocation as-is: a
/// `read` keeps the buffer `String::from_utf8` already owns.
///
/// Migrating from `Arc<str>`: a `String` converts zero-copy with
/// `SourceText::from(string)`; an `Arc<str>` converts with
/// `SourceText::from(&*arc)`, which copies. Like `Arc<str>`, it derefs to
/// `str` and implements `Display`, `Hash` and `Borrow<str>`, so it formats
/// as the text and a `HashMap<SourceText, _>` can be looked up by `&str`.
///
/// A file whose bytes are not all UTF-8 is decoded lossily (each invalid
/// sequence becomes U+FFFD) by [`SourceText::from_utf8_lossy`], which keeps
/// where those sequences were ([`SourceText::invalid_utf8`]), so the loader
/// can report them as beancount does instead of accepting them silently.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceText(Arc<String>, Option<Arc<[std::ops::Range<usize>]>>);

// Hand-written rather than derived so the `Borrow<str>` contract is explicit:
// a `SourceText` must hash exactly as its `str` contents do.
impl std::hash::Hash for SourceText {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl std::borrow::Borrow<str> for SourceText {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl std::fmt::Display for SourceText {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl SourceText {
    /// The contents as a `str`.
    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// Decode `bytes` as UTF-8, replacing each invalid sequence with U+FFFD
    /// and recording where each replacement is (see [`Self::invalid_utf8`]).
    ///
    /// Valid input keeps its allocation (`String::from_utf8` takes the `Vec`
    /// by value); only a genuinely non-UTF-8 file pays for the rebuild.
    #[must_use]
    pub fn from_utf8_lossy(bytes: Vec<u8>) -> Self {
        let bytes = match String::from_utf8(bytes) {
            Ok(s) => return Self::from(s),
            Err(e) => e.into_bytes(),
        };
        let mut text = String::with_capacity(bytes.len() + 16);
        let mut invalid = Vec::new();
        for chunk in bytes.utf8_chunks() {
            text.push_str(chunk.valid());
            if !chunk.invalid().is_empty() {
                let start = text.len();
                text.push(char::REPLACEMENT_CHARACTER);
                invalid.push(start..text.len());
            }
        }
        Self(Arc::new(text), Some(invalid.into()))
    }

    /// The byte ranges of the decoded text that replaced bytes which were not
    /// UTF-8 (each a U+FFFD), in order. Empty for text that was valid.
    #[must_use]
    pub fn invalid_utf8(&self) -> &[std::ops::Range<usize>] {
        self.1.as_deref().unwrap_or(&[])
    }
}

impl From<&str> for SourceText {
    fn from(s: &str) -> Self {
        Self(Arc::new(s.to_owned()), None)
    }
}

impl From<String> for SourceText {
    fn from(s: String) -> Self {
        Self(Arc::new(s), None)
    }
}

impl std::ops::Deref for SourceText {
    type Target = str;

    fn deref(&self) -> &str {
        self.0.as_str()
    }
}

impl AsRef<str> for SourceText {
    fn as_ref(&self) -> &str {
        self.0.as_str()
    }
}

/// A source file in the source map.
#[derive(Debug, Clone)]
pub struct SourceFile {
    /// Unique ID for this file.
    pub id: usize,
    /// Path to the file: its identity, symlinks resolved on disk (see
    /// [`crate::FileSystem::normalize`]). Two includes of one file share it.
    ///
    /// For identity only: include cycles, duplicate includes, path security,
    /// matching the file an editor has open. A path shown to anyone (an error
    /// location, BQL's `filename`, the `filename` metadata a plugin sees, an
    /// embedder's file list) is [`Self::display_path`] (#3494).
    pub path: PathBuf,
    /// The path the file was opened by: absolute, `.` and `..` collapsed
    /// textually, symlinks NOT resolved (see
    /// [`crate::FileSystem::normalize_lexical`]). Relative paths written in
    /// the file — `include`, `document`, `option "documents"` — resolve
    /// against its parent, [`Self::dir`], as beancount resolves them (#2635).
    /// Equal to [`Self::path`] unless a symlink is on the way.
    pub opened_path: PathBuf,
    /// Source content (shared via [`SourceText`] to avoid cloning).
    ///
    /// Empty and inert after [`SourceMap::drop_text`], which see: the
    /// loader can shed the whole text once processing has resolved every
    /// error location, for consumers that never draw a snippet.
    pub source: SourceText,
    /// Line start offsets (byte positions where each line starts).
    ///
    /// Built on first use, not on construction. Every consumer is a
    /// diagnostic — `line_col`, `line`, `line_start`, `num_lines` — so a
    /// ledger that reports nothing never needs it, and building it eagerly
    /// meant scanning the whole source for newlines and keeping a `usize`
    /// per line: 3.9% of a warm `check` and 320 KB on a 40,000-line ledger,
    /// for a table nothing read.
    line_starts: std::sync::OnceLock<Vec<usize>>,
    /// Character marks ([`char_marks_of`]), built on the first column
    /// lookup, for the same reason as [`Self::line_starts`].
    char_marks: std::sync::OnceLock<Vec<usize>>,
    /// Whether [`Self::source`] still holds the file's text. False after
    /// [`SourceMap::drop_text`]; line numbers still answer from the kept
    /// offsets table, but no text is handable and columns are 0.
    text_retained: bool,
}

/// Line and column (1-based, the column in CHARACTERS) for a byte offset in
/// `source`.
///
/// The definition of the rule, for a one-off lookup in a `&str`. For many
/// lookups in one text use [`LineIndex`], which answers identically. Parse
/// errors are reported before a `SourceMap` exists, so they cannot use
/// [`SourceFile::line_col`]; before
/// #2341 `check.rs` carried its own copy of this and the two conventions
/// disagreed on every non-ASCII line.
///
/// [`SourceFile::line_col`] answers the same question with a cached line-start
/// table, which is what a file reporting thousands of diagnostics needs. The
/// two strategies are pinned to agree by `char_columns_agree_between_surfaces`
/// below; this one is the definition of the rule.
#[must_use]
pub fn line_col_in(source: &str, offset: usize) -> (usize, usize) {
    let mut line = 1;
    let mut col = 1;
    for (i, ch) in source.char_indices() {
        if i >= offset {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// Byte offsets at which each line of `source` starts (entry 0 is always 0).
fn line_starts_of(source: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(source.match_indices('\n').map(|(i, _)| i + 1))
        .collect()
}

/// Bytes between two entries of a character-mark table ([`char_marks_of`]).
const CHAR_MARK_STRIDE: usize = 256;

/// Whether `b` starts a character (is not a UTF-8 continuation byte).
const fn starts_a_char(b: u8) -> bool {
    b & 0xC0 != 0x80
}

/// A character-mark table for `source`: entry `k` is the number of characters
/// that start before byte `k * CHAR_MARK_STRIDE`. With it, the characters
/// before any offset are counted by walking fewer than `CHAR_MARK_STRIDE`
/// bytes ([`chars_before`]).
fn char_marks_of(source: &str) -> Vec<usize> {
    let mut marks = Vec::with_capacity(source.len() / CHAR_MARK_STRIDE + 1);
    let mut chars = 0;
    marks.push(0);
    for chunk in source.as_bytes().chunks(CHAR_MARK_STRIDE) {
        chars += chunk.iter().filter(|&&b| starts_a_char(b)).count();
        marks.push(chars);
    }
    marks
}

/// The number of characters of `source` that start before `offset` (any
/// byte offset, inside a character or past the end).
fn chars_before(source: &str, marks: &[usize], offset: usize) -> usize {
    let offset = offset.min(source.len());
    let k = offset / CHAR_MARK_STRIDE;
    let from = k * CHAR_MARK_STRIDE;
    marks[k]
        + source.as_bytes()[from..offset]
            .iter()
            .filter(|&&b| starts_a_char(b))
            .count()
}

/// [`line_col_in`]'s answer, found through a line-start table and a
/// character-mark table: the line by `partition_point`, the column as the
/// characters before the offset less those before the line start.
fn line_col_indexed(
    source: &str,
    starts: &[usize],
    marks: &[usize],
    offset: usize,
) -> (usize, usize) {
    // `partition_point`, not `rposition`: the table is sorted ascending,
    // so a linear scan would be O(lines) per lookup — fine for one
    // diagnostic, quadratic for a file that reports thousands. The
    // predicate is monotone over a sorted slice, so the count of entries
    // satisfying it is one past the last that does; entry 0 is always 0,
    // so the count is never zero and the subtraction cannot underflow.
    let line = starts.partition_point(|&start| start <= offset) - 1;

    // Characters on this line that START before the offset -- the same
    // rule `line_col_in` applies. Counted, not sliced: an offset can land
    // INSIDE a multi-byte character (slicing there made `get` return `None`,
    // which the drift guard caught answering column 1) or past the end.
    //
    // Through the mark table, not by walking the line: a walk per lookup made
    // a file with thousands of errors on one long line quadratic (#2868
    // review: 40,000 bad dates on one 440 KB line took a minute, two walks
    // of up to 440 KB per diagnostic).
    let line_start = starts[line];
    let col = chars_before(source, marks, offset) - chars_before(source, marks, line_start);

    (line + 1, col + 1)
}

/// [`line_col_in`] for many lookups in one `&str`: the line-start and
/// character-mark tables are built once, so a lookup walks fewer than
/// `CHAR_MARK_STRIDE` bytes instead of the file or the line.
///
/// For callers that have the text but no [`SourceFile`] — parse errors are
/// reported before a [`SourceMap`] exists. Rescanning from byte 0 per lookup
/// made `check --format json` quadratic in the number of parse errors (#2632).
#[derive(Debug, Clone)]
pub struct LineIndex<'a> {
    source: &'a str,
    starts: Vec<usize>,
    marks: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    /// Index `source`.
    #[must_use]
    pub fn new(source: &'a str) -> Self {
        Self {
            source,
            starts: line_starts_of(source),
            marks: char_marks_of(source),
        }
    }

    /// Line and column (1-based, the column in CHARACTERS) for a byte offset,
    /// exactly as [`line_col_in`] answers it.
    #[must_use]
    pub fn line_col(&self, offset: usize) -> (usize, usize) {
        line_col_indexed(self.source, &self.starts, &self.marks, offset)
    }
}

/// Where [`SourceFile::line_forward`] last stopped: a byte offset and the
/// 1-based line it is on. Starts at the top of the file.
#[derive(Debug, Clone, Copy)]
pub struct LineCursor {
    offset: usize,
    line: usize,
}

impl Default for LineCursor {
    fn default() -> Self {
        Self { offset: 0, line: 1 }
    }
}

impl SourceFile {
    /// Create a new source file.
    #[cfg(test)]
    fn new(id: usize, path: PathBuf, source: SourceText) -> Self {
        let opened_path = path.clone();
        Self::new_opened(id, path, opened_path, source)
    }

    /// Create a new source file reached by `opened_path`.
    const fn new_opened(
        id: usize,
        path: PathBuf,
        opened_path: PathBuf,
        source: SourceText,
    ) -> Self {
        Self {
            id,
            path,
            opened_path,
            source,
            line_starts: std::sync::OnceLock::new(),
            char_marks: std::sync::OnceLock::new(),
            text_retained: true,
        }
    }

    /// The path to show for this file wherever a path leaves the program:
    /// error locations, BQL's `filename` column and `meta('filename')`, the
    /// `filename` metadata plugins see, embedders' file lists.
    ///
    /// The path it was opened by ([`Self::opened_path`]), symlinks kept, as
    /// beancount shows it: beancount builds every path by joining an include
    /// onto its includer's path and never resolves a symlink, so `bean-check`
    /// and bean-query name a ledger opened as `link.beancount` by that name,
    /// and a file included through a symlinked directory by the path through
    /// it (#3494). Identity stays on [`Self::path`].
    ///
    /// The one place that decision is made: every surface that shows a path
    /// asks here rather than choosing a field itself.
    #[must_use]
    pub fn display_path(&self) -> &Path {
        &self.opened_path
    }

    /// The directory relative paths in this file resolve against: the parent
    /// of [`Self::opened_path`], or `.` when it has none.
    #[must_use]
    pub fn dir(&self) -> &Path {
        self.opened_path.parent().unwrap_or_else(|| Path::new("."))
    }

    /// Whether the file's text is still held. See [`SourceMap::drop_text`].
    #[must_use]
    pub const fn has_source(&self) -> bool {
        self.text_retained
    }

    /// The line-start table, built on first use.
    pub(crate) fn line_starts(&self) -> &[usize] {
        self.line_starts
            .get_or_init(|| line_starts_of(&self.source))
    }

    /// This file's lines, held apart from the map, so a lookup can outlive
    /// a borrow of it ([`crate::source_lines`]). Nothing is copied while
    /// the text is held: the table is built from the shared text on the
    /// first lookup, and never for a file nothing looks up. A file whose
    /// text was dropped hands over the table the drop kept.
    pub(crate) fn detached_lines(&self) -> DetachedLines {
        let starts = if self.text_retained {
            std::sync::OnceLock::new()
        } else {
            // `drop_text` built it before emptying the text.
            std::sync::OnceLock::from(self.line_starts().to_vec())
        };
        DetachedLines {
            text: self.source.clone(),
            starts,
        }
    }

    /// Get the line and column (1-based) for a byte offset.
    ///
    /// The column counts CHARACTERS, not bytes. It counted bytes until #2341,
    /// which put two conventions in one `rledger check --format json` output:
    /// the parse phase converted with a private character-counting helper in
    /// `check.rs` while every validate-phase diagnostic came through here, so
    /// on a line holding `Assets:Café` the two disagreed by one column per
    /// extra byte and an editor placed the caret in the wrong place.
    ///
    /// Counting characters costs a short walk, not one of the file or the
    /// line: the line is found with the cached line-start table and
    /// `partition_point`, and the characters before an offset with the cached
    /// character-mark table. The helper this replaced rescanned from byte 0
    /// on every call, and a later one walked the line, which was quadratic on
    /// one long line with thousands of errors.
    ///
    /// The line survives [`SourceMap::drop_text`] (it comes from the
    /// offsets table, which the drop keeps), but the column does not:
    /// counting characters needs the text, so a dropped file answers
    /// column 0, the same "no text to count in" convention as a
    /// placeholder [`crate::ErrorLocation`]. Error locations on
    /// [`crate::LedgerError`]s are computed during processing and keep
    /// their real line AND column either way.
    #[must_use]
    pub fn line_col(&self, offset: usize) -> (usize, usize) {
        if !self.text_retained {
            let starts = self.line_starts();
            // Same rule as `line_col_indexed`: entry 0 is always 0, so the
            // count is at least 1 and the subtraction cannot underflow.
            let line = starts.partition_point(|&start| start <= offset) - 1;
            return (line + 1, 0);
        }
        let marks = self.char_marks.get_or_init(|| char_marks_of(&self.source));
        line_col_indexed(&self.source, self.line_starts(), marks, offset)
    }

    /// The 1-based line of `offset`, as [`Self::line_col`] answers it, found
    /// by counting `\n`s forward from where `cursor` last stood instead of
    /// through the line-start and character-mark tables.
    ///
    /// For a few lookups in increasing offset order on a clean load: the
    /// loader records the line of every `option` (#2925), and building both
    /// tables for the two options at the top of a ledger scanned the whole
    /// file twice (2% of `check` on a 10k-transaction ledger) for tables that
    /// nothing else reads unless there is a diagnostic. In order, the counts
    /// add up to one scan of the text up to the last lookup; out of order, or
    /// once the text is dropped, it falls back to [`Self::line_col`].
    // A plain count: no `bytecount` dependency for a scan that stops at the
    // last option, normally a few lines into the file.
    #[allow(clippy::naive_bytecount)]
    pub(crate) fn line_forward(&self, cursor: &mut LineCursor, offset: usize) -> usize {
        if !self.text_retained || offset < cursor.offset {
            return self.line_col(offset).0;
        }
        let bytes = self.source.as_bytes();
        let to = offset.min(bytes.len());
        let from = cursor.offset.min(to);
        // A line starts after each `\n` strictly before `offset`, exactly the
        // entries `line_col`'s `partition_point` counts past entry 0.
        cursor.line += bytes[from..to].iter().filter(|&&b| b == b'\n').count();
        cursor.offset = to;
        cursor.line
    }

    /// Get the source text for a span.
    ///
    /// Empty once the text has been dropped; see [`SourceMap::drop_text`].
    #[must_use]
    pub fn span_text(&self, span: &Span) -> &str {
        if !self.text_retained {
            return "";
        }
        &self.source[span.start()..span.end().min(self.source.len())]
    }

    /// Get a specific line (1-based).
    ///
    /// `None` once the text has been dropped, whatever the line number:
    /// the offsets table still knows where the line WAS, but there is no
    /// text there to hand back. See [`SourceMap::drop_text`].
    #[must_use]
    pub fn line(&self, line_num: usize) -> Option<&str> {
        if !self.text_retained {
            return None;
        }
        let starts = self.line_starts();
        if line_num == 0 || line_num > starts.len() {
            return None;
        }

        let start = starts[line_num - 1];
        let end = if line_num < starts.len() {
            starts[line_num] - 1 // Exclude newline
        } else {
            self.source.len()
        };

        Some(&self.source[start..end])
    }

    /// Get the total number of lines.
    #[must_use]
    pub fn num_lines(&self) -> usize {
        self.line_starts().len()
    }

    /// Get the byte offset where a line starts (1-based line number).
    ///
    /// Returns `None` if the line number is out of range.
    #[must_use]
    pub fn line_start(&self, line_num: usize) -> Option<usize> {
        let starts = self.line_starts();
        if line_num == 0 || line_num > starts.len() {
            return None;
        }
        Some(starts[line_num - 1])
    }
}

/// A map of source files for error reporting.
#[derive(Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
    /// The files each file includes, by file id, parallel to
    /// [`Self::files`]: every `include` (each match of a glob) that named a
    /// loaded file, in the order the file names them, an include of a file
    /// loaded earlier (a duplicate, or a cycle) included. Beancount's parse
    /// order ([`Self::parse_ranks`]) is read off these.
    includes: Vec<Vec<u16>>,
    /// The placeholder locations handed out by
    /// [`Self::placeholder_file_id`], in id order from
    /// [`rustledger_parser::FIRST_PLACEHOLDER_FILE_ID`]. Behind a lock
    /// because plugins run with a shared `&SourceMap` (the loader and the
    /// LSP hand one to [`crate::run_plugins`]); placeholders are only added,
    /// never changed, so an id stays valid for the map's life.
    placeholders: Arc<parking_lot::Mutex<Placeholders>>,
    /// Where each file's parse errors start (byte offsets), by file id: the
    /// validator reads a directive's text for beancount's verdict on it only
    /// where one is ([`Self::parse_error_starts`]). Empty, or shorter than
    /// [`Self::files`], for files with none.
    parse_errors: Vec<Vec<usize>>,
    /// Every include glob the loader expanded, with what it matched; see
    /// [`Self::include_globs`].
    include_globs: Vec<IncludeGlob>,
}

/// An `include` glob as the loader expanded it: the pattern it handed the
/// filesystem and the paths that came back.
///
/// The loaded files alone do not say which files a load would read now: a
/// file created later that the pattern matches is none of them. The load
/// cache keeps these and expands each pattern again before it serves a hit,
/// so a file added under a glob (or removed from one) is a miss (#3473).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IncludeGlob {
    /// The pattern, joined to the including file's directory, exactly as the
    /// loader passed it to [`crate::FileSystem::glob`].
    pub pattern: String,
    /// What [`crate::FileSystem::glob`] returned for it, in its order.
    pub matches: Vec<PathBuf>,
}

/// One file's lines, apart from its [`SourceMap`]; see
/// [`SourceFile::detached_lines`].
pub struct DetachedLines {
    text: SourceText,
    starts: std::sync::OnceLock<Vec<usize>>,
}

impl DetachedLines {
    /// The 1-based line of byte `offset`.
    pub(crate) fn line(&self, offset: usize) -> usize {
        // The first start is 0, so the count of starts at or before the
        // offset is the line.
        self.starts
            .get_or_init(|| line_starts_of(&self.text))
            .partition_point(|&start| start <= offset)
    }

    /// The lines of `text`, built now, for a file whose text is not the
    /// map's (an editor buffer with unsaved edits). The text is kept too, so
    /// [`Self::text`] reads the buffer as it is.
    pub(crate) fn of_text(text: &str) -> Self {
        Self {
            text: SourceText::from(text),
            starts: std::sync::OnceLock::from(line_starts_of(text)),
        }
    }

    /// Bytes `range` of the file's text, or `None` when the text was dropped
    /// ([`SourceMap::drop_text`]) or `range` is not a slice of it.
    pub(crate) fn text(&self, range: std::ops::Range<usize>) -> Option<&str> {
        self.text.get(range)
    }
}

/// The lines of a map's placeholder locations, shared with the map, so a
/// lookup sees the ones a plugin adds after it was taken; see
/// [`SourceMap::placeholder_lines`].
#[derive(Clone)]
pub struct PlaceholderLines(Arc<parking_lot::Mutex<Placeholders>>);

impl PlaceholderLines {
    /// The line of placeholder location `file_id`, or `None` when `file_id`
    /// is not one.
    pub(crate) fn line(&self, file_id: u16) -> Option<u32> {
        placeholder_index(file_id)
            .and_then(|index| self.0.lock().locations.get(index).map(|(_, line)| *line))
    }
}

/// `file_id`'s index among the placeholder locations, or `None` when it is
/// not in their range.
fn placeholder_index(file_id: u16) -> Option<usize> {
    if rustledger_parser::is_source_file_id(file_id)
        || file_id == rustledger_parser::SYNTHESIZED_FILE_ID
    {
        return None;
    }
    Some(usize::from(
        file_id - rustledger_parser::FIRST_PLACEHOLDER_FILE_ID,
    ))
}

/// See [`SourceMap::placeholder_file_id`].
#[derive(Debug, Default)]
struct Placeholders {
    /// `(name, line)` of each placeholder, by `id - FIRST_PLACEHOLDER_FILE_ID`.
    locations: Vec<(PathBuf, u32)>,
    /// The id of each `(name, line)`, so one location gets one id.
    ids: rustc_hash::FxHashMap<(PathBuf, u32), u16>,
}

impl SourceMap {
    /// Create a new source map.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Add a file to the source map.
    ///
    /// Returns the file ID.
    ///
    /// # Panics
    ///
    /// Panics if adding this file would produce an ID at or above
    /// [`rustledger_parser::FIRST_PLACEHOLDER_FILE_ID`] (i.e., with more than
    /// 61,440 loaded files). Directives stored in `Spanned<T>` use a `u16`
    /// for `file_id`, and the ids from there up are reserved for placeholder
    /// locations and the plugin-synthesized sentinel
    /// [`rustledger_parser::SYNTHESIZED_FILE_ID`].
    pub fn add_file(&mut self, path: PathBuf, source: SourceText) -> usize {
        let opened_path = path.clone();
        self.add_opened_file(path, opened_path, source)
    }

    /// Add a file reached by `opened_path` whose identity is `path`; see
    /// [`SourceFile::opened_path`].
    ///
    /// Returns the file ID.
    ///
    /// # Panics
    ///
    /// As [`Self::add_file`].
    pub fn add_opened_file(
        &mut self,
        path: PathBuf,
        opened_path: PathBuf,
        source: SourceText,
    ) -> usize {
        let id = self.files.len();
        assert!(
            id < rustledger_parser::FIRST_PLACEHOLDER_FILE_ID as usize,
            "SourceMap exceeded {} files; file_id {id} collides with the reserved placeholder ids",
            rustledger_parser::FIRST_PLACEHOLDER_FILE_ID,
        );
        self.files
            .push(SourceFile::new_opened(id, path, opened_path, source));
        self.includes.push(Vec::new());
        id
    }

    /// Record that file `includer` includes file `included`, after the
    /// includes recorded for it so far.
    ///
    /// The loader records every include that names a loaded file, in the
    /// order the includer names them, an include of a file loaded already
    /// (a duplicate, or a cycle) included: which include of a file comes
    /// first breadth first decides its place in beancount's parse order
    /// ([`Self::parse_ranks`]). Ignored unless both are files of the map.
    pub fn add_include(&mut self, includer: usize, included: usize) {
        let Ok(to) = u16::try_from(included) else {
            return;
        };
        if included < self.files.len()
            && let Some(list) = self.includes.get_mut(includer)
        {
            list.push(to);
        }
    }

    /// Record that the `include` glob `pattern` matched `matches`; see
    /// [`IncludeGlob`].
    pub fn add_include_glob(&mut self, pattern: String, matches: Vec<PathBuf>) {
        self.include_globs.push(IncludeGlob { pattern, matches });
    }

    /// Every include glob the load expanded, in the order it expanded them.
    #[must_use]
    pub fn include_globs(&self) -> &[IncludeGlob] {
        &self.include_globs
    }

    /// The files file `file_id` includes, in order; see [`Self::add_include`].
    #[must_use]
    pub fn includes(&self, file_id: usize) -> &[u16] {
        self.includes.get(file_id).map_or(&[], Vec::as_slice)
    }

    /// Each file's place in beancount's parse order, by file id.
    ///
    /// Beancount parses breadth first (`loader._parse_recursive` pops the
    /// front of its source list and appends each file's includes), skipping
    /// a file it has parsed already, and its stable entry sort keeps that
    /// order for entries tied on `(date, SORT_ORDER, lineno)`. File ids
    /// number the files depth first, the order the loader reads them, so
    /// the two differ for a file an included file includes against a file
    /// its parent includes later (#2936): `main` including `x` then `y`,
    /// and `x` including `z`, is ids `main, x, z, y` and ranks
    /// `main, x, y, z`. A file included twice takes its place from the
    /// include breadth first meets first, as beancount parses it there and
    /// reports the other as a duplicate.
    ///
    /// Records where file `file_id`'s parse errors start.
    pub fn set_parse_errors(&mut self, file_id: usize, errors: &[rustledger_parser::ParseError]) {
        if self.parse_errors.len() <= file_id {
            self.parse_errors.resize_with(file_id + 1, Vec::new);
        }
        self.parse_errors[file_id] = errors.iter().map(|e| e.span.start()).collect();
    }

    /// Where each file's parse errors start, by file id
    /// ([`Self::set_parse_errors`]); a file past the end has none.
    #[must_use]
    pub fn parse_error_starts(&self) -> &[Vec<usize>] {
        &self.parse_errors
    }

    /// The one rank every surface breaks a cross-file tie by
    /// ([`crate::source_lines`], which the validator and the WASM, FFI and
    /// LSP surfaces all read). A file no include reaches from file 0 (a map
    /// built without the loader) ranks after every file one does, by id, so
    /// a map with no includes recorded ranks its files by id.
    #[must_use]
    pub fn parse_ranks(&self) -> Vec<usize> {
        let mut rank = vec![usize::MAX; self.files.len()];
        let mut next = 0;
        let mut queue = std::collections::VecDeque::new();
        if !self.files.is_empty() {
            queue.push_back(0usize);
        }
        while let Some(id) = queue.pop_front() {
            if rank[id] != usize::MAX {
                // Parsed already: beancount's "Duplicate filename parsed".
                continue;
            }
            rank[id] = next;
            next += 1;
            queue.extend(self.includes(id).iter().map(|&to| usize::from(to)));
        }
        for r in &mut rank {
            if *r == usize::MAX {
                *r = next;
                next += 1;
            }
        }
        rank
    }

    /// Every file's includes ([`Self::includes`]), by file id: what the
    /// loader cache archives, so a hit ranks its files as the load did.
    #[must_use]
    pub fn include_lists(&self) -> Vec<Vec<u16>> {
        self.includes.clone()
    }

    /// Get a file by ID.
    #[must_use]
    pub fn get(&self, id: usize) -> Option<&SourceFile> {
        self.files.get(id)
    }

    /// Get a file by path: the path it is shown by
    /// ([`SourceFile::display_path`]) or its identity ([`SourceFile::path`]).
    ///
    /// Both, because a path handed back to the loader can be either: a
    /// plugin, an error location or an embedder returns the displayed path it
    /// was given, while a caller that resolved symlinks itself has the
    /// identity. The two cannot name different files: a file's displayed path
    /// resolves to its identity, so a displayed path equal to another file's
    /// identity names that same file.
    #[must_use]
    pub fn get_by_path(&self, path: &std::path::Path) -> Option<&SourceFile> {
        self.files
            .iter()
            .find(|f| f.display_path() == path)
            .or_else(|| self.files.iter().find(|f| f.path == path))
    }

    /// Get all files.
    #[must_use]
    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }

    /// Shed every file's text, keeping paths, file ids and line numbers.
    ///
    /// The point of the loader's memory diet on a server that loads a
    /// large ledger once and answers questions about it forever: the text
    /// of a 173 MB ledger is 173 MB of [`SourceText`] the query engine never
    /// reads. `LoadOptions::retain_source_text: false` calls this at the
    /// end of [`crate::process()`], which is the last moment the text is
    /// needed: every error location has been resolved by then.
    ///
    /// Each file's line-start table is built first and kept: it is one
    /// `usize` per line (megabytes on a huge ledger, against hundreds of
    /// the text) and it is what answers `lineno` afterwards: BQL's
    /// `filename`/`lineno` columns ([`crate::Ledger`] positions generally)
    /// stay real. What goes is the text itself: [`SourceFile::line`] and
    /// [`SourceFile::span_text`] hand back nothing, and
    /// [`SourceFile::line_col`]'s column drops to 0 (the line stands), so
    /// [`SourceMap::format_span`] renders `path:line:0`.
    /// Snippet renderers like `rledger check`'s miette output want the
    /// text and should keep it.
    pub fn drop_text(&mut self) {
        for file in &mut self.files {
            // Materialize before emptying: after the drop the table can
            // never be rebuilt from the text.
            let _ = file.line_starts();
            file.text_retained = false;
            file.source = SourceText::from("");
        }
    }

    /// The `file_id` of the placeholder location `name`, line `line`: a
    /// location with no source text, such as beancount's `<check_closing>:0`
    /// or the main file at line 0 (#2713).
    ///
    /// A plugin gives a directive it creates such a location; the loader
    /// turns it into this id, so an error on the directive is reported at
    /// `name:line`, as `bean-check` reports it, instead of with no location.
    /// The id is in [`rustledger_parser::FIRST_PLACEHOLDER_FILE_ID`]'s range,
    /// so nothing mistakes it for a source file: [`Self::get`] does not find
    /// it, and the directive has no source identity, as a synthesized one
    /// has none. One `(name, line)` gets one id.
    ///
    /// Returns [`rustledger_parser::SYNTHESIZED_FILE_ID`] (no location) once
    /// the range's 4,095 ids are taken.
    pub fn placeholder_file_id(&self, name: &Path, line: u32) -> u16 {
        let mut table = self.placeholders.lock();
        let key = (name.to_path_buf(), line);
        if let Some(&id) = table.ids.get(&key) {
            return id;
        }
        let id = usize::from(rustledger_parser::FIRST_PLACEHOLDER_FILE_ID) + table.locations.len();
        // The sentinel and above are not placeholders.
        let id = match u16::try_from(id) {
            Ok(id) if id != rustledger_parser::SYNTHESIZED_FILE_ID => id,
            _ => return rustledger_parser::SYNTHESIZED_FILE_ID,
        };
        table.locations.push(key.clone());
        table.ids.insert(key, id);
        id
    }

    /// The name and line of the placeholder location `file_id` (see
    /// [`Self::placeholder_file_id`]), or `None` when `file_id` is not one.
    #[must_use]
    pub fn placeholder(&self, file_id: u16) -> Option<(PathBuf, u32)> {
        // Without taking the lock for a source file or a synthesized
        // directive: callers ask for every directive a file does not hold,
        // most of them synthesized.
        let index = placeholder_index(file_id)?;
        let table = self.placeholders.lock();
        table.locations.get(index).cloned()
    }

    /// The lines of the placeholder locations, as [`Self::placeholder`]
    /// gives them, including the ones added after this call.
    pub(crate) fn placeholder_lines(&self) -> PlaceholderLines {
        PlaceholderLines(Arc::clone(&self.placeholders))
    }

    /// Where an error at byte `offset` of `file_id` is: the file, line and
    /// column of a source file ([`SourceFile::line_col`], so the column
    /// counts characters), or the name and line of a placeholder location
    /// (such as `<check_closing>:0`, #2713), which has no column (0) because
    /// no text is behind it. `None` for a synthesized directive, which has no
    /// location, and for any other id the map does not hold.
    ///
    /// The one rule every surface locates a finding by: the loader's own
    /// [`crate::LedgerError`]s (so `rledger check`), the FFI component's
    /// validation findings and the WASM surface's. Each surface re-derived
    /// it once, and the copies drifted (a column left out, a column counted
    /// in bytes; #2946).
    ///
    /// Differs from beancount deliberately: a location is always the span's
    /// real position, never a directive's metadata. beancount takes an
    /// entry's location from its `filename` / `lineno` metadata, so a written
    /// `lineno: 999` moves the entry and its errors to line 999; here the
    /// written keys stay ordinary metadata and the entry stays where it is
    /// written, which is what editors and the LSP need (compatibility.md
    /// L-11, #23; #3521). Pinned by `tests/written_location_meta_test.rs`.
    #[must_use]
    pub fn locate(&self, file_id: u16, offset: usize) -> Option<crate::ErrorLocation> {
        let Some(file) = self.get(usize::from(file_id)) else {
            let (file, line) = self.placeholder(file_id)?;
            return Some(crate::ErrorLocation {
                file,
                line: line as usize,
                column: 0,
            });
        };
        let (line, column) = file.line_col(offset);
        Some(crate::ErrorLocation {
            file: file.display_path().to_path_buf(),
            line,
            column,
        })
    }

    /// Format a span for display.
    #[must_use]
    pub fn format_span(&self, file_id: usize, span: &Span) -> String {
        if let Some(file) = self.get(file_id) {
            let (line, col) = file.line_col(span.start());
            format!("{}:{}:{}", file.display_path().display(), line, col)
        } else {
            format!("?:{}..{}", span.start(), span.end())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #3494: a file opened through a symlink is shown by the path it was
    /// opened by, in every location the map renders, and found by either path.
    #[test]
    fn test_display_path_is_the_opened_path_and_both_paths_find_the_file() {
        let mut sm = SourceMap::new();
        let other = sm.add_file(PathBuf::from("/l/other.beancount"), "x\n".into());
        let id = sm.add_opened_file(
            PathBuf::from("/real/main.beancount"),
            PathBuf::from("/l/link.beancount"),
            "a\nb\n".into(),
        );
        let file = sm.get(id).unwrap();
        assert_eq!(file.display_path(), Path::new("/l/link.beancount"));

        let at = sm.locate(id as u16, 2).expect("located");
        assert_eq!(at.file, PathBuf::from("/l/link.beancount"));
        assert_eq!((at.line, at.column), (2, 1));
        assert_eq!(
            sm.format_span(id, &Span::new(2, 3)),
            "/l/link.beancount:2:1"
        );

        for path in ["/l/link.beancount", "/real/main.beancount"] {
            assert_eq!(sm.get_by_path(Path::new(path)).map(|f| f.id), Some(id));
        }
        assert_eq!(
            sm.get_by_path(Path::new("/l/other.beancount"))
                .map(|f| f.id),
            Some(other)
        );
        assert!(sm.get_by_path(Path::new("/real/other.beancount")).is_none());
    }

    /// #2713: a placeholder location gets an id in the reserved range, one
    /// id per `(name, line)`, that resolves back to its name and line and is
    /// never a source file.
    #[test]
    fn placeholder_ids_resolve_and_are_not_source_files() {
        let mut map = SourceMap::new();
        map.add_file(PathBuf::from("main.beancount"), SourceText::from("x"));
        let a = map.placeholder_file_id(Path::new("<check_closing>"), 0);
        let b = map.placeholder_file_id(Path::new("main.beancount"), 0);
        assert_eq!(a, rustledger_parser::FIRST_PLACEHOLDER_FILE_ID);
        assert_eq!(b, a + 1);
        assert_eq!(map.placeholder_file_id(Path::new("<check_closing>"), 0), a);
        assert_ne!(map.placeholder_file_id(Path::new("<check_closing>"), 1), a);
        assert_eq!(
            map.placeholder(a),
            Some((PathBuf::from("<check_closing>"), 0))
        );
        assert_eq!(
            map.placeholder(b),
            Some((PathBuf::from("main.beancount"), 0))
        );
        assert!(!rustledger_parser::is_source_file_id(a));
        assert!(map.get(a as usize).is_none());
        assert_eq!(map.placeholder(0), None);
        assert_eq!(
            map.placeholder(rustledger_parser::SYNTHESIZED_FILE_ID),
            None
        );
    }

    /// Once the range is used up, a location is given no id, rather than one
    /// that collides with the synthesized sentinel.
    #[test]
    fn placeholder_ids_stop_below_the_sentinel() {
        let map = SourceMap::new();
        let room =
            rustledger_parser::SYNTHESIZED_FILE_ID - rustledger_parser::FIRST_PLACEHOLDER_FILE_ID;
        for line in 0..u32::from(room) {
            let id = map.placeholder_file_id(Path::new("<p>"), line);
            assert!(id < rustledger_parser::SYNTHESIZED_FILE_ID);
        }
        assert_eq!(
            map.placeholder_file_id(Path::new("<p>"), u32::from(room)),
            rustledger_parser::SYNTHESIZED_FILE_ID
        );
        // A location already given an id keeps it.
        assert_eq!(
            map.placeholder_file_id(Path::new("<p>"), 0),
            rustledger_parser::FIRST_PLACEHOLDER_FILE_ID
        );
    }

    #[test]
    fn test_line_col() {
        let source: SourceText = "line 1\nline 2\nline 3".into();
        let file = SourceFile::new(0, PathBuf::from("test.beancount"), source);

        assert_eq!(file.line_col(0), (1, 1)); // Start of line 1
        assert_eq!(file.line_col(5), (1, 6)); // "1" in line 1
        assert_eq!(file.line_col(7), (2, 1)); // Start of line 2
        assert_eq!(file.line_col(14), (3, 1)); // Start of line 3
    }

    /// The two surfaces of the same rule must agree (#2341).
    ///
    /// `line_col_in` walks the string; `SourceFile::line_col` finds the line
    /// with a cached table and then counts characters within it. Different
    /// strategies, one answer -- including on the non-ASCII lines that made
    /// the old byte-counting column wrong, on CRLF, and at offsets sitting on
    /// and past the end.
    #[test]
    fn char_columns_agree_between_surfaces() {
        // Lines longer than `CHAR_MARK_STRIDE`, with multi-byte characters
        // straddling the mark boundaries, so the mark table is exercised.
        let long_mixed = "Ab\u{e9} \u{1f600} x".repeat(60) + "\n" + &"\u{e9}".repeat(300);
        let long_ascii = "a".repeat(700) + "\nb";
        for source in [
            "2026-01-01 open Assets:Café\n  Assets:Café  -1 ABC\n",
            "a\r\nb\r\n",
            "ascii only\nsecond line\n",
            "\u{1f600} emoji first\nthen ascii\n",
            "no trailing newline",
            "",
            long_mixed.as_str(),
            long_ascii.as_str(),
        ] {
            let file = SourceFile::new(0, std::path::PathBuf::from("t.beancount"), source.into());
            let index = LineIndex::new(source);
            for offset in 0..=source.len() + 2 {
                let expected = line_col_in(source, offset);
                assert_eq!(
                    file.line_col(offset),
                    expected,
                    "offset {offset} in {source:?}"
                );
                assert_eq!(
                    index.line_col(offset),
                    expected,
                    "LineIndex: offset {offset} in {source:?}"
                );
            }
        }
    }

    /// `line_forward` answers `line_col`'s line at every offset, walked in
    /// order (the counting path), past the end, and backwards (the fallback),
    /// without building either lookup table on the way forward.
    #[test]
    fn test_line_forward_agrees_with_line_col() {
        for source in [
            "option \"a\" \"b\"\noption \"c\" \"d\"\n",
            "a\r\nb\r\n\n\nc",
            "\u{1f600} emoji\n\u{e9}\n",
            "no trailing newline",
            "",
            "\n",
        ] {
            let file = SourceFile::new(0, PathBuf::from("t.beancount"), source.into());
            let mut cursor = LineCursor::default();
            let forward: Vec<usize> = (0..=source.len() + 2)
                .map(|offset| file.line_forward(&mut cursor, offset))
                .collect();
            assert!(
                file.line_starts.get().is_none() && file.char_marks.get().is_none(),
                "forward lookups build no table"
            );
            for (offset, line) in forward.into_iter().enumerate() {
                assert_eq!(
                    line,
                    file.line_col(offset).0,
                    "offset {offset} in {source:?}"
                );
            }
            for offset in (0..=source.len()).rev() {
                assert_eq!(
                    file.line_forward(&mut cursor, offset),
                    file.line_col(offset).0,
                    "backwards: offset {offset} in {source:?}"
                );
            }
        }
    }

    #[test]
    fn test_get_line() {
        let source: SourceText = "line 1\nline 2\nline 3".into();
        let file = SourceFile::new(0, PathBuf::from("test.beancount"), source);

        assert_eq!(file.line(1), Some("line 1"));
        assert_eq!(file.line(2), Some("line 2"));
        assert_eq!(file.line(3), Some("line 3"));
        assert_eq!(file.line(0), None);
        assert_eq!(file.line(4), None);
    }

    #[test]
    fn test_line_start() {
        let source: SourceText = "line 1\nline 2\nline 3".into();
        let file = SourceFile::new(0, PathBuf::from("test.beancount"), source);

        // Happy path - valid line numbers
        assert_eq!(file.line_start(1), Some(0)); // Line 1 starts at byte 0
        assert_eq!(file.line_start(2), Some(7)); // Line 2 starts at byte 7 (after "line 1\n")
        assert_eq!(file.line_start(3), Some(14)); // Line 3 starts at byte 14

        // Boundary conditions
        assert_eq!(file.line_start(0), None); // Line 0 is invalid (1-based)
        assert_eq!(file.line_start(4), None); // Line 4 is out of range
        assert_eq!(file.line_start(100), None); // Way out of range
    }

    #[test]
    fn test_source_map() {
        let mut sm = SourceMap::new();
        let id = sm.add_file(PathBuf::from("test.beancount"), "content".into());

        assert_eq!(id, 0);
        assert!(sm.get(0).is_some());
        assert!(sm.get(1).is_none());
    }

    /// [`SourceMap::drop_text`] sheds the bytes and keeps the positions:
    /// a ledger that drops its text still knows WHICH file and WHICH line
    /// an error is in (BQL's `filename`/`lineno` columns resolve from the
    /// kept offsets table). Only the text and the columns counted from it
    /// go.
    #[test]
    fn drop_text_sheds_bytes_but_keeps_identity() {
        let mut sm = SourceMap::new();
        let id = sm.add_file(PathBuf::from("test.beancount"), "a\nbb\nccc".into());
        let before = sm.get(id).unwrap().source.len();
        assert!(sm.get(id).unwrap().has_source());

        sm.drop_text();

        let file = sm.get(id).unwrap();
        assert!(!file.has_source());
        assert_eq!(file.source.len(), 0);
        assert!(before > 0);
        assert_eq!(file.path, PathBuf::from("test.beancount"));
        assert_eq!(file.id, id);
        // The line stands (from the kept table); the column is 0 without
        // text to count characters in; no text is handable.
        assert_eq!(file.num_lines(), 3);
        assert_eq!(file.line_col(2), (2, 0));
        assert_eq!(file.line_start(3), Some(5));
        assert_eq!(file.line(1), None);
        assert_eq!(file.span_text(&Span::new(0, 3)), "");
    }

    /// The contract `process` relies on: positions answer with real lines
    /// and columns while the text is held (that is when every `LedgerError`
    /// location is resolved), and the line survives the drop while the
    /// column goes to 0.
    #[test]
    fn lines_resolve_before_the_drop_and_columns_do_not_after() {
        let mut sm = SourceMap::new();
        let id = sm.add_file(PathBuf::from("t.beancount"), "é\nbb".into());
        // Char columns, 1-based: the `b` after `é\n` is line 2 column 1.
        assert_eq!(sm.get(id).unwrap().line_col(3), (2, 1));

        sm.drop_text();
        assert_eq!(sm.get(id).unwrap().line_col(3), (2, 0));
    }

    /// The drop materializes the line-start table before emptying the text
    /// (afterwards it can never be rebuilt) and keeps it, one `usize` per
    /// line, because `lineno` answers from it. The pin: nothing touches the
    /// lazily built table before the drop, so the 3 lines answered after it
    /// can only come from a table the drop itself built from the text (a
    /// table built from the emptied text would answer 1).
    #[test]
    fn drop_text_keeps_the_line_table() {
        let mut sm = SourceMap::new();
        let id = sm.add_file(PathBuf::from("t.beancount"), "a\nb\nc".into());
        sm.drop_text();
        assert_eq!(sm.get(id).unwrap().num_lines(), 3);
        assert_eq!(sm.get(id).unwrap().line_start(3), Some(4));
    }

    #[test]
    fn test_source_text_from_string_keeps_allocation() {
        let s = String::from("2024-01-01 open Assets:Cash\n");
        let data = s.as_ptr();
        let text = SourceText::from(s);
        assert_eq!(text.as_str().as_ptr(), data);
    }

    #[test]
    fn test_source_text_deref_to_str() {
        let text = SourceText::from("line 1\nline 2");
        let as_str: &str = &text;
        assert_eq!(as_str, "line 1\nline 2");
        // str methods resolve through `Deref`.
        assert_eq!(text.lines().count(), 2);
        assert_eq!(AsRef::<str>::as_ref(&text), "line 1\nline 2");
    }

    #[test]
    fn test_source_text_eq_compares_contents() {
        let a = SourceText::from("abc");
        let b = SourceText::from(String::from("abc"));
        assert_eq!(a, b);
        assert_eq!(a.clone(), a);
        assert_ne!(a, SourceText::from("xyz"));
    }

    #[test]
    fn test_source_text_display_writes_contents() {
        let text = SourceText::from("2024-01-01 open Assets:Cash");
        assert_eq!(text.to_string(), "2024-01-01 open Assets:Cash");
        assert_eq!(format!("[{text}]"), "[2024-01-01 open Assets:Cash]");
    }

    #[test]
    fn test_source_text_hash_matches_str() {
        use std::hash::BuildHasher;
        let state = std::collections::hash_map::RandomState::new();
        let text = SourceText::from("abc");
        assert_eq!(state.hash_one(&text), state.hash_one("abc"));
    }

    #[test]
    fn test_source_text_hashmap_lookup_by_str() {
        let mut map = std::collections::HashMap::new();
        map.insert(SourceText::from("main.beancount"), 1);
        map.insert(SourceText::from(String::from("other.beancount")), 2);
        assert_eq!(map.get("main.beancount"), Some(&1));
        assert_eq!(map.get("other.beancount"), Some(&2));
        assert_eq!(map.get("missing.beancount"), None);
    }

    #[test]
    fn test_source_text_from_str_copies_contents() {
        let original = "include \"other.beancount\"";
        let text = SourceText::from(original);
        assert_eq!(text.as_str(), original);
        assert_ne!(text.as_str().as_ptr(), original.as_ptr());
    }

    /// A map of files `names`, ids in order, each including the files at
    /// the ids of its entry in `includes`.
    fn map_with_includes(names: &[&str], includes: &[(usize, &[usize])]) -> SourceMap {
        let mut map = SourceMap::new();
        for name in names {
            map.add_file(PathBuf::from(name), SourceText::from(""));
        }
        for (from, tos) in includes {
            for to in *tos {
                map.add_include(*from, *to);
            }
        }
        map
    }

    /// #2936: files rank breadth first, as beancount parses them. `main`
    /// includes `x` then `y`, and `x` includes `z`: the loader reads (and
    /// numbers) them `main, x, z, y`, beancount `main, x, y, z`.
    #[test]
    fn test_parse_ranks_breadth_first_over_nested_includes() {
        let map = map_with_includes(&["main", "x", "z", "y"], &[(0, &[1, 3]), (1, &[2])]);
        // By file id: main, x, z, y.
        assert_eq!(map.parse_ranks(), [0, 1, 3, 2]);
        assert_eq!(map.includes(0), [1, 3]);
        assert_eq!(map.includes(2), [] as [u16; 0]);
    }

    /// #2936: a three-level tree. `main` includes `a`, `b`; `a` includes
    /// `c`, `d`; `c` includes `e`; `b` includes `f`. Read depth first as
    /// `main, a, c, e, d, b, f`; beancount parses `main, a, b, c, d, f, e`.
    #[test]
    fn test_parse_ranks_three_levels() {
        let map = map_with_includes(
            &["main", "a", "c", "e", "d", "b", "f"],
            &[(0, &[1, 5]), (1, &[2, 4]), (2, &[3]), (5, &[6])],
        );
        let ranks = map.parse_ranks();
        let mut order: Vec<usize> = (0..ranks.len()).collect();
        order.sort_by_key(|&id| ranks[id]);
        let names: Vec<&str> = order
            .iter()
            .map(|&id| map.get(id).unwrap().path.to_str().unwrap())
            .collect();
        assert_eq!(names, ["main", "a", "b", "c", "d", "f", "e"]);
    }

    /// #2936: a file included twice takes its place from the include met
    /// first breadth first, not from the one that loaded it. `main`
    /// includes `a`, `b`; `a` includes `c`; `c` includes `b` (loaded there,
    /// depth first) and `a` (a cycle). Beancount parses `main, a, b, c`.
    #[test]
    fn test_parse_ranks_duplicate_and_cyclic_includes() {
        // Ids as the loader assigns them: main, a, c, b.
        let map = map_with_includes(
            &["main", "a", "c", "b"],
            &[(0, &[1, 3]), (1, &[2]), (2, &[3, 1])],
        );
        assert_eq!(map.parse_ranks(), [0, 1, 3, 2]);
    }

    /// A map no include was recorded for ranks its files by id, and a file
    /// no include reaches ranks after every file one does.
    #[test]
    fn test_parse_ranks_without_includes_and_unreached_files() {
        assert_eq!(
            map_with_includes(&["a", "b", "c"], &[]).parse_ranks(),
            [0, 1, 2]
        );
        assert_eq!(
            map_with_includes(&["a", "b", "c"], &[(0, &[2])]).parse_ranks(),
            [0, 2, 1]
        );
        assert!(SourceMap::new().parse_ranks().is_empty());
        // An include naming a file the map does not hold is not recorded.
        let mut map = map_with_includes(&["a"], &[]);
        map.add_include(0, 5);
        assert_eq!(map.includes(0), [] as [u16; 0]);
    }
}
