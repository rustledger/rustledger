//! Format-preserving edits of plain-text ledgers.
//!
//! An edit changes one entry and leaves every other byte of the file as it
//! was: comments, blank lines, odd indentation, tabs, CRLF line endings, a
//! BOM, a missing final newline. Only the text of the edited part of the
//! entry is written anew. The design is
//! [ADR-0014](https://github.com/rustledger/rustledger/blob/main/docs/reference/adr/0014-format-preserving-edits.md).
//!
//! ```
//! use rustledger_core::MetaValue;
//! use rustledger_edit::{At, Beancount, Edit, Line, apply};
//!
//! let source = "; my books\n2024-01-01 open Assets:Cash\t; keep this\n";
//! let edited = apply(
//!     &Beancount::default(),
//!     source,
//!     At::Entry(Line(2)),
//!     &Edit::SetMeta { key: "note".into(), value: MetaValue::String("petty".into()) },
//! )
//! .unwrap();
//! assert_eq!(
//!     edited.text,
//!     "; my books\n2024-01-01 open Assets:Cash\t; keep this\n  note: \"petty\"\n"
//! );
//! ```
//!
//! The crate is two layers:
//!
//! * a grammar-neutral engine ([`apply`], [`Edit`], [`Address`], [`Grammar`])
//!   that resolves which entry an edit targets, refuses any planned change
//!   that reaches outside that entry, splices the change in, and has the
//!   grammar certify the result;
//! * [`Beancount`], the grammar for beancount, built on the parser's lossless
//!   syntax tree. Another grammar plugs in by implementing [`Grammar`].

mod address;
pub mod beancount;
mod grammar;
mod text;

pub use address::{Address, ByteOffset, Line, SpanStart};
pub use beancount::Beancount;
pub use grammar::{Document, EntrySpan, Grammar};
pub use text::{TextEdit, line_ending, line_start};

use std::ops::Range;

/// Where an inserted entry goes relative to the entry its address names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    /// Above the entry, and above the comment lines directly over it (they
    /// describe that entry, so they stay with it).
    Before,
    /// Below the entry.
    After,
}

/// One edit, the minimal core: whole entries in and out, metadata, and a
/// posting's amount.
///
/// Generic over the grammar's entry `E`, metadata value `V` and amount `N`
/// (for [`Beancount`]: `rustledger_core::Directive`, `MetaValue` and
/// `Amount`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Edit<E, V, N> {
    /// Insert a new entry, rendered canonically, next to the target entry
    /// ([`At::Entry`]) or at the end of the file ([`At::End`]).
    Insert {
        /// The entry.
        entry: E,
        /// Which side of the target entry it goes on (ignored at [`At::End`]).
        side: Side,
    },
    /// Replace the target entry with `entry`, rendered canonically. The
    /// comments above the entry stay; an entry with comments inside it (a
    /// same-line comment, a comment line among its postings or metadata) is
    /// refused with [`EditError::InnerComments`] rather than lose them.
    Replace {
        /// The new entry.
        entry: E,
    },
    /// Delete the target entry's own lines. The comments above it stay.
    Delete,
    /// Set an entry-level metadata key: its value is rewritten in place if
    /// the key is there, else a line is added after the entry's last
    /// metadata line (after its header line when it has none).
    SetMeta {
        /// The key, without its colon.
        key: String,
        /// The value.
        value: V,
    },
    /// Remove an entry-level metadata key's line.
    RemoveMeta {
        /// The key, without its colon.
        key: String,
    },
    /// Set the units of a transaction's posting (0-based, in source order).
    /// Only the amount's own text is rewritten: the account, cost, price,
    /// comment and the column the amount starts at stay.
    SetPostingAmount {
        /// Which posting.
        posting: usize,
        /// The new units.
        amount: N,
    },
}

/// What an edit targets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum At<A> {
    /// The entry the address names.
    Entry(A),
    /// The end of the file: only for [`Edit::Insert`].
    End,
}

/// An edited file, and exactly which bytes changed.
///
/// Outside `old_range` of the source and `new_range` of `text`, the two are
/// byte-identical: `source[..old_range.start] == text[..new_range.start]` and
/// `source[old_range.end..] == text[new_range.end..]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edited {
    /// The whole edited file.
    pub text: String,
    /// The bytes of the source that were replaced.
    pub old_range: Range<usize>,
    /// The bytes of `text` that replaced them.
    pub new_range: Range<usize>,
}

/// Why an edit was refused. A refused edit changes nothing.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum EditError {
    /// The source does not parse cleanly.
    #[error("the file has {count} parse error(s) (first: {first}); fix them before editing")]
    ParseErrors {
        /// How many.
        count: usize,
        /// The first, as the parser reports it.
        first: String,
    },
    /// No entry answers to the address.
    #[error("{0}")]
    NoEntry(String),
    /// The edit does not apply to the target (no such posting, not a
    /// transaction, [`At::End`] with an edit other than an insert).
    #[error("{0}")]
    NotApplicable(String),
    /// [`Edit::RemoveMeta`] of a key the entry does not have.
    #[error("the entry has no metadata key `{0}`")]
    KeyNotFound(String),
    /// A metadata key the parser would not read back as that key.
    #[error(
        "`{0}` is not a valid metadata key (a lowercase letter, then at least one letter, digit, `-` or `_`)"
    )]
    InvalidKey(String),
    /// The grammar planned a change outside the target entry: a bug in the
    /// grammar, caught before anything is returned.
    #[error("internal error: the planned edit {planned:?} reaches outside the entry at {entry:?}")]
    OutsideEntry {
        /// The planned range.
        planned: Range<usize>,
        /// The entry's span (empty when the edit was an insertion).
        entry: Range<usize>,
    },
    /// [`Edit::Replace`] of an entry with comments inside it (a same-line
    /// comment, or a comment line among its postings or metadata). The
    /// replacement is rendered from a value that holds no comments, so they
    /// would be lost; edit the entry with the finer operations, or remove
    /// the comments first.
    #[error(
        "the entry has comments inside it (line(s) {}); replacing it would drop them",
        lines.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
    )]
    InnerComments {
        /// The comments' lines, 1-based.
        lines: Vec<usize>,
    },
    /// The edited text does not parse to what the edit asked for.
    #[error("the edit was not applied: {0}")]
    NotCertified(String),
}

/// Apply `edit` to the entry `at` names in `source`, under `grammar`.
///
/// The returned text differs from `source` only inside
/// [`Edited::old_range`], which lies inside the target entry's own lines (or
/// is an empty range between entries, for an insertion), and the grammar has
/// certified that it parses to exactly the edited meaning.
///
/// Multi-file ledgers: an edit applies to one file, the one holding the
/// entry. A loaded directive's span is in its own file's frame, so pass that
/// file's text with [`SpanStart`].
///
/// # Errors
///
/// [`EditError`]: the source does not parse, the address names no entry,
/// the edit does not apply to it, or the result does not certify.
pub fn apply<G, A>(
    grammar: &G,
    source: &str,
    at: At<A>,
    edit: &Edit<G::Entry, G::MetaValue, G::Amount>,
) -> Result<Edited, EditError>
where
    G: Grammar,
    A: Address<G::Document>,
{
    let doc = grammar.parse(source)?;
    let target = match at {
        At::Entry(address) => Some(address.resolve(&doc)?),
        At::End if matches!(edit, Edit::Insert { .. }) => None,
        At::End => {
            return Err(EditError::NotApplicable(
                "only an insert can target the end of the file".into(),
            ));
        }
    };
    let planned = grammar.plan(&doc, target, edit)?;
    check_confined(&doc, target, edit, &planned)?;

    let mut text = String::with_capacity(source.len() + planned.insert.len());
    text.push_str(&source[..planned.range.start]);
    text.push_str(&planned.insert);
    text.push_str(&source[planned.range.end..]);

    grammar.certify(&doc, target, edit, &text)?;
    let new_range = planned.range.start..planned.range.start + planned.insert.len();
    Ok(Edited {
        text,
        old_range: planned.range,
        new_range,
    })
}

/// Refuse a planned edit that reaches outside what it may touch: the target
/// entry's span, or, for an insertion, an empty range at a line start (or
/// the end of the file) that is inside no entry. Grammar-neutral, so the
/// byte guarantee does not rest on each grammar getting its ranges right.
fn check_confined<D: Document, E, V, N>(
    doc: &D,
    target: Option<usize>,
    edit: &Edit<E, V, N>,
    planned: &TextEdit,
) -> Result<(), EditError> {
    let source = doc.source();
    let range = &planned.range;
    let entry = target.and_then(|t| doc.entries().get(t));
    let in_bounds = range.start <= range.end
        && range.end <= source.len()
        && source.is_char_boundary(range.start)
        && source.is_char_boundary(range.end);
    let ok = in_bounds
        && if matches!(edit, Edit::Insert { .. }) {
            let at = range.start;
            // A line start, or the start of the first line after a leading
            // BOM (which is no line content).
            let at_line_start = matches!(&source[line_start(source, at)..at], "" | "\u{feff}");
            range.is_empty()
                && (at == source.len() || at_line_start)
                && !doc
                    .entries()
                    .iter()
                    .any(|e| e.span.start < at && at < e.span.end)
        } else {
            entry.is_some_and(|e| e.span.start <= range.start && range.end <= e.span.end)
        };
    if ok {
        Ok(())
    } else {
        Err(EditError::OutsideEntry {
            planned: range.clone(),
            entry: entry.map_or(0..0, |e| e.span.clone()),
        })
    }
}
