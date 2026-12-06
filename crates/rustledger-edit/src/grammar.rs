//! The seam a ledger grammar implements to be editable.

use std::ops::Range;

use crate::{Edit, EditError, TextEdit};

/// One addressable entry of a parsed file: where its own text is.
///
/// `span` runs from the entry's first byte (its date, for a dated entry) to
/// the end of its last line, line break included. It does NOT hold the
/// comments and blank lines above the entry: those stay where they are
/// whatever happens to the entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EntrySpan {
    /// The entry's bytes in the file.
    pub span: Range<usize>,
}

/// A parsed file, as the edit engine sees it: its source and its entries.
pub trait Document {
    /// The source this document was parsed from.
    fn source(&self) -> &str;

    /// Every addressable entry, in source order.
    fn entries(&self) -> &[EntrySpan];
}

/// A ledger grammar that can be edited without disturbing the bytes the edit
/// does not touch.
///
/// The engine ([`apply`](crate::apply)) is grammar-neutral: it resolves the
/// address, asks the grammar for ONE [`TextEdit`], refuses it unless its
/// range lies inside the target entry (or, for an insertion, is an empty
/// range at a line start), splices it, and asks the grammar to certify the
/// result. A grammar decides only what text an operation becomes and what
/// the edited file must mean.
pub trait Grammar {
    /// A parsed file.
    type Document: Document;
    /// A whole entry, as an insert or replace supplies it.
    type Entry: Clone + std::fmt::Debug;
    /// A metadata value.
    type MetaValue: Clone + std::fmt::Debug;
    /// A posting amount.
    type Amount: Clone + std::fmt::Debug;

    /// Parse `source`.
    ///
    /// # Errors
    ///
    /// [`EditError::ParseErrors`] when `source` does not parse cleanly: which
    /// text belongs to which entry is only known for text the parser
    /// understood.
    fn parse(&self, source: &str) -> Result<Self::Document, EditError>;

    /// The text edit that performs `edit`, whose target the engine has
    /// resolved to entry `target` of `doc` (`None` for an insertion at the
    /// end of the file).
    ///
    /// # Errors
    ///
    /// When the grammar cannot express the edit on that entry (no such
    /// posting, a key that is not there to remove, an entry of a kind the
    /// operation does not apply to, a value it cannot render).
    fn plan(
        &self,
        doc: &Self::Document,
        target: Option<usize>,
        edit: &Edit<Self::Entry, Self::MetaValue, Self::Amount>,
    ) -> Result<TextEdit, EditError>;

    /// Check that `edited`, the text the planned edit produced, parses
    /// cleanly and means exactly what `doc` meant with `edit` applied to
    /// entry `target`: every other entry unchanged, the edited one as asked.
    ///
    /// # Errors
    ///
    /// [`EditError::NotCertified`] naming the first difference.
    fn certify(
        &self,
        doc: &Self::Document,
        target: Option<usize>,
        edit: &Edit<Self::Entry, Self::MetaValue, Self::Amount>,
        edited: &str,
    ) -> Result<(), EditError>;
}
