//! How an edit names the entry it targets.
//!
//! Addressing is a trait so that what names an entry can grow without the
//! engine or any grammar changing: today an entry is named by where it is
//! (a byte offset, a line, the span the parser or loader reported); the
//! stable identity of decision S3 (written ID, then source IDs, then rule
//! identity, then content hash with a fingerprint) will be one more
//! implementation of [`Address`].

use std::ops::Range;

use crate::{Document, EditError};

/// Something that names one entry of a parsed file.
pub trait Address<D: Document + ?Sized> {
    /// The index, into [`Document::entries`], of the entry this names.
    ///
    /// # Errors
    ///
    /// [`EditError::NoEntry`] when no entry answers to it.
    fn resolve(&self, doc: &D) -> Result<usize, EditError>;
}

/// The entry whose text holds this byte offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ByteOffset(pub usize);

impl<D: Document + ?Sized> Address<D> for ByteOffset {
    fn resolve(&self, doc: &D) -> Result<usize, EditError> {
        doc.entries()
            .iter()
            .position(|e| e.span.contains(&self.0))
            .ok_or_else(|| EditError::NoEntry(format!("no entry at byte {}", self.0)))
    }
}

/// The entry with a line (1-based) among its own lines.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Line(pub usize);

impl<D: Document + ?Sized> Address<D> for Line {
    fn resolve(&self, doc: &D) -> Result<usize, EditError> {
        let source = doc.source();
        let none = || EditError::NoEntry(format!("no entry on line {}", self.0));
        if self.0 == 0 {
            return Err(none());
        }
        // The byte offset the line starts at.
        let start = if self.0 == 1 {
            0
        } else {
            source
                .match_indices('\n')
                .nth(self.0 - 2)
                .map(|(i, _)| i + 1)
                .ok_or_else(none)?
        };
        let end = source[start..]
            .find('\n')
            .map_or(source.len(), |i| start + i);
        doc.entries()
            .iter()
            .position(|e| e.span.start <= end && start < e.span.end)
            .ok_or_else(none)
    }
}

/// The entry that starts where this span starts: the span a parse or a load
/// reported for a directive (`Spanned::span`), so a caller holding a loaded
/// directive can name it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpanStart(pub Range<usize>);

impl<D: Document + ?Sized> Address<D> for SpanStart {
    fn resolve(&self, doc: &D) -> Result<usize, EditError> {
        doc.entries()
            .iter()
            .position(|e| e.span.start == self.0.start)
            .ok_or_else(|| EditError::NoEntry(format!("no entry starts at byte {}", self.0.start)))
    }
}
