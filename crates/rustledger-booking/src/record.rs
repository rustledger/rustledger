//! What booking established about the stream it booked, for the late
//! validator to read instead of recomputing it.
//!
//! The pipeline books a stream and then validates it (`sort → synth-plugins
//! → Early → book → regular-plugins → Late → finalize`). Late used to
//! re-derive two things booking had already computed on the very same
//! directives in the very same order:
//!
//! - **Each transaction's balance residual.** Interpolation sums every
//!   posting's weight to find what an elided amount must be; for a
//!   transaction it writes nothing to, that sum is the balance check's fast
//!   tier ([`crate::Rollback::residual_zero`]).
//! - **The inventory updates.** Booking's engine applied every posting,
//!   through the same `Inventory` operations in the same order as the
//!   validator's `update_inventories`, and refused (and removed from the
//!   stream) every transaction one of them failed for. So on that stream the
//!   validator's own updates can report nothing; it needs to replay only the
//!   accounts whose inventory it reads (a `balance`, `close` or `pad`).
//!
//! A [`BookingRecord`] carries both facts, and is valid only for the exact
//! stream booking produced: the loader hands it to the validator only when
//! no regular plugin changed that stream (an all-`Keep` op set changes
//! nothing). Every other caller (the LSP's single-pass pipeline, the FFI's
//! standalone validation, tests) passes none, and the validator recomputes
//! as it always did.

/// Facts booking established about each directive of the stream it booked,
/// by the directive's index in that stream (after the transactions booking
/// refused were taken out of it).
///
/// Holding one asserts the contract the validator relies on: every
/// transaction of the stream was booked, interpolated and applied by one
/// [`crate::BookingEngine`], in stream order, and nothing has changed the
/// stream since.
#[derive(Debug, Clone, Default)]
pub struct BookingRecord {
    /// Per directive, whether it is a transaction whose
    /// [`crate::AppliedTransaction::residual_zero`] was `true`.
    residual_zero: Vec<bool>,
}

impl BookingRecord {
    /// An empty record for a stream of `len` directives, with no verdicts.
    #[must_use]
    pub fn with_len(len: usize) -> Self {
        Self {
            residual_zero: vec![false; len],
        }
    }

    /// Record that the transaction at `index` balanced exactly as booked
    /// ([`crate::AppliedTransaction::residual_zero`]). An index past the
    /// end is ignored.
    pub fn note_residual_zero(&mut self, index: usize) {
        if let Some(slot) = self.residual_zero.get_mut(index) {
            *slot = true;
        }
    }

    /// Whether the transaction at `index` balanced exactly as booked: its
    /// residual is zero in every currency, so the balance check has nothing
    /// to report. `false` for any other directive or index.
    #[must_use]
    pub fn residual_zero(&self, index: usize) -> bool {
        self.residual_zero.get(index).copied().unwrap_or(false)
    }

    /// The number of directives in the stream this record describes.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.residual_zero.len()
    }

    /// Whether the stream this record describes is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.residual_zero.is_empty()
    }

    /// Take out the directives at the indices `remove` says (ascending
    /// order of the original stream), as the booked stream drops the
    /// transactions booking refused, so the record indexes the stream that
    /// remains.
    pub fn remove_where(&mut self, mut remove: impl FnMut(usize) -> bool) {
        let mut i = 0;
        self.residual_zero.retain(|_| {
            let keep = !remove(i);
            i += 1;
            keep
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_booking_record_remove_where_reindexes_the_rest() {
        let mut record = BookingRecord::with_len(4);
        record.note_residual_zero(1);
        record.note_residual_zero(3);
        record.note_residual_zero(9);
        record.remove_where(|i| i == 0 || i == 2);
        assert_eq!(record.len(), 2);
        assert!(record.residual_zero(0));
        assert!(record.residual_zero(1));
        assert!(!record.residual_zero(2));
    }
}
