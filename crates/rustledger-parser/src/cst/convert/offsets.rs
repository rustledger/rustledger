//! The conversion's per-item side tables of source offsets (`Conversion`'s
//! `converted` and `all_starts`), stored as narrow as the source allows.
//!
//! They hold one row per top-level item and live until the end of the parse,
//! so they count toward its peak memory: at `usize` they cost 48 bytes per
//! item (with the `directive_starts` table they used to duplicate), at `u32`
//! 20. A source of at most `u32::MAX` bytes (every file rowan's `u32` offsets
//! can address) takes the `u32` rows; a longer one keeps the `usize` rows
//! the parser always had, so its offsets are stored exactly as before, never
//! wrapped.

/// An offset as an [`OffsetTable`] stores it: `u32` or `usize`.
pub(super) trait Offset: Copy + Ord {
    /// The offset as a `usize` (lossless: `usize` is at least 32 bits on
    /// every target rustledger builds for).
    fn widen(self) -> usize;
}

impl Offset for u32 {
    #[inline]
    fn widen(self) -> usize {
        self as usize
    }
}

impl Offset for usize {
    #[inline]
    fn widen(self) -> usize {
        self
    }
}

/// Rows of `N` offsets (BOM frame), `u32` when every offset of the source
/// fits one, else `usize`.
#[derive(Debug)]
pub(super) enum OffsetTable<const N: usize> {
    Narrow(Vec<[u32; N]>),
    Wide(Vec<[usize; N]>),
}

impl<const N: usize> OffsetTable<N> {
    /// An empty table for offsets into `source` (the whole source, BOM
    /// included: every BOM-frame offset is at most its length).
    pub(super) fn for_source(source: &str) -> Self {
        if u32::try_from(source.len()).is_ok() {
            Self::Narrow(Vec::new())
        } else {
            Self::Wide(Vec::new())
        }
    }

    pub(super) const fn len(&self) -> usize {
        match self {
            Self::Narrow(rows) => rows.len(),
            Self::Wide(rows) => rows.len(),
        }
    }

    pub(super) fn reserve(&mut self, additional: usize) {
        match self {
            Self::Narrow(rows) => rows.reserve(additional),
            Self::Wide(rows) => rows.reserve(additional),
        }
    }

    /// Appends `row`. A narrow table's offsets all fit a `u32`
    /// ([`Self::for_source`]); one that does not is a bug, not a wrap.
    #[inline]
    pub(super) fn push(&mut self, row: [usize; N]) {
        match self {
            Self::Narrow(rows) => {
                // One test for the row: an offset past `u32::MAX` sets a bit
                // above it in the OR of them all.
                let all = row.iter().fold(0, |acc, &at| acc | at);
                assert!(
                    u32::try_from(all).is_ok(),
                    "an offset into a source of at most u32::MAX bytes"
                );
                rows.push(row.map(|at| at as u32));
            }
            Self::Wide(rows) => rows.push(row),
        }
    }

    /// The `k`th row, if any.
    #[inline]
    pub(super) fn get(&self, k: usize) -> Option<[usize; N]> {
        match self {
            Self::Narrow(rows) => rows.get(k).map(|row| row.map(|at| at as usize)),
            Self::Wide(rows) => rows.get(k).copied(),
        }
    }

    /// Every row, in order.
    pub(super) fn iter(&self) -> impl Iterator<Item = [usize; N]> + '_ {
        (0..self.len()).filter_map(|k| self.get(k))
    }

    /// Appends every row of `other`, a table of the same source.
    pub(super) fn append(&mut self, other: Self) {
        match (self, other) {
            (Self::Narrow(rows), Self::Narrow(more)) => rows.extend(more),
            (Self::Wide(rows), Self::Wide(more)) => rows.extend(more),
            (this, other) => {
                this.reserve(other.len());
                for row in other.iter() {
                    this.push(row);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::OffsetTable;

    #[test]
    fn test_offset_table_for_source_is_narrow_for_a_normal_source() {
        assert!(matches!(
            OffsetTable::<2>::for_source("2024-01-01 open Assets:A\n"),
            OffsetTable::Narrow(_)
        ));
    }

    /// Both widths hold and give back the same rows.
    #[test]
    fn test_offset_table_widths_agree() {
        let rows = [[3, 5, 9], [10, 12, 20], [21, 21, u32::MAX as usize]];
        let mut narrow = OffsetTable::<3>::Narrow(Vec::new());
        let mut wide = OffsetTable::<3>::Wide(Vec::new());
        for row in rows {
            narrow.push(row);
            wide.push(row);
        }
        assert_eq!(narrow.iter().collect::<Vec<_>>(), rows);
        assert_eq!(wide.iter().collect::<Vec<_>>(), rows);
        assert_eq!(narrow.get(3), None);
    }

    /// A wide table keeps an offset past `u32::MAX` exactly.
    #[test]
    #[cfg(target_pointer_width = "64")]
    fn test_offset_table_wide_keeps_offsets_past_u32() {
        let far = u32::MAX as usize + 7;
        let mut wide = OffsetTable::<2>::Wide(Vec::new());
        wide.push([far, far + 1]);
        assert_eq!(wide.get(0), Some([far, far + 1]));
    }

    /// Appending a table of the other width keeps every row.
    #[test]
    fn test_offset_table_append_mixed_widths() {
        let mut wide = OffsetTable::<2>::Wide(vec![[1, 2]]);
        wide.append(OffsetTable::Narrow(vec![[3, 4]]));
        assert_eq!(wide.iter().collect::<Vec<_>>(), [[1, 2], [3, 4]]);
        let mut narrow = OffsetTable::<2>::Narrow(vec![[1, 2]]);
        narrow.append(OffsetTable::Wide(vec![[3, 4]]));
        assert_eq!(narrow.iter().collect::<Vec<_>>(), [[1, 2], [3, 4]]);
    }

    /// A narrow table refuses an offset that does not fit rather than
    /// wrapping it.
    #[test]
    #[cfg(target_pointer_width = "64")]
    #[should_panic(expected = "an offset into a source of at most u32::MAX bytes")]
    fn test_offset_table_narrow_push_past_u32_panics() {
        let mut narrow = OffsetTable::<1>::Narrow(Vec::new());
        narrow.push([u32::MAX as usize + 1]);
    }
}
