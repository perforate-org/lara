//! The values a column scan wants: a range of values, and which blocks it can skip.

use super::block::{Cell, int};
use crate::id::Width;
use core::ops::{Bound, RangeBounds};

/// A range of a column's values, compared as big-endian unsigned integers (for values wider than
/// eight bytes, byte by byte, which orders them the same way).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Within<'a> {
    low: Bound<&'a [u8]>,
    high: Bound<&'a [u8]>,
    /// The range as inclusive integers, for blocks of values up to eight bytes; `None` when it
    /// holds no value.
    ints: Option<(u64, u64)>,
    /// Whether blocks keep their smallest and largest value (values up to eight bytes).
    bounded: Bounded,
}

/// Whether a column's blocks keep their smallest and largest value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bounded {
    Yes,
    No,
}

/// How much of a block a range takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Overlap {
    /// None of its values.
    Nothing,
    /// Some of its values, maybe: check each.
    Some,
    /// Every one of its values.
    All,
}

impl<'a> Within<'a> {
    /// Every value.
    pub(crate) const ALL: Within<'static> = Within {
        low: Bound::Unbounded,
        high: Bound::Unbounded,
        ints: Some((0, u64::MAX)),
        bounded: Bounded::No,
    };

    /// The values between `low` and `high` of a column of `width`; each bound is `width` long.
    pub(crate) fn new(width: Width, (low, high): (Bound<&'a [u8]>, Bound<&'a [u8]>)) -> Self {
        let bounded = if width.get() <= 8 {
            Bounded::Yes
        } else {
            Bounded::No
        };
        // The largest value of `width` bytes, as an integer.
        let top = u64::MAX >> (8 * 8u32.saturating_sub(u32::from(width.get())).min(7));
        let from = match low {
            Bound::Unbounded => Some(0),
            Bound::Included(bytes) => Some(int(bytes)),
            Bound::Excluded(bytes) => int(bytes).checked_add(1),
        };
        let to = match high {
            Bound::Unbounded => Some(top),
            Bound::Included(bytes) => Some(int(bytes)),
            Bound::Excluded(bytes) => int(bytes).checked_sub(1),
        };
        let ints = from.zip(to).filter(|(from, to)| from <= to && *from <= top);
        Self {
            low,
            high,
            ints,
            bounded,
        }
    }

    /// Whether the range holds no value: then no block need be read.
    pub(crate) const fn is_empty(&self) -> bool {
        matches!(self.bounded, Bounded::Yes) && self.ints.is_none()
    }

    /// How much of `cell`'s block the range takes, by the block's smallest and largest value.
    pub(crate) fn overlap(&self, cell: &Cell) -> Overlap {
        if matches!((self.low, self.high), (Bound::Unbounded, Bound::Unbounded)) {
            return Overlap::All;
        }
        if self.bounded == Bounded::No {
            return Overlap::Some;
        }
        let Some((from, to)) = self.ints else {
            return Overlap::Nothing;
        };
        let (low, high) = cell.bounds();
        if high < from || low > to {
            Overlap::Nothing
        } else if from <= low && high <= to {
            Overlap::All
        } else {
            Overlap::Some
        }
    }

    /// Whether `value` is in the range.
    pub(crate) fn holds(&self, value: &[u8]) -> bool {
        (self.low, self.high).contains(&value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn width(n: u16) -> Width {
        Width::new(n).unwrap_or_else(|| unreachable!())
    }

    #[test]
    fn an_excluded_bound_past_the_end_is_empty() {
        let max = [0xff; 2];
        let within = Within::new(width(2), (Bound::Excluded(&max), Bound::Unbounded));
        assert!(within.is_empty());
        let zero = [0; 2];
        let within = Within::new(width(2), (Bound::Unbounded, Bound::Excluded(&zero)));
        assert!(within.is_empty());
    }

    #[test]
    fn wide_values_are_never_empty_by_their_integers() {
        let low = [9; 12];
        let high = [1; 12];
        let within = Within::new(width(12), (Bound::Included(&low), Bound::Included(&high)));
        assert!(!within.is_empty());
        assert!(!within.holds(&[5; 12]));
    }

    #[test]
    fn holds_compares_bytes_in_order() {
        let low = [0, 3];
        let high = [1, 0];
        let within = Within::new(width(2), (Bound::Included(&low), Bound::Excluded(&high)));
        assert!(within.holds(&[0, 3]));
        assert!(within.holds(&[0, 0xff]));
        assert!(!within.holds(&[1, 0]));
        assert!(!within.holds(&[0, 2]));
    }
}
