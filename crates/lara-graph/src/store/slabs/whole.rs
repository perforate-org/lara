//! How many free extents each page holds, so that the slabs know, without reading a free list,
//! when a class has pages all of whose extents are free.
//!
//! The counts live in memory only and are never trusted: a sweep still finds the pages it gives
//! back by ordering the free list ([`super::sweep`]). They only decide whether a sweep is worth
//! its cost, which grows with the free list. A count is never more than the free extents on its
//! page: it starts at 0, both for a store being formatted and for one being reopened (which
//! only leaves pages unseen), rises with each extent freed and falls with each one taken.

use super::super::header::PAGE;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The pages tracked: past these a page's extents are not counted, which only leaves the page
/// unseen. 2^32 pages of 4 KiB span 16 TiB.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TRACKED: u64 = 1 << 32;

/// Whether an extent freed or taken changed whether its page is whole: all of the page's
/// extents free.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Change {
    /// The page became whole, or stopped being whole.
    Turned,
    /// The page is as whole as it was.
    Kept,
}

/// The free extents on each page, by page number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Default)]
pub(crate) struct Whole {
    counts: Vec<u16>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Whole {
    /// No page counted.
    pub(crate) const fn new() -> Self {
        Self { counts: Vec::new() }
    }

    /// The index of the page holding `offset`, if it is tracked.
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no specification of `usize::try_from(u64)`; the page is below 2^32"
    )]
    fn page(offset: u64) -> Option<usize> {
        let page = offset / PAGE;
        if page < TRACKED {
            Some(page as usize)
        } else {
            None
        }
    }

    /// Counts an extent of `size` bytes freed at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            size >= 16,
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn freed(&mut self, offset: u64, size: u64) -> Change {
        let Some(i) = Self::page(offset) else {
            return Change::Kept;
        };
        if self.counts.len() <= i {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.counts@.len() <= i + 1,
                decreases i + 1 - self.counts@.len(),
            ))]
            while self.counts.len() <= i {
                self.counts.push(0);
            }
        }
        let per = PAGE / size;
        let count = self.counts[i];
        if u64::from(count) >= per {
            return Change::Kept;
        }
        self.counts[i] = count + 1;
        if u64::from(count) + 1 == per {
            Change::Turned
        } else {
            Change::Kept
        }
    }

    /// Counts an extent of `size` bytes taken at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            size >= 16,
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn taken(&mut self, offset: u64, size: u64) -> Change {
        let Some(i) = Self::page(offset) else {
            return Change::Kept;
        };
        if i >= self.counts.len() {
            return Change::Kept;
        }
        let count = self.counts[i];
        if count == 0 {
            return Change::Kept;
        }
        self.counts[i] = count - 1;
        if u64::from(count) == PAGE / size {
            Change::Turned
        } else {
            Change::Kept
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Change, PAGE, Whole};

    #[test]
    fn a_page_turns_whole_with_its_last_free_extent_and_back_with_its_first_taken() {
        let mut whole = Whole::new();
        let page = 3 * PAGE;
        let per = PAGE / 1024;
        for k in 0..per - 1 {
            assert_eq!(whole.freed(page + k * 1024, 1024), Change::Kept);
        }
        assert_eq!(whole.freed(page + (per - 1) * 1024, 1024), Change::Turned);
        assert_eq!(whole.taken(page, 1024), Change::Turned);
        assert_eq!(whole.taken(page + 1024, 1024), Change::Kept);
    }

    #[test]
    fn extents_taken_that_were_never_counted_leave_the_count_at_zero() {
        let mut whole = Whole::new();
        // As after a reopen: extents free before it are taken without having been counted.
        assert_eq!(whole.taken(5 * PAGE, 2048), Change::Kept);
        assert_eq!(whole.freed(5 * PAGE, 2048), Change::Kept);
        assert_eq!(whole.freed(5 * PAGE + 2048, 2048), Change::Turned);
    }
}
