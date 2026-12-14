//! How many free extents each page holds, so that the slabs know, without reading a free list,
//! when a class has pages all of whose extents are free.
//!
//! The counts live in memory only and are never trusted: a sweep still finds the pages it gives
//! back by ordering extents of the free list ([`super::sweep`]). They decide whether a sweep is
//! worth its cost, which grows with the free list, and which of the extents it takes it orders:
//! those on the pages the counts show whole ([`Whole::swept`]). A count is never more than the
//! free extents on its page: it starts at 0, both for a store being formatted and for one being
//! reopened (which only leaves pages unseen), rises with each extent freed and falls with each
//! one taken. A class's counts are all its free extents ([`Seen::All`]) once every one of them
//! was freed under these counts: from the start in a store being formatted, and from its first
//! sweep, which takes them all and frees the ones it keeps, in one reopened.

use super::super::header::PAGE;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The pages tracked: past these a page's extents are not counted, which only leaves the page
/// unseen. 2^32 pages of 4 KiB span 16 TiB.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TRACKED: u64 = 1 << 32;

/// Added to the count of a page a sweep found whole, until the sweep ends ([`Whole::swept`]):
/// more than any count, a page holding at most 256 extents.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MARK: u16 = 1024;

/// How many of a class's free extents the counts have seen.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Seen {
    /// Those freed since the store was opened: a page may have more free extents than its
    /// count.
    Some,
    /// All of them: a page all of whose extents are free has a count that says so.
    All,
}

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
        let stored = self.counts[i];
        let count = Self::count(stored);
        if u64::from(count) >= per {
            return Change::Kept;
        }
        self.counts[i] = stored + 1;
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
        let stored = self.counts[i];
        let count = Self::count(stored);
        if count == 0 {
            return Change::Kept;
        }
        self.counts[i] = stored - 1;
        if u64::from(count) == PAGE / size {
            Change::Turned
        } else {
            Change::Kept
        }
    }

    /// The count in what a page stores: without the mark of a sweep.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r <= stored,
            stored < MARK ==> r == stored,
            stored >= MARK ==> r + MARK == stored,
    ))]
    const fn count(stored: u16) -> u16 {
        if stored >= MARK {
            stored - MARK
        } else {
            stored
        }
    }

    /// Whether the page of the extent of `size` bytes at `offset` had all its extents free when
    /// a sweep first asked of it: the page is marked then, so that the answer stays as the sweep
    /// takes its extents, until [`Self::unmark`].
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            size >= 16,
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn swept(&mut self, offset: u64, size: u64) -> bool {
        let Some(i) = Self::page(offset) else {
            return false;
        };
        if i >= self.counts.len() {
            return false;
        }
        let stored = self.counts[i];
        if stored >= MARK {
            return true;
        }
        if u64::from(stored) == PAGE / size {
            self.counts[i] = stored + MARK;
            true
        } else {
            false
        }
    }

    /// Takes the mark of a sweep off the page holding `offset`.
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn unmark(&mut self, offset: u64) {
        let Some(i) = Self::page(offset) else {
            return;
        };
        if i >= self.counts.len() {
            return;
        }
        let stored = self.counts[i];
        if stored >= MARK {
            self.counts[i] = stored - MARK;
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
    fn a_sweep_sees_a_whole_page_whole_until_it_ends() {
        let mut whole = Whole::new();
        let (page, other) = (3 * PAGE, 4 * PAGE);
        for k in 0..4 {
            assert_eq!(whole.freed(page + k * 1024, 1024) == Change::Turned, k == 3);
        }
        whole.freed(other, 1024);
        assert!(!whole.swept(other, 1024));
        // Each extent of the whole page is seen so, though the ones before it were taken.
        for k in 0..4 {
            assert!(whole.swept(page + k * 1024, 1024));
            assert_eq!(whole.taken(page + k * 1024, 1024) == Change::Turned, k == 0);
        }
        whole.unmark(page);
        assert!(!whole.swept(page, 1024));
        // The counts go on as if no sweep had marked the page.
        for k in 0..4 {
            assert_eq!(whole.freed(page + k * 1024, 1024) == Change::Turned, k == 3);
        }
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
