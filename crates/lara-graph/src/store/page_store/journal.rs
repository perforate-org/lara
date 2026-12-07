//! The extents a store has allocated since a mark, so that a write that fails after many
//! allocations, too many to undo one by one, can give them all back.

use super::Extent;
use alloc::boxed::Box;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// While open, the extents allocated and not released since it opened. Boxed, so that a store
/// carries one word for it: a wider field cost reads that never journal up to 1%.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(super) struct Journal(Option<Box<Held>>);

/// What an open journal holds.
#[derive(Default)]
struct Held {
    /// In the order they were allocated. A bulk load releases few extents, mostly ones it has
    /// just allocated, so a release looks from the end.
    extents: Vec<Extent>,
}

/// How a journaled write ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Settle {
    /// It succeeded: its allocations stay.
    Keep,
    /// It failed: every extent it allocated and still holds goes back.
    GiveBack,
}

impl Journal {
    /// A journal not open.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    pub(super) const fn closed() -> Self {
        Self(None)
    }

    /// Opens the journal, empty.
    pub(super) fn open(&mut self) {
        self.0 = Some(Box::default());
    }

    /// Closes the journal, returning the extents it holds.
    pub(super) fn close(&mut self) -> Vec<Extent> {
        self.0.take().map(|held| held.extents).unwrap_or_default()
    }

    /// Notes `extent`, just allocated, while the journal is open.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    pub(super) fn allocated(&mut self, extent: Extent) {
        if let Some(held) = &mut self.0 {
            held.extents.push(extent);
        }
    }

    /// Forgets `extent`, just released, while the journal is open.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    pub(super) fn released(&mut self, extent: Extent) {
        if let Some(held) = &mut self.0 {
            held.forget(extent);
        }
    }
}

impl Held {
    /// Forgets `extent`, if it was allocated while the journal was open. Out of line: outside a
    /// bulk load, a release pays for the journal's check alone.
    #[cold]
    #[inline(never)]
    fn forget(&mut self, extent: Extent) {
        if let Some(at) = self.extents.iter().rposition(|&e| e == extent) {
            self.extents.swap_remove(at);
        }
    }
}
