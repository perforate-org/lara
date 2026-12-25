//! Where a spread reads its items: a slice of them, or anything that gives its items by index, so
//! that items made from something smaller need not be laid out first.

use super::digit::Item;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What a source holds, as the proofs see it.
mod listed {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg(verus_keep_ghost)]
    verus! {

    /// The items a source gives.
    pub(in crate::graph::bulk) trait Listed<T> {
        /// The items, in order.
        spec fn listed(&self) -> Seq<T>;

        /// The source can give them.
        spec fn ready(&self) -> bool;
    }

    } // verus!

    /// The items a source gives, which only the proofs see.
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait Listed<T> {}

    #[cfg(not(verus_keep_ghost))]
    impl<T, S: ?Sized> Listed<T> for S {}
}

pub(in crate::graph::bulk) use listed::Listed;

/// Items a spread reads by index, each more than once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::graph::bulk) trait Source<T>: Listed<T> {
    /// How many items there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.ready(),
        ensures
            r == self.listed().len(),
    ))]
    fn count(&self) -> usize;

    /// The item at `index`, which is one of them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.ready(),
            index < self.listed().len(),
        ensures
            r == self.listed()[index as int],
    ))]
    fn item(&self, index: usize) -> T;
}

#[cfg(verus_keep_ghost)]
verus! {

impl<T: Item> Listed<T> for [T] {
    open spec fn listed(&self) -> Seq<T> {
        self@
    }

    open spec fn ready(&self) -> bool {
        true
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T: Item> Source<T> for [T] {
    #[inline]
    fn count(&self) -> usize {
        self.len()
    }

    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[inline]
    fn item(&self, index: usize) -> T {
        self[index]
    }
}
