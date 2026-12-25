//! Moving bytes of the extents the graph owns where they lie.

use super::super::Store;
use super::super::memory::Memory;
#[cfg(verus_keep_ghost)]
use super::super::{bytes_of, placed_map};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Store<M> {
    /// Copies the `len` bytes at `from` to `to`, all of which the graph owns, where they lie, if
    /// the memory does that ([`Memory::copy_within`]), and says whether it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            len > 0,
            old(self).wf(),
            old(self).owns(from as int, len as int),
            old(self).owns(to as int, len as int),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).spare() == old(self).spare(),
            final(self).owned() == if r {
                placed_map(old(self).owned(), to as int, bytes_of(old(self).owned(), from as nat, len as nat))
            } else {
                old(self).owned()
            },
            final(self).nodes() == old(self).nodes(),
            forall|i: int| #[trigger] final(self).spec_record_at(i) == old(self).spec_record_at(i),
            forall|i: int| #[trigger] final(self).record_bytes(i) == old(self).record_bytes(i),
    ))]
    #[inline]
    pub(crate) fn copy_within(&mut self, from: u64, to: u64, len: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.graph.borrow_mut()));
        self.bytes.copy_in(from, to, len)
    }
}
