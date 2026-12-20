//! Reads of the extents held aside, each through its token: copied into a buffer, or where they
//! lie when the memory lends them.

#[cfg(verus_keep_ghost)]
use super::super::Span;
use super::super::Store;
use super::super::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Store<M> {
    /// Fills `buf` with the bytes at `offset` of a page held aside, whose token is `span`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&Span>
        requires
            self.wf(),
            span.id() == self.id(),
            span.covers(offset as int, old(buf)@.len() as int),
        ensures
            final(buf)@ == span.at(offset as int, old(buf)@.len() as int),
    ))]
    pub(crate) fn read_aside(&self, offset: u64, buf: &mut [u8]) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        self.bytes.read(offset, buf);
    }

    /// The `len` bytes at `offset` of a page held aside, whose token is `span`, where they lie,
    /// if the memory lends them ([`Memory::slice`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            self.wf(),
            span.id() == self.id(),
            span.covers(offset as int, len as int),
        ensures
            r matches Some(bytes) ==> bytes@ == span.at(offset as int, len as int),
    ))]
    #[inline]
    pub(crate) fn slice_aside(&self, offset: u64, len: usize) -> Option<&[u8]> {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        self.bytes.slice(offset, len)
    }

    /// The bytes at `offset` of a page held aside, whose token is `span`, as many as `buf` holds:
    /// where they lie if the memory lends them, and read into `buf` otherwise.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            self.wf(),
            span.id() == self.id(),
            span.covers(offset as int, old(buf)@.len() as int),
        ensures
            r@ == span.at(offset as int, old(buf)@.len() as int),
            final(buf)@.len() == old(buf)@.len(),
    ))]
    pub(crate) fn aside_bytes<'a>(&'a self, offset: u64, buf: &'a mut [u8]) -> &'a [u8] {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        let lent = self.slice_aside(offset, buf.len());
        if let Some(bytes) = lent {
            return bytes;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        self.read_aside(offset, buf);
        buf
    }
}
