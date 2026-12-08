//! The memory, as the proofs see it: the one trusted layer.
//!
//! Every read takes a `Span` (`span`) covering what it reads and returns what that token says the bytes
//! hold; every write takes one covering what it writes, mutably, and changes its bytes alone.
//! Nothing here is proved: each function's specification is what the memory does, and what the
//! rest of the store's proofs build on.

use lara_graph::{GrowFailed, Memory};
#[cfg(verus_keep_ghost)]
use vstd::bytes::{
    spec_u32_from_le_bytes, spec_u32_to_le_bytes, spec_u64_from_le_bytes, spec_u64_to_le_bytes,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::span::{Span, written};

/// Bytes per page of the memory: [`Bytes::grow`] counts in these.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MEMORY_PAGE: u64 = 65_536;
const _: () = assert!(MEMORY_PAGE == lara_graph::PAGE_SIZE);

/// The memory a store owns.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub(crate) struct Bytes<M> {
    memory: M,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M> Bytes<M> {
    /// How many bytes the memory holds.
    pub(crate) uninterp spec fn backed(&self) -> nat;

    /// A token owns bytes the memory holds: every token comes from them, and the memory never
    /// shrinks.
    pub(crate) axiom fn within(&self, tracked span: &Span)
        ensures
            span.end() <= self.backed();
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Bytes<M> {
    /// Takes `memory`, with the token for every byte it holds: the first token of all.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> whole: Tracked<Span>
        ensures
            whole@.start() == 0,
            whole@.bytes().len() == r.backed(),
            r.backed() % (MEMORY_PAGE as nat) == 0,
    ))]
    pub(crate) fn new(memory: M) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked::assume_new());
        Self { memory }
    }

    /// The memory back, for a store that is done with it.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    pub(crate) fn into_memory(self) -> M {
        self.memory
    }

    /// How many bytes the memory holds.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as nat == self.backed(),
    ))]
    pub(crate) fn len(&self) -> u64 {
        self.memory.size().saturating_mul(MEMORY_PAGE)
    }

    /// Grows the memory by `pages` of [`MEMORY_PAGE`] bytes, returning the token for the bytes
    /// added, which hold zeros. Failing, it changes nothing and returns an empty token.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> more: Tracked<Span>
        ensures
            more@.start() == old(self).backed(),
            match r {
                Ok(()) => {
                    &&& final(self).backed() == old(self).backed() + pages * MEMORY_PAGE
                    &&& more@.bytes() == Seq::new((pages * MEMORY_PAGE) as nat, |_i: int| 0u8)
                },
                Err(_) => final(self).backed() == old(self).backed() && more@.bytes().len() == 0,
            },
    ))]
    pub(crate) fn grow(&mut self, pages: u64) -> Result<(), GrowFailed> {
        let grown = self.memory.grow(pages).map(|_| ());
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked::assume_new());
        grown
    }

    /// Fills `buf` with the bytes at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&Span>
        requires
            span.covers(offset as int, old(buf)@.len() as int),
        ensures
            final(buf)@ == span.at(offset as int, old(buf)@.len() as int),
    ))]
    #[cfg_attr(
        not(any(test, verus_keep_ghost)),
        expect(
            dead_code,
            reason = "node records and buckets (stage N2) read and write spans"
        )
    )]
    pub(crate) fn read(&self, offset: u64, buf: &mut [u8]) {
        self.memory.read(offset, buf);
    }

    /// Writes `data` at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
        requires
            old(span).covers(offset as int, data@.len() as int),
        ensures
            final(span).start() == old(span).start(),
            final(span).bytes() == written(old(span).bytes(), offset - old(span).start(), data@),
    ))]
    #[cfg_attr(
        not(any(test, verus_keep_ghost)),
        expect(
            dead_code,
            reason = "node records and buckets (stage N2) read and write spans"
        )
    )]
    pub(crate) fn write(&self, offset: u64, data: &[u8]) {
        self.memory.write(offset, data);
    }

    /// The `u32` stored little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            span.covers(offset as int, 4),
        ensures
            r == spec_u32_from_le_bytes(span.at(offset as int, 4)),
    ))]
    pub(crate) fn read_u32(&self, offset: u64) -> u32 {
        let mut word = [0; 4];
        self.memory.read(offset, &mut word);
        u32::from_le_bytes(word)
    }

    /// Stores `value` little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
        requires
            old(span).covers(offset as int, 4),
        ensures
            final(span).start() == old(span).start(),
            final(span).bytes() == written(old(span).bytes(), offset - old(span).start(), spec_u32_to_le_bytes(value)),
    ))]
    pub(crate) fn write_u32(&self, offset: u64, value: u32) {
        self.memory.write(offset, &value.to_le_bytes());
    }

    /// The `u64` stored little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            span.covers(offset as int, 8),
        ensures
            r == spec_u64_from_le_bytes(span.at(offset as int, 8)),
    ))]
    pub(crate) fn read_u64(&self, offset: u64) -> u64 {
        let mut word = [0; 8];
        self.memory.read(offset, &mut word);
        u64::from_le_bytes(word)
    }

    /// Stores `value` little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
        requires
            old(span).covers(offset as int, 8),
        ensures
            final(span).start() == old(span).start(),
            final(span).bytes() == written(old(span).bytes(), offset - old(span).start(), spec_u64_to_le_bytes(value)),
    ))]
    pub(crate) fn write_u64(&self, offset: u64, value: u64) {
        self.memory.write(offset, &value.to_le_bytes());
    }
}

/// Reads that need no token, for reopening a store ([`super::open`]), and the node records' and
/// buckets' reads and writes ([`Store::read`](super::Store::read)), not yet proved: nothing proved
/// relies on what they return, and they write only inside node records and extents the store
/// handed out.
impl<M: Memory> Bytes<M> {
    /// Reads `buf.len()` bytes at `offset`.
    pub(crate) fn load(&self, offset: u64, buf: &mut [u8]) {
        self.memory.read(offset, buf);
    }

    /// Writes `data` at `offset`.
    pub(crate) fn store(&self, offset: u64, data: &[u8]) {
        self.memory.write(offset, data);
    }

    /// The `u32` stored little-endian at `offset`.
    pub(crate) fn peek_u32(&self, offset: u64) -> u32 {
        let mut word = [0; 4];
        self.memory.read(offset, &mut word);
        u32::from_le_bytes(word)
    }

    /// The `u64` stored little-endian at `offset`.
    pub(crate) fn peek_u64(&self, offset: u64) -> u64 {
        let mut word = [0; 8];
        self.memory.read(offset, &mut word);
        u64::from_le_bytes(word)
    }
}
