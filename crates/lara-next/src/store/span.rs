//! Owning bytes of the memory, for the proofs.
//!
//! A `Span` is a token for a range of the memory's bytes and what they hold. Tokens are linear:
//! one cannot be copied, only split into two that cover its range or joined from two that are
//! adjacent, so two tokens held at once never overlap (`Span::disjoint`). Every read of the
//! memory needs a token covering what it reads, and every write a token covering what it writes,
//! held mutably; a write changes the bytes of that token alone ([`super::bytes`]). Whoever holds a
//! token therefore knows the bytes under it, and nothing it does not hold can change them.
//!
//! [`super::bytes::Bytes::new`] makes the first token, for every byte the memory holds, and
//! growing the memory makes one for the bytes added: no other code makes a token over bytes.
//! The allocator holds the tokens of what is free and hands one out with every extent it
//! allocates; releasing an extent hands its token back.
//!
//! Trusted, not proved: the axioms below, and that no code but the proved store writes the
//! memory while a store holds it (a memory has one owner at a time).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Owning bytes `[start, start + bytes.len())` of the memory, which hold `bytes`.
pub(crate) tracked struct Span {
    ghost start: nat,
    ghost bytes: Seq<u8>,
}

impl Span {
    /// The first byte owned.
    pub(crate) closed spec fn start(self) -> nat {
        self.start
    }

    /// What the bytes owned hold.
    pub(crate) closed spec fn bytes(self) -> Seq<u8> {
        self.bytes
    }

    /// One past the last byte owned.
    pub(crate) open spec fn end(self) -> nat {
        self.start() + self.bytes().len()
    }

    /// Whether the token owns the `len` bytes at `offset`.
    pub(crate) open spec fn covers(self, offset: int, len: int) -> bool {
        &&& 0 <= len
        &&& self.start() <= offset
        &&& offset + len <= self.end()
    }

    /// What the `len` bytes at `offset` hold, for a token that covers them.
    pub(crate) open spec fn at(self, offset: int, len: int) -> Seq<u8> {
        self.bytes().subrange(offset - self.start(), offset - self.start() + len)
    }

    /// A token that owns no bytes: it grants nothing.
    pub(crate) axiom fn empty(start: nat) -> (tracked r: Span)
        ensures
            r.start() == start,
            r.bytes().len() == 0;

    /// The two tokens for the bytes before `at` and from it.
    pub(crate) axiom fn split(tracked self, at: nat) -> (tracked r: (Span, Span))
        requires
            at <= self.bytes().len(),
        ensures
            r.0.start() == self.start(),
            r.0.bytes() == self.bytes().take(at as int),
            r.1.start() == self.start() + at,
            r.1.bytes() == self.bytes().skip(at as int);

    /// The token for two adjacent tokens' bytes.
    pub(crate) axiom fn join(tracked self, tracked next: Span) -> (tracked r: Span)
        requires
            self.end() == next.start(),
        ensures
            r.start() == self.start(),
            r.bytes() == self.bytes() + next.bytes();

    /// Two tokens held at once do not overlap, unless one is empty.
    pub(crate) axiom fn disjoint(tracked &mut self, tracked other: &Span)
        requires
            old(self).bytes().len() > 0,
            other.bytes().len() > 0,
        ensures
            *final(self) == *old(self),
            final(self).end() <= other.start() || other.end() <= final(self).start();
}

/// Takes the token out of `slot`, leaving an empty one.
pub(crate) proof fn take(tracked slot: &mut Span) -> (tracked r: Span)
    ensures
        r == *old(slot),
        final(slot).bytes().len() == 0,
{
    let tracked mut out = Span::empty(0);
    vstd::modes::tracked_swap(slot, &mut out);
    out
}

/// What `bytes` hold after `data` is written at `at` (`at + data.len()` within them).
pub(crate) open spec fn written(bytes: Seq<u8>, at: int, data: Seq<u8>) -> Seq<u8> {
    bytes.take(at) + data + bytes.skip(at + data.len())
}

/// A write leaves the bytes outside it as they were.
pub(crate) proof fn lemma_written_outside(bytes: Seq<u8>, at: int, data: Seq<u8>, from: int, len: int)
    requires
        0 <= at,
        at + data.len() <= bytes.len(),
        0 <= from,
        0 <= len,
        from + len <= bytes.len(),
        from + len <= at || at + data.len() <= from,
    ensures
        written(bytes, at, data).subrange(from, from + len) == bytes.subrange(from, from + len),
        written(bytes, at, data).len() == bytes.len(),
{
    assert(written(bytes, at, data).subrange(from, from + len) =~= bytes.subrange(from, from + len));
}

/// A write puts `data` where it was written.
pub(crate) proof fn lemma_written_inside(bytes: Seq<u8>, at: int, data: Seq<u8>)
    requires
        0 <= at,
        at + data.len() <= bytes.len(),
    ensures
        written(bytes, at, data).subrange(at, at + data.len()) == data,
        written(bytes, at, data).len() == bytes.len(),
{
    assert(written(bytes, at, data).subrange(at, at + data.len()) =~= data);
}

} // verus!
