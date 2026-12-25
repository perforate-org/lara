//! The memory, as the proofs see it.
//!
//! # The contract: the one trusted part
//!
//! [`Memory`] states its contract on its methods, in verification builds, over the bytes the
//! memory holds, its `View`: its size is the view's length (a whole number of
//! [`MEMORY_PAGE`]s), a read in bounds returns the view's bytes, a write in bounds changes them
//! and nothing else, and growing appends zeros or, failing, changes nothing. That a memory keeps
//! it, and that no code but the store writes the memory while a store holds it, are all the
//! store's proofs rest on. [`HeapMemory`] is proved to keep it; other memories are trusted to.
//!
//! The functions under "The memory's contract" call [`Memory`] and do nothing else, and are
//! proved from it: they restate it over `view`, in bytes rather than pages.
//!
//! # The rest: proved
//!
//! [`Bytes`] holds the memory and the authority over a ghost map from addresses to bytes, which
//! it keeps equal to the view. Every `Span` is a piece of that map, so whoever holds a span
//! knows what the memory holds under it: every read takes a span covering what it reads and
//! returns that span's bytes, and every write takes one covering what it writes, mutably, and
//! changes its bytes alone.

use crate::error::GrowFailed;
use crate::store::le;
use crate::store::memory::{HeapMemory, Memory, Prefetch};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::{GhostMapAuth, GhostSubmap};

#[cfg(verus_keep_ghost)]
use super::span::{Span, agrees, bytes_of, changes, range, written};
#[cfg(verus_keep_ghost)]
use crate::store::le::{u32_bytes, u32_of, u64_bytes, u64_of};

/// Bytes per page of the memory: [`Bytes::grow`] counts in these.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MEMORY_PAGE: u64 = 65_536;
const _: () = assert!(MEMORY_PAGE == crate::store::memory::PAGE_SIZE);

#[cfg(verus_keep_ghost)]
verus! {

/// The bytes `memory` holds.
pub(crate) open spec fn view<M: Memory>(memory: &M) -> Seq<u8> {
    memory@
}

/// Whether `map` has every address of the `len` bytes at `offset`.
pub(crate) open spec fn owned(map: Map<nat, u8>, offset: int, len: int) -> bool {
    forall|i: nat| offset <= i < offset + len ==> #[trigger] map.dom().contains(i)
}

/// `bytes` after a write of `data` at `offset`: as they were when `data` is empty.
pub(crate) open spec fn after(bytes: Seq<u8>, offset: int, data: Seq<u8>) -> Seq<u8> {
    if data.len() == 0 { bytes } else { written(bytes, offset, data) }
}

/// `map` after a write of `data` at `offset`, at addresses it has.
pub(crate) open spec fn placed_map(map: Map<nat, u8>, offset: int, data: Seq<u8>) -> Map<nat, u8> {
    Map::new(
        map.dom(),
        |a: nat| if offset <= a < offset + data.len() { data[a - offset] } else { map[a] },
    )
}

/// A write of `data` at `at` leaves the `len` owned bytes at `from`, outside it, as they were.
pub(crate) proof fn lemma_outside(map: Map<nat, u8>, at: int, data: Seq<u8>, from: int, len: int)
    requires
        0 <= from,
        0 <= len,
        owned(map, from, len),
        from + len <= at || at + data.len() <= from,
    ensures
        bytes_of(placed_map(map, at, data), from as nat, len as nat) == bytes_of(map, from as nat, len as nat),
{
    assert forall|k: int| 0 <= k < len implies #[trigger] bytes_of(placed_map(map, at, data), from as nat, len as nat)[k]
        == bytes_of(map, from as nat, len as nat)[k] by {
        assert(map.dom().contains((from + k) as nat));
    }
    assert(bytes_of(placed_map(map, at, data), from as nat, len as nat) =~= bytes_of(map, from as nat, len as nat));
}

/// After a write of `data` at `at`, the `len` bytes from byte `j` of it are `data`'s.
pub(crate) proof fn lemma_inside(map: Map<nat, u8>, at: int, data: Seq<u8>, j: int, len: int)
    requires
        0 <= at,
        0 <= j,
        0 <= len,
        j + len <= data.len(),
        owned(map, at, data.len() as int),
    ensures
        bytes_of(placed_map(map, at, data), (at + j) as nat, len as nat) == data.subrange(j, j + len),
{
    assert forall|k: int| 0 <= k < len implies #[trigger] bytes_of(placed_map(map, at, data), (at + j) as nat, len as nat)[k]
        == data.subrange(j, j + len)[k] by {
        assert(map.dom().contains((at + j + k) as nat));
    }
    assert(bytes_of(placed_map(map, at, data), (at + j) as nat, len as nat) =~= data.subrange(j, j + len));
}

/// `k` of the `len` bytes `map` holds at `at`, from byte `j`, are the `k` it holds there.
pub(crate) proof fn lemma_window(map: Map<nat, u8>, at: nat, len: nat, j: nat, k: nat)
    requires
        j + k <= len,
    ensures
        bytes_of(map, at, len).subrange(j as int, (j + k) as int) == bytes_of(map, at + j, k),
{
    assert(bytes_of(map, at, len).subrange(j as int, (j + k) as int) =~= bytes_of(map, at + j, k));
}

/// Lends the `len` bytes of `region` at `offset` as a span, for a write through it.
pub(crate) proof fn lend(tracked region: &mut GhostSubmap<nat, u8>, offset: int, len: int) -> (tracked span: Span)
    requires
        0 <= offset,
        0 <= len,
        owned(old(region)@, offset, len),
    ensures
        span.id() == old(region).id(),
        span.start() == offset,
        span.bytes() == bytes_of(old(region)@, offset as nat, len as nat),
        span.covers(offset, len),
        final(region).id() == old(region).id(),
        final(region)@ == old(region)@.remove_keys(range(offset as nat, len as nat)),
{
    assert(range(offset as nat, len as nat) <= old(region)@.dom());
    let tracked piece = region.split(range(offset as nat, len as nat));
    let tracked span = Span::of(piece, offset as nat, len as nat);
    span
}

/// Takes back into `region` a span [`lend`] lent from `before`, after a write of `data`
/// through it.
pub(crate) proof fn restore(
    tracked region: &mut GhostSubmap<nat, u8>,
    tracked span: Span,
    before: Map<nat, u8>,
    offset: int,
    data: Seq<u8>,
)
    requires
        0 <= offset,
        owned(before, offset, data.len() as int),
        old(region)@ == before.remove_keys(range(offset as nat, data.len())),
        span.id() == old(region).id(),
        span.start() == offset,
        span.bytes() == written(bytes_of(before, offset as nat, data.len()), 0, data),
    ensures
        final(region).id() == old(region).id(),
        final(region)@ == placed_map(before, offset, data),
{
    let len = data.len();
    let tracked (_, _, map) = span.into_parts();
    region.combine(map);
    assert forall|a: nat| #[trigger] region@.dom().contains(a) <==> before.dom().contains(a) by {}
    assert forall|a: nat| offset <= a < offset + len implies #[trigger] map@[a] == data[a - offset] by {
        assert(bytes_of(map@, offset as nat, len)[a - offset] == map@[a]);
    }
    assert(region@ =~= placed_map(before, offset, data));
}

/// `bytes` as a map from addresses.
pub(crate) open spec fn as_map(bytes: Seq<u8>) -> Map<nat, u8> {
    Map::new(Set::<nat>::range(0, bytes.len()), |i: nat| bytes[i as int])
}

} // verus!

// The memory's contract, in bytes.

/// How many bytes `memory` holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as nat == view(memory).len(),
        view(memory).len() % (MEMORY_PAGE as nat) == 0,
))]
fn size_of<M: Memory>(memory: &M) -> u64 {
    let pages = memory.size();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(view(memory).len() % (MEMORY_PAGE as nat) == 0) by (nonlinear_arith)
            requires pages * MEMORY_PAGE == view(memory).len();
    }
    pages.saturating_mul(MEMORY_PAGE)
}

/// Grows `memory` by `pages` of [`MEMORY_PAGE`] bytes, which hold zeros.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        view(old(memory)).len() + pages * MEMORY_PAGE <= u64::MAX,
    ensures
        match r {
            Ok(()) => view(final(memory)) == view(old(memory)) + Seq::new((pages * MEMORY_PAGE) as nat, |_i: int| 0u8),
            Err(_) => view(final(memory)) == view(old(memory)),
        },
))]
fn grow_by<M: Memory>(memory: &mut M, pages: u64) -> Result<(), GrowFailed> {
    memory.grow(pages).map(|_| ())
}

/// The `N` bytes at `offset`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        offset + N <= view(memory).len(),
    ensures
        r@ == view(memory).subrange(offset as int, offset + N),
))]
fn read_at<M: Memory, const N: usize>(memory: &M, offset: u64) -> [u8; N] {
    let mut buf = [0; N];
    memory.read(offset, &mut buf);
    buf
}

/// Fills `buf` with the bytes at `offset`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        offset + old(buf)@.len() <= view(memory).len(),
    ensures
        final(buf)@ == view(memory).subrange(offset as int, offset + old(buf)@.len()),
))]
fn read_into<M: Memory>(memory: &M, offset: u64, buf: &mut [u8]) {
    memory.read(offset, buf);
}

/// The `len` bytes at `offset` where they lie, if the memory lends them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        offset + len <= view(memory).len(),
    ensures
        r matches Some(bytes) ==> bytes@ == view(memory).subrange(offset as int, offset + len),
))]
fn slice_at<M: Memory>(memory: &M, offset: u64, len: usize) -> Option<&[u8]> {
    memory.slice(offset, len)
}

/// Hints that the bytes at `offset` will be read soon ([`Memory::prefetch`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn prefetch_at<M: Memory>(memory: &M, offset: u64) -> Prefetch {
    memory.prefetch(offset)
}

/// Writes `data` at `offset`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        offset + data@.len() <= view(old(memory)).len(),
    ensures
        view(final(memory)) == written(view(old(memory)), offset as int, data@),
))]
fn write_at<M: Memory>(memory: &mut M, offset: u64, data: &[u8]) {
    memory.write(offset, data);
}

/// Copies the `len` bytes at `from` to `to` where they lie, if the memory does that.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        from + len <= view(old(memory)).len(),
        to + len <= view(old(memory)).len(),
    ensures
        view(final(memory)) == if r {
            written(view(old(memory)), to as int, view(old(memory)).subrange(from as int, from + len))
        } else {
            view(old(memory))
        },
))]
fn copy_at<M: Memory>(memory: &mut M, from: u64, to: u64, len: usize) -> bool {
    memory.copy_within(from, to, len)
}

/// A heap memory of one page of zeros.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        view(&r) == Seq::new(MEMORY_PAGE as nat, |_i: int| 0u8),
))]
pub(crate) fn one_page() -> HeapMemory {
    HeapMemory::one_page()
}

// Proved from the contract.

/// The memory a store owns, and the authority over the ghost map of its bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Bytes<M> {
    memory: M,
    #[cfg(verus_keep_ghost)]
    auth: Tracked<GhostMapAuth<nat, u8>>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Bytes<M> {
    /// The ghost map is the memory's bytes.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.auth@@ == as_map(view(&self.memory))
        &&& view(&self.memory).len() <= u64::MAX
    }

    /// The authority every span of this memory is a piece of.
    pub(crate) closed spec fn id(&self) -> Loc {
        self.auth@.id()
    }

    /// How many bytes the memory holds.
    pub(crate) closed spec fn backed(&self) -> nat {
        view(&self.memory).len()
    }

    /// The bytes the memory holds.
    pub(crate) closed spec fn contents(&self) -> Seq<u8> {
        view(&self.memory)
    }

    /// The memory holds as many bytes as it is long.
    pub(crate) proof fn lemma_contents(&self)
        ensures
            self.contents().len() == self.backed(),
            self.wf() ==> self.backed() <= u64::MAX,
    {
    }

    /// Well formed, and the memory of authority `id`.
    pub(crate) open spec fn serves(&self, id: Loc) -> bool {
        self.wf() && self.id() == id
    }

    /// Whether `span`, a token of this memory, owns the `len` bytes at `offset`.
    pub(crate) open spec fn grants(&self, span: Span, offset: int, len: int) -> bool {
        self.serves(span.id()) && span.covers(offset, len)
    }

    /// After a write of `data` at `offset` through `was`, which is now `span`: the memory as
    /// well formed and as long, and the span's bytes `data` there and as they were elsewhere.
    pub(crate) open spec fn wrote(&self, before: &Bytes<M>, span: Span, was: Span, offset: int, data: Seq<u8>) -> bool {
        &&& self.kept(before)
        &&& span.id() == was.id()
        &&& span.start() == was.start()
        &&& span.bytes() == written(was.bytes(), offset - was.start(), data)
    }

    /// Still well formed, the same authority and as many bytes as `before`.
    pub(crate) open spec fn kept(&self, before: &Bytes<M>) -> bool {
        &&& self.wf()
        &&& self.id() == before.id()
        &&& self.backed() == before.backed()
    }

    /// A span of this memory that owns bytes lies within it.
    pub(crate) proof fn within(tracked &self, tracked span: &Span)
        requires
            self.wf(),
            span.id() == self.id(),
            span.bytes().len() > 0,
        ensures
            span.end() <= self.backed(),
    {
        span.agree(self.auth.borrow());
        let last = span.bytes().len() - 1;
        assert(self.auth@@.contains_key((span.start() + last) as nat));
    }

    /// A span of this memory covering `[offset, offset + len)` holds the memory's bytes there.
    pub(crate) proof fn lemma_holds(tracked &self, tracked span: &Span, offset: int, len: int)
        requires
            self.wf(),
            span.id() == self.id(),
            span.covers(offset, len),
            len > 0,
        ensures
            offset + len <= self.backed(),
            span.at(offset, len) == self.contents().subrange(offset, offset + len),
    {
        span.agree(self.auth.borrow());
        let v = view(&self.memory);
        let at = offset - span.start();
        assert(self.auth@@.contains_key((span.start() + (at + len - 1)) as nat));
        assert forall|i: int| 0 <= i < len implies #[trigger] span.at(offset, len)[i] == v.subrange(offset, offset + len)[i] by {
            assert(self.auth@@.contains_key((span.start() + (at + i)) as nat));
        }
        assert(span.at(offset, len) =~= v.subrange(offset, offset + len));
    }

    /// The bytes a region of this memory owns have addresses that fit a `u64`.
    pub(crate) proof fn lemma_bounded(tracked &self, tracked region: &GhostSubmap<nat, u8>, offset: int, len: int)
        requires
            self.wf(),
            region.id() == self.id(),
            owned(region@, offset, len),
            0 <= offset,
            len > 0,
        ensures
            offset + len <= u64::MAX,
            offset + len <= self.backed(),
    {
        self.lemma_region(region, offset, len);
    }

    /// The bytes a region of this memory owns lie within it.
    proof fn lemma_region(tracked &self, tracked region: &GhostSubmap<nat, u8>, offset: int, len: int)
        requires
            self.wf(),
            region.id() == self.id(),
            owned(region@, offset, len),
            0 <= offset,
            len > 0,
        ensures
            offset + len <= self.backed(),
            bytes_of(region@, offset as nat, len as nat) == self.contents().subrange(offset, offset + len),
    {
        region.agree(self.auth.borrow());
        assert(region@.dom().contains((offset + len - 1) as nat));
        assert(self.auth@@.contains_key((offset + len - 1) as nat));
        let v = self.contents();
        assert forall|i: int| 0 <= i < len implies #[trigger] bytes_of(region@, offset as nat, len as nat)[i]
            == v.subrange(offset, offset + len)[i] by {
            assert(region@.dom().contains((offset + i) as nat));
            assert(self.auth@@.contains_key((offset + i) as nat));
        }
        assert(bytes_of(region@, offset as nat, len as nat) =~= v.subrange(offset, offset + len));
    }

    /// A region of this memory holds the memory's bytes.
    pub(crate) proof fn lemma_agrees(tracked &self, tracked region: &GhostSubmap<nat, u8>)
        requires
            self.wf(),
            region.id() == self.id(),
        ensures
            agrees(region@, self.contents()),
    {
        region.agree(self.auth.borrow());
        assert forall|a: nat| #[trigger] region@.dom().contains(a) implies a < self.contents().len()
            && self.contents()[a as int] == region@[a] by {
            assert(self.auth@@.contains_key(a));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Bytes<M> {
    /// Takes `memory`, with the token for every byte it holds: the first token of all.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> whole: Tracked<Span>
        ensures
            r.wf(),
            r.contents() == view(&memory),
            whole@.id() == r.id(),
            whole@.start() == 0,
            whole@.bytes() == r.contents(),
            whole@.bytes().len() == r.backed(),
    ))]
    pub(crate) fn new(memory: M) -> Self {
        #[cfg(verus_keep_ghost)]
        let _size = size_of(&memory);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost v = view(&memory);
            let tracked (auth, map) = GhostMapAuth::<nat, u8>::new(as_map(v));
            assert(map@.dom() =~= range(0, v.len()));
            let tracked whole = Span::of(map, 0, v.len());
            assert(whole.bytes() =~= v);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {auth: Tracked(auth)}
        let bytes = Self {
            memory,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            auth: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(whole));
        bytes
    }

    /// Takes `memory` back from a store that saved `auth`, the authority over its bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(auth): Tracked<GhostMapAuth<nat, u8>>
        requires
            auth@ == as_map(view(&memory)),
        ensures
            r.wf(),
            r.id() == auth.id(),
            r.contents() == view(&memory),
            r.backed() == view(&memory).len(),
    ))]
    pub(crate) fn reopen(memory: M) -> Self {
        #[cfg(verus_keep_ghost)]
        let _size = size_of(&memory);
        #[cfg(verus_keep_ghost_body)]
        proof_with! {auth: Tracked(auth)}
        Self {
            memory,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            auth: erased!(Tracked),
        }
    }

    /// The memory, to read.
    pub(crate) const fn memory(&self) -> &M {
        &self.memory
    }

    /// The memory back, for a store that is done with it, and the authority over its bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> auth: Tracked<GhostMapAuth<nat, u8>>
        requires
            self.wf(),
        ensures
            view(&r) == self.contents(),
            view(&r).len() == self.backed(),
            auth@@ == as_map(view(&r)),
            auth@.id() == self.id(),
    ))]
    pub(crate) fn into_memory(self) -> M {
        let Self {
            memory,
            #[cfg(verus_keep_ghost)]
            auth,
        } = self;
        #[cfg(verus_keep_ghost)]
        proof_with!(|= auth);
        memory
    }

    /// How many bytes the memory holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as nat == self.backed(),
            self.backed() % (MEMORY_PAGE as nat) == 0,
    ))]
    pub(crate) fn len(&self) -> u64 {
        size_of(&self.memory)
    }

    /// Grows the memory by `pages` of [`MEMORY_PAGE`] bytes, returning the token for the bytes
    /// added, which hold zeros. Failing, it changes nothing and returns an empty token.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> more: Tracked<Span>
        requires
            old(self).wf(),
            old(self).backed() + pages * MEMORY_PAGE <= u64::MAX,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            more@.id() == old(self).id(),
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost v = view(&self.memory);
            let ghost n = (pages * MEMORY_PAGE) as nat;
            let ghost zeros = Seq::new(n, |_i: int| 0u8);
        }
        let grown = grow_by(&mut self.memory, pages);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked more;
            if grown is Ok {
                let ghost added = changes(v.len() as int, zeros);
                assert(self.auth@@.dom().disjoint(added.dom()));
                let tracked map = self.auth.borrow_mut().insert_map(added);
                assert(map@.dom() =~= range(v.len(), n));
                more = Span::of(map, v.len(), n);
                assert(more.bytes() =~= zeros);
                assert(self.auth@@ =~= as_map(v + zeros));
            } else {
                let tracked map = self.auth.borrow().empty();
                assert(map@.dom() =~= range(v.len(), 0));
                more = Span::of(map, v.len(), 0);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(more));
        grown
    }

    /// Fills `buf` with the bytes at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&Span>
        requires
            self.grants(*span, offset as int, old(buf)@.len() as int),
        ensures
            final(buf)@ == span.at(offset as int, old(buf)@.len() as int),
    ))]
    pub(crate) fn read(&self, offset: u64, buf: &mut [u8]) {
        if buf.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(buf@ =~= span.at(offset as int, 0));
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_holds(span, offset as int, buf@.len() as int);
        }
        read_into(&self.memory, offset, buf);
    }

    /// The `len` bytes at `offset` where they lie, if the memory lends them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            self.grants(*span, offset as int, len as int),
        ensures
            r matches Some(bytes) ==> bytes@ == span.at(offset as int, len as int),
    ))]
    pub(crate) fn slice(&self, offset: u64, len: usize) -> Option<&[u8]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            if len > 0 {
                self.lemma_holds(span, offset as int, len as int);
            }
        }
        self.lend(offset, len)
    }

    /// Writes `data` at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
        requires
            old(self).grants(*old(span), offset as int, data@.len() as int),
        ensures
            final(self).wrote(old(self), *final(span), *old(span), offset as int, data@),
            final(self).contents() == after(old(self).contents(), offset as int, data@),
    ))]
    pub(crate) fn write(&mut self, offset: u64, data: &[u8]) {
        if data.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(written(span.bytes(), offset - span.start(), data@) =~= span.bytes());
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_holds(span, offset as int, data@.len() as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = view(&self.memory);
        }
        write_at(&mut self.memory, offset, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_wrote(span, before, offset as int, data@);
        }
    }

    /// Fills `buf` with the bytes at `offset`, which `region`, a piece of this memory, owns.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(region): Tracked<&GhostSubmap<nat, u8>>
        requires
            self.wf(),
            region.id() == self.id(),
            owned(region@, offset as int, old(buf)@.len() as int),
        ensures
            final(buf)@ == bytes_of(region@, offset as nat, old(buf)@.len()),
    ))]
    pub(crate) fn read_in(&self, offset: u64, buf: &mut [u8]) {
        if buf.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(buf@ =~= bytes_of(region@, offset as nat, 0));
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_region(region, offset as int, buf@.len() as int);
        }
        read_into(&self.memory, offset, buf);
    }

    /// The `len` bytes at `offset`, which `region`, a piece of this memory, owns, where they lie,
    /// if the memory lends them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(region): Tracked<&GhostSubmap<nat, u8>>
        requires
            self.wf(),
            region.id() == self.id(),
            owned(region@, offset as int, len as int),
        ensures
            r matches Some(bytes) ==> bytes@ == bytes_of(region@, offset as nat, len as nat),
    ))]
    pub(crate) fn slice_in(&self, offset: u64, len: usize) -> Option<&[u8]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            if len > 0 {
                self.lemma_region(region, offset as int, len as int);
            }
        }
        self.lend(offset, len)
    }

    /// The `len` bytes at `offset` where they lie, if there are any and the memory lends them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            len > 0 ==> offset + len <= self.backed(),
        ensures
            r matches Some(bytes) ==> len > 0 && bytes@ == self.contents().subrange(offset as int, offset + len),
    ))]
    fn lend(&self, offset: u64, len: usize) -> Option<&[u8]> {
        if len == 0 {
            return None;
        }
        slice_at(&self.memory, offset, len)
    }

    /// Hints that the bytes at `offset` will be read soon, and says whether it did.
    pub(crate) fn prefetch(&self, offset: u64) -> Prefetch {
        prefetch_at(&self.memory, offset)
    }

    /// Writes `data` at `offset`, which `region`, a piece of this memory, owns.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(region): Tracked<&mut GhostSubmap<nat, u8>>
        requires
            old(self).wf(),
            old(region).id() == old(self).id(),
            owned(old(region)@, offset as int, data@.len() as int),
        ensures
            final(self).kept(old(self)),
            final(self).contents() == after(old(self).contents(), offset as int, data@),
            final(region).id() == old(region).id(),
            final(region)@ == placed_map(old(region)@, offset as int, data@),
    ))]
    pub(crate) fn write_in(&mut self, offset: u64, data: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = old(region)@;
            let tracked mut span = lend(region, offset as int, data@.len() as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut span));
        self.write(offset, data);
        #[cfg(verus_keep_ghost)]
        proof! {
            restore(region, span, before, offset as int, data@);
        }
    }

    /// Copies the `len` bytes at `from` to `to`, all of which `region`, a piece of this memory,
    /// owns, where they lie, and says whether the memory did; nothing changed when it did not.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(region): Tracked<&mut GhostSubmap<nat, u8>>
        requires
            len > 0,
            old(self).wf(),
            old(region).id() == old(self).id(),
            owned(old(region)@, from as int, len as int),
            owned(old(region)@, to as int, len as int),
        ensures
            final(self).kept(old(self)),
            final(region).id() == old(region).id(),
            final(region)@ == if r {
                placed_map(old(region)@, to as int, bytes_of(old(region)@, from as nat, len as nat))
            } else {
                old(region)@
            },
            final(self).contents() == if r {
                after(old(self).contents(), to as int, bytes_of(old(region)@, from as nat, len as nat))
            } else {
                old(self).contents()
            },
    ))]
    pub(crate) fn copy_in(&mut self, from: u64, to: u64, len: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = view(&self.memory);
            let ghost map = old(region)@;
            self.lemma_region(region, from as int, len as int);
            self.lemma_region(region, to as int, len as int);
            let ghost moved = bytes_of(map, from as nat, len as nat);
        }
        let copied = copy_at(&mut self.memory, from, to, len);
        #[cfg(verus_keep_ghost)]
        proof! {
            if copied {
                let tracked mut span = lend(region, to as int, len as int);
                self.lemma_wrote(&mut span, before, to as int, moved);
                restore(region, span, map, to as int, moved);
            }
        }
        copied
    }

    /// The `u32` stored little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            self.grants(*span, offset as int, 4),
        ensures
            r == u32_of(span.at(offset as int, 4)),
    ))]
    pub(crate) fn read_u32(&self, offset: u64) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_holds(span, offset as int, 4);
        }
        le::u32_from(read_at(&self.memory, offset))
    }

    /// Stores `value` little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
        requires
            old(self).grants(*old(span), offset as int, 4),
        ensures
            final(self).wrote(old(self), *final(span), *old(span), offset as int, u32_bytes(value)),
    ))]
    pub(crate) fn write_u32(&mut self, offset: u64, value: u32) {
        let data = le::u32_to(value);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        self.write(offset, data.as_slice());
    }

    /// The `u64` stored little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
        requires
            self.grants(*span, offset as int, 8),
        ensures
            r == u64_of(span.at(offset as int, 8)),
    ))]
    pub(crate) fn read_u64(&self, offset: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_holds(span, offset as int, 8);
        }
        le::u64_from(read_at(&self.memory, offset))
    }

    /// Stores `value` little-endian at `offset`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
        requires
            old(self).grants(*old(span), offset as int, 8),
        ensures
            final(self).wrote(old(self), *final(span), *old(span), offset as int, u64_bytes(value)),
    ))]
    pub(crate) fn write_u64(&mut self, offset: u64, value: u64) {
        let data = le::u64_to(value);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        self.write(offset, data.as_slice());
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Bytes<M> {
    /// After the memory took `data` at `offset`, the span and the authority take it too.
    proof fn lemma_wrote(tracked &mut self, tracked span: &mut Span, before: Seq<u8>, offset: int, data: Seq<u8>)
        requires
            old(span).id() == old(self).id(),
            old(span).covers(offset, data.len() as int),
            old(self).auth@@ == as_map(before),
            offset + data.len() <= before.len(),
            before.len() <= u64::MAX,
            view(&old(self).memory) == written(before, offset, data),
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).memory == old(self).memory,
            final(span).id() == old(span).id(),
            final(span).start() == old(span).start(),
            final(span).bytes() == written(old(span).bytes(), offset - old(span).start(), data),
    {
        span.update(self.auth.borrow_mut(), offset - span.start(), data);
        assert(self.auth@@ =~= as_map(written(before, offset, data)));
    }
}

} // verus!

/// A read that needs no token, for the cheap header check of reopening a store
/// ([`super::open`]), which holds none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Bytes<M> {
    /// Fills `buf` from `offset` on, within the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            offset + old(buf)@.len() <= self.contents().len(),
        ensures
            final(buf)@ == self.contents().subrange(offset as int, offset + old(buf)@.len()),
    ))]
    pub(crate) fn peek(&self, offset: u64, buf: &mut [u8]) {
        self.memory.read(offset, buf);
    }
}
