//! The bytes a checked open has handed out, for [`super::Store::open_checked`].
//!
//! Opening a memory without what the store saved of it, the tokens of every part are cut from
//! the one token of the whole memory, and two parts that overlap must be refused: the tokens of
//! one authority never do. `Claims` keeps a bit for each [`UNIT`] of the memory, set once a token
//! covers it, together with the piece of the whole that no token covers yet. A claim of bytes of
//! which any is taken already fails, so every token it returns is a piece of that rest.
//!
//! The bits take one byte for every 128 of the memory, for as long as the open runs.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::map::GhostSubmap;

#[cfg(verus_keep_ghost)]
use super::Store;
#[cfg(verus_keep_ghost)]
use super::bytes::owned;
#[cfg(verus_keep_ghost)]
use super::memory::Memory;
#[cfg(verus_keep_ghost)]
use super::span::{Span, bytes_of, range};
#[cfg(verus_keep_ghost)]
use super::{same_but_owned, shrunk};

/// Bytes per bit: every extent the store hands out starts and ends at a multiple of it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const UNIT: u64 = 16;

/// Bytes per word of bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const WORD_BYTES: u64 = 1024;

/// A bit for each unit of a memory, set once the unit is taken.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Marks {
    words: Vec<u64>,
}

/// The bits of the units taken, and the piece of the memory no token covers yet.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Claims {
    marks: Marks,
    #[cfg(verus_keep_ghost)]
    rest: Tracked<GhostSubmap<nat, u8>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Bit `b` of `w`.
pub(crate) open spec fn bit(w: u64, b: u64) -> bool {
    (w >> b) & 1 == 1
}

/// Setting bit `b` sets it and leaves the others.
proof fn lemma_set(w: u64, b: u64)
    requires
        b < 64,
    ensures
        forall|c: u64| c < 64 ==> #[trigger] bit(w | (1u64 << b), c) == (c == b || bit(w, c)),
{
    assert forall|c: u64| c < 64 implies #[trigger] bit(w | (1u64 << b), c) == (c == b || bit(w, c)) by {
        assert(c < 64 && b < 64 ==> (((w | (1u64 << b)) >> c) & 1 == 1) == (c == b || (w >> c) & 1 == 1)) by (bit_vector);
    }
}

/// No bit of 0 is set, and every bit of `u64::MAX` is.
proof fn lemma_words()
    ensures
        forall|c: u64| c < 64 ==> !#[trigger] bit(0, c),
        forall|c: u64| c < 64 ==> #[trigger] bit(u64::MAX, c),
{
    assert forall|c: u64| c < 64 implies !#[trigger] bit(0, c) by {
        assert(c < 64 ==> (0u64 >> c) & 1 == 0) by (bit_vector);
    }
    assert forall|c: u64| c < 64 implies #[trigger] bit(u64::MAX, c) by {
        assert(c < 64 ==> (0xffff_ffff_ffff_ffffu64 >> c) & 1 == 1) by (bit_vector);
    }
}

/// The units of the word that unit `u`, the first of its word, starts are the 64 from `u`.
proof fn lemma_word(u: int, v: int)
    requires
        u >= 0,
        v >= 0,
        u % 64 == 0,
    ensures
        (v / 64 == u / 64) == (u <= v < u + 64),
        u <= v < u + 64 ==> v % 64 == v - u,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u, 64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(v, 64);
    assert((v / 64 == u / 64) == (u <= v < u + 64)) by (nonlinear_arith)
        requires u == 64 * (u / 64), v == 64 * (v / 64) + v % 64, 0 <= v % 64 < 64;
}

/// Units in the same word at the same bit are the same.
proof fn lemma_same(u: int, v: int)
    requires
        u >= 0,
        v >= 0,
    ensures
        (v / 64 == u / 64 && v % 64 == u % 64) == (v == u),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u, 64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(v, 64);
}

/// For `start` and `len` multiples of the unit, a byte lies in `[start, start + len)` exactly
/// when its unit lies in the units of that range.
proof fn lemma_units(start: nat, len: nat, a: nat)
    requires
        start % 16 == 0,
        len % 16 == 0,
    ensures
        (start <= a < start + len) == (start / 16 <= a / 16 < (start + len) / 16),
{
    assert((start <= a < start + len) == (start / 16 <= a / 16 < (start + len) / 16)) by (nonlinear_arith)
        requires start % 16 == 0, len % 16 == 0;
}

impl Marks {
    /// Whether unit `u` is taken: none past the memory is.
    pub(crate) closed spec fn taken(&self, u: int) -> bool {
        &&& 0 <= u < self.words@.len() * 64
        &&& bit(self.words@[u / 64], (u % 64) as u64)
    }

    /// The bytes covered: the memory's.
    pub(crate) closed spec fn len(&self) -> nat {
        (self.words@.len() * WORD_BYTES) as nat
    }

    /// The bytes covered are whole units.
    pub(crate) proof fn lemma_len(&self)
        ensures
            self.len() % 16 == 0,
    {
    }

    /// Whether the `len` bytes at `offset` are whole units of the memory, none taken.
    pub(crate) open spec fn fits(&self, offset: int, len: int) -> bool {
        &&& offset >= 0
        &&& offset % 16 == 0
        &&& len % 16 == 0
        &&& offset + len <= self.len()
        &&& offset + len <= u64::MAX
        &&& forall|u: int| offset / 16 <= u < (offset + len) / 16 ==> !#[trigger] self.taken(u)
    }

    /// Every byte of the memory whose unit is not taken is in `map`.
    pub(crate) open spec fn spares(&self, map: Map<nat, u8>) -> bool {
        forall|a: nat| a < self.len() && !#[trigger] self.taken(a as int / 16) ==> map.dom().contains(a)
    }

    /// Whether byte `a` is the memory's and its unit untaken.
    pub(crate) open spec fn free_at(&self, a: int) -> bool {
        &&& 0 <= a < self.len()
        &&& !self.taken(a / 16)
    }

    /// Whole units of bytes each free fit.
    pub(crate) proof fn lemma_fits(&self, offset: int, len: int)
        requires
            offset >= 0,
            offset % 16 == 0,
            len % 16 == 0,
            len > 0,
            offset + len <= u64::MAX,
            forall|a: int| offset <= a < offset + len ==> #[trigger] self.free_at(a),
        ensures
            self.fits(offset, len),
    {
        assert(self.free_at(offset + len - 1));
        assert forall|u: int| offset / 16 <= u < (offset + len) / 16 implies !#[trigger] self.taken(u) by {
            assert(offset <= 16 * u < offset + len) by (nonlinear_arith)
                requires offset / 16 <= u < (offset + len) / 16, offset % 16 == 0, len % 16 == 0, offset >= 0;
            assert(self.free_at(16 * u));
            assert((16 * u) / 16 == u);
        }
    }

    /// Units stay taken.
    pub(crate) open spec fn grew(&self, before: &Marks) -> bool {
        &&& self.len() == before.len()
        &&& forall|u: int| 0 <= u < before.len() / 16 && #[trigger] before.taken(u) ==> self.taken(u)
    }

    /// Units taken before are taken still, and marks grown from grown marks grew.
    pub(crate) proof fn lemma_grown(&self, mid: &Marks, before: &Marks)
        requires
            self.grew(mid),
            mid.grew(before),
        ensures
            self.grew(before),
            forall|u: int| #[trigger] mid.taken(u) ==> self.taken(u),
            forall|u: int| #[trigger] before.taken(u) ==> self.taken(u),
    {
    }
}

/// What a step of a checked open leaves of `before` and `first`: the store well formed and the
/// same but for fewer bytes of its own, each untaken unit still its own, and the marks grown.
pub(crate) open spec fn narrowed<M: Memory>(store: &Store<M>, before: &Store<M>, marks: &Marks, first: &Marks) -> bool {
    &&& store.wf()
    &&& same_but_owned(store, before)
    &&& shrunk(store, before)
    &&& marks.spares(store.owned())
    &&& marks.grew(first)
}

/// Steps one after another narrow as much.
pub(crate) proof fn lemma_narrowed<M: Memory>(s2: &Store<M>, s1: &Store<M>, s0: &Store<M>, m2: &Marks, m1: &Marks, m0: &Marks)
    requires
        narrowed(s2, s1, m2, m1),
        narrowed(s1, s0, m1, m0),
    ensures
        narrowed(s2, s0, m2, m0),
{
    assert forall|a: nat| #[trigger] s2.owned().dom().contains(a) implies s0.owned().dom().contains(a)
        && s2.owned()[a] == s0.owned()[a] by {
        assert(s1.owned().dom().contains(a));
    }
    assert forall|u: int| 0 <= u < m0.len() / 16 && #[trigger] m0.taken(u) implies m2.taken(u) by {
        assert(m1.taken(u));
    }
}

/// A store and marks narrow themselves.
pub(crate) proof fn lemma_narrowed_same<M: Memory>(store: &Store<M>, marks: &Marks)
    requires
        store.wf(),
        marks.spares(store.owned()),
    ensures
        narrowed(store, store, marks, marks),
{
}

impl Claims {
    /// Whether unit `u` is taken.
    pub(crate) closed spec fn taken(&self, u: int) -> bool {
        self.marks.taken(u)
    }

    /// The bytes covered: the memory's.
    pub(crate) closed spec fn len(&self) -> nat {
        self.marks.len()
    }

    /// The authority the tokens are pieces of.
    pub(crate) closed spec fn id(&self) -> Loc {
        self.rest@.id()
    }

    /// The rest is every byte of the memory whose unit no token covers.
    pub(crate) closed spec fn wf(&self) -> bool {
        forall|a: nat| #[trigger] self.rest@@.dom().contains(a) <==> (a < self.len() && !self.taken(a as int / 16))
    }

    /// Whether the `len` bytes at `offset` are whole units of the memory, none taken.
    pub(crate) open spec fn fits(&self, offset: int, len: int) -> bool {
        &&& offset >= 0
        &&& offset % 16 == 0
        &&& len % 16 == 0
        &&& offset + len <= self.len()
        &&& offset + len <= u64::MAX
        &&& forall|u: int| offset / 16 <= u < (offset + len) / 16 ==> !#[trigger] self.taken(u)
    }

    /// Units stay taken.
    pub(crate) open spec fn grew(&self, before: &Claims) -> bool {
        &&& self.wf()
        &&& self.id() == before.id()
        &&& self.len() == before.len()
        &&& forall|u: int| 0 <= u < before.len() / 16 && #[trigger] before.taken(u) ==> self.taken(u)
    }
}

/// Unit `u` lies in one of the `size`-byte extents that start at the offsets on `list`.
#[verifier::opaque]
pub(crate) open spec fn in_extents(list: Seq<u64>, size: nat, u: int) -> bool {
    exists|i: int| 0 <= i < list.len() && #[trigger] list[i] / 16 <= u < (list[i] + size) / 16
}

/// What `claims` took since `start` lies in the `size`-byte extents on `list`.
pub(crate) open spec fn took_only(claims: Claims, start: Claims, list: Seq<u64>, size: nat) -> bool {
    forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) ==> start.taken(u) || in_extents(list, size, u)
}

/// Taking the extent at `o` after `list` took only those of `list` and the one at `o`.
pub(crate) proof fn lemma_took_more(claims: Claims, before: Claims, start: Claims, list: Seq<u64>, size: nat, o: u64)
    requires
        took_only(before, start, list, size),
        forall|u: int| 0 <= u < before.len() / 16 && #[trigger] claims.taken(u) ==> before.taken(u) || o / 16 <= u < (o + size) / 16,
        before.len() == start.len(),
    ensures
        took_only(claims, start, list.push(o), size),
{
    reveal(in_extents);
    let l2 = list.push(o);
    assert(l2[list.len() as int] == o);
    assert forall|u: int| 0 <= u < start.len() / 16 && #[trigger] claims.taken(u) implies start.taken(u) || in_extents(l2, size, u) by {
        if !before.taken(u) {
            assert(l2[list.len() as int] / 16 <= u < (l2[list.len() as int] + size) / 16);
        } else if !start.taken(u) {
            let i = choose|i: int| 0 <= i < list.len() && #[trigger] list[i] / 16 <= u < (list[i] + size) / 16;
            assert(l2[i] == list[i]);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Marks {
    /// Nothing taken of a memory of `len` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            len % WORD_BYTES == 0,
        ensures
            r.len() == len,
            forall|u: int| 0 <= u < len / 16 ==> !#[trigger] r.taken(u),
    ))]
    fn new(len: u64) -> Self {
        let count = len / WORD_BYTES;
        let mut words: Vec<u64> = Vec::new();
        let mut i: u64 = 0;
        // Bound: memory: one word for every 64 units of the memory.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= count,
                words@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] words@[k] == 0,
            decreases count - i,
        ))]
        while i < count {
            words.push(0);
            i += 1;
        }
        let r = Self { words };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_words();
            assert forall|u: int| 0 <= u < len / 16 implies !#[trigger] r.taken(u) by {
                assert(u / 64 < count) by (nonlinear_arith) requires 0 <= u < len / 16, len == count * 1024;
                assert(u % 64 < 64);
                assert(r.words@[u / 64] == 0);
            }
        }
        r
    }

    /// Takes the `len` bytes at `offset` unless they are not whole units of the memory or some
    /// are taken already: then nothing is taken. No bytes are always free to take.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(map): Ghost<Map<nat, u8>>
        requires
            old(self).spares(map),
        ensures
            final(self).len() == old(self).len(),
            final(self).spares(map),
            r ==> owned(map, offset as int, len as int),
            len == 0 || old(self).fits(offset as int, len as int) ==> r,
            !r || len == 0 ==> *final(self) == *old(self),
            r && len > 0 ==> {
                &&& offset % 16 == 0
                &&& len % 16 == 0
                &&& offset + len <= old(self).len()
                &&& forall|u: int| offset / 16 <= u < (offset + len) / 16 ==> !#[trigger] old(self).taken(u)
                &&& forall|u: int| 0 <= u < old(self).len() / 16 ==>
                    #[trigger] final(self).taken(u) == (old(self).taken(u) || offset / 16 <= u < (offset + len) / 16)
            },
    ))]
    #[expect(clippy::as_conversions, reason = "a vector's length fits a u64")]
    pub(crate) fn mark(&mut self, offset: u64, len: u64) -> bool {
        let units = Self::units(self.words.len() as u64, offset, len);
        match units {
            Some((first, last)) => {
                if self.free(first, last) {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! {
                        let ghost before = *self;
                    }
                    self.take(first, last);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|a: nat| offset <= a < offset + len implies #[trigger] map.dom().contains(a) by {
                            lemma_units(offset as nat, len as nat, a);
                            assert(!before.taken(a as int / 16));
                        }
                        assert forall|a: nat| a < self.len() && !#[trigger] self.taken(a as int / 16) implies map.dom().contains(a) by {
                            assert(a / 16 < self.words@.len() * 64) by (nonlinear_arith)
                                requires a < self.words@.len() * 1024;
                        }
                    }
                    true
                } else {
                    false
                }
            }
            None => len == 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Claims {
    /// Nothing taken of a memory of `len` bytes, whose token is `whole`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(whole): Tracked<Span>
        requires
            whole.start() == 0,
            whole.bytes().len() == len,
            len % WORD_BYTES == 0,
        ensures
            r.wf(),
            r.id() == whole.id(),
            r.len() == len,
            forall|u: int| 0 <= u < len / 16 ==> !#[trigger] r.taken(u),
    ))]
    pub(crate) fn new(len: u64) -> Self {
        let marks = Marks::new(len);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked (Ghost(_start), Ghost(_len), map) = whole.into_parts();
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {rest: Tracked(map)}
        let r = Self {
            marks,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            rest: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| #[trigger] r.rest@@.dom().contains(a) <==> (a < r.len() && !r.taken(a as int / 16)) by {
                if a < r.len() {
                    assert(a / 16 < len / 16) by (nonlinear_arith) requires a < len, len % 1024 == 0;
                }
            }
        }
        r
    }

    /// Takes the `len` bytes at `offset`, returning their token, unless they are not whole units
    /// of the memory or some are taken already: then nothing is taken and the token is empty.
    /// No bytes are always free to take: their token is empty.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> span: Tracked<Span>
        requires
            old(self).wf(),
        ensures
            final(self).grew(old(self)),
            len == 0 || old(self).fits(offset as int, len as int) ==> r,
            forall|u: int| 0 <= u < old(self).len() / 16 && #[trigger] final(self).taken(u)
                ==> old(self).taken(u) || (r && offset / 16 <= u < (offset + len) / 16),
            r ==> {
                &&& span@.id() == old(self).id()
                &&& span@.start() == offset
                &&& span@.bytes().len() == len
                &&& len > 0 ==> offset + len <= old(self).len()
                &&& forall|u: int| offset / 16 <= u < (offset + len) / 16 ==> {
                    &&& !old(self).taken(u)
                    &&& #[trigger] final(self).taken(u)
                }
            },
    ))]
    pub(crate) fn claim(&mut self, offset: u64, len: u64) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked nothing = self.rest.borrow().empty();
            assert(nothing@.dom() =~= range(offset as nat, 0));
            let tracked mut span = Span::of(nothing, offset as nat, 0);
            let ghost before = *self;
            if self.fits(offset as int, len as int) {
                assert forall|u: int| offset / 16 <= u < (offset + len) / 16 implies !#[trigger] self.marks.taken(u) by {
                    assert(!self.taken(u));
                }
                assert(self.marks.fits(offset as int, len as int));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.rest@@));
        let free = self.marks.mark(offset, len);
        if free && len > 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let s = range(offset as nat, len as nat);
                assert forall|a: nat| s.contains(a) implies #[trigger] self.rest@@.dom().contains(a) by {
                    lemma_units(offset as nat, len as nat, a);
                    assert(!before.taken(a as int / 16));
                }
                let tracked piece = self.rest.borrow_mut().split(s);
                span = Span::of(piece, offset as nat, len as nat);
                assert forall|a: nat| #[trigger] self.rest@@.dom().contains(a) <==> (a < self.len() && !self.taken(a as int / 16)) by {
                    lemma_units(offset as nat, len as nat, a);
                    assert(before.rest@@.dom().contains(a) <==> (a < before.len() && !before.taken(a as int / 16)));
                    if a < self.len() {
                        assert(a / 16 < self.len() / 16) by (nonlinear_arith)
                            requires a < self.len(), self.len() % 16 == 0;
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|u: int| 0 <= u < before.len() / 16 && #[trigger] before.taken(u) implies self.taken(u) by {
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(span));
        free
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Marks {
    /// The units `[first, last)` of the `len` bytes at `offset`, if they are whole units within
    /// a memory of `words` words of bits, and at least one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some((first, last)) ==> {
                &&& offset % 16 == 0
                &&& len % 16 == 0
                &&& first == offset / 16
                &&& last == (offset + len) / 16
                &&& first < last
                &&& last <= words * 64
                &&& offset + len <= words * WORD_BYTES
            },
            offset % 16 == 0 && len % 16 == 0 && len > 0 && offset + len <= words * WORD_BYTES
                && offset + len <= u64::MAX ==> r is Some,
    ))]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn units(words: u64, offset: u64, len: u64) -> Option<(u64, u64)> {
        if offset % UNIT != 0 || len % UNIT != 0 || len == 0 {
            return None;
        }
        let end = offset.checked_add(len)?;
        if end / WORD_BYTES > words || (end / WORD_BYTES == words && end % WORD_BYTES != 0) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(end <= words * 1024 && end / 16 <= words * 64) by (nonlinear_arith)
                requires end / 1024 <= words, end / 1024 == words ==> end % 1024 == 0;
            assert(offset / 16 < end / 16) by (nonlinear_arith)
                requires offset % 16 == 0, end == offset + len, len >= 16;
        }
        Some((offset / UNIT, end / UNIT))
    }

    /// Whether units `[first, last)`, within the memory, are all untaken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            first < last,
            last <= self.words@.len() * 64,
            self.words@.len() <= usize::MAX,
        ensures
            r == forall|u: int| first <= u < last ==> !#[trigger] self.taken(u),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus proves every word index within the vector's length"
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn free(&self, first: u64, last: u64) -> bool {
        let mut u = first;
        // Bound: memory: the units lie within the claims, one bit a unit of the memory.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                first <= u <= last,
                last <= self.words@.len() * 64,
                self.words@.len() <= usize::MAX,
                forall|v: int| first <= v < u ==> !#[trigger] self.taken(v),
            decreases last - u,
        ))]
        while u < last {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(u / 64 < self.words@.len()) by (nonlinear_arith)
                    requires u < last, last <= self.words@.len() * 64;
            }
            let w = self.words[(u / 64) as usize];
            if u % 64 == 0 && last - u >= 64 && w == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_words();
                    assert forall|v: int| first <= v < u + 64 implies !#[trigger] self.taken(v) by {
                        lemma_word(u as int, v);
                    }
                }
                u += 64;
            } else {
                if (w >> (u % 64)) & 1 == 1 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(self.words@[u as int / 64] == w);
                        assert(((u as int) % 64) as u64 == u % 64);
                        assert(bit(w, u % 64));
                        assert(self.taken(u as int));
                    }
                    return false;
                }
                u += 1;
            }
        }
        true
    }

    /// Takes units `[first, last)` and nothing else.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            first < last,
            last <= old(self).words@.len() * 64,
            old(self).words@.len() <= usize::MAX,
        ensures
            final(self).words@.len() == old(self).words@.len(),
            forall|u: int| 0 <= u < final(self).words@.len() * 64 ==>
                #[trigger] final(self).taken(u) == (old(self).taken(u) || first <= u < last),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus proves every word index within the vector's length"
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn take(&mut self, first: u64, last: u64) {
        let mut u = first;
        // Bound: memory: the units lie within the claims, one bit a unit of the memory.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                first <= u <= last,
                last <= self.words@.len() * 64,
                self.words@.len() == old(self).words@.len(),
                old(self).words@.len() <= usize::MAX,
                forall|v: int| 0 <= v < self.words@.len() * 64 ==>
                    #[trigger] self.taken(v) == (old(self).taken(v) || first <= v < u),
            decreases last - u,
        ))]
        while u < last {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(u / 64 < self.words@.len()) by (nonlinear_arith)
                    requires u < last, last <= self.words@.len() * 64;
            }
            let i = (u / 64) as usize;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev = *self;
            }
            if u % 64 == 0 && last - u >= 64 {
                self.words[i] = u64::MAX;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_words();
                    assert forall|v: int| 0 <= v < self.words@.len() * 64 implies
                        #[trigger] self.taken(v) == (old(self).taken(v) || first <= v < u + 64) by {
                        lemma_word(u as int, v);
                        if v / 64 != i as int {
                            assert(prev.taken(v) == self.taken(v));
                        }
                    }
                }
                u += 64;
            } else {
                let b = u % 64;
                let w = self.words[i] | (1u64 << b);
                self.words[i] = w;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_set(prev.words@[i as int], b);
                    assert(self.words@[i as int] == prev.words@[i as int] | (1u64 << b));
                    assert forall|v: int| 0 <= v < self.words@.len() * 64 implies
                        #[trigger] self.taken(v) == (old(self).taken(v) || first <= v < u + 1) by {
                        if v / 64 != i as int {
                            assert(prev.taken(v) == self.taken(v));
                        } else {
                            lemma_same(u as int, v);
                            assert(prev.taken(v) == (old(self).taken(v) || first <= v < u));
                            assert(self.taken(v) == (((v % 64) as u64 == b) || prev.taken(v)));
                        }
                    }
                }
                u += 1;
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Claims {
    /// Gives up the claims, returning the bytes no token covers, once every structure has
    /// claimed what it owns what the graph owns, and the units taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> rest: Tracked<GhostSubmap<nat, u8>>
        requires
            self.wf(),
        ensures
            rest@.id() == self.id(),
            r.len() == self.len(),
            forall|u: int| #[trigger] r.taken(u) == self.taken(u),
            forall|a: nat| #[trigger] rest@@.dom().contains(a) <==> (a < r.len() && !r.taken(a as int / 16)),
    ))]
    pub(crate) fn into_marks(self) -> Marks {
        #[cfg(verus_keep_ghost)]
        let Self { marks, rest } = self;
        #[cfg(not(verus_keep_ghost))]
        let Self { marks } = self;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked rest = rest.get();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(rest));
        marks
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Byte `a` lies in unit `u`.
pub(crate) open spec fn in_unit(u: int, a: nat) -> bool {
    16 * u <= a < 16 * u + 16
}

/// The unit of byte `x`, which `before` covers, was free in `before` and is taken in `now`.
pub(crate) open spec fn anew(before: Marks, now: Marks, x: int) -> bool {
    &&& 0 <= x < before.len()
    &&& !before.taken(x / 16)
    &&& now.taken(x / 16)
}

} // verus!
