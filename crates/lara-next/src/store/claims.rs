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
use super::span::{Span, range};

/// Bytes per bit: every extent the store hands out starts and ends at a multiple of it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const UNIT: u64 = 16;

/// Bytes per word of bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const WORD_BYTES: u64 = 1024;

/// The bits of the units taken, and the piece of the memory no token covers yet.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Claims {
    words: Vec<u64>,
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

impl Claims {
    /// Whether unit `u` is taken.
    pub(crate) closed spec fn taken(&self, u: int) -> bool {
        bit(self.words@[u / 64], (u % 64) as u64)
    }

    /// The bytes covered: the memory's.
    pub(crate) closed spec fn len(&self) -> nat {
        (self.words@.len() * WORD_BYTES) as nat
    }

    /// The authority the tokens are pieces of.
    pub(crate) closed spec fn id(&self) -> Loc {
        self.rest@.id()
    }

    /// The rest is every byte of the memory whose unit no token covers.
    pub(crate) closed spec fn wf(&self) -> bool {
        forall|a: nat| #[trigger] self.rest@@.dom().contains(a) <==> (a < self.len() && !self.taken(a as int / 16))
    }

    /// Units stay taken.
    pub(crate) open spec fn grew(&self, before: &Claims) -> bool {
        &&& self.wf()
        &&& self.id() == before.id()
        &&& self.len() == before.len()
        &&& forall|u: int| 0 <= u < before.len() / 16 && #[trigger] before.taken(u) ==> self.taken(u)
    }
}

} // verus!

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
    ))]
    pub(crate) fn new(len: u64) -> Self {
        let count = len / WORD_BYTES;
        let mut words: Vec<u64> = Vec::new();
        let mut i: u64 = 0;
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
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked (Ghost(_start), Ghost(_len), map) = whole.into_parts();
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {rest: Tracked(map)}
        let r = Self {
            words,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            rest: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_words();
            assert forall|a: nat| #[trigger] r.rest@@.dom().contains(a) <==> (a < r.len() && !r.taken(a as int / 16)) by {
                if a < r.len() {
                    assert(a / 16 / 64 < count) by (nonlinear_arith) requires a < count * 1024;
                    assert((a / 16) % 64 < 64);
                    assert(r.words@[a as int / 16 / 64] == 0);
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
    #[expect(clippy::as_conversions, reason = "a vector's length fits a u64")]
    pub(crate) fn claim(&mut self, offset: u64, len: u64) -> bool {
        let units = Self::units(self.words.len() as u64, offset, len);
        let free = match units {
            Some((first, last)) => self.free(first, last),
            None => len == 0,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked nothing = self.rest.borrow().empty();
            assert(nothing@.dom() =~= range(offset as nat, 0));
            let tracked mut span = Span::of(nothing, offset as nat, 0);
            let ghost before = *self;
        }
        if let (Some((first, last)), true) = (units, free) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let s = range(offset as nat, len as nat);
                assert forall|a: nat| s.contains(a) implies #[trigger] self.rest@@.dom().contains(a) by {
                    lemma_units(offset as nat, len as nat, a);
                }
                let tracked piece = self.rest.borrow_mut().split(s);
                span = Span::of(piece, offset as nat, len as nat);
            }
            self.take(first, last);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: nat| #[trigger] self.rest@@.dom().contains(a) <==> (a < self.len() && !self.taken(a as int / 16)) by {
                    lemma_units(offset as nat, len as nat, a);
                    assert(before.rest@@.dom().contains(a) <==> (a < before.len() && !before.taken(a as int / 16)));
                    if a < self.len() {
                        assert(a / 16 < self.words@.len() * 64) by (nonlinear_arith)
                            requires a < self.words@.len() * 1024;
                        assert(self.taken(a as int / 16) == (before.taken(a as int / 16) || first <= a / 16 < last));
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(span));
        free
    }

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
            final(self).rest == old(self).rest,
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
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                first <= u <= last,
                last <= self.words@.len() * 64,
                self.words@.len() == old(self).words@.len(),
                old(self).words@.len() <= usize::MAX,
                self.rest == old(self).rest,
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
    /// Gives up the claims, returning the bytes no token covers: once every structure has
    /// claimed what it owns, what the graph owns.
    #[cfg_attr(verus_keep_ghost, verus_spec(with -> rest: Tracked<GhostSubmap<nat, u8>>
        ensures
            rest@.id() == self.id(),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "it gives up the claims; the rest is ghost"
        )
    )]
    pub(crate) fn into_rest(self) {
        #[cfg(verus_keep_ghost)]
        let Self { rest, .. } = self;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked rest = rest.get();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(rest));
        #[cfg(verus_keep_ghost)]
        {}
    }
}
