//! Halves of edges that carry no value, each packed into one number: the node it is kept at
//! above the rank of its key above its other end, in no more bits than the graph's nodes and
//! labels take. The numbers sort as the halves do, and a half unpacks from its number.
//!
//! # Proof
//!
//! Checked by Verus: only one half packs into a number (`Pack::lemma_one`), and a half whose
//! number is no larger sorts no later (`Pack::lemma_order`).

use super::Half;
#[cfg(verus_keep_ghost)]
use super::Seen;
use super::plain::Plain;
#[cfg(verus_keep_ghost)]
use super::seen_all;
#[cfg(verus_keep_ghost)]
use super::sort::Listed;
#[cfg(verus_keep_ghost)]
use super::sort::ascending;
use super::sort::{Source, bits_of};
#[cfg(verus_keep_ghost)]
use super::sort::{lemma_lex, two};
#[cfg(verus_keep_ghost)]
use super::{in_order, sorts_before};
use crate::edge::{Direction, Key, Label};
use crate::record::rank;
#[cfg(verus_keep_ghost)]
use crate::record::{lemma_rank_unique, rank_of};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{
    lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How halves are packed: in how many bits each part is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Pack {
    /// The bits of a node.
    ends: u32,
    /// The bits of the rank of a key.
    rank: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Pack {
    /// A half takes at most 63 bits.
    pub(super) closed spec fn wf(self) -> bool {
        &&& self.ends <= 32
        &&& self.rank <= 18
        &&& 2 * self.ends + self.rank <= 63
    }

    /// The bits a half takes.
    pub(super) closed spec fn total_of(self) -> int {
        2 * self.ends + self.rank
    }

    /// Half `v` packs: its parts fit in their bits, it carries no value and is directed.
    pub(super) closed spec fn holds(self, v: Seen) -> bool {
        &&& v.0 < two(self.ends as int)
        &&& v.2 < two(self.ends as int)
        &&& rank_of(v.1) < two(self.rank as int)
        &&& v.1.direction_of() != Direction::Undirected
        &&& v.3 == Seq::<u8>::empty()
    }

    /// The number of half `v`.
    pub(super) closed spec fn number(self, v: Seen) -> int {
        (v.0 * two(self.rank as int) + rank_of(v.1)) * two(self.ends as int) + v.2
    }

    /// Half `v` packs into number `x`.
    pub(super) open spec fn packs(self, v: Seen, x: u64) -> bool {
        self.holds(v) && self.number(v) == x
    }

    /// The half that packs into number `x`.
    pub(super) open spec fn half_of(self, x: u64) -> Seen {
        choose|v: Seen| #[trigger] self.packs(v, x)
    }

    /// Some half packs into number `x`.
    pub(super) open spec fn good(self, x: u64) -> bool {
        exists|v: Seen| #[trigger] self.packs(v, x)
    }

    /// The halves that pack into the numbers `xs`.
    pub(super) open spec fn halves_of(self, xs: Seq<u64>) -> Seq<Seen> {
        Seq::new(xs.len(), |k: int| self.half_of(xs[k]))
    }

    /// A half whose number is no larger sorts no later.
    proof fn lemma_order(self, a: Seen, b: Seen)
        requires
            self.holds(a),
            self.holds(b),
            self.number(a) <= self.number(b),
        ensures
            sorts_before(a, b),
    {
        let (e, r) = (two(self.ends as int), two(self.rank as int));
        lemma_lex(a.0 * r + rank_of(a.1), a.2 as int, b.0 * r + rank_of(b.1), b.2 as int, e);
        lemma_lex(a.0 as int, rank_of(a.1), b.0 as int, rank_of(b.1), r);
        lemma_lex(b.0 as int, rank_of(b.1), a.0 as int, rank_of(a.1), r);
    }

    /// Only one half packs into a number.
    pub(super) proof fn lemma_one(self, v: Seen, x: u64)
        requires
            self.packs(v, x),
        ensures
            self.good(x),
            self.half_of(x) == v,
    {
        let u = self.half_of(x);
        assert(self.packs(u, x));
        self.lemma_order(u, v);
        self.lemma_order(v, u);
        lemma_rank_unique(u.1, v.1);
        assert(u.3 =~= v.3);
    }

    /// A half that packs carries no value.
    pub(super) proof fn lemma_bare(self, x: u64)
        requires
            self.good(x),
        ensures
            self.half_of(x).3 == Seq::<u8>::empty(),
    {
        assert(self.packs(self.half_of(x), x));
    }

    /// The number of a half fits in the bits a half takes.
    proof fn lemma_fits(self, v: Seen)
        requires
            self.wf(),
            self.holds(v),
        ensures
            0 <= v.0 * two(self.rank as int) + rank_of(v.1) < two(self.ends + self.rank),
            0 <= self.number(v) < two(self.total_of()),
            two(self.total_of()) <= 0x8000_0000_0000_0000,
    {
        let (e, r) = (self.ends as int, self.rank as int);
        lemma2_to64();
        lemma_pow2_pos(e as nat);
        lemma_pow2_pos(r as nat);
        lemma_pow2_adds(e as nat, r as nat);
        lemma_pow2_adds((e + r) as nat, e as nat);
        let t = self.total_of();
        if t < 63 {
            lemma_pow2_strictly_increases(t as nat, 63);
        }
        assert(vstd::arithmetic::power2::pow2(63) == 0x8000_0000_0000_0000) by {
            vstd::arithmetic::power2::lemma2_to64_rest();
        }
        let (n, k, o) = (v.0 as int, rank_of(v.1), v.2 as int);
        assert(0 <= n * two(r) + k < two(e) * two(r)) by (nonlinear_arith)
            requires
                0 <= n < two(e),
                0 <= k < two(r);
        let p = n * two(r) + k;
        let m = two(e + r);
        assert(0 <= p * two(e) + o < m * two(e)) by (nonlinear_arith)
            requires
                0 <= p < m,
                0 <= o < two(e);
    }

    /// Numbers that rise unpack to halves in order.
    pub(super) proof fn lemma_in_order(self, xs: Seq<u64>)
        requires
            ascending(xs),
            forall|k: int| 0 <= k < xs.len() ==> self.good(#[trigger] xs[k]),
        ensures
            in_order(self.halves_of(xs)),
    {
        let s = self.halves_of(xs);
        assert forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a <= b < s.len() implies sorts_before(s[a], s[b]) by {
            assert(self.good(xs[a]) && self.good(xs[b]));
            assert(self.packs(s[a], xs[a]) && self.packs(s[b], xs[b]));
            assert(xs[a] <= xs[b]);
            self.lemma_order(s[a], s[b]);
        }
    }

    /// Numbers the same but for their order unpack to halves the same but for their order.
    pub(super) proof fn lemma_perm(self, a: Seq<u64>, b: Seq<u64>)
        requires
            a.to_multiset() == b.to_multiset(),
        ensures
            self.halves_of(a).to_multiset() == self.halves_of(b).to_multiset(),
        decreases a.len(),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        a.to_multiset_ensures();
        b.to_multiset_ensures();
        if a.len() == 0 {
            assert(b.len() == 0);
            assert(self.halves_of(a) =~= self.halves_of(b));
        } else {
            let x = a.last();
            assert(b.to_multiset().count(x) > 0);
            assert(b.contains(x));
            let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
            assert(a.drop_last().to_multiset() =~= b.remove(j).to_multiset()) by {
                assert(a =~= a.drop_last().push(x));
            }
            self.lemma_perm(a.drop_last(), b.remove(j));
            assert(self.halves_of(a) =~= self.halves_of(a.drop_last()).push(self.half_of(x)));
            assert(self.halves_of(b.remove(j)) =~= self.halves_of(b).remove(j));
            assert(self.halves_of(b)[j] == self.half_of(x));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Pack {
    /// How to pack halves whose ends are at most `last` and whose keys rank at most `top`, if
    /// they fit.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            top < 0x4_0000,
        ensures
            r matches Some(pack) ==> {
                &&& pack.wf()
                &&& forall|v: Seen| v.0 <= last && v.2 <= last && rank_of(v.1) <= top
                    && v.1.direction_of() != Direction::Undirected && v.3 == Seq::<u8>::empty()
                    ==> #[trigger] pack.holds(v)
            },
    ))]
    pub(super) fn of(last: u32, top: u32) -> Option<Self> {
        let ends = bits_of(last);
        let rank = bits_of(top);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma2_to64();
            if rank > 19 {
                lemma_pow2_strictly_increases(18, (rank - 1) as nat);
            }
        }
        if 2 * ends + rank > 63 {
            return None;
        }
        Some(Self { ends, rank })
    }

    /// The bits a half takes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self.total_of(),
            self.ends_of() <= r <= 63,
    ))]
    pub(super) const fn total(self) -> u32 {
        2 * self.ends + self.rank
    }

    /// The bits a node takes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.ends_of(),
    ))]
    pub(super) const fn node_bits(self) -> u32 {
        self.ends
    }

    /// The number of the half kept at `node` in its bucket of `key`, naming `other`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            self.holds((node, key, other, Seq::empty())),
        ensures
            r == self.number((node, key, other, Seq::empty())),
    ))]
    #[inline]
    fn pack(self, node: u32, key: Key, other: u32) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let v: Seen = (node, key, other, Seq::empty());
            self.lemma_fits(v);
            let (e, r) = (two(self.ends as int), two(self.rank as int));
            lemma2_to64();
            lemma_pow2_pos(self.ends as nat);
            lemma_pow2_pos(self.rank as nat);
            assert(0 <= node * r);
            assert(0 <= (node * r + rank_of(key)) * e) by (nonlinear_arith)
                requires
                    0 <= node * r + rank_of(key),
                    0 < e;
            assert(node * r + rank_of(key) <= (node * r + rank_of(key)) * e) by (nonlinear_arith)
                requires
                    0 <= node * r + rank_of(key),
                    1 <= e;
            vstd::bits::lemma_u64_shl_is_mul(node as u64, self.rank as u64);
            vstd::bits::lemma_u64_shl_is_mul((node * r + rank_of(key)) as u64, self.ends as u64);
        }
        let place = (u64::from(node) << self.rank) + u64::from(rank(key));
        (place << self.ends) + u64::from(other)
    }

    /// The half that packs into `x`, of the first edge loaded.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            self.good(x),
        ensures
            r.seen() == self.half_of(x),
            r.edge == 0,
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "each part is as wide as it was packed; Verus has no `u32::try_from`"
    )]
    #[expect(
        clippy::let_and_return,
        reason = "`proof_with!` gives the value only to a `let`"
    )]
    #[inline]
    fn unpack(self, x: u64) -> Half {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost v = self.half_of(x);
            let ghost place = v.0 * two(self.rank as int) + rank_of(v.1);
            assert(self.packs(v, x));
            self.lemma_fits(v);
            lemma2_to64();
            lemma_pow2_pos(self.ends as nat);
            lemma_pow2_pos(self.rank as nat);
            lemma_fundamental_div_mod_converse(x as int, two(self.ends as int), place, v.2 as int);
            lemma_fundamental_div_mod_converse(place, two(self.rank as int), v.0 as int, rank_of(v.1));
            vstd::bits::lemma_u64_shr_is_div(x, self.ends as u64);
            vstd::bits::lemma_u64_shr_is_div(place as u64, self.rank as u64);
            vstd::bits::lemma_u64_shl_is_mul(1, self.ends as u64);
            vstd::bits::lemma_u64_shl_is_mul(1, self.rank as u64);
            if self.ends < 32 {
                lemma_pow2_strictly_increases(self.ends as nat, 32);
            }
            if self.rank < 18 {
                lemma_pow2_strictly_increases(self.rank as nat, 18);
            }
            vstd::bits::lemma_u64_low_bits_mask_is_mod(x, self.ends as nat);
            vstd::bits::lemma_u64_low_bits_mask_is_mod(place as u64, self.rank as nat);
        }
        let other = (x & ((1u64 << self.ends) - 1)) as u32;
        let place = x >> self.ends;
        let ranked = (place & ((1u64 << self.rank) - 1)) as u32;
        let node = (place >> self.rank) as u32;
        let direction = if ranked % 4 == 0 {
            Direction::Outgoing
        } else {
            Direction::Incoming
        };
        let key = Key::new(Label::new((ranked / 4) as u16), direction);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_rank_unique(key, v.1);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(Seq::<u8>::empty()));
        let half = Half::new(node, key, other, 0);
        half
    }

    /// The halves that pack into the numbers `xs` into `out`, each as of the first edge loaded.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.wf(),
            forall|k: int| 0 <= k < xs@.len() ==> self.good(#[trigger] xs@[k]),
        ensures
            seen_all(final(out)@) == self.halves_of(xs@),
            forall|k: int| 0 <= k < final(out)@.len() ==> (#[trigger] final(out)@[k]).edge == 0,
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(super) fn unpack_all(self, xs: &[u64], out: &mut Vec<Half>) {
        out.clear();
        let mut i: usize = 0;
        // Bound: slice: `i` walks `xs`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                forall|k: int| 0 <= k < xs@.len() ==> self.good(#[trigger] xs@[k]),
                i <= xs@.len(),
                out@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]).seen() == self.half_of(xs@[k]) && out@[k].edge == 0,
            decreases xs@.len() - i,
        ))]
        while i < xs.len() {
            out.push(self.unpack(xs[i]));
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(seen_all(out@) =~= self.halves_of(xs@));
        }
    }
}

/// The numbers of the two halves of each of `edges`, in turn, made when they are read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Numbers<'a> {
    /// The edges: fewer than 2 to the 31.
    pub(super) edges: &'a [Plain],
    /// How the halves are packed.
    pub(super) pack: Pack,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Pack {
    /// The bits a node takes.
    pub(super) closed spec fn ends_of(self) -> int {
        self.ends as int
    }
}

/// Half `i` of the halves of `edges`: an even one is kept at the source of its edge, the one
/// after it at the target.
pub(super) open spec fn half_at(edges: Seq<Plain>, i: int) -> Seen {
    let (s, l, t) = edges[i / 2].parts_of();
    if i % 2 == 0 {
        (s, Key::of(l, Direction::Outgoing), t, Seq::empty())
    } else {
        (t, Key::of(l, Direction::Incoming), s, Seq::empty())
    }
}

/// The halves of `edges`.
pub(super) open spec fn halves_at(edges: Seq<Plain>) -> Seq<Seen> {
    Seq::new(2 * edges.len(), |i: int| half_at(edges, i))
}

impl Listed<u64> for Numbers<'_> {
    open spec fn listed(&self) -> Seq<u64> {
        Seq::new(2 * self.edges@.len(), |i: int| self.pack.number(half_at(self.edges@, i)) as u64)
    }

    open spec fn ready(&self) -> bool {
        &&& self.pack.wf()
        &&& self.edges@.len() <= 0x7fff_ffff
        &&& forall|i: int| 0 <= i < 2 * self.edges@.len() ==> self.pack.holds(#[trigger] half_at(self.edges@, i))
    }
}

impl Numbers<'_> {
    /// Each number is that of its half, and fits in the bits a half takes.
    pub(super) proof fn lemma_listed(&self)
        requires
            self.ready(),
        ensures
            forall|i: int| 0 <= i < 2 * self.edges@.len() ==> {
                let x = #[trigger] self.listed()[i];
                &&& self.pack.good(x)
                &&& self.pack.half_of(x) == half_at(self.edges@, i)
                &&& x < two(self.pack.total_of())
            },
            self.pack.halves_of(self.listed()) == halves_at(self.edges@),
    {
        assert forall|i: int| 0 <= i < 2 * self.edges@.len() implies {
            let x = #[trigger] self.listed()[i];
            &&& self.pack.good(x)
            &&& self.pack.half_of(x) == half_at(self.edges@, i)
            &&& x < two(self.pack.total_of())
        } by {
            let v = half_at(self.edges@, i);
            assert(self.pack.holds(v));
            self.pack.lemma_fits(v);
            self.pack.lemma_one(v, self.listed()[i]);
        }
        assert(self.pack.halves_of(self.listed()) =~= halves_at(self.edges@));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Source<u64> for Numbers<'_> {
    #[inline]
    fn count(&self) -> usize {
        self.edges.len() * 2
    }

    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[inline]
    fn item(&self, index: usize) -> u64 {
        let (source, label, target) = self.edges[index / 2].parts();
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = half_at(self.edges@, index as int);
            assert(self.pack.holds(v));
            self.pack.lemma_fits(v);
        }
        if index % 2 == 0 {
            let key = Key::new(label, Direction::Outgoing);
            self.pack.pack(source, key, target)
        } else {
            let key = Key::new(label, Direction::Incoming);
            self.pack.pack(target, key, source)
        }
    }
}
