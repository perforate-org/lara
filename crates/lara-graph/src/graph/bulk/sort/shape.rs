//! How many bits the numbers that order the halves have, so that no pass counts by bits that
//! none of them has, and which of the node's bits group the halves first.

use super::super::Half;
#[cfg(verus_keep_ghost)]
use super::super::*;
use super::digit::{Digit, Word};
#[cfg(verus_keep_ghost)]
use super::digit::{Numbered, two, value_of};
use crate::record::rank;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{
    lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64, pow2,
};

/// The halves a group holds when their nodes spread evenly: as many as the cache closest to the
/// processor keeps with their buffer and the counts of a pass.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const GROUP: usize = 4096;

/// The most groups: what a pass counts by.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOST: usize = 2048;

/// The bits of the numbers that order the halves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Shape {
    /// The bits of the node at the other end.
    other: u32,
    /// The bits of the rank of the key.
    rank: u32,
    /// The bits of the node that halves of one group may differ in: its lowest.
    low: u32,
    /// The bits of the node above them, which are the group's.
    high: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Shape {
    /// The bits are of numbers halves may have.
    pub(super) closed spec fn wf(self) -> bool {
        self.other <= 32 && self.rank <= 18 && self.low + self.high <= 32 && self.high <= 11
    }

    /// The numbers that order `h` have no more bits than these.
    pub(super) closed spec fn holds(self, h: Half) -> bool {
        &&& h.other < two(self.other as int)
        &&& rank_of(h.key) < two(self.rank as int)
        &&& h.node < two(self.low + self.high)
    }

    /// The bits of the node at the other end.
    pub(super) closed spec fn other_bits(self) -> int {
        self.other as int
    }

    /// The bits of the key's rank and of the node within a group.
    pub(super) closed spec fn place_bits(self) -> int {
        self.rank + self.low
    }

    /// The word of the node above the key's rank.
    pub(super) closed spec fn place(self) -> Word {
        Word::Place(self.rank)
    }

    /// The digit that groups the halves.
    pub(super) closed spec fn grouped_by(self) -> Digit {
        Digit { word: Word::Node, low: self.low, bits: self.high }
    }

    /// How far apart the places of nodes that follow one another are.
    pub(super) closed spec fn apart(self) -> int {
        two(self.rank as int)
    }

    /// The bits make up words and a digit a pass can count by.
    pub(super) proof fn lemma_fine(self)
        requires
            self.wf(),
        ensures
            self.grouped_by().fine(),
            self.place().fine(),
            0 <= self.other_bits() <= 32,
            0 <= self.place_bits() <= 50,
    {
    }

    /// What `holds` says of a half's numbers: its other end has only its bits, and the digit
    /// that groups it is all that its place has above the bits within a group.
    pub(super) proof fn lemma_holds(self, h: Half)
        requires
            self.wf(),
            self.holds(h),
        ensures
            h.other < two(self.other_bits()),
            h.number_of(self.place()) == h.node * self.apart() + rank_of(h.key),
            0 <= rank_of(h.key) < self.apart(),
            value_of(h, self.grouped_by()) == h.number_of(self.place()) / two(self.place_bits()),
    {
        let (r, l, g) = (self.rank as nat, self.low as nat, self.high as nat);
        let w = h.number_of(self.place());
        lemma_pow2_pos(r);
        lemma_pow2_pos(g);
        lemma_pow2_pos(r + l);
        lemma_pow2_adds(l + g, r);
        lemma_pow2_adds(r + l, g);
        assert(l + g + r == r + l + g);
        let (pr, pn, pm, pg) = (pow2(r) as int, pow2(l + g) as int, pow2(r + l) as int, pow2(g) as int);
        assert(pn * pr == pm * pg);
        assert(0 <= w < pm * pg) by (nonlinear_arith)
            requires
                w == h.node * pr + rank_of(h.key),
                0 <= rank_of(h.key) < pr,
                0 <= h.node < pn,
                pn * pr == pm * pg;
        assert(0 <= w / pm < pg) by (nonlinear_arith)
            requires
                0 <= w < pm * pg,
                pm > 0;
        vstd::arithmetic::div_mod::lemma_small_mod((w / pm) as nat, pg as nat);
        let pl = pow2(l) as int;
        lemma_pow2_pos(l);
        lemma_pow2_adds(r, l);
        vstd::arithmetic::div_mod::lemma_div_denominator(w, pr, pl);
        assert(w / pr == h.node) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(w, pr, h.node as int, rank_of(h.key) as int);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Shape {
    /// The bits of the numbers that order `halves`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.wf(),
            forall|k: int| 0 <= k < halves@.len() ==> r.holds(#[trigger] halves@[k]),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(super) fn of(halves: &[Half]) -> Self {
        let (mut other, mut ranked, mut node) = (0u32, 0u32, 0u32);
        let mut i = 0;
        // Bound: slice: the halves.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= halves@.len(),
                ranked < 0x4_0000,
                forall|k: int| 0 <= k < i ==> (#[trigger] halves@[k]).other <= other
                    && rank_of(halves@[k].key) <= ranked && halves@[k].node <= node,
            decreases halves@.len() - i,
        ))]
        while i < halves.len() {
            let h = halves[i];
            let r = rank(h.key);
            other = larger(other, h.other);
            ranked = larger(ranked, r);
            node = larger(node, h.node);
            i += 1;
        }
        let (other, ranked, node) = (bits_of(other), bits_of(ranked), bits_of(node));
        let wanted = bits_of(groups_for(halves.len()));
        let most = if node < wanted { node } else { wanted };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma2_to64();
            if ranked > 18 {
                if ranked > 19 {
                    lemma_pow2_strictly_increases(18, (ranked - 1) as nat);
                }
            }
        }
        Self {
            other,
            rank: ranked,
            low: node - most,
            high: most,
        }
    }

    /// The bits of the node at the other end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.other_bits(),
    ))]
    pub(super) const fn other(self) -> u32 {
        self.other
    }

    /// The word of the node above the key's rank, and its bits that halves of one group may
    /// differ in.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.0 == self.place(),
            r.1 == self.place_bits(),
    ))]
    pub(super) const fn within(self) -> (Word, u32) {
        (Word::Place(self.rank), self.rank + self.low)
    }

    /// The digit that groups the halves.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self.grouped_by(),
    ))]
    pub(super) const fn groups(self) -> Digit {
        Digit {
            word: Word::Node,
            low: self.low,
            bits: self.high,
        }
    }
}

/// The larger of two numbers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == if a > b { a } else { b },
))]
const fn larger(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

/// One less than the groups `n` halves take, below [`MOST`]: so many that each fits in the cache,
/// or, when all of them do, that sorting by insertion does the rest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r < 2048,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 2048; Verus has no `u32::try_from`"
)]
pub(in crate::graph::bulk) const fn groups_for(n: usize) -> u32 {
    let groups = if n < GROUP { n / 4 } else { n / GROUP };
    if groups < MOST { groups as u32 } else { 2047 }
}

/// The bits `v` has: none is set from there up.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= 32,
        v < two(r as int),
        r > 0 ==> v >= two(r - 1),
))]
pub(in crate::graph::bulk) fn bits_of(v: u32) -> u32 {
    let mut bits: u32 = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma2_to64();
    }
    // Bound: constant: a number has 32 bits.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            two(32) == 0x1_0000_0000,
            bits <= 32,
            bits > 0 ==> v >= two(bits - 1),
        ensures
            bits <= 32,
            bits > 0 ==> v >= two(bits - 1),
            v < two(bits as int),
        decreases 32 - bits,
    ))]
    while bits < 32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_shifted(v, bits);
        }
        if v >> bits == 0 {
            break;
        }
        bits += 1;
    }
    bits
}

#[cfg(verus_keep_ghost)]
verus! {

/// Nothing is left of a number shifted by `bits` just when it is below 2 to `bits`.
proof fn lemma_shifted(v: u32, bits: u32)
    requires
        bits < 32,
    ensures
        (v >> bits) == 0 <==> v < two(bits as int),
{
    lemma_pow2_pos(bits as nat);
    vstd::bits::lemma_u32_shr_is_div(v, bits);
    let (x, p) = (v as int, two(bits as int));
    assert(x / p == 0 <==> x < p) by (nonlinear_arith)
        requires
            0 <= x,
            p > 0;
}

} // verus!
