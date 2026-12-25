//! What a pass sorts the halves by: a few bits of one of the two numbers that order them.
//!
//! # Proof
//!
//! Checked by Verus: a digit is the number divided by 2 to its lowest bit, modulo 2 to its
//! width (`value_of`), so the digits below a bit stack up to the number modulo 2 to that bit
//! (`lemma_upto_step`).

use super::super::Half;
#[cfg(verus_keep_ghost)]
use super::super::*;
use crate::record::rank;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{
    lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64, pow2,
};

/// A number that orders the halves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(in crate::graph::bulk) enum Word {
    /// The node at the other end.
    Other,
    /// The node the half is kept at.
    Node,
    /// The node the half is kept at, above the rank of the key in this many bits.
    Place(u32),
}

/// What a sort sorts by, as the proofs see it.
mod numbered {
    #[cfg(verus_keep_ghost)]
    use super::Word;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg(verus_keep_ghost)]
    verus! {

    /// The numbers that order an item.
    pub(in crate::graph::bulk) trait Numbered: Sized {
        /// The number `word` is of the item.
        spec fn number_of(&self, word: Word) -> int;

        /// A number is not negative, and fits in 64 bits.
        proof fn lemma_number(&self, word: Word)
            requires
                word.fine(),
            ensures
                0 <= self.number_of(word) <= u64::MAX;
    }

    } // verus!

    /// The numbers that order an item, which only the proofs see.
    #[cfg(not(verus_keep_ghost))]
    pub(in crate::graph::bulk) trait Numbered {}

    #[cfg(not(verus_keep_ghost))]
    impl<T> Numbered for T {}
}

pub(in crate::graph::bulk) use numbered::Numbered;

/// What a sort sorts: an item ordered by numbers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::graph::bulk) trait Item: Numbered + Copy {
    /// The number `word` is of the item.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            word.fine(),
        ensures
            r == self.number_of(word),
    ))]
    fn number(&self, word: Word) -> u64;
}

#[cfg(verus_keep_ghost)]
verus! {

impl Numbered for Half {
    open spec fn number_of(&self, word: Word) -> int {
        match word {
            Word::Other => self.other as int,
            Word::Node => self.node as int,
            Word::Place(bits) => self.node as int * two(bits as int) + rank_of(self.key),
        }
    }

    proof fn lemma_number(&self, word: Word) {
        if let Word::Place(bits) = word {
            lemma2_to64();
            lemma_pow2_pos(bits as nat);
            if bits < 18 {
                lemma_pow2_strictly_increases(bits as nat, 18);
            }
            assert(0 <= self.node as int * two(bits as int) <= 0xffff_ffff * 0x4_0000) by (nonlinear_arith)
                requires
                    0 <= self.node <= 0xffff_ffff,
                    0 < two(bits as int) <= 0x4_0000;
        }
    }
}

/// A number is ordered by itself, whatever the word.
impl Numbered for u64 {
    open spec fn number_of(&self, word: Word) -> int {
        *self as int
    }

    proof fn lemma_number(&self, word: Word) {
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Item for Half {
    #[inline]
    fn number(&self, word: Word) -> u64 {
        match word {
            Word::Other => u64::from(self.other),
            Word::Node => u64::from(self.node),
            Word::Place(bits) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_number(word);
                    lemma2_to64();
                    assert(0 <= self.node as int * two(bits as int));
                    vstd::bits::lemma_u64_shl_is_mul(self.node as u64, bits as u64);
                }
                (u64::from(self.node) << bits) + u64::from(rank(self.key))
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Item for u64 {
    #[inline]
    fn number(&self, _word: Word) -> u64 {
        *self
    }
}

/// A few bits of a word.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Digit {
    /// The word.
    pub(super) word: Word,
    /// Its lowest bit.
    pub(super) low: u32,
    /// How many bits it has.
    pub(super) bits: u32,
}

#[cfg(verus_keep_ghost)]
verus! {

/// An order of what a sort sorts: by a number each has.
pub(super) type Order<T> = spec_fn(T) -> int;

/// 2 to the `k`.
pub(in crate::graph::bulk) open spec fn two(k: int) -> int {
    pow2(k as nat) as int
}

/// The value of `digit` of half `h`.
pub(super) open spec fn value_of<T: Item>(h: T, digit: Digit) -> int {
    h.number_of(digit.word) / two(digit.low as int) % two(digit.bits as int)
}

impl Word {
    /// The number is one of 64 bits.
    pub(in crate::graph::bulk) open spec fn fine(self) -> bool {
        self matches Word::Place(bits) ==> bits <= 18
    }
}

impl Digit {
    /// The digit is one a pass can count by.
    pub(super) open spec fn fine(self) -> bool {
        self.word.fine() && self.low < 64 && self.bits <= 11
    }
}

/// The order by the `bits` lowest bits of `word`, above `base`, which is below `bound`.
pub(super) open spec fn upto<T: Item>(word: Word, bits: int, base: Order<T>, bound: int) -> Order<T> {
    |h: T| h.number_of(word) % two(bits) * bound + base(h)
}

/// A digit is below 2 to its width, which is at most 2048.
pub(super) proof fn lemma_value<T: Item>(h: T, digit: Digit)
    requires
        digit.fine(),
    ensures
        0 <= value_of(h, digit) < two(digit.bits as int) <= 2048,
{
    lemma2_to64();
    lemma_pow2_pos(digit.bits as nat);
    if digit.bits < 11 {
        lemma_pow2_strictly_increases(digit.bits as nat, 11);
    }
    vstd::arithmetic::div_mod::lemma_mod_bound(h.number_of(digit.word) / two(digit.low as int), two(digit.bits as int));
}

/// A digit stacked on the bits of the word below it makes up the word's bits to its end.
pub(super) proof fn lemma_upto_step<T: Item>(h: T, digit: Digit, base: Order<T>, bound: int)
    requires
        digit.fine(),
    ensures
        value_of(h, digit) * (two(digit.low as int) * bound) + upto(digit.word, digit.low as int, base, bound)(h)
            == upto(digit.word, digit.low + digit.bits, base, bound)(h),
{
    let w = h.number_of(digit.word);
    let (l, b) = (two(digit.low as int), two(digit.bits as int));
    h.lemma_number(digit.word);
    lemma_pow2_pos(digit.low as nat);
    lemma_pow2_pos(digit.bits as nat);
    lemma_pow2_adds(digit.low as nat, digit.bits as nat);
    vstd::arithmetic::div_mod::lemma_breakdown(w, l, b);
    let v = w / l % b;
    assert(v * (l * bound) + (w % l) * bound == (l * v + w % l) * bound) by (nonlinear_arith);
}

/// The bits of a word below `bits`, above a base below `bound`, are below 2 to `bits` times it.
pub(super) proof fn lemma_upto_bound<T: Item>(h: T, word: Word, bits: int, base: Order<T>, bound: int)
    requires
        bits >= 0,
        0 <= base(h) < bound,
    ensures
        0 <= upto(word, bits, base, bound)(h) < two(bits) * bound,
{
    lemma_pow2_pos(bits as nat);
    let (m, t, k) = (h.number_of(word) % two(bits), two(bits), base(h));
    vstd::arithmetic::div_mod::lemma_mod_bound(h.number_of(word), t);
    assert(0 <= m * bound + k < t * bound) by (nonlinear_arith)
        requires
            0 <= m < t,
            0 <= k < bound;
}

} // verus!

/// The values `digit` can take.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        digit.fine(),
    ensures
        r == two(digit.bits as int),
        1 <= r <= 2048,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "at most 2048; Verus has no `usize::try_from`"
)]
pub(super) fn values(digit: Digit) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma2_to64();
        lemma_pow2_pos(digit.bits as nat);
        if digit.bits < 11 {
            lemma_pow2_strictly_increases(digit.bits as nat, 11);
        }
        vstd::bits::lemma_u64_shl_is_mul(1, digit.bits as u64);
    }
    (1u64 << digit.bits) as usize
}

/// The value of `digit` of `h`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        digit.fine(),
    ensures
        r as int == value_of(*h, digit),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 2048; Verus has no `usize::try_from`"
)]
#[inline]
pub(super) fn value<T: Item>(h: &T, digit: Digit) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_value(*h, digit);
        lemma2_to64();
        lemma_pow2_pos(digit.low as nat);
        lemma_pow2_pos(digit.bits as nat);
        vstd::bits::lemma_u64_shl_is_mul(1, digit.bits as u64);
    }
    let above = h.number(digit.word) >> digit.low;
    let mask = (1u64 << digit.bits) - 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::bits::lemma_u64_shr_is_div(h.number_of(digit.word) as u64, digit.low as u64);
        vstd::bits::lemma_u64_low_bits_mask_is_mod(above, digit.bits as nat);
    }
    (above & mask) as usize
}
