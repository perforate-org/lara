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
pub(super) enum Word {
    /// The node at the other end.
    Other,
    /// The node the half is kept at.
    Node,
    /// The node the half is kept at, above the rank of the key in this many bits.
    Place(u32),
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

/// An order of halves: by a number each has.
pub(super) type Order = spec_fn(Half) -> int;

/// 2 to the `k`.
pub(super) open spec fn two(k: int) -> int {
    pow2(k as nat) as int
}

/// The number `word` is of half `h`.
pub(super) open spec fn word_of(h: Half, word: Word) -> int {
    match word {
        Word::Other => h.other as int,
        Word::Node => h.node as int,
        Word::Place(bits) => h.node as int * two(bits as int) + rank_of(h.key),
    }
}

/// The value of `digit` of half `h`.
pub(super) open spec fn value_of(h: Half, digit: Digit) -> int {
    word_of(h, digit.word) / two(digit.low as int) % two(digit.bits as int)
}

impl Word {
    /// The number is one of 64 bits.
    pub(super) open spec fn fine(self) -> bool {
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
pub(super) open spec fn upto(word: Word, bits: int, base: Order, bound: int) -> Order {
    |h: Half| word_of(h, word) % two(bits) * bound + base(h)
}

/// Words are not negative, and fit in 64 bits.
pub(super) proof fn lemma_word(h: Half, word: Word)
    requires
        word.fine(),
    ensures
        0 <= word_of(h, word) <= u64::MAX,
{
    if let Word::Place(bits) = word {
        lemma2_to64();
        lemma_pow2_pos(bits as nat);
        if bits < 18 {
            lemma_pow2_strictly_increases(bits as nat, 18);
        }
        assert(0 <= h.node as int * two(bits as int) <= 0xffff_ffff * 0x4_0000) by (nonlinear_arith)
            requires
                0 <= h.node <= 0xffff_ffff,
                0 < two(bits as int) <= 0x4_0000;
    }
}

/// A digit is below 2 to its width, which is at most 2048.
pub(super) proof fn lemma_value(h: Half, digit: Digit)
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
    vstd::arithmetic::div_mod::lemma_mod_bound(word_of(h, digit.word) / two(digit.low as int), two(digit.bits as int));
}

/// A digit stacked on the bits of the word below it makes up the word's bits to its end.
pub(super) proof fn lemma_upto_step(h: Half, digit: Digit, base: Order, bound: int)
    requires
        digit.fine(),
    ensures
        value_of(h, digit) * (two(digit.low as int) * bound) + upto(digit.word, digit.low as int, base, bound)(h)
            == upto(digit.word, digit.low + digit.bits, base, bound)(h),
{
    let w = word_of(h, digit.word);
    let (l, b) = (two(digit.low as int), two(digit.bits as int));
    lemma_word(h, digit.word);
    lemma_pow2_pos(digit.low as nat);
    lemma_pow2_pos(digit.bits as nat);
    lemma_pow2_adds(digit.low as nat, digit.bits as nat);
    vstd::arithmetic::div_mod::lemma_breakdown(w, l, b);
    let v = w / l % b;
    assert(v * (l * bound) + (w % l) * bound == (l * v + w % l) * bound) by (nonlinear_arith);
}

/// The bits of a word below `bits`, above a base below `bound`, are below 2 to `bits` times it.
pub(super) proof fn lemma_upto_bound(h: Half, word: Word, bits: int, base: Order, bound: int)
    requires
        bits >= 0,
        0 <= base(h) < bound,
    ensures
        0 <= upto(word, bits, base, bound)(h) < two(bits) * bound,
{
    lemma_pow2_pos(bits as nat);
    let (m, t, k) = (word_of(h, word) % two(bits), two(bits), base(h));
    vstd::arithmetic::div_mod::lemma_mod_bound(word_of(h, word), t);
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
pub(super) fn value(h: &Half, digit: Digit) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_word(*h, digit.word);
        lemma_value(*h, digit);
        lemma2_to64();
        lemma_pow2_pos(digit.low as nat);
        lemma_pow2_pos(digit.bits as nat);
        vstd::bits::lemma_u64_shl_is_mul(1, digit.bits as u64);
    }
    let word = match digit.word {
        Word::Other => u64::from(h.other),
        Word::Node => u64::from(h.node),
        Word::Place(bits) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(0 <= h.node as int * two(bits as int));
                vstd::bits::lemma_u64_shl_is_mul(h.node as u64, bits as u64);
            }
            (u64::from(h.node) << bits) + u64::from(rank(h.key))
        }
    };
    let above = word >> digit.low;
    let mask = (1u64 << digit.bits) - 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::bits::lemma_u64_shr_is_div(word, digit.low as u64);
        vstd::bits::lemma_u64_low_bits_mask_is_mod(above, digit.bits as nat);
    }
    (above & mask) as usize
}
