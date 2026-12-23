//! Numbers of up to 32 bytes, which no integer holds, for comparing the widest values.

use super::number;
#[cfg(verus_keep_ghost)]
use super::{be, lemma_be_concat, lemma_room_16, room};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The number up to 32 bytes spell big-endian: its lowest 16 bytes, and those above them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq, PartialOrd, Ord))]
pub(crate) struct Number {
    high: u128,
    low: u128,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Number {
    /// The number.
    pub(crate) closed spec fn value(self) -> nat {
        self.high as nat * room(16) + self.low as nat
    }
}

/// Numbers of two halves compare by their high ones, then by their low ones.
proof fn lemma_halves(a: Number, b: Number)
    ensures
        a.high < b.high ==> a.value() < b.value(),
        a.high == b.high ==> (a.value() <= b.value() <==> a.low <= b.low),
{
    lemma_room_16();
    let r = room(16);
    if a.high < b.high {
        let ((ah, al), (bh, bl)) = ((a.high as nat, a.low as nat), (b.high as nat, b.low as nat));
        assert(ah * r + al < bh * r + bl) by (nonlinear_arith)
            requires ah < bh, al < r;
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Number {
    /// The number `bytes`, at most 32, spell.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            bytes@.len() <= 32,
        ensures
            r.value() == be(bytes@),
    ))]
    #[inline]
    pub(crate) fn of(bytes: &[u8]) -> Self {
        if bytes.len() <= 16 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(0 * room(16) == 0) by (nonlinear_arith);
            }
            return Self {
                high: 0,
                low: number(bytes),
            };
        }
        let (high, low) = bytes.split_at(bytes.len() - 16);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(high@ + low@ =~= bytes@);
            lemma_be_concat(high@, low@);
        }
        Self {
            high: number(high),
            low: number(low),
        }
    }

    /// Whether the number is at most `other`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.value() <= other.value()),
    ))]
    #[inline]
    pub(crate) fn at_most(&self, other: &Self) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_halves(*self, *other);
            lemma_halves(*other, *self);
        }
        if self.high == other.high {
            self.low <= other.low
        } else {
            self.high < other.high
        }
    }

    /// Whether the number is `other`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.value() == other.value()),
    ))]
    #[inline]
    pub(crate) fn same(&self, other: &Self) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_halves(*self, *other);
            lemma_halves(*other, *self);
        }
        self.high == other.high && self.low == other.low
    }
}
