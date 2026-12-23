//! Numbers of up to 32 bytes, which no integer holds, for comparing the widest values.

use super::number;
#[cfg(verus_keep_ghost)]
use super::{be, lemma_be_concat, lemma_room_16, lemma_room_step, room};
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

/// The numbers of 32 bytes are as many as the pairs of halves.
pub(crate) proof fn lemma_room_32()
    ensures
        room(32) == room(16) * room(16),
        room(16) == u128::MAX + 1,
{
    lemma_room_16();
    assert(room(32) == room(16) * room(16)) by (compute);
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

    /// The least number: 0.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.value() == 0,
    ))]
    pub(crate) const fn least() -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(0 * room(16) == 0) by (nonlinear_arith);
        }
        Self { high: 0, low: 0 }
    }

    /// The greatest number 32 bytes spell.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.value() == room(32) - 1,
    ))]
    pub(crate) const fn greatest() -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room_32();
            let r = room(16);
            assert((r - 1) * r + (r - 1) == r * r - 1) by (nonlinear_arith);
        }
        Self {
            high: u128::MAX,
            low: u128::MAX,
        }
    }

    /// The number past this one, unless it is the greatest.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(n) ==> n.value() == self.value() + 1,
            r is None ==> self.value() == room(32) - 1,
    ))]
    pub(crate) fn next(&self) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room_32();
            let (h, r) = (self.high as nat, room(16));
            assert((h + 1) * r == h * r + r) by (nonlinear_arith);
            assert((r - 1) * r + (r - 1) == r * r - 1) by (nonlinear_arith);
        }
        if let Some(low) = self.low.checked_add(1) {
            return Some(Self {
                high: self.high,
                low,
            });
        }
        let high = self.high.checked_add(1)?;
        Some(Self { high, low: 0 })
    }

    /// The number before this one, unless it is the least.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(n) ==> n.value() == self.value() - 1,
            r is None ==> self.value() == 0,
    ))]
    pub(crate) fn before(&self) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room_16();
            let (h, r) = (self.high as int, room(16) as int);
            assert((h - 1) * r == h * r - r) by (nonlinear_arith);
            assert(0 * r == 0) by (nonlinear_arith);
        }
        if let Some(low) = self.low.checked_sub(1) {
            return Some(Self {
                high: self.high,
                low,
            });
        }
        let high = self.high.checked_sub(1)?;
        Some(Self {
            high,
            low: u128::MAX,
        })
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
