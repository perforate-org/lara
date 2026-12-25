//! How a reader of many values keeps each as a number: in no more room than values of its widths
//! need, so that what holds it stays small.

use super::{Number, narrow};
#[cfg(verus_keep_ghost)]
use super::{be, lemma_be_room, lemma_room};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What a kept value is, as the proofs see it.
mod told {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg(verus_keep_ghost)]
    verus! {

    /// The number a kept value is, and the widths a kind of them keeps.
    pub(crate) trait Kept {
        /// The number.
        spec fn spells(&self) -> nat;

        /// Whether values of `width` bytes are kept so.
        spec fn holds(width: nat) -> bool;
    }

    } // verus!

    /// What a kept value is, which only the proofs see.
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait Kept {}

    #[cfg(not(verus_keep_ghost))]
    impl<T> Kept for T {}
}

pub(crate) use told::Kept;

/// A value of some widths kept as the number its bytes spell big-endian.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Keep: Kept + Copy {
    /// The number `bytes` spell.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            Self::holds(bytes@.len()),
        ensures
            r.spells() == be(bytes@),
    ))]
    fn keep(bytes: &[u8]) -> Self;

    /// Whether the number is at most `other`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.spells() <= other.spells()),
    ))]
    fn up_to(&self, other: &Self) -> bool;

    /// Whether the number is `other`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (self.spells() == other.spells()),
    ))]
    fn equals(&self, other: &Self) -> bool;
}

/// The value of an edge that carries none: no bytes, kept in no room.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Nothing;

/// A value of 1 to 8 bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub(crate) struct Short(u64);

#[cfg(verus_keep_ghost)]
verus! {

impl Kept for Nothing {
    open spec fn spells(&self) -> nat {
        0
    }

    open spec fn holds(width: nat) -> bool {
        width == 0
    }
}

impl Kept for Short {
    closed spec fn spells(&self) -> nat {
        self.0 as nat
    }

    open spec fn holds(width: nat) -> bool {
        0 < width <= 8
    }
}

impl Kept for Number {
    open spec fn spells(&self) -> nat {
        self.value()
    }

    open spec fn holds(width: nat) -> bool {
        8 < width <= 32
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Keep for Nothing {
    #[inline]
    fn keep(_bytes: &[u8]) -> Self {
        Self
    }

    #[inline]
    fn up_to(&self, _other: &Self) -> bool {
        true
    }

    #[inline]
    fn equals(&self, _other: &Self) -> bool {
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Keep for Short {
    #[inline]
    fn keep(bytes: &[u8]) -> Self {
        Self(narrow(bytes))
    }

    #[inline]
    fn up_to(&self, other: &Self) -> bool {
        self.0 <= other.0
    }

    #[inline]
    fn equals(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Keep for Number {
    #[inline]
    fn keep(bytes: &[u8]) -> Self {
        Self::of(bytes)
    }

    #[inline]
    fn up_to(&self, other: &Self) -> bool {
        self.at_most(other)
    }

    #[inline]
    fn equals(&self, other: &Self) -> bool {
        self.same(other)
    }
}
