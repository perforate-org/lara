//! How a block stores its values, and values up to eight bytes as integers.

use crate::id::Width;
use crate::store::corrupt::corrupt;
use alloc::vec;
use alloc::vec::Vec;

/// The widest value compared as an integer.
const NUMERIC_BYTES: u16 = 8;

const CODING_SAME: u8 = 0;
const CODING_BIT: u8 = 1;
const CODING_BYTES: u8 = 2;
const CODING_WHOLE: u8 = 10;

/// How a block stores its values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Coding {
    /// All equal the smallest: nothing stored.
    Same,
    /// The smallest or one more: a bit each.
    Bit,
    /// The value less the smallest in this many bytes, 1 to 8.
    Bytes(u8),
    /// The value itself, for values wider than eight bytes.
    Whole,
}

impl Coding {
    /// The values plane's cell width, if values are stored.
    pub(super) fn cell(self, width: Width) -> Option<Width> {
        match self {
            Self::Same => None,
            Self::Bit => Width::new(1),
            Self::Bytes(n) => Width::new(u16::from(n)),
            Self::Whole => Some(width),
        }
    }

    pub(super) fn code(self) -> u8 {
        match self {
            Self::Same => CODING_SAME,
            Self::Bit => CODING_BIT,
            Self::Bytes(n) => CODING_BYTES + n - 1,
            Self::Whole => CODING_WHOLE,
        }
    }

    pub(super) fn decode(code: u8) -> Self {
        match code {
            CODING_SAME => Self::Same,
            CODING_BIT => Self::Bit,
            CODING_WHOLE => Self::Whole,
            n if (CODING_BYTES..CODING_BYTES + 8).contains(&n) => Self::Bytes(n - CODING_BYTES + 1),
            _ => corrupt("column block coding"),
        }
    }

    /// Whether `n` (a value as an integer) is stored in this coding beside the smallest `low`.
    pub(super) fn holds(self, low: u64, n: u64) -> bool {
        let Some(spread) = n.checked_sub(low) else {
            return false;
        };
        match self {
            Self::Same => spread == 0,
            Self::Bit => spread <= 1,
            Self::Bytes(bytes) => bytes >= 8 || spread >> (8 * u32::from(bytes)) == 0,
            Self::Whole => true,
        }
    }

    /// The narrowest coding of values from `low` to `high`.
    pub(super) fn of_spread(low: u64, high: u64) -> Self {
        match high - low {
            0 => Self::Same,
            1 => Self::Bit,
            spread => {
                let bits = u64::BITS - spread.leading_zeros();
                Self::Bytes(u8::try_from(bits.div_ceil(8)).unwrap_or(8))
            }
        }
    }

    /// The values plane's bytes for `ints` (values as integers, at least `low`) in this coding:
    /// a bit each for [`Self::Bit`], the difference from `low` in `n` little-endian bytes each
    /// for [`Self::Bytes`]; nothing otherwise.
    pub(super) fn pack(self, ints: impl ExactSizeIterator<Item = u64>, low: u64) -> Vec<u8> {
        match self {
            Self::Bit => {
                let mut bits = vec![0u8; ints.len().div_ceil(8)];
                for (k, n) in ints.enumerate() {
                    if n > low
                        && let Some(b) = bits.get_mut(k / 8)
                    {
                        *b |= 1 << (k % 8);
                    }
                }
                bits
            }
            Self::Bytes(n) => {
                let mut cells = Vec::with_capacity(ints.len() * usize::from(n));
                for value in ints {
                    let delta = (value - low).to_le_bytes();
                    cells.extend_from_slice(delta.get(..usize::from(n)).unwrap_or(&[]));
                }
                cells
            }
            Self::Same | Self::Whole => Vec::new(),
        }
    }
}

/// A value up to eight bytes as a big-endian unsigned integer.
pub(crate) fn int(value: &[u8]) -> u64 {
    let mut be = [0u8; 8];
    if let Some(dst) = be.get_mut(8usize.saturating_sub(value.len())..) {
        dst.copy_from_slice(value.get(..dst.len()).unwrap_or(&[]));
    }
    u64::from_be_bytes(be)
}

/// Writes `n` big-endian into `out`, whose length is the value's width.
pub(super) fn put_int(n: u64, out: &mut [u8]) {
    let be = n.to_be_bytes();
    if let Some(src) = be.get(8usize.saturating_sub(out.len())..) {
        out.copy_from_slice(src);
    }
}

/// Whether values of `width` are compared as integers.
pub(super) fn numeric(width: Width) -> bool {
    width.get() <= NUMERIC_BYTES
}

/// Proofs over every input, checked by Kani (`cargo kani -p lara-graph`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// The narrowest coding of a spread holds both its ends.
    #[kani::proof]
    fn a_spread_coding_holds_its_ends() {
        let (low, high): (u64, u64) = (kani::any(), kani::any());
        kani::assume(low <= high);
        let coding = Coding::of_spread(low, high);
        assert!(coding.holds(low, low) && coding.holds(low, high));
    }
}
