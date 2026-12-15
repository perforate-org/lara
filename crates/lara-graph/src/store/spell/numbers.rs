//! The spellings of each number type, made by macros over [`super`]'s proved core: one set per
//! type, each a call or two into it with the casts the proofs show in range.
#![expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "Verus proves each cast keeps the number: the types differ per instance, and `try_from` has no specification"
)]

#[cfg(not(verus_keep_ghost))]
use super::Spelled;
#[cfg(verus_keep_ghost)]
use super::{be, key32, key64, le, lemma_bound, lemma_widths, room};
use super::{be_bytes, be_value, le_bytes, le_value};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Implements the spelling of unsigned numbers: little-endian, and big-endian (sortable).
macro_rules! unsigned {
    ($($t:ty, $n:literal, $le:ident, $from_le:ident, $be:ident, $from_be:ident;)*) => {$(
        /// The number's bytes, least significant first.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                le(r@) == x,
        ))]
        pub(super) fn $le(x: $t) -> [u8; $n] {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
            }
            le_bytes::<$n>(u128::from(x))
        }

        /// The number `bytes` spell, least significant first.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                r == le(bytes@),
        ))]
        pub(super) fn $from_le(bytes: &[u8; $n]) -> $t {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
                lemma_bound(bytes@);
            }
            le_value::<$n>(bytes) as $t
        }

        /// The number's bytes, most significant first: they sort as the numbers do.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                be(r@) == x,
        ))]
        pub(super) fn $be(x: $t) -> [u8; $n] {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
            }
            be_bytes::<$n>(u128::from(x))
        }

        /// The number `bytes` spell, most significant first.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                r == be(bytes@),
        ))]
        pub(super) fn $from_be(bytes: &[u8; $n]) -> $t {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
                lemma_bound(bytes@);
            }
            be_value::<$n>(bytes) as $t
        }
    )*};
}

unsigned! {
    u8, 1, u8_le, u8_of_le, u8_be, u8_of_be;
    u16, 2, u16_le, u16_of_le, u16_be, u16_of_be;
    u32, 4, u32_le, u32_of_le, u32_be, u32_of_be;
    u64, 8, u64_le, u64_of_le, u64_be, u64_of_be;
    u128, 16, u128_le, u128_of_le, u128_be, u128_of_be;
}

/// Implements the spelling of signed numbers: two's complement little-endian, and big-endian
/// shifted up by half the range (the sign bit flipped), which sorts as the numbers do.
macro_rules! signed {
    ($($t:ty, $n:literal, $le:ident, $from_le:ident, $be:ident, $from_be:ident;)*) => {$(
        /// The number's two's complement bytes, least significant first.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                le(r@) == x + if x < 0 { room($n) as int } else { 0 },
        ))]
        pub(super) fn $le(x: $t) -> [u8; $n] {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
            }
            let half = <$t>::MAX as u128 + 1;
            let n = if x < 0 { (x - <$t>::MIN) as u128 + half } else { x as u128 };
            le_bytes::<$n>(n)
        }

        /// The number `bytes` spell in two's complement, least significant first.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                r == le(bytes@) - if le(bytes@) > <$t>::MAX { room($n) as int } else { 0 },
        ))]
        pub(super) fn $from_le(bytes: &[u8; $n]) -> $t {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
                lemma_bound(bytes@);
            }
            let half = <$t>::MAX as u128 + 1;
            let n = le_value::<$n>(bytes);
            if n < half { n as $t } else { (n - half) as $t + <$t>::MIN }
        }

        /// The number's bytes, most significant first, shifted up by half the range: they sort
        /// as the numbers do.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                be(r@) == x - <$t>::MIN,
        ))]
        pub(super) fn $be(x: $t) -> [u8; $n] {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
            }
            let half = <$t>::MAX as u128 + 1;
            let n = if x < 0 { (x - <$t>::MIN) as u128 } else { x as u128 + half };
            be_bytes::<$n>(n)
        }

        /// The number `bytes` spell most significant first, shifted down by half the range.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                r == be(bytes@) + <$t>::MIN,
        ))]
        pub(super) fn $from_be(bytes: &[u8; $n]) -> $t {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_widths();
                lemma_bound(bytes@);
            }
            let half = <$t>::MAX as u128 + 1;
            let n = be_value::<$n>(bytes);
            if n < half { n as $t + <$t>::MIN } else { (n - half) as $t }
        }
    )*};
}

signed! {
    i8, 1, i8_le, i8_of_le, i8_be, i8_of_be;
    i16, 2, i16_le, i16_of_le, i16_be, i16_of_be;
    i32, 4, i32_le, i32_of_le, i32_be, i32_of_be;
    i64, 8, i64_le, i64_of_le, i64_be, i64_of_be;
    i128, 16, i128_le, i128_of_le, i128_be, i128_of_be;
}

/// Implements the sortable bytes of floats, by their bits.
macro_rules! float {
    ($($bits:ty, $n:literal, $sign:literal, $key:ident, $sortable:ident, $of_sortable:ident, $to_be:ident, $of_be:ident;)*) => {$(
        /// The bytes the float of bits `bits` sorts by, as `total_cmp` orders the floats.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                be(r@) == $key(bits),
        ))]
        pub(super) fn $sortable(bits: $bits) -> [u8; $n] {
            let sign: $bits = $sign;
            $to_be(if bits >= sign { !bits } else { bits | sign })
        }

        /// The bits of the float that sorts by `bytes`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            ensures
                $key(r) == be(bytes@),
        ))]
        pub(super) fn $of_sortable(bytes: &[u8; $n]) -> $bits {
            let sign: $bits = $sign;
            let key = $of_be(bytes);
            let bits = if key >= sign { key ^ sign } else { !key };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(key >= sign ==> $key(key ^ sign) == key) by (bit_vector) requires sign == $sign;
                assert(key < sign ==> $key(!key) == key) by (bit_vector) requires sign == $sign;
            }
            bits
        }
    )*};
}

float! {
    u32, 4, 0x8000_0000, key32, f32_sortable, f32_of_sortable, u32_be, u32_of_be;
    u64, 8, 0x8000_0000_0000_0000, key64, f64_sortable, f64_of_sortable, u64_be, u64_of_be;
}

/// Implements [`Spelled`] for a number type with its proved spellings.
macro_rules! spelled {
    ($($t:ty: $le:ident, $of_le:ident, $be:ident, $of_be:ident;)*) => {$(
        #[cfg(not(verus_keep_ghost))]
        impl Spelled for $t {
            type Bytes = [u8; core::mem::size_of::<$t>()];

            fn spelled(self) -> Self::Bytes {
                $le(self)
            }

            fn of_spelled(bytes: &Self::Bytes) -> Self {
                $of_le(bytes)
            }

            fn sortable(self) -> Self::Bytes {
                $be(self)
            }

            fn of_sortable(bytes: &Self::Bytes) -> Self {
                $of_be(bytes)
            }
        }
    )*};
}

spelled! {
    u8: u8_le, u8_of_le, u8_be, u8_of_be;
    u16: u16_le, u16_of_le, u16_be, u16_of_be;
    u32: u32_le, u32_of_le, u32_be, u32_of_be;
    u64: u64_le, u64_of_le, u64_be, u64_of_be;
    u128: u128_le, u128_of_le, u128_be, u128_of_be;
    i8: i8_le, i8_of_le, i8_be, i8_of_be;
    i16: i16_le, i16_of_le, i16_be, i16_of_be;
    i32: i32_le, i32_of_le, i32_be, i32_of_be;
    i64: i64_le, i64_of_le, i64_be, i64_of_be;
    i128: i128_le, i128_of_le, i128_be, i128_of_be;
}

/// Implements [`Spelled`] for a float type through its bits: kept as the bits' little-endian
/// bytes, sorted by the proved keys, which order the floats as `total_cmp` does.
macro_rules! spelled_float {
    ($($t:ty: $le:ident, $of_le:ident, $sortable:ident, $of_sortable:ident;)*) => {$(
        #[cfg(not(verus_keep_ghost))]
        impl Spelled for $t {
            type Bytes = [u8; core::mem::size_of::<$t>()];

            fn spelled(self) -> Self::Bytes {
                $le(self.to_bits())
            }

            fn of_spelled(bytes: &Self::Bytes) -> Self {
                <$t>::from_bits($of_le(bytes))
            }

            fn sortable(self) -> Self::Bytes {
                $sortable(self.to_bits())
            }

            fn of_sortable(bytes: &Self::Bytes) -> Self {
                <$t>::from_bits($of_sortable(bytes))
            }
        }
    )*};
}

spelled_float! {
    f32: u32_le, u32_of_le, f32_sortable, f32_of_sortable;
    f64: u64_le, u64_of_le, f64_sortable, f64_of_sortable;
}
