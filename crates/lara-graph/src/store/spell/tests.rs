//! The proved spellings agree with the standard library's, on many numbers.
#![expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    reason = "sampling each type from the same numbers"
)]

use super::numbers::*;
use super::{Spelled, narrow, number};
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::fmt::Debug;
use proptest::prelude::*;

/// Numbers from a xorshift, with the edges of the range.
fn numbers() -> impl Iterator<Item = u128> {
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    let edges = [
        0,
        1,
        0x7f,
        0x80,
        0xff,
        0x7fff_ffff,
        0x8000_0000,
        u128::MAX,
        u128::MAX >> 1,
    ];
    edges.into_iter().chain((0..20_000).map(move |_| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        u128::from(x) << 64 | u128::from(x.rotate_left(29))
    }))
}

macro_rules! agree {
    ($($name:ident: $t:ty, $le:ident, $of_le:ident, $be:ident, $of_be:ident, $flip:expr;)*) => {$(
        #[test]
        fn $name() {
            let mut last: Option<($t, [u8; core::mem::size_of::<$t>()])> = None;
            for n in numbers() {
                let x = n as $t;
                assert_eq!($le(x), x.to_le_bytes());
                assert_eq!($of_le(&x.to_le_bytes()), x);
                let mut sortable = x.to_be_bytes();
                $flip(&mut sortable);
                assert_eq!($be(x), sortable);
                assert_eq!($of_be(&sortable), x);
                if let Some((y, bytes)) = last {
                    assert_eq!(x.cmp(&y), sortable.cmp(&bytes));
                }
                last = Some((x, sortable));
            }
        }
    )*};
}

/// Unsigned numbers sort as their big-endian bytes.
fn none(_: &mut [u8]) {}

/// Signed numbers sort with the sign bit flipped.
fn sign(bytes: &mut [u8]) {
    if let Some(first) = bytes.first_mut() {
        *first ^= 0x80;
    }
}

agree! {
    u8_agrees: u8, u8_le, u8_of_le, u8_be, u8_of_be, none;
    u16_agrees: u16, u16_le, u16_of_le, u16_be, u16_of_be, none;
    u32_agrees: u32, u32_le, u32_of_le, u32_be, u32_of_be, none;
    u64_agrees: u64, u64_le, u64_of_le, u64_be, u64_of_be, none;
    u128_agrees: u128, u128_le, u128_of_le, u128_be, u128_of_be, none;
    i8_agrees: i8, i8_le, i8_of_le, i8_be, i8_of_be, sign;
    i16_agrees: i16, i16_le, i16_of_le, i16_be, i16_of_be, sign;
    i32_agrees: i32, i32_le, i32_of_le, i32_be, i32_of_be, sign;
    i64_agrees: i64, i64_le, i64_of_le, i64_be, i64_of_be, sign;
    i128_agrees: i128, i128_le, i128_of_le, i128_be, i128_of_be, sign;
}

#[test]
fn floats_sort_as_total_cmp_orders_them() {
    let specials = [
        0.0_f64,
        -0.0,
        1.0,
        -1.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        -f64::NAN,
        f64::MIN_POSITIVE,
    ];
    let mut all: Vec<f64> = specials
        .into_iter()
        .chain(numbers().map(|n| f64::from_bits(n as u64)))
        .collect();
    all.sort_by(f64::total_cmp);
    for pair in all.windows(2) {
        let [a, b] = [pair[0], pair[1]];
        assert!(f64_sortable(a.to_bits()) <= f64_sortable(b.to_bits()));
        assert_eq!(f64_of_sortable(&f64_sortable(a.to_bits())), a.to_bits());
        let (c, d) = (a as f32, b as f32);
        assert_eq!(
            c.total_cmp(&d),
            f32_sortable(c.to_bits()).cmp(&f32_sortable(d.to_bits()))
        );
        assert_eq!(f32_of_sortable(&f32_sortable(c.to_bits())), c.to_bits());
    }
}

/// Each spelling of `a` reads back as `a`, and the sortable bytes of `a` and `b` compare as
/// `order` says they do.
fn laws<T: Spelled + Copy + PartialEq + Debug>(a: T, b: T, order: fn(&T, &T) -> Ordering)
where
    T::Bytes: Ord + Debug,
{
    assert_eq!(T::of_spelled(&a.spelled()), a);
    assert_eq!(T::of_sortable(&a.sortable()), a);
    assert_eq!(a.sortable().cmp(&b.sortable()), order(&a, &b));
}

proptest! {
    #[test]
    fn every_type_spells_back_and_sorts(
        a in any::<u128>(), b in any::<u128>(), t in any::<bool>(), u in any::<bool>(),
    ) {
        laws(t, u, bool::cmp);
        laws(a as u8, b as u8, u8::cmp);
        laws(a as u16, b as u16, u16::cmp);
        laws(a as u32, b as u32, u32::cmp);
        laws(a as u64, b as u64, u64::cmp);
        laws(a, b, u128::cmp);
        laws(a as i8, b as i8, i8::cmp);
        laws(a as i16, b as i16, i16::cmp);
        laws(a as i32, b as i32, i32::cmp);
        laws(a as i64, b as i64, i64::cmp);
        laws(a as i128, b as i128, i128::cmp);
    }

    /// Compared bit for bit, so that a NaN reads back as itself.
    #[test]
    fn floats_spell_back_bit_for_bit_and_sort_by_total_cmp(a in any::<u64>(), b in any::<u64>()) {
        let (x, y) = (f64::from_bits(a), f64::from_bits(b));
        prop_assert_eq!(f64::of_spelled(&x.spelled()).to_bits(), a);
        prop_assert_eq!(f64::of_sortable(&x.sortable()).to_bits(), a);
        prop_assert_eq!(x.sortable().cmp(&y.sortable()), x.total_cmp(&y));
        let (c, d) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
        prop_assert_eq!(f32::of_spelled(&c.spelled()).to_bits(), a as u32);
        prop_assert_eq!(f32::of_sortable(&c.sortable()).to_bits(), a as u32);
        prop_assert_eq!(c.sortable().cmp(&d.sortable()), c.total_cmp(&d));
    }
}

/// Runs of every length up to 16 read as the number they spell, the eight bytes written out too.
#[test]
fn runs_read_as_numbers() {
    for n in numbers().take(2_000) {
        let bytes = n.to_be_bytes();
        for len in 0..=bytes.len() {
            let run = &bytes[..len];
            let spelled = run.iter().fold(0, |n, &b| n << 8 | u128::from(b));
            assert_eq!(number(run), spelled);
            if len <= 8 {
                assert_eq!(u128::from(narrow(run)), spelled);
            }
        }
    }
}
