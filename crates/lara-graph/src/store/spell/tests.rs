//! The proved spellings agree with the standard library's, on many numbers.
#![expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    reason = "sampling each type from the same numbers"
)]

use super::numbers::*;
use super::*;
use alloc::vec::Vec;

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

#[test]
fn steps_move_by_one() {
    let mut bytes = [0x12, 0xff, 0xff];
    assert!(step(&mut bytes, Way::Up));
    assert_eq!(bytes, [0x13, 0, 0]);
    assert!(step(&mut bytes, Way::Down));
    assert_eq!(bytes, [0x12, 0xff, 0xff]);
    let mut top = [0xff, 0xff];
    assert!(!step(&mut top, Way::Up));
    let mut bottom = [0, 0];
    assert!(!step(&mut bottom, Way::Down));
}
