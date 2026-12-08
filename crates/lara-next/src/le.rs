//! Little-endian numbers in byte buffers. A read past the end reads 0 and a write past the end
//! writes nothing: callers size their buffers, and these never panic.
//!
//! The proved half: what four or eight bytes spell ([`u32_of`], [`u64_of`]) and the bytes that
//! spell a number ([`u32_bytes`], [`u64_bytes`]), with the conversions between arrays and
//! numbers that the proofs read and write the memory through.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The `u32` that `s`'s first four bytes spell, least significant first.
pub(crate) closed spec fn u32_of(s: Seq<u8>) -> u32 {
    (s[0] as u32) | (s[1] as u32) << 8 | (s[2] as u32) << 16 | (s[3] as u32) << 24
}

/// The four bytes that spell `x`, least significant first.
pub(crate) closed spec fn u32_bytes(x: u32) -> Seq<u8> {
    seq![(x & 0xff) as u8, ((x >> 8) & 0xff) as u8, ((x >> 16) & 0xff) as u8, ((x >> 24) & 0xff) as u8]
}

/// The `u64` that `s`'s first eight bytes spell, least significant first.
pub(crate) closed spec fn u64_of(s: Seq<u8>) -> u64 {
    (s[0] as u64) | (s[1] as u64) << 8 | (s[2] as u64) << 16 | (s[3] as u64) << 24
        | (s[4] as u64) << 32 | (s[5] as u64) << 40 | (s[6] as u64) << 48 | (s[7] as u64) << 56
}

/// The eight bytes that spell `x`, least significant first.
pub(crate) closed spec fn u64_bytes(x: u64) -> Seq<u8> {
    seq![
        (x & 0xff) as u8, ((x >> 8) & 0xff) as u8, ((x >> 16) & 0xff) as u8, ((x >> 24) & 0xff) as u8,
        ((x >> 32) & 0xff) as u8, ((x >> 40) & 0xff) as u8, ((x >> 48) & 0xff) as u8, ((x >> 56) & 0xff) as u8,
    ]
}

/// A `u32`'s bytes spell it back, and four bytes are those of what they spell.
pub(crate) proof fn lemma_u32()
    ensures
        forall|x: u32| {
            &&& #[trigger] u32_bytes(x).len() == 4
            &&& u32_of(u32_bytes(x)) == x
        },
        forall|s: Seq<u8>| s.len() == 4 ==> #[trigger] u32_bytes(u32_of(s)) == s,
{
    assert forall|x: u32| {
        &&& #[trigger] u32_bytes(x).len() == 4
        &&& u32_of(u32_bytes(x)) == x
    } by {
        assert(x == ((x & 0xff) as u8 as u32) | (((x >> 8) & 0xff) as u8 as u32) << 8
            | (((x >> 16) & 0xff) as u8 as u32) << 16 | (((x >> 24) & 0xff) as u8 as u32) << 24) by (bit_vector);
    }
    assert forall|s: Seq<u8>| s.len() == 4 implies #[trigger] u32_bytes(u32_of(s)) == s by {
        let (a, b, c, d) = (s[0], s[1], s[2], s[3]);
        let x = u32_of(s);
        assert(x == (a as u32) | (b as u32) << 8 | (c as u32) << 16 | (d as u32) << 24);
        assert(x == (a as u32) | (b as u32) << 8 | (c as u32) << 16 | (d as u32) << 24 ==> {
            &&& (x & 0xff) as u8 == a
            &&& ((x >> 8) & 0xff) as u8 == b
            &&& ((x >> 16) & 0xff) as u8 == c
            &&& ((x >> 24) & 0xff) as u8 == d
        }) by (bit_vector);
        assert(u32_bytes(x) =~= s);
    }
}

/// A `u64`'s bytes spell it back, and eight bytes are those of what they spell.
pub(crate) proof fn lemma_u64()
    ensures
        forall|x: u64| {
            &&& #[trigger] u64_bytes(x).len() == 8
            &&& u64_of(u64_bytes(x)) == x
        },
        forall|s: Seq<u8>| s.len() == 8 ==> #[trigger] u64_bytes(u64_of(s)) == s,
{
    assert forall|x: u64| {
        &&& #[trigger] u64_bytes(x).len() == 8
        &&& u64_of(u64_bytes(x)) == x
    } by {
        assert(x == ((x & 0xff) as u8 as u64) | (((x >> 8) & 0xff) as u8 as u64) << 8
            | (((x >> 16) & 0xff) as u8 as u64) << 16 | (((x >> 24) & 0xff) as u8 as u64) << 24
            | (((x >> 32) & 0xff) as u8 as u64) << 32 | (((x >> 40) & 0xff) as u8 as u64) << 40
            | (((x >> 48) & 0xff) as u8 as u64) << 48 | (((x >> 56) & 0xff) as u8 as u64) << 56) by (bit_vector);
    }
    assert forall|s: Seq<u8>| s.len() == 8 implies #[trigger] u64_bytes(u64_of(s)) == s by {
        let (a, b, c, d) = (s[0], s[1], s[2], s[3]);
        let (e, f, g, h) = (s[4], s[5], s[6], s[7]);
        let x = u64_of(s);
        assert(x == (a as u64) | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24
            | (e as u64) << 32 | (f as u64) << 40 | (g as u64) << 48 | (h as u64) << 56);
        assert(x == (a as u64) | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24
            | (e as u64) << 32 | (f as u64) << 40 | (g as u64) << 48 | (h as u64) << 56 ==> {
            &&& (x & 0xff) as u8 == a
            &&& ((x >> 8) & 0xff) as u8 == b
            &&& ((x >> 16) & 0xff) as u8 == c
            &&& ((x >> 24) & 0xff) as u8 == d
            &&& ((x >> 32) & 0xff) as u8 == e
            &&& ((x >> 40) & 0xff) as u8 == f
            &&& ((x >> 48) & 0xff) as u8 == g
            &&& ((x >> 56) & 0xff) as u8 == h
        }) by (bit_vector);
        assert(u64_bytes(x) =~= s);
    }
}

} // verus!

/// The `u32` that `bytes` spell.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == u32_of(bytes@),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u32::from_le_bytes`; widening casts"
)]
pub(crate) const fn u32_from(bytes: [u8; 4]) -> u32 {
    (bytes[0] as u32) | (bytes[1] as u32) << 8 | (bytes[2] as u32) << 16 | (bytes[3] as u32) << 24
}

/// The bytes that spell `x`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@ == u32_bytes(x),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u32::to_le_bytes`; each cast keeps the 8 bits masked"
)]
pub(crate) const fn u32_to(x: u32) -> [u8; 4] {
    let r = [
        (x & 0xff) as u8,
        ((x >> 8) & 0xff) as u8,
        ((x >> 16) & 0xff) as u8,
        ((x >> 24) & 0xff) as u8,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(r@ =~= u32_bytes(x));
    }
    r
}

/// The `u64` that `bytes` spell.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == u64_of(bytes@),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::from_le_bytes`; widening casts"
)]
pub(crate) const fn u64_from(bytes: [u8; 8]) -> u64 {
    (bytes[0] as u64)
        | (bytes[1] as u64) << 8
        | (bytes[2] as u64) << 16
        | (bytes[3] as u64) << 24
        | (bytes[4] as u64) << 32
        | (bytes[5] as u64) << 40
        | (bytes[6] as u64) << 48
        | (bytes[7] as u64) << 56
}

/// The bytes that spell `x`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@ == u64_bytes(x),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::to_le_bytes`; each cast keeps the 8 bits masked"
)]
pub(crate) const fn u64_to(x: u64) -> [u8; 8] {
    let r = [
        (x & 0xff) as u8,
        ((x >> 8) & 0xff) as u8,
        ((x >> 16) & 0xff) as u8,
        ((x >> 24) & 0xff) as u8,
        ((x >> 32) & 0xff) as u8,
        ((x >> 40) & 0xff) as u8,
        ((x >> 48) & 0xff) as u8,
        ((x >> 56) & 0xff) as u8,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(r@ =~= u64_bytes(x));
    }
    r
}

/// The `u16` at `at`.
pub(crate) fn u16_at(bytes: &[u8], at: usize) -> u16 {
    bytes
        .get(at..)
        .and_then(<[u8]>::first_chunk::<2>)
        .map_or(0, |b| u16::from_le_bytes(*b))
}

/// The `u32` at `at`.
pub(crate) fn u32_at(bytes: &[u8], at: usize) -> u32 {
    bytes
        .get(at..)
        .and_then(<[u8]>::first_chunk::<4>)
        .map_or(0, |b| u32::from_le_bytes(*b))
}

/// The `u64` at `at`.
pub(crate) fn u64_at(bytes: &[u8], at: usize) -> u64 {
    bytes
        .get(at..)
        .and_then(<[u8]>::first_chunk::<8>)
        .map_or(0, |b| u64::from_le_bytes(*b))
}

/// Writes `value` at `at`.
pub(crate) fn put_u16(bytes: &mut [u8], at: usize, value: u16) {
    put(bytes, at, &value.to_le_bytes());
}

/// Writes `value` at `at`.
pub(crate) fn put_u32(bytes: &mut [u8], at: usize, value: u32) {
    put(bytes, at, &value.to_le_bytes());
}

/// Writes `value` at `at`.
pub(crate) fn put_u64(bytes: &mut [u8], at: usize, value: u64) {
    put(bytes, at, &value.to_le_bytes());
}

/// Writes `data` at `at`.
pub(crate) fn put(bytes: &mut [u8], at: usize, data: &[u8]) {
    if let Some(dst) = bytes.get_mut(at..).and_then(|b| b.get_mut(..data.len())) {
        dst.copy_from_slice(data);
    }
}

/// The bytes at `at..at + len`, or none past the end.
pub(crate) fn slice(bytes: &[u8], at: usize, len: usize) -> &[u8] {
    bytes
        .get(at..)
        .and_then(|b| b.get(..len))
        .unwrap_or_default()
}

/// The targets in `bytes`, four bytes each.
pub(crate) fn words(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|w| u32::from_le_bytes(*w))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_proved_conversions_match_the_standard_ones() {
        for x in [0, 1, 0xff, 0x100, 0x1234_5678, u32::MAX] {
            assert_eq!(u32_to(x), x.to_le_bytes());
            assert_eq!(u32_from(x.to_le_bytes()), x);
        }
        for x in [0, 1, 0xff, 0x100, 0x0123_4567_89ab_cdef, u64::MAX] {
            assert_eq!(u64_to(x), x.to_le_bytes());
            assert_eq!(u64_from(x.to_le_bytes()), x);
        }
    }
}
