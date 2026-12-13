//! Little-endian numbers in byte buffers. A read past the end reads 0 and a write past the end
//! writes nothing: callers size their buffers, and these never panic.
//!
//! The proved half: what four or eight bytes spell (`u32_of`, `u64_of`) and the bytes that
//! spell a number (`u32_bytes`, `u64_bytes`), with the conversions between arrays and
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

/// Bytes that are all zero spell zero.
pub(crate) proof fn lemma_zeros(s: Seq<u8>)
    requires
        4 <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == 0,
    ensures
        u32_of(s) == 0,
        8 <= s.len() ==> u64_of(s) == 0,
{
    assert(s[0] == 0 && s[1] == 0 && s[2] == 0 && s[3] == 0);
    assert(((0u8 as u32) | (0u8 as u32) << 8 | (0u8 as u32) << 16 | (0u8 as u32) << 24) == 0) by (bit_vector);
    if 8 <= s.len() {
        assert(s[4] == 0 && s[5] == 0 && s[6] == 0 && s[7] == 0);
        assert(((0u8 as u64) | (0u8 as u64) << 8 | (0u8 as u64) << 16 | (0u8 as u64) << 24
            | (0u8 as u64) << 32 | (0u8 as u64) << 40 | (0u8 as u64) << 48 | (0u8 as u64) << 56) == 0) by (bit_vector);
    }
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

/// The bytes of a number below `2^56` end in a zero.
pub(crate) proof fn lemma_u64_short(x: u64)
    requires
        x < 0x100_0000_0000_0000,
    ensures
        u64_bytes(x) == u64_bytes(x).subrange(0, 7).push(0),
{
    assert((x >> 56) & 0xff == 0) by (bit_vector)
        requires x < 0x100_0000_0000_0000u64;
    assert(u64_bytes(x) =~= u64_bytes(x).subrange(0, 7).push(0));
}

/// Eight zero bytes spell 0.
pub(crate) proof fn lemma_u64_zero()
    ensures
        u64_of(Seq::new(8, |i: int| 0u8)) == 0,
{
    let s = Seq::new(8, |i: int| 0u8);
    assert(s[0] == 0 && s[1] == 0 && s[2] == 0 && s[3] == 0 && s[4] == 0 && s[5] == 0 && s[6] == 0 && s[7] == 0);
    assert((0u8 as u64) | (0u8 as u64) << 8 | (0u8 as u64) << 16 | (0u8 as u64) << 24
        | (0u8 as u64) << 32 | (0u8 as u64) << 40 | (0u8 as u64) << 48 | (0u8 as u64) << 56 == 0) by (bit_vector);
}

/// Eight bytes that spell 0 are zero.
pub(crate) proof fn lemma_u64_zero_bytes(s: Seq<u8>)
    requires
        8 <= s.len(),
        u64_of(s) == 0,
    ensures
        forall|i: int| 0 <= i < 8 ==> #[trigger] s[i] == 0,
{
    let (a, b, c, d, e, f, g, h) = (s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
    assert((a as u64) | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24
        | (e as u64) << 32 | (f as u64) << 40 | (g as u64) << 48 | (h as u64) << 56 == 0
        ==> a == 0 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0 && g == 0 && h == 0) by (bit_vector);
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

#[cfg(verus_keep_ghost)]
verus! {

/// `bytes`' `len` bytes from `at`, or none when they run past the end.
pub(crate) open spec fn window(bytes: Seq<u8>, at: int, len: int) -> Seq<u8> {
    if fits(bytes, at, len) { bytes.subrange(at, at + len) } else { Seq::empty() }
}

/// Whether `bytes` hold `len` bytes from `at`.
pub(crate) open spec fn fits(bytes: Seq<u8>, at: int, len: int) -> bool {
    0 <= at && 0 <= len && at + len <= bytes.len()
}

/// `bytes` with `data` written at `at`, or as they were when it would run past the end.
pub(crate) open spec fn placed(bytes: Seq<u8>, at: int, data: Seq<u8>) -> Seq<u8> {
    if fits(bytes, at, data.len() as int) { bytes.take(at) + data + bytes.skip(at + data.len()) } else { bytes }
}

/// The `u16` that `s`'s first two bytes spell, least significant first.
pub(crate) open spec fn u16_of(s: Seq<u8>) -> u16 {
    (s[0] as u16) | (s[1] as u16) << 8
}

/// The two bytes that spell `x`, least significant first.
pub(crate) open spec fn u16_bytes(x: u16) -> Seq<u8> {
    seq![(x & 0xff) as u8, ((x >> 8) & 0xff) as u8]
}

/// A `u16`'s bytes spell it back, and two bytes are those of what they spell.
pub(crate) proof fn lemma_u16()
    ensures
        forall|x: u16| {
            &&& #[trigger] u16_bytes(x).len() == 2
            &&& u16_of(u16_bytes(x)) == x
        },
        forall|s: Seq<u8>| s.len() == 2 ==> #[trigger] u16_bytes(u16_of(s)) == s,
{
    assert forall|x: u16| {
        &&& #[trigger] u16_bytes(x).len() == 2
        &&& u16_of(u16_bytes(x)) == x
    } by {
        assert(x == ((x & 0xff) as u8 as u16) | (((x >> 8) & 0xff) as u8 as u16) << 8) by (bit_vector);
    }
    assert forall|s: Seq<u8>| s.len() == 2 implies #[trigger] u16_bytes(u16_of(s)) == s by {
        let (a, b) = (s[0], s[1]);
        let x = u16_of(s);
        assert(x == (a as u16) | (b as u16) << 8 ==> {
            &&& (x & 0xff) as u8 == a
            &&& ((x >> 8) & 0xff) as u8 == b
        }) by (bit_vector);
        assert(u16_bytes(x) =~= s);
    }
}

/// Byte `k` of eight is the `k`-th lowest byte of the number they spell.
pub(crate) proof fn lemma_u64_byte(s: Seq<u8>)
    requires
        s.len() == 8,
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] s[k] == ((u64_of(s) >> (8 * k) as u64) & 0xff) as u8,
{
    lemma_u64();
    let x = u64_of(s);
    assert(u64_bytes(x) == s);
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s[k] == ((x >> (8 * k) as u64) & 0xff) as u8 by {
        assert(s[k] == u64_bytes(x)[k]);
        if k == 0 {
            assert((x >> 0u64) & 0xff == x & 0xff) by (bit_vector);
        }
        assert((8 * k) as u64 == 8 * k);
    }
}

/// Eight bytes whose last three are 0 spell a number below 2^40, and such a number's last three
/// bytes are 0.
pub(crate) proof fn lemma_u40()
    ensures
        forall|s: Seq<u8>|
            s.len() == 8 && s[5] == 0 && s[6] == 0 && s[7] == 0 ==> #[trigger] u64_of(s)
                < 0x100_0000_0000,
        forall|x: u64| x < 0x100_0000_0000 ==> (#[trigger] u64_bytes(x)).skip(5) == seq![0u8, 0, 0],
{
    assert forall|s: Seq<u8>|
        s.len() == 8 && s[5] == 0 && s[6] == 0 && s[7] == 0 implies #[trigger] u64_of(s)
            < 0x100_0000_0000 by {
        let (a, b, c, d, e) = (s[0], s[1], s[2], s[3], s[4]);
        assert((a as u64) | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24 | (e as u64) << 32
            | (0u8 as u64) << 40 | (0u8 as u64) << 48 | (0u8 as u64) << 56 < 0x100_0000_0000)
            by (bit_vector);
    }
    assert forall|x: u64| x < 0x100_0000_0000 implies (#[trigger] u64_bytes(x)).skip(5)
        == seq![0u8, 0, 0] by {
        assert(x < 0x100_0000_0000 ==> {
            &&& ((x >> 40) & 0xff) as u8 == 0
            &&& ((x >> 48) & 0xff) as u8 == 0
            &&& ((x >> 56) & 0xff) as u8 == 0
        }) by (bit_vector);
        assert(u64_bytes(x).skip(5) =~= seq![0u8, 0, 0]);
    }
}

} // verus!

/// `bytes` split at `at`, which is no further than their end: `split_at`, but an empty front
/// for nothing, as for edges without values, costs no call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at <= bytes@.len(),
    ensures
        r.0@ == bytes@.subrange(0, at as int),
        r.1@ == bytes@.subrange(at as int, bytes@.len() as int),
))]
#[inline]
pub(crate) fn split(bytes: &[u8], at: usize) -> (&[u8], &[u8]) {
    if at == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@);
        }
        (&[], bytes)
    } else {
        bytes.split_at(at)
    }
}

/// The bytes at `at..at + len`, or none past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@ == window(bytes@, at as int, len as int),
))]
pub(crate) fn slice(bytes: &[u8], at: usize, len: usize) -> &[u8] {
    let found = match bytes.get(at..) {
        Some(rest) => rest.get(..len),
        None => None,
    };
    match found {
        Some(r) => r,
        None => &[],
    }
}

/// Writes `data` at `at`; nothing when it would run past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(bytes)@ == placed(old(bytes)@, at as int, data@),
))]
pub(crate) fn put(bytes: &mut [u8], at: usize, data: &[u8]) {
    let found = match bytes.get_mut(at..) {
        Some(rest) => rest.get_mut(..data.len()),
        None => None,
    };
    if let Some(dst) = found {
        dst.copy_from_slice(data);
    }
}

/// The `u16` at `at`, or 0 past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if fits(bytes@, at as int, 2) { u16_of(window(bytes@, at as int, 2)) } else { 0 }),
))]
pub(crate) fn u16_at(bytes: &[u8], at: usize) -> u16 {
    match bytes.get(at..) {
        Some(rest) => match rest.get(..2) {
            Some(&[b0, b1]) => u16::from(b0) | u16::from(b1) << 8,
            _ => 0,
        },
        None => 0,
    }
}

/// The `u32` at `at`, or 0 past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if fits(bytes@, at as int, 4) { u32_of(window(bytes@, at as int, 4)) } else { 0 }),
))]
pub(crate) fn u32_at(bytes: &[u8], at: usize) -> u32 {
    match bytes.get(at..) {
        Some(rest) => match rest.get(..4) {
            Some(&[b0, b1, b2, b3]) => u32_from([b0, b1, b2, b3]),
            _ => 0,
        },
        None => 0,
    }
}

/// The `u64` at `at`, or 0 past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if fits(bytes@, at as int, 8) { u64_of(window(bytes@, at as int, 8)) } else { 0 }),
))]
pub(crate) fn u64_at(bytes: &[u8], at: usize) -> u64 {
    match bytes.get(at..) {
        Some(rest) => match rest.get(..8) {
            Some(&[b0, b1, b2, b3, b4, b5, b6, b7]) => u64_from([b0, b1, b2, b3, b4, b5, b6, b7]),
            _ => 0,
        },
        None => 0,
    }
}

/// The 40-bit number in the five bytes at `at`, or 0 past the end: read without a copy.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if fits(bytes@, at as int, 5) { u64_of(window(bytes@, at as int, 5) + seq![0u8, 0, 0]) } else { 0 }),
))]
pub(crate) fn u40_at(bytes: &[u8], at: usize) -> u64 {
    match bytes.get(at..) {
        Some(rest) => match rest.get(..5) {
            Some(&[b0, b1, b2, b3, b4]) => {
                let r = u64_from([b0, b1, b2, b3, b4, 0, 0, 0]);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert([b0, b1, b2, b3, b4, 0u8, 0u8, 0u8]@ =~= window(bytes@, at as int, 5) + seq![0u8, 0, 0]);
                }
                r
            }
            _ => 0,
        },
        None => 0,
    }
}

/// Writes `value` at `at`; nothing when it would run past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(bytes)@ == placed(old(bytes)@, at as int, u16_bytes(value)),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u16::to_le_bytes`; each cast keeps the 8 bits masked"
)]
pub(crate) fn put_u16(bytes: &mut [u8], at: usize, value: u16) {
    let data = [(value & 0xff) as u8, ((value >> 8) & 0xff) as u8];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(data@ =~= u16_bytes(value));
    }
    put(bytes, at, &data);
}

/// Writes `value` at `at`; nothing when it would run past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(bytes)@ == placed(old(bytes)@, at as int, u32_bytes(value)),
))]
pub(crate) fn put_u32(bytes: &mut [u8], at: usize, value: u32) {
    put(bytes, at, &u32_to(value));
}

/// Writes `value` at `at`; nothing when it would run past the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(bytes)@ == placed(old(bytes)@, at as int, u64_bytes(value)),
))]
pub(crate) fn put_u64(bytes: &mut [u8], at: usize, value: u64) {
    put(bytes, at, &u64_to(value));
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
