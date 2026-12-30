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

/// Bit `x` of the number eight bytes spell is bit `x % 8` of byte `x / 8`.
pub(crate) proof fn lemma_u64_bit(s: Seq<u8>, x: int)
    requires
        s.len() == 8,
        0 <= x < 64,
    ensures
        (u64_of(s) >> (x as u64)) & 1 == 1 <==> (s[x / 8] >> ((x % 8) as u8)) & 1 == 1,
{
    let (a, b, c, d) = (s[0], s[1], s[2], s[3]);
    let (e, f, g, h) = (s[4], s[5], s[6], s[7]);
    let (i, r) = (x as u64, (x % 8) as u8);
    let byte = s[x / 8];
    let n = u64_of(s);
    assert((n >> i) & 1 == ((byte >> r) & 1) as u64) by (bit_vector)
        requires
            n == (a as u64) | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24
                | (e as u64) << 32 | (f as u64) << 40 | (g as u64) << 48 | (h as u64) << 56,
            i < 64u64,
            r == i % 8,
            i / 8 == 0 ==> byte == a,
            i / 8 == 1 ==> byte == b,
            i / 8 == 2 ==> byte == c,
            i / 8 == 3 ==> byte == d,
            i / 8 == 4 ==> byte == e,
            i / 8 == 5 ==> byte == f,
            i / 8 == 6 ==> byte == g,
            i / 8 == 7 ==> byte == h;
}

/// Eight bytes, each 0 or 1, spell a number with no bit set but the lowest of each byte.
pub(crate) proof fn lemma_u64_flags(s: Seq<u8>)
    requires
        s.len() == 8,
        forall|k: int| 0 <= k < 8 ==> #[trigger] s[k] <= 1,
    ensures
        u64_of(s) & !0x0101_0101_0101_0101u64 == 0,
{
    let (a, b, c, d) = (s[0], s[1], s[2], s[3]);
    let (e, f, g, h) = (s[4], s[5], s[6], s[7]);
    let n = u64_of(s);
    assert(n & !0x0101_0101_0101_0101u64 == 0) by (bit_vector)
        requires
            n == (a as u64) | (b as u64) << 8 | (c as u64) << 16 | (d as u64) << 24
                | (e as u64) << 32 | (f as u64) << 40 | (g as u64) << 48 | (h as u64) << 56,
            a <= 1u8, b <= 1u8, c <= 1u8, d <= 1u8, e <= 1u8, f <= 1u8, g <= 1u8, h <= 1u8;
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

/// `bytes` as the arrays of `N` they hold, less what is left over. Taken on trust, as vstd says
/// nothing of `as_chunks`; Kani checks it (`words_are_the_bytes_cut`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        N > 0,
    ensures
        r@.len() == bytes@.len() / (N as nat),
        forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k])@ == bytes@.subrange(k * N, k * N + N),
))]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[inline]
pub(crate) const fn words<const N: usize>(bytes: &[u8]) -> &[[u8; N]] {
    bytes.as_chunks().0
}

/// The number below 2^16 that `bytes` spell.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == u16_of(bytes@) as u32,
))]
#[expect(
    clippy::as_conversions,
    reason = "`u32::from` is not const; widening casts"
)]
pub(crate) const fn short_from(bytes: [u8; 2]) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        let (a, b) = (bytes@[0], bytes@[1]);
        assert(((a as u16) | (b as u16) << 8) as u32 == (a as u32) | (b as u32) << 8) by (bit_vector);
    }
    (bytes[0] as u32) | (bytes[1] as u32) << 8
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

/// The first two of the four bytes of a `u32` below 2^16 are its two as a `u16`.
pub(crate) proof fn lemma_u32_low(x: u32)
    requires
        x < 0x1_0000,
    ensures
        u32_bytes(x).subrange(0, 2) == u16_bytes(x as u16),
{
    assert((x & 0xff) as u8 == ((x as u16) & 0xff) as u8 && ((x >> 8) & 0xff) as u8 == (((x as u16) >> 8) & 0xff) as u8) by (bit_vector)
        requires x < 0x1_0000u32;
    assert(u32_bytes(x).subrange(0, 2) =~= u16_bytes(x as u16));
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

/// `x`'s first `n` bytes, least significant first, the rest cleared.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((r >> (8 * k) as u64) & 0xff)
            == if k < n { (x >> (8 * k) as u64) & 0xff } else { 0 },
))]
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "a mask and an and; out of line, the call costs more than they do"
)]
#[expect(clippy::as_conversions, reason = "a count of bytes below 8 widens")]
const fn low_bytes(x: u64, n: usize) -> u64 {
    let mask = if n >= 8 {
        u64::MAX
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = n as u64;
            assert(t < 8 ==> 1u64 << (8 * t) >= 1) by (bit_vector);
        }
        (1u64 << (8 * n as u64)) - 1
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_low_bytes(x, mask, if n >= 8 { 8 } else { n as u64 });
    }
    x & mask
}

/// `raw`'s first `room` bytes, the rest cleared: masked a word at a time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        forall|i: int| 0 <= i < 20 ==> #[trigger] r@[i] == if i < room { raw@[i] } else { 0u8 },
))]
#[expect(
    clippy::implicit_saturating_sub,
    reason = "Verus has no specification of `usize::saturating_sub`"
)]
pub(crate) fn kept(raw: [u8; 20], room: usize) -> [u8; 20] {
    let [
        a0,
        a1,
        a2,
        a3,
        a4,
        a5,
        a6,
        a7,
        a8,
        a9,
        a10,
        a11,
        a12,
        a13,
        a14,
        a15,
        a16,
        a17,
        a18,
        a19,
    ] = raw;
    let (s0, s1, s2) = (
        [a0, a1, a2, a3, a4, a5, a6, a7],
        [a8, a9, a10, a11, a12, a13, a14, a15],
        [a16, a17, a18, a19, 0, 0, 0, 0],
    );
    let n1 = if room > 8 { room - 8 } else { 0 };
    let n2 = if room > 16 { room - 16 } else { 0 };
    let (w0, w1, w2) = (u64_from(s0), u64_from(s1), u64_from(s2));
    let (x0, x1, x2) = (low_bytes(w0, room), low_bytes(w1, n1), low_bytes(w2, n2));
    let [b0, b1, b2, b3, b4, b5, b6, b7] = u64_to(x0);
    let [b8, b9, b10, b11, b12, b13, b14, b15] = u64_to(x1);
    let [b16, b17, b18, b19, _, _, _, _] = u64_to(x2);
    let r = [
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_words_kept(raw@, r@, (s0@, s1@, s2@), (x0, x1, x2), room as int);
    }
    r
}

#[cfg(verus_keep_ghost)]
verus! {

/// Byte `k` of `x` masked by `mask`, its first `n` bytes, is byte `k` of `x` below `n`, else 0.
proof fn lemma_low_bytes(x: u64, mask: u64, n: u64)
    requires
        n <= 8,
        mask == if n >= 8 { 0xffff_ffff_ffff_ffffu64 } else { ((1u64 << (8 * n)) - 1) as u64 },
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] (((x & mask) >> (8 * k) as u64) & 0xff)
            == if k < n { (x >> (8 * k) as u64) & 0xff } else { 0 },
{
    if n == 0 {
        assert(1u64 << 0u64 == 0x1u64) by (bit_vector);
        assert((8 * n) as u64 == 0u64);
        assert(mask == 0x0u64);
        assert(((x & 0x0u64) >> 0u64) & 0xff == 0 && ((x & 0x0u64) >> 8u64) & 0xff == 0 && ((x & 0x0u64) >> 16u64) & 0xff == 0 && ((x & 0x0u64) >> 24u64) & 0xff == 0 && ((x & 0x0u64) >> 32u64) & 0xff == 0 && ((x & 0x0u64) >> 40u64) & 0xff == 0 && ((x & 0x0u64) >> 48u64) & 0xff == 0 && ((x & 0x0u64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 1 {
        assert(1u64 << 8u64 == 0x100u64) by (bit_vector);
        assert((8 * n) as u64 == 8u64);
        assert(mask == 0xffu64);
        assert(((x & 0xffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffu64) >> 8u64) & 0xff == 0 && ((x & 0xffu64) >> 16u64) & 0xff == 0 && ((x & 0xffu64) >> 24u64) & 0xff == 0 && ((x & 0xffu64) >> 32u64) & 0xff == 0 && ((x & 0xffu64) >> 40u64) & 0xff == 0 && ((x & 0xffu64) >> 48u64) & 0xff == 0 && ((x & 0xffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 2 {
        assert(1u64 << 16u64 == 0x10000u64) by (bit_vector);
        assert((8 * n) as u64 == 16u64);
        assert(mask == 0xffffu64);
        assert(((x & 0xffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffu64) >> 16u64) & 0xff == 0 && ((x & 0xffffu64) >> 24u64) & 0xff == 0 && ((x & 0xffffu64) >> 32u64) & 0xff == 0 && ((x & 0xffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 3 {
        assert(1u64 << 24u64 == 0x1000000u64) by (bit_vector);
        assert((8 * n) as u64 == 24u64);
        assert(mask == 0xffffffu64);
        assert(((x & 0xffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffu64) >> 24u64) & 0xff == 0 && ((x & 0xffffffu64) >> 32u64) & 0xff == 0 && ((x & 0xffffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 4 {
        assert(1u64 << 32u64 == 0x100000000u64) by (bit_vector);
        assert((8 * n) as u64 == 32u64);
        assert(mask == 0xffffffffu64);
        assert(((x & 0xffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffu64) >> 32u64) & 0xff == 0 && ((x & 0xffffffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 5 {
        assert(1u64 << 40u64 == 0x10000000000u64) by (bit_vector);
        assert((8 * n) as u64 == 40u64);
        assert(mask == 0xffffffffffu64);
        assert(((x & 0xffffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffffffffffu64) >> 40u64) & 0xff == 0 && ((x & 0xffffffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 6 {
        assert(1u64 << 48u64 == 0x1000000000000u64) by (bit_vector);
        assert((8 * n) as u64 == 48u64);
        assert(mask == 0xffffffffffffu64);
        assert(((x & 0xffffffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffffffffffffu64) >> 40u64) & 0xff == (x >> 40u64) & 0xff && ((x & 0xffffffffffffu64) >> 48u64) & 0xff == 0 && ((x & 0xffffffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 7 {
        assert(1u64 << 56u64 == 0x100000000000000u64) by (bit_vector);
        assert((8 * n) as u64 == 56u64);
        assert(mask == 0xffffffffffffffu64);
        assert(((x & 0xffffffffffffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffffffffffffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffffffffffffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffffffffffffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffffffffffffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffffffffffffffu64) >> 40u64) & 0xff == (x >> 40u64) & 0xff && ((x & 0xffffffffffffffu64) >> 48u64) & 0xff == (x >> 48u64) & 0xff && ((x & 0xffffffffffffffu64) >> 56u64) & 0xff == 0) by (bit_vector);
    }
    if n == 8 {
        assert(mask == 0xffff_ffff_ffff_ffffu64);
        assert(((x & 0xffff_ffff_ffff_ffffu64) >> 0u64) & 0xff == (x >> 0u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 8u64) & 0xff == (x >> 8u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 16u64) & 0xff == (x >> 16u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 24u64) & 0xff == (x >> 24u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 32u64) & 0xff == (x >> 32u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 40u64) & 0xff == (x >> 40u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 48u64) & 0xff == (x >> 48u64) & 0xff && ((x & 0xffff_ffff_ffff_ffffu64) >> 56u64) & 0xff == (x >> 56u64) & 0xff) by (bit_vector);
    }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] (((x & mask) >> (8 * k) as u64) & 0xff)
        == if k < n { (x >> (8 * k) as u64) & 0xff } else { 0 } by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7);
    }
}

/// Twenty bytes from three words: each of `raw`'s words (the third padded) masked to its share
/// of `room` and spelled back into `r` keep `raw`'s first `room` bytes and clear the rest.
proof fn lemma_words_kept(raw: Seq<u8>, r: Seq<u8>, s: (Seq<u8>, Seq<u8>, Seq<u8>), x: (u64, u64, u64), room: int)
    requires
        raw.len() == 20,
        r.len() == 20,
        s.0.len() == 8 && s.1.len() == 8 && s.2.len() == 8,
        forall|k: int| 0 <= k < 8 ==> #[trigger] s.0[k] == raw[k],
        forall|k: int| 0 <= k < 8 ==> #[trigger] s.1[k] == raw[8 + k],
        forall|k: int| 0 <= k < 4 ==> #[trigger] s.2[k] == raw[16 + k],
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((x.0 >> (8 * k) as u64) & 0xff)
            == if k < room { (u64_of(s.0) >> (8 * k) as u64) & 0xff } else { 0 },
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((x.1 >> (8 * k) as u64) & 0xff)
            == if k < room - 8 { (u64_of(s.1) >> (8 * k) as u64) & 0xff } else { 0 },
        forall|k: int| 0 <= k < 8 ==> #[trigger] ((x.2 >> (8 * k) as u64) & 0xff)
            == if k < room - 16 { (u64_of(s.2) >> (8 * k) as u64) & 0xff } else { 0 },
        forall|k: int| 0 <= k < 8 ==> r[k] == #[trigger] u64_bytes(x.0)[k],
        forall|k: int| 0 <= k < 8 ==> r[8 + k] == #[trigger] u64_bytes(x.1)[k],
        forall|k: int| 0 <= k < 4 ==> r[16 + k] == #[trigger] u64_bytes(x.2)[k],
    ensures
        forall|i: int| 0 <= i < 20 ==> #[trigger] r[i] == if i < room { raw[i] } else { 0u8 },
{
    lemma_u64();
    lemma_u64_byte(s.0);
    lemma_u64_byte(s.1);
    lemma_u64_byte(s.2);
    lemma_u64_byte(u64_bytes(x.0));
    lemma_u64_byte(u64_bytes(x.1));
    lemma_u64_byte(u64_bytes(x.2));
    assert forall|i: int| 0 <= i < 20 implies #[trigger] r[i] == if i < room { raw[i] } else { 0u8 } by {
        if i < 8 {
            assert(r[i] == u64_bytes(x.0)[i]);
            assert(s.0[i] == raw[i]);
        } else if i < 16 {
            let k = i - 8;
            assert(r[8 + k] == u64_bytes(x.1)[k]);
            assert(s.1[k] == raw[8 + k]);
        } else {
            let k = i - 16;
            assert(r[16 + k] == u64_bytes(x.2)[k]);
            assert(s.2[k] == raw[16 + k]);
        }
    }
}

} // verus!

/// Whether `a` and `b` hold the same bytes: eight at a time, then one at a time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (a@ == b@),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
pub(crate) fn same(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i = 0;
    // Bound: slice: `n` is the length of `a`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == a@.len(),
            n == b@.len(),
            a@.subrange(0, i as int) == b@.subrange(0, i as int),
        decreases n - i,
    ))]
    while i < n {
        if n - i >= 8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_u64();
                let (wa, wb) = (a@.subrange(i as int, i + 8), b@.subrange(i as int, i + 8));
                assert(u64_bytes(u64_of(wa)) == wa && u64_bytes(u64_of(wb)) == wb);
            }
            if u64_at(a, i) != u64_at(b, i) {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(a@.subrange(i as int, i + 8) == b@.subrange(i as int, i + 8));
                assert(a@.subrange(0, i + 8) =~= a@.subrange(0, i as int) + a@.subrange(i as int, i + 8));
                assert(b@.subrange(0, i + 8) =~= b@.subrange(0, i as int) + b@.subrange(i as int, i + 8));
            }
            i += 8;
        } else {
            if a[i] != b[i] {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(a@[i as int] != b@[i as int]);
                }
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(a@.subrange(0, i + 1) =~= a@.subrange(0, i as int).push(a@[i as int]));
                assert(b@.subrange(0, i + 1) =~= b@.subrange(0, i as int).push(b@[i as int]));
            }
            i += 1;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= a@.subrange(0, i as int));
        assert(b@ =~= b@.subrange(0, i as int));
    }
    true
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

#[cfg(kani)]
mod proofs {
    use super::words;

    /// [`words`] does what Verus takes on trust, for both widths of targets and every slice of up
    /// to 13 bytes.
    #[kani::proof]
    #[kani::unwind(14)]
    fn words_are_the_bytes_cut() {
        cut::<2>();
        cut::<4>();
    }

    fn cut<const N: usize>() {
        let bytes: [u8; 13] = kani::any();
        let len: usize = kani::any_where(|n| *n <= bytes.len());
        let slice = &bytes[..len];
        let cut = words::<N>(slice);
        assert_eq!(cut.len(), len / N);
        for (k, word) in cut.iter().enumerate() {
            assert_eq!(word.as_slice(), &slice[k * N..k * N + N]);
        }
    }
}
