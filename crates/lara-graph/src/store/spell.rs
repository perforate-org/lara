//! Numbers spelled in bytes, proved: least significant byte first, and sortably, so that the
//! bytes compare byte by byte as the values do. [`Spelled`] gives each value type its spellings.
//!
//! A number of `N` bytes is spelled through `u128`: [`le_bytes`] and [`le_value`] (least
//! significant first), [`be_bytes`] and [`be_value`] (most significant first) turn the number
//! into the bytes that spell it (`le`, `be`) and back. Bytes of one length compare byte by byte
//! (`before`, as Rust compares slices) exactly when the numbers they spell big-endian do
//! (`lemma_be_order`). Signed numbers are spelled sortably shifted up by half their range, and
//! floats by keys of their bits that order them as `total_cmp` does (`lemma_key32`,
//! `lemma_key64`, against the expressions of its source). Turning a float into its bits and back
//! is the standard library's.
//!
//! [`le`] holds the plain little-endian codecs the store's own fields use, which need no order, and
//! [`ids`] the runs of node numbers of two bytes or four that buckets keep their targets in.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// `bytes` read as a big-endian number.
pub(crate) open spec fn be(bytes: Seq<u8>) -> nat
    decreases bytes.len(),
{
    if bytes.len() == 0 { 0 } else { be(bytes.drop_last()) * 256 + bytes.last() as nat }
}

/// `256` to the `n`th: one past the greatest number `n` bytes spell.
pub(crate) open spec fn room(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 256 * room((n - 1) as nat) }
}

/// No more than 8 bytes spell no number past a `u64`.
pub(crate) proof fn lemma_room(n: nat)
    requires
        n <= 8,
    ensures
        1 <= room(n) <= 0x1_0000_0000_0000_0000,
        n < 8 ==> room(n) <= 0x1_0000_0000_0000_00,
{
    reveal_with_fuel(room, 9);
    if n == 0 {} else if n == 1 {} else if n == 2 {} else if n == 3 {} else if n == 4 {}
    else if n == 5 {} else if n == 6 {} else if n == 7 {} else {}
}

/// `bytes` spell a number below [`room`] of their length.
pub(crate) proof fn lemma_be_room(bytes: Seq<u8>)
    ensures
        be(bytes) < room(bytes.len()),
    decreases bytes.len(),
{
    if bytes.len() > 0 {
        lemma_be_room(bytes.drop_last());
        let r = room(bytes.drop_last().len());
        let n = be(bytes.drop_last());
        assert(n * 256 + bytes.last() < 256 * r) by (nonlinear_arith)
            requires n < r, bytes.last() < 256;
    }
}

/// The number `s` spells, least significant byte first.
pub(crate) open spec fn le(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] as nat + 256 * le(s.skip(1)) }
}

/// Whether `s` comes before `t` byte by byte: at the first byte where they differ, `s`'s is
/// smaller, or `s` ends first.
pub(crate) open spec fn before(s: Seq<u8>, t: Seq<u8>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        t.len() > 0
    } else if t.len() == 0 {
        false
    } else {
        s[0] < t[0] || s[0] == t[0] && before(s.skip(1), t.skip(1))
    }
}

/// `256^n` is positive and grows by 256 a step.
pub(crate) proof fn lemma_room_step(n: nat)
    ensures
        room(n) >= 1,
        room(n + 1) == 256 * room(n),
    decreases n,
{
    if n > 0 {
        lemma_room_step((n - 1) as nat);
    }
}

/// `256^16` is one past `u128::MAX`.
pub(crate) proof fn lemma_room_16()
    ensures
        room(16) == u128::MAX + 1,
{
    assert(room(16) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000) by (compute);
}

/// `256^n` grows with `n`.
pub(crate) proof fn lemma_room_grows(m: nat, n: nat)
    requires
        m <= n,
    ensures
        room(m) <= room(n),
    decreases n - m,
{
    if m < n {
        lemma_room_grows(m, (n - 1) as nat);
        lemma_room_step((n - 1) as nat);
    }
}

/// Bytes spelling big-endian take their first byte as the most significant.
pub(crate) proof fn lemma_be_front(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        be(s) == s[0] as nat * room((s.len() - 1) as nat) + be(s.skip(1)),
    decreases s.len(),
{
    let n = (s.len() - 1) as nat;
    if n == 0 {
        assert(s.drop_last() =~= Seq::<u8>::empty());
        assert(s.skip(1) =~= Seq::<u8>::empty());
        assert(room(0) == 1);
        let one = room(n);
        assert(s[0] as nat * one == s[0] as nat) by (nonlinear_arith) requires one == 1;
    } else {
        let d = s.drop_last();
        lemma_be_front(d);
        assert(d.skip(1) =~= s.skip(1).drop_last());
        assert(d[0] == s[0] && s.skip(1).last() == s.last());
        lemma_room_step((n - 1) as nat);
        let q = room((n - 1) as nat);
        assert((s[0] as nat * q + be(d.skip(1))) * 256 == s[0] as nat * room(n) + be(d.skip(1)) * 256)
            by (nonlinear_arith) requires room(n) == 256 * q;
    }
}

/// `n` bytes spell less than `256^n`, either way round.
pub(crate) proof fn lemma_bound(s: Seq<u8>)
    ensures
        be(s) < room(s.len()),
        le(s) < room(s.len()),
    decreases s.len(),
{
    lemma_be_room(s);
    if s.len() > 0 {
        let n = (s.len() - 1) as nat;
        lemma_bound(s.skip(1));
        lemma_room_step(n);
        let (a, r) = (s[0] as int, le(s.skip(1)) as int);
        assert(a + 256 * r < 256 * room(n)) by (nonlinear_arith)
            requires 0 <= a < 256, 0 <= r < room(n);
    }
}

/// A byte more at the end: big-endian, the number shifts up a byte; little-endian, the byte goes
/// on top.
pub(crate) proof fn lemma_push(s: Seq<u8>, x: u8)
    ensures
        be(s.push(x)) == be(s) * 256 + x,
        le(s.push(x)) == le(s) + x as nat * room(s.len()),
    decreases s.len(),
{
    let p = s.push(x);
    assert(p.drop_last() =~= s);
    if s.len() == 0 {
        assert(p.skip(1) =~= Seq::<u8>::empty());
        assert(le(p.skip(1)) == 0);
        assert(room(0) == 1);
        assert(p[0] == x && p.len() == 1);
        assert(le(p) == x as nat);
    } else {
        let n = (s.len() - 1) as nat;
        assert(p.skip(1) =~= s.skip(1).push(x));
        lemma_push(s.skip(1), x);
        lemma_room_step(n);
        assert(p[0] == s[0] && p.len() == n + 2);
        assert(le(p) == s[0] as nat + 256 * le(p.skip(1)));
        assert(256 * (le(s.skip(1)) + x as nat * room(n)) == 256 * le(s.skip(1)) + x as nat * room(n + 1))
            by (nonlinear_arith) requires room(n + 1) == 256 * room(n);
    }
}

/// Bytes of one length compare byte by byte as the numbers they spell big-endian do.
pub(crate) proof fn lemma_be_order(s: Seq<u8>, t: Seq<u8>)
    requires
        s.len() == t.len(),
    ensures
        before(s, t) <==> be(s) < be(t),
        s == t <==> be(s) == be(t),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= t);
    } else {
        let n = (s.len() - 1) as nat;
        let (a, b) = (s[0] as nat, t[0] as nat);
        let (rs, rt) = (be(s.skip(1)), be(t.skip(1)));
        lemma_be_order(s.skip(1), t.skip(1));
        lemma_be_front(s);
        lemma_be_front(t);
        lemma_bound(s.skip(1));
        lemma_bound(t.skip(1));
        let p = room(n);
        if a < b {
            assert(a * p + rs < b * p + rt) by (nonlinear_arith)
                requires a < b, rs < p, rt >= 0;
        } else if b < a {
            assert(b * p + rt < a * p + rs) by (nonlinear_arith)
                requires b < a, rt < p, rs >= 0;
        } else {
            assert(s == t <==> s.skip(1) == t.skip(1)) by {
                if s.skip(1) == t.skip(1) {
                    assert(s =~= seq![s[0]] + s.skip(1));
                    assert(t =~= seq![t[0]] + t.skip(1));
                }
                if s == t {
                    assert(s.skip(1) =~= t.skip(1));
                }
            }
        }
    }
}

/// Eight bytes spell big-endian the sum of each times its place's worth.
proof fn lemma_be_eight(s: Seq<u8>)
    requires
        s.len() == 8,
    ensures
        be(s) == s[0] * 0x100_0000_0000_0000 + s[1] * 0x1_0000_0000_0000 + s[2] * 0x100_0000_0000
            + s[3] * 0x1_0000_0000 + s[4] * 0x100_0000 + s[5] * 0x1_0000 + s[6] * 0x100 + s[7],
{
    reveal_with_fuel(be, 9);
    assert(s.take(8) =~= s);
    assert forall|i: int| 0 < i <= 8 implies (#[trigger] s.take(i)).drop_last() =~= s.take(i - 1) by {}
    assert(be(s.take(0)) == 0);
    assert(be(s.take(1)) == be(s.take(0)) * 256 + s[0]);
    assert(be(s.take(2)) == be(s.take(1)) * 256 + s[1]);
    assert(be(s.take(3)) == be(s.take(2)) * 256 + s[2]);
    assert(be(s.take(4)) == be(s.take(3)) * 256 + s[3]);
    assert(be(s.take(5)) == be(s.take(4)) * 256 + s[4]);
    assert(be(s.take(6)) == be(s.take(5)) * 256 + s[5]);
    assert(be(s.take(7)) == be(s.take(6)) * 256 + s[6]);
    assert(be(s.take(8)) == be(s.take(7)) * 256 + s[7]);
}

/// Little-endian bytes of one length spell the same number only when they are the same bytes.
pub(crate) proof fn lemma_le_same(s: Seq<u8>, t: Seq<u8>)
    requires
        s.len() == t.len(),
        le(s) == le(t),
    ensures
        s == t,
    decreases s.len(),
{
    if s.len() > 0 {
        let (rs, rt) = (le(s.skip(1)), le(t.skip(1)));
        let (a, b) = (s[0] as int, t[0] as int);
        assert(a == b && rs == rt) by (nonlinear_arith)
            requires a + 256 * rs == b + 256 * rt, 0 <= a < 256, 0 <= b < 256, rs >= 0, rt >= 0;
        lemma_le_same(s.skip(1), t.skip(1));
        assert(s =~= seq![s[0]] + s.skip(1));
        assert(t =~= seq![t[0]] + t.skip(1));
    } else {
        assert(s =~= t);
    }
}

} // verus!

/// `bytes`, 8 of them, as a big-endian number: written out, which compilers make one load of.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bytes@.len() == 8,
    ensures
        r == be(bytes@),
))]
#[expect(
    clippy::indexing_slicing,
    clippy::missing_asserts_for_indexing,
    reason = "Verus proves the indices in bounds"
)]
#[inline]
fn eight(bytes: &[u8]) -> u64 {
    let number = u64::from(bytes[0]) << 56
        | u64::from(bytes[1]) << 48
        | u64::from(bytes[2]) << 40
        | u64::from(bytes[3]) << 32
        | u64::from(bytes[4]) << 24
        | u64::from(bytes[5]) << 16
        | u64::from(bytes[6]) << 8
        | u64::from(bytes[7]);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_be_eight(bytes@);
        let (a, b, c, d) = (bytes@[0], bytes@[1], bytes@[2], bytes@[3]);
        let (e, f, g, h) = (bytes@[4], bytes@[5], bytes@[6], bytes@[7]);
        assert(number == a as u64 * 0x100_0000_0000_0000 + b as u64 * 0x1_0000_0000_0000 + c as u64 * 0x100_0000_0000
            + d as u64 * 0x1_0000_0000 + e as u64 * 0x100_0000 + f as u64 * 0x1_0000 + g as u64 * 0x100 + h as u64)
            by (bit_vector) requires number == (a as u64) << 56 | (b as u64) << 48 | (c as u64) << 40 | (d as u64) << 32
                | (e as u64) << 24 | (f as u64) << 16 | (g as u64) << 8 | (h as u64);
    }
    number
}

/// `bytes`, at most 8, as a big-endian number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bytes@.len() <= 8,
    ensures
        r == be(bytes@),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
#[inline]
pub(crate) fn narrow(bytes: &[u8]) -> u64 {
    if bytes.len() == 8 {
        return eight(bytes);
    }
    let mut n: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        i <= bytes@.len() <= 8,
        n == be(bytes@.take(i as int)),
        n < room(i as nat),
    decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room(i as nat);
            assert(n * 256 + bytes@[i as int] < 256 * room(i as nat)) by (nonlinear_arith)
                requires n < room(i as nat), bytes@[i as int] < 256;
            assert(bytes@.take(i + 1).drop_last() =~= bytes@.take(i as int));
        }
        n = n * 256 + u64::from(bytes[i]);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.take(i as int) =~= bytes@);
    }
    n
}

/// `bytes`, at most 16, as a big-endian number: of two as wide, the one that sorts first byte by
/// byte is the smaller. Up to 8 bytes are spelled as a `u64`, so that the common widths pay for
/// no wider arithmetic.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bytes@.len() <= 16,
    ensures
        r == be(bytes@),
))]
#[inline]
pub(crate) fn number(bytes: &[u8]) -> u128 {
    if bytes.len() <= 8 {
        return u128::from(narrow(bytes));
    }
    let (high, low) = bytes.split_at(bytes.len() - 8);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(high@ + low@ =~= bytes@);
        lemma_be_concat(high@, low@);
        assert(room(8) == 0x1_0000_0000_0000_0000) by (compute);
        lemma_be_room(high@);
        lemma_room(high@.len());
        lemma_be_room(low@);
        assert(be(high@) * room(8) + be(low@) == be(bytes@));
    }
    let (high, low) = (u128::from(narrow(high)), u128::from(narrow(low)));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(high * 0x1_0000_0000_0000_0000 + low == (high << 64) | low) by (bit_vector)
            requires high < 0x1_0000_0000_0000_0000, low < 0x1_0000_0000_0000_0000;
    }
    (high << 64) | low
}

/// The `N` bytes that spell `value`, most significant first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        N <= 16,
        value < room(N as nat),
    ensures
        be(r@) == value,
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn be_bytes<const N: usize>(value: u128) -> [u8; N] {
    let mut bytes = [0_u8; N];
    let mut rest = value;
    let mut i = N;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.skip(N as int) =~= Seq::<u8>::empty());
        assert(be(bytes@.skip(N as int)) == 0);
        assert(room(0) == 1);
        assert(bytes@.len() == N);
        assert(rest * room(0) == rest);
    }
    // Bound: constant: `N` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= N,
            N <= 16,
            bytes@.len() == N,
            rest < room(i as nat),
            rest * room((N - i) as nat) + be(bytes@.skip(i as int)) == value,
        decreases i,
    ))]
    while i > 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost old_rest = rest as nat;
            let ghost old_bytes = bytes@;
            let ghost k = (N - i) as nat;
        }
        i -= 1;
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "the remainder is below 256"
        )]
        let byte = (rest % 256) as u8;
        bytes[i] = byte;
        rest /= 256;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room_step(k);
            lemma_room_step(i as nat);
            assert(bytes@.skip(i as int).skip(1) =~= old_bytes.skip(i + 1));
            assert(bytes@.skip(i as int)[0] == byte);
            lemma_be_front(bytes@.skip(i as int));
            let p = room(k);
            assert(old_rest == rest as nat * 256 + byte as nat);
            assert(old_rest * p == rest as nat * room(k + 1) + byte as nat * p) by (nonlinear_arith)
                requires old_rest == rest as nat * 256 + byte as nat, room(k + 1) == 256 * p;
            assert(rest < room(i as nat)) by (nonlinear_arith)
                requires old_rest < room((i + 1) as nat), room((i + 1) as nat) == 256 * room(i as nat),
                    old_rest == rest as nat * 256 + byte as nat;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.skip(0) =~= bytes@);
        assert(room(0) == 1);
    }
    bytes
}

/// The number `bytes` spell, most significant first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        N <= 16,
    ensures
        r == be(bytes@),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn be_value<const N: usize>(bytes: &[u8; N]) -> u128 {
    let mut value: u128 = 0;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.take(0) =~= Seq::<u8>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= N,
            N <= 16,
            bytes@.len() == N,
            value == be(bytes@.take(i as int)),
        decreases N - i,
    ))]
    while i < N {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.take(i + 1) =~= bytes@.take(i as int).push(bytes@[i as int]));
            lemma_push(bytes@.take(i as int), bytes@[i as int]);
            lemma_bound(bytes@.take(i + 1));
            lemma_room_grows((i + 1) as nat, 16);
            lemma_room_16();
        }
        value = value * 256 + u128::from(bytes[i]);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.take(N as int) =~= bytes@);
    }
    value
}

/// The `N` bytes that spell `value`, least significant first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        N <= 16,
        value < room(N as nat),
    ensures
        le(r@) == value,
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn le_bytes<const N: usize>(value: u128) -> [u8; N] {
    let mut bytes = [0_u8; N];
    let mut rest = value;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.take(0) =~= Seq::<u8>::empty());
        assert(le(bytes@.take(0)) == 0);
        assert(room(0) == 1);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= N,
            N <= 16,
            bytes@.len() == N,
            le(bytes@.take(i as int)) + room(i as nat) * rest == value,
            rest < room((N - i) as nat),
        decreases N - i,
    ))]
    while i < N {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost old_rest = rest as nat;
            let ghost old_bytes = bytes@;
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "the remainder is below 256"
        )]
        let byte = (rest % 256) as u8;
        bytes[i] = byte;
        rest /= 256;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.take(i + 1) =~= old_bytes.take(i as int).push(byte));
            lemma_push(old_bytes.take(i as int), byte);
            lemma_room_step(i as nat);
            lemma_room_step((N - i - 1) as nat);
            let p = room(i as nat);
            assert(p * old_rest == byte as nat * p + room((i + 1) as nat) * rest) by (nonlinear_arith)
                requires old_rest == rest as nat * 256 + byte as nat, room((i + 1) as nat) == 256 * p;
            assert(rest < room((N - i - 1) as nat)) by (nonlinear_arith)
                requires old_rest < room((N - i) as nat), room((N - i) as nat) == 256 * room((N - i - 1) as nat),
                    old_rest == rest as nat * 256 + byte as nat;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.take(N as int) =~= bytes@);
    }
    bytes
}

/// The number `bytes` spell, least significant first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        N <= 16,
    ensures
        r == le(bytes@),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn le_value<const N: usize>(bytes: &[u8; N]) -> u128 {
    let mut value: u128 = 0;
    let mut i = N;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.skip(N as int) =~= Seq::<u8>::empty());
    }
    // Bound: constant: `N` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= N,
            N <= 16,
            bytes@.len() == N,
            value == le(bytes@.skip(i as int)),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.skip(i as int).skip(1) =~= bytes@.skip(i + 1));
            lemma_bound(bytes@.skip(i as int));
            lemma_room_grows((N - i) as nat, 16);
            lemma_room_16();
        }
        value = u128::from(bytes[i]) + value * 256;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.skip(0) =~= bytes@);
    }
    value
}

#[cfg(verus_keep_ghost)]
verus! {

/// `256^n` for the widths of the numbers.
pub(crate) proof fn lemma_widths()
    ensures
        room(1) == 0x100,
        room(2) == 0x1_0000,
        room(4) == 0x1_0000_0000,
        room(8) == 0x1_0000_0000_0000_0000,
        room(16) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
{
    assert(room(1) == 0x100) by (compute);
    assert(room(2) == 0x1_0000) by (compute);
    assert(room(4) == 0x1_0000_0000) by (compute);
    assert(room(8) == 0x1_0000_0000_0000_0000) by (compute);
    lemma_room_16();
}

/// Bytes one after the other spell, big-endian, the first's number shifted up past the second's.
pub(crate) proof fn lemma_be_concat(a: Seq<u8>, b: Seq<u8>)
    ensures
        be(a + b) == be(a) * room(b.len()) + be(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(room(0) == 1);
        let one = room(0);
        assert(be(a) * one == be(a)) by (nonlinear_arith) requires one == 1;
    } else {
        let d = b.drop_last();
        lemma_be_concat(a, d);
        assert((a + b).drop_last() =~= a + d);
        assert((a + b).last() == b.last());
        lemma_room_step(d.len());
        let r = room(d.len());
        assert((be(a) * r + be(d)) * 256 == be(a) * room(b.len()) + be(d) * 256) by (nonlinear_arith)
            requires room(b.len()) == 256 * r, b.len() == d.len() + 1;
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// `f32::total_cmp`'s key, as its source computes it from the bits.
pub(crate) open spec fn std_key32(b: u32) -> i32 {
    let left = b as i32;
    left ^ ((((left >> 31u32) as u32) >> 1u32) as i32)
}

/// The bytes `f32` bits sort by: a positive float gets its sign bit set, a negative one all its
/// bits flipped.
pub(crate) open spec fn key32(b: u32) -> u32 {
    if b >= 0x8000_0000 { !b } else { b | 0x8000_0000 }
}

/// Keys compare as `f32::total_cmp` compares the floats, and differ for different bits.
pub(crate) proof fn lemma_key32(a: u32, b: u32)
    ensures
        key32(a) < key32(b) <==> std_key32(a) < std_key32(b),
        key32(a) == key32(b) <==> a == b,
{
    assert(key32(a) < key32(b) <==> std_key32(a) < std_key32(b)) by (bit_vector);
    assert(key32(a) == key32(b) <==> a == b) by (bit_vector);
}

/// `f64::total_cmp`'s key, as its source computes it from the bits.
pub(crate) open spec fn std_key64(b: u64) -> i64 {
    let left = b as i64;
    left ^ ((((left >> 63u64) as u64) >> 1u64) as i64)
}

/// The bytes `f64` bits sort by: a positive float gets its sign bit set, a negative one all its
/// bits flipped.
pub(crate) open spec fn key64(b: u64) -> u64 {
    if b >= 0x8000_0000_0000_0000 { !b } else { b | 0x8000_0000_0000_0000 }
}

/// Keys compare as `f64::total_cmp` compares the floats, and differ for different bits.
pub(crate) proof fn lemma_key64(a: u64, b: u64)
    ensures
        key64(a) < key64(b) <==> std_key64(a) < std_key64(b),
        key64(a) == key64(b) <==> a == b,
{
    assert(key64(a) < key64(b) <==> std_key64(a) < std_key64(b)) by (bit_vector);
    assert(key64(a) == key64(b) <==> a == b) by (bit_vector);
}

} // verus!

/// The byte of a `bool`: 1 for true, 0 for false.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@ == seq![if x { 1u8 } else { 0u8 }],
))]
#[expect(
    clippy::fn_params_excessive_bools,
    reason = "the value spelled is a bool"
)]
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus has no specification of `u8::from(bool)`"
)]
fn bool_bytes(x: bool) -> [u8; 1] {
    let r = [if x { 1 } else { 0 }];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(r@ =~= seq![if x { 1u8 } else { 0u8 }]);
    }
    r
}

/// The `bool` a byte keeps: any but 0 is true.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (bytes@[0] != 0),
))]
fn bool_of(bytes: [u8; 1]) -> bool {
    let [byte] = bytes;
    byte != 0
}

/// A type spelled in bytes by the proved functions here: least significant byte first, and
/// sortably, so that the bytes compare byte by byte as the values do.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Spelled: Sized {
    /// The bytes.
    type Bytes;

    /// The value's bytes, least significant first.
    fn spelled(self) -> Self::Bytes;

    /// The value [`Self::spelled`] gave as `bytes`.
    fn of_spelled(bytes: &Self::Bytes) -> Self;

    /// The value's sortable bytes.
    fn sortable(self) -> Self::Bytes;

    /// The value [`Self::sortable`] gave as `bytes`.
    fn of_sortable(bytes: &Self::Bytes) -> Self;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Spelled for bool {
    type Bytes = [u8; 1];

    fn spelled(self) -> Self::Bytes {
        bool_bytes(self)
    }

    fn of_spelled(bytes: &Self::Bytes) -> Self {
        bool_of(*bytes)
    }

    fn sortable(self) -> Self::Bytes {
        bool_bytes(self)
    }

    fn of_sortable(bytes: &Self::Bytes) -> Self {
        bool_of(*bytes)
    }
}

pub(crate) mod ids;
mod kept;
pub(crate) mod le;
mod numbers;
mod wide;

pub(crate) use kept::{Keep, Nothing, Short};
pub(crate) use wide::Number;

#[cfg(test)]
mod tests;
