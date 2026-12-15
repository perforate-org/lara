//! Numbers spelled in bytes, proved: least significant byte first, and sortably, so that the
//! bytes compare byte by byte as the values do. [`Spelled`] gives each value type its spellings;
//! [`step`] moves sortable bytes to the next or previous value.
//!
//! A number of `N` bytes is spelled through `u128`: [`le_bytes`] and [`le_value`] (least
//! significant first), [`be_bytes`] and [`be_value`] (most significant first) turn the number
//! into the bytes that spell it (`le`, `be`) and back. Bytes of one length compare byte by byte
//! (`before`, as Rust compares slices) exactly when the numbers they spell big-endian do
//! (`lemma_be_order`). Signed numbers are spelled sortably shifted up by half their range, and
//! floats by keys of their bits that order them as `total_cmp` does (`lemma_key32`,
//! `lemma_key64`, against the expressions of its source). Turning a float into its bits and back
//! is the standard library's.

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

/// Bytes that are all `0xff` spell one less than `256^n`; all zero, zero.
pub(crate) proof fn lemma_be_full(s: Seq<u8>)
    ensures
        (forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == 0xff) ==> be(s) + 1 == room(s.len()),
        (forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == 0) ==> be(s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        lemma_be_full(d);
        lemma_room_step(d.len());
        if forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == 0xff {
            assert(forall|i: int| 0 <= i < d.len() ==> #[trigger] d[i] == 0xff) by {
                assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] == 0xff by {
                    assert(d[i] == s[i]);
                }
            }
            assert(s.last() == 0xff);
        }
        if forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == 0 {
            assert(forall|i: int| 0 <= i < d.len() ==> #[trigger] d[i] == 0) by {
                assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] == 0 by {
                    assert(d[i] == s[i]);
                }
            }
            assert(s.last() == 0);
        }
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

#[cfg(verus_keep_ghost)]
verus! {

/// Bytes `head`, then `byte`, then `k` bytes `fill`, spell big-endian: the head's number, shifted
/// up past the byte and the rest.
proof fn lemma_split(s: Seq<u8>, i: int)
    requires
        0 < i <= s.len(),
    ensures
        be(s) == (be(s.take(i - 1)) * 256 + s[i - 1]) * room((s.len() - i) as nat) + be(s.skip(i)),
{
    assert(s =~= s.take(i) + s.skip(i));
    lemma_be_concat(s.take(i), s.skip(i));
    assert(s.take(i) =~= s.take(i - 1).push(s[i - 1]));
    lemma_push(s.take(i - 1), s[i - 1]);
}

} // verus!

/// Which way [`step`] moves a number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Way {
    /// Up by one.
    Up,
    /// Down by one.
    Down,
}

/// Moves the big-endian number `bytes` spell by one, `way`. Returns false when it cannot, up
/// from the greatest or down from zero, and leaves the bytes wrapped round.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        way == Way::Up && r ==> be(final(bytes)@) == be(old(bytes)@) + 1,
        way == Way::Up && !r ==> be(old(bytes)@) + 1 == room(old(bytes)@.len()),
        way == Way::Down && r ==> be(final(bytes)@) + 1 == be(old(bytes)@),
        way == Way::Down && !r ==> be(old(bytes)@) == 0,
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
pub(crate) fn step(bytes: &mut [u8], way: Way) -> bool {
    let (edge, wrap) = match way {
        Way::Up => (u8::MAX, 0),
        Way::Down => (0, u8::MAX),
    };
    let mut i = bytes.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = bytes@;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bytes@.len(),
            was == old(bytes)@,
            bytes@.len() == was.len(),
            bytes@.take(i as int) == was.take(i as int),
            (edge, wrap) == (if way == Way::Up { (0xffu8, 0u8) } else { (0u8, 0xffu8) }),
            forall|k: int| i <= k < was.len() ==> #[trigger] was[k] == edge && bytes@[k] == wrap,
        decreases i,
    ))]
    while i > 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = bytes@;
            let ghost top = i;
        }
        i -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before[i as int] == before.take(top as int)[i as int]);
            assert(was[i as int] == was.take(top as int)[i as int]);
            assert(before[i as int] == was[i as int]);
        }
        let byte = bytes[i];
        if byte != edge {
            bytes[i] = match way {
                Way::Up => byte + 1,
                Way::Down => byte - 1,
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(bytes@ =~= before.update(i as int, bytes@[i as int]));
                assert(byte == was[i as int]);
                assert(before.take(i as int) =~= was.take(i as int)) by {
                    assert forall|k: int| 0 <= k < i implies before[k] == was[k] by {
                        assert(was[k] == was.take(top as int)[k]);
                        assert(before[k] == before.take(top as int)[k]);
                    }
                }
                assert forall|k: int| i < k < was.len() implies #[trigger] was[k] == edge by {
                    assert(was[k] == edge && before[k] == wrap);
                }
                assert forall|k: int| i < k < was.len() implies #[trigger] before[k] == wrap by {
                    assert(was[k] == edge && before[k] == wrap);
                }
                lemma_stepped(was, bytes@, before, (i as int, edge, wrap));
            }
            return true;
        }
        bytes[i] = wrap;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| i <= k < was.len() implies #[trigger] was[k] == edge && bytes@[k] == wrap by {
                if k > i {
                    assert(was[k] == edge);
                    assert(before[k] == wrap);
                }
            }
            assert(bytes@.take(i as int) =~= was.take(i as int)) by {
                assert forall|k: int| 0 <= k < i implies bytes@[k] == was[k] by {
                    assert(was[k] == was.take(top as int)[k]);
                    assert(before[k] == before.take(top as int)[k]);
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(was.skip(0) =~= was);
        lemma_be_full(was);
    }
    false
}

#[cfg(verus_keep_ghost)]
verus! {

/// `now` is `was` with byte `at.0` moved by one, `at.1` (`0xff` up, 0 down) to its other side,
/// and the bytes past it, `at.1` before, wrapped round to `at.2`: the number moved by one.
proof fn lemma_stepped(was: Seq<u8>, now: Seq<u8>, before: Seq<u8>, at: (int, u8, u8))
    requires
        0 <= at.0 < was.len(),
        now.len() == was.len(),
        before.len() == was.len(),
        (at.1, at.2) == (0xffu8, 0u8) || (at.1, at.2) == (0u8, 0xffu8),
        was[at.0] != at.1,
        now[at.0] == if at.1 == 0xff { was[at.0] + 1 } else { was[at.0] - 1 },
        before.take(at.0) == was.take(at.0),
        now == before.update(at.0, now[at.0]),
        forall|k: int| at.0 < k < was.len() ==> #[trigger] was[k] == at.1,
        forall|k: int| at.0 < k < was.len() ==> #[trigger] before[k] == at.2,
    ensures
        at.1 == 0xff ==> be(now) == be(was) + 1,
        at.1 == 0 ==> be(now) + 1 == be(was),
{
    let (i, edge, wrap) = at;
    let j = i + 1;
    let k = (was.len() - j) as nat;
    assert(now.take(i) =~= was.take(i));
    lemma_split(was, j);
    lemma_split(now, j);
    assert forall|m: int| 0 <= m < was.skip(j).len() implies #[trigger] was.skip(j)[m] == edge by {
        assert(was[j + m] == edge);
    }
    assert forall|m: int| 0 <= m < now.skip(j).len() implies #[trigger] now.skip(j)[m] == wrap by {
        assert(was[j + m] == edge);
        assert(before[j + m] == wrap);
    }
    lemma_be_full(was.skip(j));
    lemma_be_full(now.skip(j));
    let h = be(was.take(i)) * 256 + was[i];
    assert((h + 1) * room(k) == h * room(k) + room(k)) by (nonlinear_arith);
    assert(h * room(k) == (h - 1) * room(k) + room(k)) by (nonlinear_arith);
}

} // verus!

/// A type spelled in bytes by the proved functions here: least significant byte first, and
/// sortably, so that the bytes compare byte by byte as the values do.
#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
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

mod numbers;

#[cfg(test)]
mod tests;
