//! Which of 64 values lie within the bounds of a scan, as the bits of a word: all are compared,
//! and no branch is taken on how one compares. In a column whose values lie in no order, a scan
//! that branched on each would guess wrong at every other one.

use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, lemma_u64_bit, lemma_u64_flags, u64_of, window};
#[cfg(verus_keep_ghost)]
use crate::store::spell::be;
use crate::store::spell::{narrow, number};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u64_trailing_zeros, u64_trailing_zeros};

/// How many nodes a word of a block's bitmap marks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const NODES: u64 = 64;

#[cfg(verus_keep_ghost)]
verus! {

/// Whether bit `x` of `word` is set.
pub(super) open spec fn has_bit(word: u64, x: int) -> bool {
    (word >> (x as u64)) & 1 == 1
}

/// Value `x` of `vals`, each `w` wide.
pub(super) open spec fn nth(vals: Seq<u8>, w: int, x: int) -> Seq<u8> {
    vals.subrange(x * w, x * w + w)
}

/// Whether value `x` of `vals`, each `w` wide, lies from `low` to `high` as a number.
pub(super) open spec fn lies(vals: Seq<u8>, w: int, x: int, low: int, high: int) -> bool {
    low <= be(nth(vals, w, x)) <= high
}

/// The bits two words share.
pub(super) proof fn lemma_and(a: u64, b: u64, x: int)
    requires
        0 <= x < 64,
    ensures
        has_bit(a & b, x) == (has_bit(a, x) && has_bit(b, x)),
{
    let i = x as u64;
    assert(((a & b) >> i) & 1 == 1 <==> (a >> i) & 1 == 1 && (b >> i) & 1 == 1) by (bit_vector);
}

/// The ones from bit `s` on.
pub(super) proof fn lemma_from(s: u64, x: int)
    requires
        s < 64,
        0 <= x < 64,
    ensures
        has_bit(u64::MAX << s, x) == (x >= s),
{
    let i = x as u64;
    assert(((0xffff_ffff_ffff_ffffu64 << s) >> i) & 1 == 1 <==> i >= s) by (bit_vector)
        requires s < 64u64, i < 64u64;
}

/// Every bit of the greatest word is set, and none of zero.
pub(super) proof fn lemma_ends(x: int)
    requires
        0 <= x < 64,
    ensures
        has_bit(u64::MAX, x),
        !has_bit(0, x),
{
    let i = x as u64;
    assert((0xffff_ffff_ffff_ffffu64 >> i) & 1 == 1 && (0u64 >> i) & 1 == 0) by (bit_vector)
        requires i < 64u64;
}

/// `word`'s lowest set bit is `t`, and taking one from `word` clears it and leaves the others.
pub(super) proof fn lemma_lowest(word: u64, t: u32)
    requires
        word != 0,
        t == u64_trailing_zeros(word),
    ensures
        t < 64,
        has_bit(word, t as int),
        forall|x: int| 0 <= x < t ==> !#[trigger] has_bit(word, x),
        word & (word - 1) as u64 <= word - 1,
        forall|x: int| 0 <= x < 64 ==> #[trigger] has_bit(word & (word - 1) as u64, x) == (has_bit(word, x) && x != t),
{
    axiom_u64_trailing_zeros(word);
    let (s, less) = (t as u64, (word - 1) as u64);
    assert(word & less <= less) by (bit_vector);
    assert forall|x: int| 0 <= x < t implies !#[trigger] has_bit(word, x) by {
        assert((word >> (x as u64)) & 1u64 == 0);
    }
    assert forall|x: int| 0 <= x < 64 implies #[trigger] has_bit(word & less, x) == (has_bit(word, x) && x != t) by {
        let i = x as u64;
        assert(((word & less) >> i) & 1 == 1 <==> (word >> i) & 1 == 1 && i != s) by (bit_vector)
            requires
                i < 64u64,
                s < 64u64,
                less == sub(word, 1u64),
                word != 0u64,
                (word >> s) & 1u64 == 1u64,
                word << sub(64u64, s) == 0u64 || s == 0u64;
    }
}

} // verus!

/// A word whose bit `x` says whether value `x` of the 64 in `vals`, each `width` wide, lies within
/// `bounds` as a number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= width <= 16,
        vals@.len() == 64 * width,
    ensures
        forall|x: int| 0 <= x < 64 ==> #[trigger] has_bit(r, x) == lies(vals@, width as int, x, bounds.0 as int, bounds.1 as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "each at most `u64::MAX`; Verus has no `u64::try_from`"
)]
pub(super) fn kept(vals: &[u8], width: usize, bounds: &(u128, u128)) -> u64 {
    if width > 8 {
        return kept_wide(vals, width, bounds);
    }
    let most = u128::from(u64::MAX);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|x: int| 0 <= x < 64 implies be(#[trigger] nth(vals@, width as int, x)) <= u64::MAX by {
            lemma_nth(vals@, width as int, x);
        }
    }
    if bounds.0 > bounds.1 || bounds.0 > most {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|x: int| 0 <= x < 64 implies #[trigger] has_bit(0, x) == lies(vals@, width as int, x, bounds.0 as int, bounds.1 as int) by {
                lemma_ends(x);
                assert(be(nth(vals@, width as int, x)) <= u64::MAX);
            }
        }
        return 0;
    }
    let high = if bounds.1 > most { most } else { bounds.1 };
    let (low, high) = (bounds.0 as u64, high as u64);
    let r = match width {
        1 => kept_narrow(vals, 1, low, high),
        2 => kept_narrow(vals, 2, low, high),
        4 => kept_narrow(vals, 4, low, high),
        8 => kept_narrow(vals, 8, low, high),
        _ => kept_narrow(vals, width, low, high),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|x: int| 0 <= x < 64 implies #[trigger] has_bit(r, x) == lies(vals@, width as int, x, bounds.0 as int, bounds.1 as int) by {
            assert(be(nth(vals@, width as int, x)) <= u64::MAX);
            assert(has_bit(r, x) == lies(vals@, width as int, x, low as int, high as int));
        }
    }
    r
}

#[cfg(verus_keep_ghost)]
verus! {

/// Value `x` of 64 lies within them all, and one of at most 8 bytes spells no more than a `u64`.
pub(super) proof fn lemma_nth(vals: Seq<u8>, w: int, x: int)
    requires
        1 <= w <= 16,
        vals.len() == 64 * w,
        0 <= x < 64,
    ensures
        0 <= x * w && x * w + w <= vals.len(),
        nth(vals, w, x).len() == w,
        w <= 8 ==> be(nth(vals, w, x)) <= u64::MAX,
{
    assert(0 <= x * w && x * w + w <= 64 * w) by (nonlinear_arith)
        requires 0 <= x < 64, 1 <= w;
    if w <= 8 {
        crate::store::spell::lemma_be_room(nth(vals, w, x));
        crate::store::spell::lemma_room_grows(w as nat, 8);
        assert(crate::store::spell::room(8) == 0x1_0000_0000_0000_0000) by (compute);
    }
}

/// `rest`, what is left of `vals` past `x` values of `w` bytes, starts with value `x`.
pub(super) proof fn lemma_next(vals: Seq<u8>, rest: Seq<u8>, w: int, x: int)
    requires
        1 <= w <= 16,
        vals.len() == 64 * w,
        0 <= x < 64,
        rest == vals.skip(x * w),
    ensures
        w <= rest.len(),
        rest.take(w) == nth(vals, w, x),
        rest.skip(w) == vals.skip((x + 1) * w),
{
    lemma_nth(vals, w, x);
    assert((x + 1) * w == x * w + w) by (nonlinear_arith);
    assert(rest.take(w) =~= nth(vals, w, x));
    assert(rest.skip(w) =~= vals.skip((x + 1) * w));
}

} // verus!

/// As [`kept`], for values of at most 8 bytes from `low` to `high`: made for each common width
/// apart, so that the compiler knows it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= width <= 8,
        vals@.len() == 64 * width,
        low <= high,
    ensures
        forall|x: int| 0 <= x < 64 ==> #[trigger] has_bit(r, x) == lies(vals@, width as int, x, low as int, high as int),
))]
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "each call names its width, which the loop is then made for"
)]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn kept_narrow(vals: &[u8], width: usize, low: u64, high: u64) -> u64 {
    // One comparison for both bounds: a value below `low` wraps past any span.
    let span = high - low;
    let mut flags = [0u8; 64];
    let (mut x, mut rest) = (0_usize, vals);
    // Bound: constant: a word marks 64 nodes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        1 <= width <= 8 && vals@.len() == 64 * width,
        low <= high && span == high - low,
        x <= 64 && flags@.len() == 64,
        rest@ == vals@.skip(x * (width as int)),
        forall|y: int| 0 <= y < x ==> #[trigger] flags@[y] == if lies(vals@, width as int, y, low as int, high as int) { 1u8 } else { 0u8 },
    decreases 64 - x,
    ))]
    while x < 64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_nth(vals@, width as int, x as int);
            lemma_next(vals@, rest@, width as int, x as int);
        }
        let (value, after) = rest.split_at(width);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(value@ =~= nth(vals@, width as int, x as int));
            assert(after@ =~= vals@.skip((x + 1) * (width as int)));
        }
        flags[x] = flag(narrow(value).wrapping_sub(low) <= span);
        rest = after;
        x += 1;
    }
    packed(&flags)
}

/// As [`kept`], for values of 9 to 16 bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= width <= 16,
        vals@.len() == 64 * width,
    ensures
        forall|x: int| 0 <= x < 64 ==> #[trigger] has_bit(r, x) == lies(vals@, width as int, x, bounds.0 as int, bounds.1 as int),
))]
#[cold]
#[inline(never)]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn kept_wide(vals: &[u8], width: usize, bounds: &(u128, u128)) -> u64 {
    let mut flags = [0u8; 64];
    let (mut x, mut rest) = (0_usize, vals);
    // Bound: constant: a word marks 64 nodes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        1 <= width <= 16 && vals@.len() == 64 * width,
        x <= 64 && flags@.len() == 64,
        rest@ == vals@.skip(x * (width as int)),
        forall|y: int| 0 <= y < x ==> #[trigger] flags@[y] == if lies(vals@, width as int, y, bounds.0 as int, bounds.1 as int) { 1u8 } else { 0u8 },
    decreases 64 - x,
    ))]
    while x < 64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_nth(vals@, width as int, x as int);
            lemma_next(vals@, rest@, width as int, x as int);
        }
        let (value, after) = rest.split_at(width);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(value@ =~= nth(vals@, width as int, x as int));
            assert(after@ =~= vals@.skip((x + 1) * (width as int)));
        }
        let v = number(value);
        let (from, upto) = (flag(bounds.0 <= v), flag(v <= bounds.1));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(from & upto == if from == 1 && upto == 1 { 1u8 } else { 0u8 }) by (bit_vector)
                requires from <= 1u8, upto <= 1u8;
        }
        flags[x] = from & upto;
        rest = after;
        x += 1;
    }
    packed(&flags)
}

/// 1 for true, 0 for false.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == if x { 1u8 } else { 0u8 },
))]
#[expect(
    clippy::fn_params_excessive_bools,
    reason = "the value counted is a bool"
)]
#[inline]
const fn flag(x: bool) -> u8 {
    if x { 1 } else { 0 }
}

/// The word whose bit `x` is `flags[x]`, each 0 or 1.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        forall|x: int| 0 <= x < 64 ==> #[trigger] flags@[x] <= 1,
    ensures
        forall|x: int| 0 <= x < 64 ==> #[trigger] has_bit(r, x) == (flags@[x] == 1),
))]
#[inline]
fn packed(flags: &[u8; 64]) -> u64 {
    let (mut word, mut j): (u64, usize) = (0, 0);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|x: int| 0 <= x < 64 implies !#[trigger] has_bit(0, x) by { lemma_ends(x); }
    }
    // Bound: constant: a word has 8 bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        j <= 8 && flags@.len() == 64,
        forall|x: int| 0 <= x < 64 ==> #[trigger] flags@[x] <= 1,
        forall|x: int| 0 <= x < 64 ==> #[trigger] has_bit(word, x) == (x < 8 * j && flags@[x] == 1),
    decreases 8 - j,
    ))]
    while j < 8 {
        let eight = le::u64_at(flags, 8 * j);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (was, s) = (word, flags@.subrange(8 * j, 8 * j + 8));
            assert(fits(flags@, 8 * j, 8) && window(flags@, 8 * j, 8) =~= s);
            lemma_u64_flags(s);
        }
        let byte = gathered(eight);
        word |= byte << (8 * j);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|x: int| 0 <= x < 64 implies #[trigger] has_bit(word, x) == (x < 8 * (j + 1) && flags@[x] == 1) by {
                let (i, n) = (x as u64, (8 * j) as u64);
                assert(has_bit(was, x) == (x < 8 * j && flags@[x] == 1));
                assert(((was | byte << n) >> i) & 1 == 1 <==> (was >> i) & 1 == 1 || (n <= i && i < n + 8 && (byte >> sub(i, n)) & 1 == 1)) by (bit_vector)
                    requires i < 64u64, n < 64u64, byte < 256u64;
                if n <= i < n + 8 {
                    let k = (i - n) as u64;
                    assert((byte >> k) & 1 == (eight >> ((8 * k) as u64)) & 1);
                    lemma_u64_bit(s, 8 * k as int);
                    assert(s[(8 * k as int) / 8] == flags@[x]);
                    let f = flags@[x];
                    assert((f >> 0u8) & 1 == 1 <==> f == 1) by (bit_vector) requires f <= 1u8;
                }
            }
        }
        j += 1;
    }
    word
}

/// The lowest bits of the eight bytes of `x`, no other of which is set, side by side.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        x & !0x0101_0101_0101_0101u64 == 0,
    ensures
        r < 256,
        forall|k: u64| k < 8 ==> #[trigger] ((r >> k) & 1) == (x >> ((8 * k) as u64)) & 1,
))]
#[inline]
const fn gathered(x: u64) -> u64 {
    // Each factor's bit moves one byte's lowest bit to its place in the highest byte, and no two
    // land on one place below it, so that nothing carries.
    let r = x.wrapping_mul(0x0102_0408_1020_4080) >> 56;
    #[cfg(verus_keep_ghost)]
    proof! {
        let y = x.wrapping_mul(0x0102_0408_1020_4080);
        assert(y == (x * 0x0102_0408_1020_4080) % 0x1_0000_0000_0000_0000);
        assert(r < 256) by (bit_vector) requires r == y >> 56;
        assert forall|k: u64| k < 8 implies #[trigger] ((r >> k) & 1) == (x >> ((8 * k) as u64)) & 1 by {
            let i = (8 * k) as u64;
            assert((r >> k) & 1 == (x >> i) & 1) by (bit_vector)
                requires
                    x & !0x0101_0101_0101_0101u64 == 0,
                    y == (x * 0x0102_0408_1020_4080) % 0x1_0000_0000_0000_0000,
                    r == y >> 56,
                    k < 8u64,
                    i == 8 * k;
        }
    }
    r
}
