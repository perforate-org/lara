//! A node's labels kept in its record: up to [`MOST_INLINE`] of them in a 56-bit word.
//!
//! ```text
//! bit 0        kind: 0, the labels are here
//! bits 1..=3   how many, n (0 to 7)
//! bits 4..     n slots of 52 / n bits each, the labels in rising order
//! ```
//!
//! One label takes 52 bits, two 26, three 17, four 13, five 10, six 8 and seven 7: a set whose
//! labels do not fit their slots is kept elsewhere.
//!
//! The proved half: the word [`pack`] writes reads back (`unpacked`) as the labels it was given,
//! and it writes one exactly when they fit (`fits`).

use crate::node::label::NodeLabel;
#[cfg(verus_keep_ghost)]
use crate::node::label::label_numbers;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered_by_denominator, lemma_fundamental_div_mod_converse,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{
    lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64, lemma2_to64_rest,
    pow2,
};
#[cfg(verus_keep_ghost)]
use vstd::bits::{
    lemma_u64_low_bits_mask_is_mod, lemma_u64_shl_is_mul, lemma_u64_shr_is_div, low_bits_mask,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The most labels a record holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::graph) const MOST_INLINE: usize = 7;

/// Bits the slots share.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SLOT_BITS: u64 = 52;

#[cfg(verus_keep_ghost)]
verus! {

/// The bits of each of `n` slots.
pub(in crate::graph) open spec fn width(n: nat) -> nat {
    if n == 0 { 0 } else { 52nat / n }
}

/// `x` divided by `2^w`, `i` times over.
pub(in crate::graph) open spec fn shifted(x: nat, w: nat, i: nat) -> nat
    decreases i,
{
    if i == 0 { x } else { shifted(x, w, (i - 1) as nat) / pow2(w) }
}

/// Slot `i` of `w` bits of `x`.
pub(in crate::graph) open spec fn slot(x: nat, w: nat, i: nat) -> nat {
    shifted(x, w, i) % pow2(w)
}

/// `ls` in slots of `w` bits, the first lowest.
pub(in crate::graph) open spec fn packed(ls: Seq<u16>, w: nat) -> nat
    decreases ls.len(),
{
    if ls.len() == 0 { 0 } else { ls[0] as nat + pow2(w) * packed(ls.drop_first(), w) }
}

/// Whether the word keeps the labels itself.
pub(in crate::graph) open spec fn is_inline(word: u64) -> bool {
    word % 2 == 0
}

/// How many labels an inline word keeps.
pub(in crate::graph) open spec fn count_of(word: u64) -> nat {
    ((word / 2) % 8) as nat
}

/// The labels an inline word keeps.
pub(in crate::graph) open spec fn unpacked(word: u64) -> Seq<u16> {
    let n = count_of(word);
    Seq::new(n, |i: int| (slot((word / 16) as nat, width(n), i as nat) % 0x10000) as u16)
}

/// Whether `ls` fit the slots of a word.
pub(in crate::graph) open spec fn fits(ls: Seq<u16>) -> bool {
    &&& ls.len() <= MOST_INLINE
    &&& forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]) < pow2(width(ls.len()))
}

/// One to seven slots take from 7 to 52 bits each, 52 at most in all.
proof fn lemma_width(n: nat)
    requires
        1 <= n <= MOST_INLINE,
    ensures
        7 <= width(n) <= 52,
        width(n) * n <= 52,
{
    if n == 1 {
        assert(width(1) == 52) by (compute);
    } else if n == 2 {
        assert(width(2) == 26) by (compute);
    } else if n == 3 {
        assert(width(3) == 17) by (compute);
    } else if n == 4 {
        assert(width(4) == 13) by (compute);
    } else if n == 5 {
        assert(width(5) == 10) by (compute);
    } else if n == 6 {
        assert(width(6) == 8) by (compute);
    } else {
        assert(width(7) == 7) by (compute);
    }
}

/// Labels below `2^w` packed take fewer than `w` bits each.
proof fn lemma_packed_bound(ls: Seq<u16>, w: nat)
    requires
        forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]) < pow2(w),
    ensures
        packed(ls, w) < pow2(w * ls.len()),
    decreases ls.len(),
{
    if ls.len() == 0 {
        lemma2_to64();
        lemma2_to64_rest();
    } else {
        let rest = ls.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]) < pow2(w) by {
            assert(rest[i] == ls[i + 1]);
        }
        lemma_packed_bound(rest, w);
        assert(ls[0] < pow2(w));
        let p = packed(rest, w);
        assert(p + 1 <= pow2(w * rest.len()));
        assert(ls[0] as nat + pow2(w) * p < pow2(w) * (p + 1)) by (nonlinear_arith)
            requires ls[0] < pow2(w);
        assert(pow2(w) * (p + 1) <= pow2(w) * pow2(w * rest.len())) by (nonlinear_arith)
            requires p + 1 <= pow2(w * rest.len()), pow2(w) >= 0;
        lemma_pow2_adds(w, w * rest.len());
        assert(w + w * rest.len() == w * ls.len()) by (nonlinear_arith)
            requires ls.len() == rest.len() + 1;
    }
}

/// Labels below `2^w` packed read back from their slots, from `i` on.
proof fn lemma_shifted_packed(ls: Seq<u16>, w: nat, i: nat)
    requires
        w > 0,
        i <= ls.len(),
        forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]) < pow2(w),
    ensures
        shifted(packed(ls, w), w, i) == packed(ls.subrange(i as int, ls.len() as int), w),
    decreases i,
{
    if i == 0 {
        assert(ls.subrange(0, ls.len() as int) =~= ls);
    } else {
        let j = (i - 1) as nat;
        lemma_shifted_packed(ls, w, j);
        let tail = ls.subrange(j as int, ls.len() as int);
        let rest = ls.subrange(i as int, ls.len() as int);
        assert(tail.drop_first() =~= rest);
        assert(tail[0] == ls[j as int]);
        lemma_pow2_pos(w);
        assert(packed(tail, w) == packed(rest, w) * pow2(w) + ls[j as int]) by (nonlinear_arith)
            requires packed(tail, w) == ls[j as int] as nat + pow2(w) * packed(rest, w);
        lemma_fundamental_div_mod_converse(packed(tail, w) as int, pow2(w) as int, packed(rest, w) as int, ls[j as int] as int);
    }
}

/// Slot `i` of labels below `2^w` packed is label `i`.
proof fn lemma_slot_packed(ls: Seq<u16>, w: nat, i: nat)
    requires
        w > 0,
        i < ls.len(),
        forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]) < pow2(w),
    ensures
        slot(packed(ls, w), w, i) == ls[i as int],
{
    lemma_shifted_packed(ls, w, i);
    let tail = ls.subrange(i as int, ls.len() as int);
    let rest = tail.drop_first();
    assert(tail[0] == ls[i as int]);
    lemma_pow2_pos(w);
    assert(packed(tail, w) == packed(rest, w) * pow2(w) + ls[i as int]) by (nonlinear_arith)
        requires packed(tail, w) == ls[i as int] as nat + pow2(w) * packed(rest, w);
    lemma_fundamental_div_mod_converse(packed(tail, w) as int, pow2(w) as int, packed(rest, w) as int, ls[i as int] as int);
}

/// `pack`'s word for labels that fit keeps them.
proof fn lemma_word(ls: Seq<u16>, word: u64)
    requires
        1 <= ls.len() <= MOST_INLINE,
        forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]) < pow2(width(ls.len())),
        word == 2 * ls.len() + 16 * packed(ls, width(ls.len())),
    ensures
        is_inline(word),
        unpacked(word) == ls,
{
    let n = ls.len();
    let w = width(n);
    let p = packed(ls, w);
    lemma_width(n);
    lemma_fundamental_div_mod_converse(word as int, 2, (n + 8 * p) as int, 0);
    lemma_fundamental_div_mod_converse((n + 8 * p) as int, 8, p as int, n as int);
    lemma_fundamental_div_mod_converse(word as int, 16, p as int, (2 * n) as int);
    assert(count_of(word) == n);
    assert forall|i: int| 0 <= i < n implies #[trigger] unpacked(word)[i] == ls[i] by {
        lemma_slot_packed(ls, w, i as nat);
        assert(ls[i] < 0x10000);
    }
    assert(unpacked(word) =~= ls);
}

/// The labels an inline word keeps fit its slots.
pub(in crate::graph) proof fn lemma_word_fits(word: u64)
    requires
        is_inline(word),
    ensures
        fits(unpacked(word)),
{
    let n = count_of(word);
    let ls = unpacked(word);
    if n > 0 {
        lemma_width(n);
        let w = width(n);
        lemma_pow2_pos(w);
        assert forall|i: int| 0 <= i < n implies (#[trigger] ls[i]) < pow2(w) by {
            let x = slot((word / 16) as nat, w, i as nat);
            assert(x < pow2(w));
            assert(ls[i] == x % 0x10000);
            if w < 16 {
                assert(x % 0x10000 <= x) by (nonlinear_arith) requires x >= 0;
            } else {
                lemma2_to64();
                if w > 16 {
                    lemma_pow2_strictly_increases(16, w);
                }
            }
        }
    }
}

/// Labels that fit, packed, make a word below `2^56` that keeps them.
proof fn lemma_packed_word(ns: Seq<u16>, w: nat, acc: nat)
    requires
        1 <= ns.len() <= MOST_INLINE,
        w == width(ns.len()),
        w * ns.len() <= 52,
        acc == packed(ns, w),
        forall|j: int| 0 <= j < ns.len() ==> (#[trigger] ns[j]) < pow2(w),
    ensures
        2 * ns.len() + 16 * acc < 0x100_0000_0000_0000,
        is_inline((2 * ns.len() + 16 * acc) as u64),
        unpacked((2 * ns.len() + 16 * acc) as u64) == ns,
        fits(ns),
{
    let n = ns.len();
    lemma_packed_bound(ns, w);
    lemma2_to64();
    lemma2_to64_rest();
    assert(pow2(w * n) <= pow2(52)) by {
        if w * n < 52 {
            lemma_pow2_strictly_increases(w * n, 52);
        }
    }
    assert(pow2(52) == 0x10_0000_0000_0000);
    assert(acc < 0x10_0000_0000_0000);
    assert(2 * n + 16 * acc < 0x100_0000_0000_0000);
    lemma_word(ns, (2 * n + 16 * acc) as u64);
}

/// Labels that fit still fit with one taken out: fewer slots are as wide or wider.
pub(in crate::graph) proof fn lemma_fits_fewer(ls: Seq<u16>, i: int)
    requires
        fits(ls),
        0 <= i < ls.len(),
    ensures
        fits(ls.remove(i)),
{
    let n = ls.len();
    let rest = ls.remove(i);
    if n > 1 {
        lemma_div_is_ordered_by_denominator(52, (n - 1) as int, n as int);
        assert(width((n - 1) as nat) >= width(n));
        if width((n - 1) as nat) > width(n) {
            lemma_pow2_strictly_increases(width(n), width((n - 1) as nat));
        }
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]) < pow2(width(rest.len())) by {
            if j < i {
                assert(rest[j] == ls[j]);
            } else {
                assert(rest[j] == ls[j + 1]);
            }
        }
    }
}

} // verus!

/// The labels an inline `word` keeps, pushed onto `out` in its order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        is_inline(word),
    ensures
        label_numbers(final(out)@) == label_numbers(old(out)@) + unpacked(word),
))]
pub(super) fn unpack(word: u64, out: &mut Vec<NodeLabel>) {
    let n = (word >> 1) & 7;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(n == (word / 2) % 8) by (bit_vector)
            requires n == (word >> 1) & 7;
    }
    if n == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(unpacked(word) =~= Seq::<u16>::empty());
            assert(label_numbers(out@) + unpacked(word) =~= label_numbers(out@));
        }
        return;
    }
    let w = SLOT_BITS / n;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        lemma_width(n as nat);
        assert(w == width(n as nat));
        lemma_pow2_strictly_increases(w as nat, 64);
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_pos(w as nat);
        lemma_u64_shl_is_mul(1, w);
        let ghost start = label_numbers(out@);
        let ghost all = (word / 16) as nat;
    }
    let pw = 1u64 << w;
    let mut x = word >> 4;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(x == word / 16) by (bit_vector)
            requires x == word >> 4;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == count_of(word),
            w == width(n as nat),
            pw == pow2(w as nat),
            pw > 0,
            all == (word / 16) as nat,
            i <= n,
            x == shifted(all, w as nat, i as nat),
            label_numbers(out@) == start + unpacked(word).subrange(0, i as int),
        decreases n - i,
    ))]
    while i < n {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(slot(all, w as nat, i as nat) == x % pw);
            let ghost k = count_of(word);
            assert(k == n as nat);
            assert(0 <= i < k);
            assert(unpacked(word)[i as int] == (slot(all, width(k), i as nat) % 0x10000) as u16);
            assert(unpacked(word)[i as int] == (x % pw % 0x10000) as u16);
            assert(shifted(all, w as nat, (i + 1) as nat) == shifted(all, w as nat, i as nat) / pow2(w as nat));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = out@;
        }
        let (low, high) = split(x, w, pw);
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "a remainder of 0x10000 fits a u16; Verus has no `u16::try_from`"
        )]
        let label = NodeLabel::new((low % 0x10000) as u16);
        out.push(label);
        x = high;
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(label_numbers(out@) =~= label_numbers(was).push(label.number()));
            assert(label_numbers(out@) =~= start + unpacked(word).subrange(0, i as int));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(unpacked(word).subrange(0, n as int) =~= unpacked(word));
    }
}

/// The inline word that keeps `ls`, in its order, if they fit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(word) ==> is_inline(word) && unpacked(word) == label_numbers(ls@) && word < 0x100_0000_0000_0000,
        r is None <==> !fits(label_numbers(ls@)),
))]
pub(super) fn pack(ls: &[NodeLabel]) -> Option<u64> {
    let n = ls.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ns = label_numbers(ls@);
    }
    if n == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(unpacked(0) =~= ns);
        }
        return Some(0);
    }
    if n > MOST_INLINE {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ns.len() == n);
    }
    #[expect(
        clippy::as_conversions,
        reason = "at most MOST_INLINE; Verus has no `u64::try_from`"
    )]
    let count = n as u64;
    let w = SLOT_BITS / count;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        lemma_width(n as nat);
        assert(w == width(n as nat));
        lemma_pow2_strictly_increases(w as nat, 64);
        lemma2_to64();
        lemma2_to64_rest();
        lemma_u64_shl_is_mul(1, w);
    }
    let pw = 1u64 << w;
    let mut acc: u64 = 0;
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= n <= MOST_INLINE,
            n == ns.len(),
            ns == label_numbers(ls@),
            w == width(n as nat),
            7 <= w <= 52,
            w * n <= 52,
            pw == pow2(w as nat),
            i <= n,
            acc == packed(ns.subrange(i as int, n as int), w as nat),
            forall|j: int| i <= j < n ==> (#[trigger] ns[j]) < pw,
        decreases i,
    ))]
    while i > 0 {
        let l = u64::from(ls.get(i - 1)?.id());
        if l >= pw {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ns[i - 1] >= pow2(width(ns.len())));
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = ns.subrange(i as int, n as int);
            assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]) < pow2(w as nat) by {
                assert(rest[j] == ns[i + j]);
            }
            lemma_packed_bound(rest, w as nat);
            lemma_pow2_adds((w * rest.len()) as nat, w as nat);
            assert(w * rest.len() + w <= w * n) by (nonlinear_arith)
                requires rest.len() < n, 0 <= w;
            lemma_pow2_strictly_increases((w * rest.len() + w) as nat, 64);
            assert(acc * pw + l < pow2((w * rest.len() + w) as nat)) by (nonlinear_arith)
                requires acc < pow2((w * rest.len()) as nat), l < pw,
                    pow2((w * rest.len() + w) as nat) == pow2((w * rest.len()) as nat) * pw;
            let more = ns.subrange(i - 1, n as int);
            assert(more.drop_first() =~= rest);
            assert(more[0] == ns[i - 1]);
            assert(packed(more, w as nat) == more[0] as nat + pow2(w as nat) * packed(rest, w as nat));
            assert(acc * pw + l == l + pw * acc) by (nonlinear_arith);
            lemma2_to64();
        lemma2_to64_rest();
            assert(acc * pw + l < 0x1_0000_0000_0000_0000);
            assert(acc * pw <= acc * pw + l);
        }
        acc = acc * pw + l;
        i -= 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ns.subrange(0, n as int) =~= ns);
        lemma_packed_word(ns, w as nat, acc as nat);
    }
    Some(2 * count + 16 * acc)
}

/// `x`'s lowest slot of `w` bits and the slots above it, by mask and shift rather than by
/// division: a division costs the Internet Computer ten instructions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        w < 64,
        pw == pow2(w as nat),
    ensures
        r.0 == x % pw,
        r.1 == x / pw,
))]
fn split(x: u64, w: u64, pw: u64) -> (u64, u64) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_pow2_pos(w as nat);
        lemma_u64_low_bits_mask_is_mod(x, w as nat);
        lemma_u64_shr_is_div(x, w);
        assert(low_bits_mask(w as nat) == pw - 1);
    }
    (x & (pw - 1), x >> w)
}

/// Whether an inline `word` keeps `label`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        is_inline(word),
    ensures
        r == unpacked(word).contains(label.number()),
))]
pub(super) fn has(word: u64, label: NodeLabel) -> bool {
    let count = (word >> 1) & 7;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(count == (word / 2) % 8) by (bit_vector)
            requires count == (word >> 1) & 7;
    }
    if count == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(unpacked(word) =~= Seq::<u16>::empty());
        }
        return false;
    }
    let bits = SLOT_BITS / count;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        lemma_width(count as nat);
        assert(bits == width(count as nat));
        lemma_pow2_strictly_increases(bits as nat, 64);
        lemma2_to64();
        lemma2_to64_rest();
        lemma_pow2_pos(bits as nat);
        lemma_u64_shl_is_mul(1, bits);
        let ghost all = (word / 16) as nat;
    }
    let pw = 1u64 << bits;
    let sought = u64::from(label.id());
    let mut rest = word >> 4;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rest == word / 16) by (bit_vector)
            requires rest == word >> 4;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count == count_of(word),
            bits == width(count as nat),
            pw == pow2(bits as nat),
            pw > 0,
            all == (word / 16) as nat,
            sought == label.number(),
            i <= count,
            rest == shifted(all, bits as nat, i as nat),
            forall|j: int| 0 <= j < i ==> unpacked(word)[j] != label.number(),
        decreases count - i,
    ))]
    while i < count {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(slot(all, bits as nat, i as nat) == rest % pw);
            assert(unpacked(word)[i as int] == (rest % pw % 0x10000) as u16);
            assert(shifted(all, bits as nat, (i + 1) as nat) == shifted(all, bits as nat, i as nat) / pow2(bits as nat));
        }
        let (low, high) = split(rest, bits, pw);
        if low % 0x10000 == sought {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(unpacked(word)[i as int] == label.number());
            }
            return true;
        }
        rest = high;
        i += 1;
    }
    false
}
