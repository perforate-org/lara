//! Searches of a bucket by its stored words alone, without decoding a slot: how many entries to a
//! node a run of positions holds, and which of them is the `k`-th. These are the rank and the
//! selection that pair an edge's halves (`bucket::rank`), computed.
//!
//! A bucket is read a window at a time, and the answers carry from one window to the next:
//! [`count_word`] adds a window's entries to the count so far, and [`nth_word`] finds the entry
//! in the window or tells how many are still to skip after it. Both are proved by Verus for every
//! window (`lemma_count_add` makes the windows' answers the whole bucket's), and
//! `lemma_rank_counts` ties them to the model: the rank of an entry is the count of entries to
//! its node before it, and the entry `nth_word` finds for `skip` is the one of that rank.
//!
//! Trusted: that a window's bytes are its slots in order, `word_in` (a definition of
//! `quad_word`), and [`quad_count`] on `wasm32` with `simd128`, a vector compare of four slots
//! whose contract the scalar version, proved, shares.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{Span, Window, scan};
use crate::bucket::descriptor::{Descriptor, Slot};
use crate::bucket::rank::word_of;
#[cfg(verus_keep_ghost)]
use crate::bucket::rank::{Entry, ids_to, rank, slot_word, slot_words};
use crate::id::{NodeId, Position};
use crate::input::Order;
use crate::store::memory::Memory;
use crate::store::page_store::Pages;
use core::ops::ControlFlow;

/// Live edges to `target` among positions `low..high`, counted by their stored words alone
/// ([`count_word`], a window at a time).
pub(crate) fn count_to<M: Memory>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    (low, high): (u32, u32),
    target: NodeId,
) -> u32 {
    let word = Slot::Live(target).word();
    let mut count = 0;
    let span = Span::new(low, high.min(d.stored()), Order::Ascending);
    scan(d, view, span, Window::Page.slots(), |_, bytes| {
        count += count_word(bytes.as_chunks::<4>().0, word);
        ControlFlow::<()>::Continue(())
    });
    u32::try_from(count).unwrap_or(u32::MAX)
}

/// The position of the live edge to `target` that `skip` others to it precede among positions
/// `low..high`, found by the stored words alone ([`nth_word`], a window at a time).
pub(crate) fn nth_to<M: Memory>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    (low, high): (u32, u32),
    target: NodeId,
    mut skip: u32,
) -> Option<Position> {
    let word = Slot::Live(target).word();
    let span = Span::new(low, high.min(d.stored()), Order::Ascending);
    scan(d, view, span, Window::Page.slots(), |first, bytes| {
        let (quads, rest) = bytes.as_chunks::<16>();
        match nth_word(quads, rest.as_chunks::<4>().0, word, skip) {
            Ok(i) => ControlFlow::Break(Position::new(
                first.wrapping_add(u32::try_from(i).unwrap_or(u32::MAX)),
            )),
            Err(left) => {
                skip = left;
                ControlFlow::Continue(())
            }
        }
    })
}

#[cfg(verus_keep_ghost)]
verus! {

/// Words equal to `t` in `w`.
pub(crate) open spec fn count(w: Seq<u32>, t: u32) -> nat
    decreases w.len(),
{
    if w.len() == 0 {
        0
    } else {
        count(w.drop_last(), t) + if w.last() == t { 1nat } else { 0nat }
    }
}

/// The stored words of a bucket the model reads.
pub(crate) open spec fn words(s: Seq<Entry>) -> Seq<u32> {
    s.map_values(|e: Entry| e.word)
}

proof fn lemma_count_push(w: Seq<u32>, t: u32, x: u32)
    ensures
        count(w.push(x), t) == count(w, t) + if x == t { 1nat } else { 0nat },
{
    assert(w.push(x).drop_last() =~= w);
}

/// Counts add up over windows.
pub(crate) proof fn lemma_count_add(a: Seq<u32>, b: Seq<u32>, t: u32)
    ensures
        count(a + b, t) == count(a, t) + count(b, t),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_count_add(a, b.drop_last(), t);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

proof fn lemma_count_bound(w: Seq<u32>, t: u32)
    ensures
        count(w, t) <= w.len(),
    decreases w.len(),
{
    if w.len() > 0 {
        lemma_count_bound(w.drop_last(), t);
    }
}

/// The entries to `t` are as many as the words equal to `t`.
pub(crate) proof fn lemma_ids_to_count(s: Seq<Entry>, t: u32)
    ensures
        ids_to(s, t).len() == count(words(s), t),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ids_to_count(s.drop_last(), t);
        assert(words(s).drop_last() =~= words(s.drop_last()));
    }
}

/// The rank of the entry at `i` is the count of words equal to its own before it: what
/// [`count_word`] computes over positions `0..i`, and what [`nth_word`] finds an entry by.
pub(crate) proof fn lemma_rank_counts(s: Seq<Entry>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        rank(s, i) == count(words(s).take(i), s[i].word),
{
    lemma_ids_to_count(s.take(i), s[i].word);
    assert(words(s.take(i)) =~= words(s).take(i));
}

} // verus!

/// The words in `slots` equal to `target`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == count(slot_words(slots@), target),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
#[inline]
fn count_word(slots: &[[u8; 4]], target: u32) -> usize {
    let mut n: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= slots@.len(),
            n == count(slot_words(slots@).take(i as int), target),
            n <= i,
        decreases slots@.len() - i,
    ))]
    while i < slots.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = slot_words(slots@);
            assert(w.take(i + 1) =~= w.take(i as int).push(w[i as int]));
            lemma_count_push(w.take(i as int), target, w[i as int]);
        }
        if word_of(slots[i]) == target {
            n += 1;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(slot_words(slots@).take(i as int) =~= slot_words(slots@));
    }
    n
}

#[cfg(verus_keep_ghost)]
verus! {

/// The word of the `k`-th slot of four slots' bytes `q`, as [`slot_word`] reads it.
pub(crate) uninterp spec fn quad_word(q: [u8; 16], k: int) -> u32;

/// The words of four slots' bytes `q`.
pub(crate) open spec fn quad_words(q: [u8; 16]) -> Seq<u32> {
    seq![quad_word(q, 0), quad_word(q, 1), quad_word(q, 2), quad_word(q, 3)]
}

/// The words of quads `s`, in order.
pub(crate) open spec fn quads_words(s: Seq<[u8; 16]>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        quads_words(s.drop_last()) + quad_words(s.last())
    }
}

proof fn lemma_quads_len(s: Seq<[u8; 16]>)
    ensures
        quads_words(s).len() == 4 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_quads_len(s.drop_last());
    }
}

proof fn lemma_quad_index(q: [u8; 16], k: int)
    requires
        0 <= k < 4,
    ensures
        quad_words(q).len() == 4,
        quad_words(q)[k] == quad_word(q, k),
{
    let w = quad_words(q);
    assert(w[0] == quad_word(q, 0));
    assert(w[1] == quad_word(q, 1));
    assert(w[2] == quad_word(q, 2));
    assert(w[3] == quad_word(q, 3));
}

proof fn lemma_quad_count(q: [u8; 16], t: u32)
    ensures
        count(quad_words(q), t) == (if quad_word(q, 0) == t { 1nat } else { 0nat }) + (if quad_word(
            q,
            1,
        ) == t { 1nat } else { 0nat }) + (if quad_word(q, 2) == t { 1nat } else { 0nat }) + (
        if quad_word(q, 3) == t { 1nat } else { 0nat }),
{
    let w = quad_words(q);
    reveal_with_fuel(count, 5);
    assert(w.drop_last().drop_last().drop_last().drop_last() =~= Seq::<u32>::empty());
    assert(w.drop_last().drop_last().drop_last().last() == quad_word(q, 0));
    assert(w.drop_last().drop_last().last() == quad_word(q, 1));
    assert(w.drop_last().last() == quad_word(q, 2));
    assert(w.last() == quad_word(q, 3));
}

} // verus!

/// The word of the `k`-th slot in `q`, four slots' bytes. Trusted: a definition of `quad_word`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        k < 4,
    ensures
        r == quad_word(*q, k as int),
))]
#[inline]
fn word_in(q: &[u8; 16], k: usize) -> u32 {
    q.as_chunks::<4>().0.get(k).map_or(0, |w| word_of(*w))
}

/// One when the `k`-th slot of `q` holds `word`.
#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        k < 4,
    ensures
        r == if quad_word(*q, k as int) == word { 1u32 } else { 0u32 },
))]
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus has no specification of `u32::from(bool)`"
)]
#[inline]
fn hit(q: &[u8; 16], k: usize, word: u32) -> u32 {
    if word_in(q, k) == word { 1 } else { 0 }
}

/// The slots of `q`, four slots' bytes, whose word is `word`.
#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == count(quad_words(*q), word),
))]
#[inline]
fn quad_count(q: &[u8; 16], word: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_quad_count(*q, word);
    }
    hit(q, 0, word) + hit(q, 1, word) + hit(q, 2, word) + hit(q, 3, word)
}

/// The slots of `q`, four slots' bytes, whose word is `word`: one vector compare. Trusted, with
/// the contract of the scalar version above.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
fn quad_count(q: &[u8; 16], word: u32) -> u32 {
    use core::arch::wasm32::{i32x4_bitmask, u8x16, u32x4_eq, u32x4_splat};
    let [
        b0,
        b1,
        b2,
        b3,
        b4,
        b5,
        b6,
        b7,
        b8,
        b9,
        b10,
        b11,
        b12,
        b13,
        b14,
        b15,
    ] = *q;
    let slots = u8x16(
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    );
    i32x4_bitmask(u32x4_eq(slots, u32x4_splat(word))).count_ones()
}

/// The quads of `quads` whose entries to `target` are all among the `skip` to pass, from the
/// first: how many, and what is left to skip after them. The quad after them, if any, holds more
/// entries to `target` than are left.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 <= quads@.len(),
        count(quads_words(quads@.take(r.0 as int)), target) + r.1 == skip,
        r.0 < quads@.len() ==> count(quad_words(quads@[r.0 as int]), target) > r.1,
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
#[inline]
fn skip_quads(quads: &[[u8; 16]], target: u32, skip: u32) -> (usize, u32) {
    let mut left = skip;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= quads@.len(),
            count(quads_words(quads@.take(j as int)), target) + left == skip,
        ensures
            j <= quads@.len(),
            count(quads_words(quads@.take(j as int)), target) + left == skip,
            j < quads@.len() ==> count(quad_words(quads@[j as int]), target) > left,
        decreases quads@.len() - j,
    ))]
    while j < quads.len() {
        let n = quad_count(&quads[j], target);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(quads@.take(j + 1).drop_last() =~= quads@.take(j as int));
            lemma_count_add(quads_words(quads@.take(j as int)), quad_words(quads@[j as int]), target);
        }
        if n > left {
            break;
        }
        left -= n;
        j += 1;
    }
    (j, left)
}

/// The slot of `q`, four slots' bytes, whose word is `target` with `skip` others before it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count(quad_words(*q), target) > skip,
    ensures
        r < 4,
        quad_words(*q)[r as int] == target,
        count(quad_words(*q).take(r as int), target) == skip,
))]
#[inline]
fn nth_in_quad(q: &[u8; 16], target: u32, skip: u32) -> usize {
    let mut left = skip;
    let mut k: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost u = quad_words(*q);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= 4,
            u == quad_words(*q),
            count(u, target) > skip,
            count(u.take(k as int), target) + left == skip,
        decreases 4 - k,
    ))]
    while k < 3 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_quad_index(*q, k as int);
            assert(u.take(k + 1) =~= u.take(k as int).push(u[k as int]));
            lemma_count_push(u.take(k as int), target, u[k as int]);
        }
        if word_in(q, k) == target {
            if left == 0 {
                return k;
            }
            left -= 1;
        }
        k += 1;
    }
    // The last: the quad holds more entries to `target` than were skipped before it.
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_quad_index(*q, 3);
        assert(u.take(4) =~= u);
        assert(u =~= u.take(3).push(u[3]));
        lemma_count_push(u.take(3), target, u[3]);
    }
    3
}

/// The slot in `slots` whose word is `target` with `skip` others before it: `Ok` with its index,
/// or `Err` with `skip` lowered by the words equal to `target` they hold.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match r {
            Ok(i) => i < slots@.len() && slot_words(slots@)[i as int] == target
                && count(slot_words(slots@).take(i as int), target) == skip,
            Err(left) => count(slot_words(slots@), target) + left == skip,
        },
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
#[inline]
fn nth_in(slots: &[[u8; 4]], target: u32, skip: u32) -> Result<usize, u32> {
    let mut left = skip;
    let mut i: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = slot_words(slots@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            w == slot_words(slots@),
            i <= slots@.len(),
            count(w.take(i as int), target) + left == skip,
        decreases slots@.len() - i,
    ))]
    while i < slots.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(w.take(i + 1) =~= w.take(i as int).push(w[i as int]));
            lemma_count_push(w.take(i as int), target, w[i as int]);
        }
        if word_of(slots[i]) == target {
            if left == 0 {
                return Ok(i);
            }
            left -= 1;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(w.take(i as int) =~= w);
    }
    Err(left)
}

/// The slot whose word is `target` with `skip` others before it, among `quads`, four slots'
/// bytes each, then `rest`: `Ok` with its index, or `Err` with `skip` lowered by the words equal
/// to `target` they hold. A quad whose entries to `target` are all skipped is passed whole by
/// one [`quad_count`] (parallel edges' counterparts 20-38 % cheaper on the IC).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * quads@.len() + rest@.len() <= usize::MAX,
    ensures
        ({
            let w = quads_words(quads@) + slot_words(rest@);
            match r {
                Ok(i) => i < w.len() && w[i as int] == target && count(w.take(i as int), target)
                    == skip,
                Err(left) => count(w, target) + left == skip,
            }
        }),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves every index in bounds"
)]
#[inline]
fn nth_word(quads: &[[u8; 16]], rest: &[[u8; 4]], target: u32, skip: u32) -> Result<usize, u32> {
    let (j, left) = skip_quads(quads, target, skip);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost q = quads_words(quads@);
        let ghost r = slot_words(rest@);
        let ghost w = q + r;
        let ghost p = quads_words(quads@.take(j as int));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_quads_prefix(quads@, j as int);
        lemma_quads_len(quads@);
        lemma_quads_len(quads@.take(j as int));
    }
    if j < quads.len() {
        let k = nth_in_quad(&quads[j], target, left);
        #[cfg(verus_keep_ghost)]
        proof! {
            let u = quad_words(quads@[j as int]);
            assert(w.subrange(4 * j, 4 * j + 4) =~= u);
            assert forall|x: int| 0 <= x < 4 * j + k implies #[trigger] w.take(4 * j + k)[x]
                == (p + u.take(k as int))[x] by {
                if x < 4 * j {
                    assert(q.take(4 * j)[x] == w[x]);
                } else {
                    assert(w.subrange(4 * j, 4 * j + 4)[x - 4 * j] == w[x]);
                }
            }
            assert(w.take(4 * j + k) =~= p + u.take(k as int));
            assert(w.subrange(4 * j, 4 * j + 4)[k as int] == w[4 * j + k]);
            lemma_count_add(p, u.take(k as int), target);
        }
        return Ok(4 * j + k);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(quads@.take(j as int) =~= quads@);
        lemma_count_add(q, r, target);
    }
    match nth_in(rest, target, left) {
        Ok(i) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(w.take(4 * j + i) =~= q + r.take(i as int));
                lemma_count_add(q, r.take(i as int), target);
                assert(w[4 * j + i] == r[i as int]);
            }
            Ok(4 * j + i)
        }
        Err(left) => Err(left),
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Quads' words add up.
proof fn lemma_quads_add(a: Seq<[u8; 16]>, b: Seq<[u8; 16]>)
    ensures
        quads_words(a + b) == quads_words(a) + quads_words(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(quads_words(a) + quads_words(b) =~= quads_words(a));
    } else {
        lemma_quads_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(quads_words(a) + (quads_words(b.drop_last()) + quad_words(b.last())) =~= (
        quads_words(a) + quads_words(b.drop_last())) + quad_words(b.last()));
    }
}

/// The words of the first `j` quads come first, then the `j`-th quad's.
proof fn lemma_quads_prefix(s: Seq<[u8; 16]>, j: int)
    requires
        0 <= j <= s.len(),
    ensures
        quads_words(s).take(4 * j) == quads_words(s.take(j)),
        j < s.len() ==> quads_words(s).subrange(4 * j, 4 * j + 4) == quad_words(s[j]),
{
    lemma_quads_len(s.take(j));
    assert(s =~= s.take(j) + s.skip(j));
    lemma_quads_add(s.take(j), s.skip(j));
    assert(quads_words(s).take(4 * j) =~= quads_words(s.take(j)));
    if j < s.len() {
        let t = s.skip(j);
        assert(t =~= seq![s[j]] + t.skip(1));
        lemma_quads_add(seq![s[j]], t.skip(1));
        assert(seq![s[j]].drop_last() =~= Seq::<[u8; 16]>::empty());
        reveal_with_fuel(quads_words, 2);
        assert(Seq::<u32>::empty() + quad_words(s[j]) =~= quad_words(s[j]));
        assert(quads_words(seq![s[j]]) =~= quad_words(s[j]));
        assert(quads_words(s).subrange(4 * j, 4 * j + 4) =~= quad_words(s[j]));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    /// Every sequence of up to nine words over {hole, target, other}, every skip: the answers
    /// are those of a plain search.
    #[test]
    fn counts_and_selections_are_a_plain_search() {
        let (target, other) = (7, 9);
        for len in 0..=9u32 {
            for code in 0..3u32.pow(len) {
                let words: Vec<u32> = (0..len)
                    .map(|i| match code / 3u32.pow(i) % 3 {
                        0 => 0,
                        1 => target,
                        _ => other,
                    })
                    .collect();
                let slots: Vec<[u8; 4]> = words.iter().map(|w| w.to_le_bytes()).collect();
                let hits: Vec<usize> = (0..)
                    .zip(&words)
                    .filter(|&(_, &w)| w == target)
                    .map(|(i, _)| i)
                    .collect();
                assert_eq!(count_word(&slots, target), hits.len(), "{words:?}");
                for skip in 0..=len {
                    let want = hits
                        .get(usize::try_from(skip).unwrap_or(usize::MAX))
                        .copied()
                        .ok_or_else(|| skip - u32::try_from(hits.len()).unwrap_or(0));
                    let (quads, rest) = slots.as_flattened().as_chunks::<16>();
                    assert_eq!(
                        nth_word(quads, rest.as_chunks::<4>().0, target, skip),
                        want,
                        "{words:?} skip {skip}"
                    );
                }
            }
        }
    }
}
