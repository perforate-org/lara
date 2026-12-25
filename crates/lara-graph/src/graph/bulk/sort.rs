//! Sorting the halves of the edges to load: halves already in order stay as they are; others
//! spread by the high bits of their node into groups that fit in the cache (an MSD radix pass),
//! and each group then sorts by stable counting passes, from the lowest bits up, on the other
//! end and then on the node above the key's rank (an LSD radix sort). A pass counts by 8 bits in
//! a small group and by up to 11 in others, and only by bits that some half has.
//!
//! # Proof
//!
//! Checked by Verus: each stable pass stacks its digit above the order the halves had (`stacked`),
//! so the passes of a group leave it rising by the node, the rank and the other end (`full`),
//! and the groups follow one another by the high bits of the node. The halves come out in order
//! without a check at run time.

mod digit;
mod few;
mod numbers;
mod shape;
mod source;
mod spread;

use super::Half;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::record::rank;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
pub(super) use digit::two;
use digit::{Digit, Item, Word};
#[cfg(verus_keep_ghost)]
use digit::{Numbered, Order, lemma_upto_bound, lemma_upto_step, upto, value_of};
pub(super) use numbers::Groups;
#[cfg(verus_keep_ghost)]
pub(super) use numbers::ascending;
use shape::Shape;
pub(super) use shape::bits_of;
#[cfg(verus_keep_ghost)]
pub(super) use source::Listed;
pub(super) use source::Source;
use spread::{Side, spread};
#[cfg(verus_keep_ghost)]
pub(super) use spread::{lemma_kept, lemma_lex};
#[cfg(verus_keep_ghost)]
use spread::{lemma_stacked, rising, run_start, runs_of, sorted_by, spread_by, stacked};

/// The most halves sorted by insertion: more are counted by their digits, which costs as much
/// for a few as for these.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SMALL: usize = 32;

/// The halves of a group from which on a pass counts by up to 11 bits: fewer halves than counts
/// would pay more for the counts than another pass costs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LARGE: usize = 1024;

/// `halves` in order: by node, the rank of the key, then the other end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@.to_multiset() == halves@.to_multiset() && in_order(seen_all(r@)),
))]
pub(super) fn sorted_halves(halves: Vec<Half>) -> Vec<Half> {
    if in_order_all(&halves) {
        return halves;
    }
    let shape = Shape::of(&halves);
    #[cfg(verus_keep_ghost)]
    proof! {
        shape.lemma_fine();
    }
    let mut grouped = Vec::new();
    let ends = spread(halves.as_slice(), shape.groups(), &mut grouped);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept(halves@, grouped@, |h: Half| shape.holds(h));
        assert forall|k: int| 0 <= k < grouped@.len() implies shape.holds(#[trigger] grouped@[k]) by {
            assert((|h: Half| shape.holds(h))(grouped@[k]));
        }
    }
    let mut buffer = halves;
    sort_groups(&mut grouped, &mut buffer, &ends, shape);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_full_in_order(grouped@);
    }
    grouped
}

/// `halves` with each group of them, which ends at the next of `ends`, sorted in place, `buffer`
/// a buffer as long.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        shape.wf(),
        forall|k: int| 0 <= k < old(halves)@.len() ==> shape.holds(#[trigger] old(halves)@[k]),
        old(buffer)@.len() == old(halves)@.len(),
        runs_of(old(halves)@, shape.grouped_by(), ends@),
        rising(ends@),
        ends@.len() == 0 ==> old(halves)@.len() == 0,
        ends@.len() > 0 ==> ends@[ends@.len() - 1] == old(halves)@.len(),
    ensures
        final(halves)@.to_multiset() == old(halves)@.to_multiset(),
        sorted_by(final(halves)@, |h: Half| full(h)),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn sort_groups(halves: &mut [Half], buffer: &mut [Half], ends: &[usize], shape: Shape) {
    let mut counts = Vec::new();
    let mut lo: usize = 0;
    let mut g: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = halves@;
        let ghost coarse = shape.grouped_by();
    }
    // Bound: slice: the groups' ends.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            g <= ends@.len(),
            lo <= halves@.len() == all.len(),
            buffer@.len() == all.len(),
            lo == run_start(ends@, g as int),
            rising(ends@),
            ends@.len() > 0 ==> ends@[ends@.len() - 1] == all.len(),
            shape.wf(),
            coarse == shape.grouped_by(),
            runs_of(all, coarse, ends@),
            halves@.to_multiset() == all.to_multiset(),
            forall|k: int| 0 <= k < halves@.len() ==> shape.holds(#[trigger] halves@[k]),
            forall|k: int| lo <= k < all.len() ==> #[trigger] halves@[k] == all[k],
            done(halves@, lo as int, coarse, g as int),
        decreases ends@.len() - g,
    ))]
    while g < ends.len() {
        let hi = ends[g];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = halves@;
            assert(ends@[g as int] <= ends@[ends@.len() - 1]);
            assert(lo <= hi);
            assert forall|k: int| lo <= k < hi implies #[trigger] value_of(was[k], coarse) == g as int by {
                assert(was[k] == all[k]);
                assert(value_of(all[k], coarse) == g);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g as int));
        sort_run(halves, buffer, (lo, hi), &mut counts, shape);
        #[cfg(verus_keep_ghost)]
        proof! {
            let (part, a) = (was.subrange(lo as int, hi as int), halves@.subrange(lo as int, hi as int));
            let has = |h: Half| shape.holds(h) && value_of(h, coarse) == g as int;
            assert forall|k: int| 0 <= k < part.len() implies #[trigger] has(part[k]) by {
                assert(part[k] == was[lo + k]);
            }
            lemma_kept(part, a, has);
            assert forall|k: int| 0 <= k < a.len() implies #[trigger] value_of(a[k], coarse) == g as int by {
                assert(has(a[k]));
            }
            lemma_put(was, halves@, lo as int, hi as int);
            assert forall|k: int| 0 <= k < halves@.len() implies shape.holds(#[trigger] halves@[k]) by {
                if lo <= k < hi {
                    assert(has(a[k - lo]));
                } else {
                    assert(halves@[k] == was[k]);
                }
            }
            lemma_done_group(was, halves@, a, lo as int, hi as int, shape, g as int);
            assert forall|k: int| hi <= k < all.len() implies #[trigger] halves@[k] == all[k] by {
                assert(halves@[k] == was[k]);
            }
        }
        lo = hi;
        g += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(lo == all.len());
        assert forall|p: int, q: int| #![trigger halves@[p], halves@[q]] 0 <= p <= q < halves@.len()
            implies (|h: Half| full(h))(halves@[p]) <= (|h: Half| full(h))(halves@[q]) by {
            assert(full(halves@[p]) <= full(halves@[q]));
        }
    }
}

/// The halves from `run.0` up to `run.1`, all of one group, sorted in place, `buffer` a buffer as
/// long as `halves`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g): Ghost<int>
    requires
        shape.wf(),
        run.0 <= run.1 <= old(halves)@.len(),
        old(buffer)@.len() == old(halves)@.len(),
        forall|k: int| 0 <= k < old(halves)@.len() ==> shape.holds(#[trigger] old(halves)@[k]),
        forall|k: int| run.0 <= k < run.1 ==> #[trigger] value_of(old(halves)@[k], shape.grouped_by()) == g,
    ensures
        final(buffer)@.len() == old(buffer)@.len(),
        final(halves)@.len() == old(halves)@.len(),
        final(halves)@ == old(halves)@.take(run.0 as int) + final(halves)@.subrange(run.0 as int, run.1 as int)
            + old(halves)@.skip(run.1 as int),
        final(halves)@.subrange(run.0 as int, run.1 as int).to_multiset()
            == old(halves)@.subrange(run.0 as int, run.1 as int).to_multiset(),
        sorted_by(final(halves)@.subrange(run.0 as int, run.1 as int), |h: Half| full(h)),
))]
fn sort_run(
    halves: &mut [Half],
    buffer: &mut [Half],
    run: (usize, usize),
    counts: &mut Vec<usize>,
    shape: Shape,
) {
    let (lo, hi) = run;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = halves@;
    }
    let (_, from) = halves.split_at_mut(lo);
    let (group, _) = from.split_at_mut(hi - lo);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(group@ =~= was.subrange(lo as int, hi as int));
    }
    if hi - lo <= SMALL {
        few::sort_few(group);
    } else {
        let (_, from) = buffer.split_at_mut(lo);
        let (spare, _) = from.split_at_mut(hi - lo);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g));
        sort_group(group, spare, counts, shape);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost made = group@;
        vstd::seq_lib::to_multiset_len(made);
        vstd::seq_lib::to_multiset_len(was.subrange(lo as int, hi as int));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(halves@ =~= was.take(lo as int) + made + was.skip(hi as int));
        assert(halves@.subrange(lo as int, hi as int) =~= made);
    }
}

/// `a`, the halves of a group, sorted by the node, the key's rank and the other end, `b` a buffer
/// as long.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(g): Ghost<int>
    requires
        shape.wf(),
        old(b)@.len() == old(a)@.len(),
        forall|k: int| 0 <= k < old(a)@.len() ==> shape.holds(#[trigger] old(a)@[k]),
        forall|k: int| 0 <= k < old(a)@.len() ==> #[trigger] value_of(old(a)@[k], shape.grouped_by()) == g,
    ensures
        final(a)@.len() == old(a)@.len(),
        final(b)@.len() == old(b)@.len(),
        final(a)@.to_multiset() == old(a)@.to_multiset(),
        sorted_by(final(a)@, |h: Half| full(h)),
))]
fn sort_group(a: &mut [Half], b: &mut [Half], counts: &mut Vec<usize>, shape: Shape) {
    let widest = if a.len() < LARGE { 8 } else { 11 };
    let (place, within) = shape.within();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = a@;
        let ghost none = |h: Half| 0int;
        let ghost by_other = upto(Word::Other, shape.other_bits(), none, 1);
        shape.lemma_fine();
        assert forall|h: Half| 0 <= #[trigger] by_other(h) < two(shape.other_bits()) by {
            lemma_upto_bound(h, Word::Other, shape.other_bits(), none, 1);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(none), Ghost(1int));
    let side = sort_word(
        a,
        b,
        counts,
        (Word::Other, shape.other(), widest),
        Side::Here,
    );
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(by_other), Ghost(two(shape.other_bits())));
    let side = sort_word(a, b, counts, (place, within, widest), side);
    if matches!(side, Side::There) {
        a.copy_from_slice(b);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let has = |h: Half| shape.holds(h) && value_of(h, shape.grouped_by()) == g;
        assert forall|k: int| 0 <= k < was.len() implies #[trigger] has(was[k]) by {
            assert(shape.holds(was[k]) && value_of(was[k], shape.grouped_by()) == g);
        }
        lemma_kept(was, a@, has);
        assert forall|k: int| 0 <= k < a@.len() implies shape.holds(#[trigger] a@[k]) && value_of(a@[k], shape.grouped_by()) == g by {
            assert(has(a@[k]));
        }
        lemma_group(a@, shape, g);
    }
}

/// The halves at `side`, of `a` when here and of `b` when there, sorted stably by the lowest bits
/// of a word: `by` is the word, how many bits, and the most a pass counts by. Returns where they
/// end up; the other slice is a buffer. Halves that rise by `base`, below `bound`, then rise by
/// the bits and then by `base`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(base): Ghost<Order<T>>, Ghost(bound): Ghost<int>
    requires
        old(b)@.len() == old(a)@.len(),
        by.0.fine(),
        by.1 <= 64,
        1 <= by.2 <= 11,
        sorted_by(on(side, old(a)@, old(b)@), base),
        forall|h: T| 0 <= #[trigger] base(h) < bound,
    ensures
        final(a)@.len() == old(a)@.len(),
        final(b)@.len() == old(b)@.len(),
        on(r, final(a)@, final(b)@).to_multiset() == on(side, old(a)@, old(b)@).to_multiset(),
        sorted_by(on(r, final(a)@, final(b)@), upto(by.0, by.1 as int, base, bound)),
))]
fn sort_word<T: Item>(
    a: &mut [T],
    b: &mut [T],
    counts: &mut Vec<usize>,
    by: (Word, u32, u32),
    side: Side,
) -> Side {
    let (word, total, widest) = by;
    let mut side = side;
    let mut low: u32 = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = on(side, a@, b@);
        lemma_upto_none(was, word, base, bound);
    }
    let width = width_for(total, widest);
    // Bound: constant: a word has at most 64 bits.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= total <= 64,
            word.fine(),
            1 <= width <= 11,
            a@.len() == b@.len() == was.len(),
            on(side, a@, b@).to_multiset() == was.to_multiset(),
            sorted_by(on(side, a@, b@), upto(word, low as int, base, bound)),
            forall|h: T| 0 <= #[trigger] base(h) < bound,
        decreases total - low,
    ))]
    while low < total {
        let bits = if total - low < width {
            total - low
        } else {
            width
        };
        let digit = Digit { word, low, bits };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost key = upto(word, low as int, base, bound);
            let ghost over = two(low as int) * bound;
            assert forall|h: T| 0 <= #[trigger] key(h) < over by {
                assert(0 <= base(h) < bound);
                lemma_upto_bound(h, word, low as int, base, bound);
            }
        }
        side = match side {
            Side::Here => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(key));
                spread::pass(a, b, digit, counts)
            }
            Side::There => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(key));
                let moved = spread::pass(b, a, digit, counts);
                match moved {
                    Side::Here => Side::There,
                    Side::There => Side::Here,
                }
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = on(side, a@, b@);
            vstd::seq_lib::to_multiset_len(now);
            vstd::seq_lib::to_multiset_len(was);
            assert(spread_by(now, digit, key));
            lemma_stacked(now, digit, key, over);
            assert forall|k: int| 0 <= k < now.len() implies
                #[trigger] stacked(digit, key, over)(now[k]) == upto(word, low + bits, base, bound)(now[k]) by {
                lemma_upto_step(now[k], digit, base, bound);
            }
            lemma_same_key(now, stacked(digit, key, over), upto(word, low + bits, base, bound));
        }
        low += bits;
    }
    side
}

/// The bits each pass over `total` of them counts by, so that no more passes are made than with
/// `widest` each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        total <= 64,
        1 <= widest <= 11,
    ensures
        1 <= r <= widest,
))]
const fn width_for(total: u32, widest: u32) -> u32 {
    if total <= widest {
        return widest;
    }
    let passes = (total - 1) / widest + 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1 <= passes <= 64 && passes * widest >= total) by (nonlinear_arith)
            requires
                passes == (total - 1) as int / widest as int + 1,
                widest < total <= 64,
                1 <= widest <= 11;
        assert(1 <= (total - 1) as int / passes as int + 1 <= widest) by (nonlinear_arith)
            requires
                1 <= passes,
                1 <= total <= passes * widest;
    }
    (total - 1) / passes + 1
}

#[cfg(verus_keep_ghost)]
verus! {

/// The slice at `side`.
spec fn on<T: Item>(side: Side, a: Seq<T>, b: Seq<T>) -> Seq<T> {
    match side {
        Side::Here => a,
        Side::There => b,
    }
}

/// Halves that rise by `base` rise by none of the bits of a word above it.
proof fn lemma_upto_none<T: Item>(s: Seq<T>, word: Word, base: Order<T>, bound: int)
    requires
        sorted_by(s, base),
    ensures
        sorted_by(s, upto(word, 0, base, bound)),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] base(s[k]) == upto(word, 0, base, bound)(s[k]) by {
        assert(s[k].number_of(word) % 1 == 0);
        assert(0 * bound == 0);
    }
    lemma_same_key(s, base, upto(word, 0, base, bound));
}

/// A slice whose halves from `lo` to `hi` changed places among themselves holds the halves it did.
proof fn lemma_put<T: Item>(was: Seq<T>, s: Seq<T>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= was.len(),
        s.len() == was.len(),
        s == was.take(lo) + s.subrange(lo, hi) + was.skip(hi),
        s.subrange(lo, hi).to_multiset() == was.subrange(lo, hi).to_multiset(),
    ensures
        s.to_multiset() == was.to_multiset(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (part, made) = (was.subrange(lo, hi), s.subrange(lo, hi));
    assert(was =~= was.take(lo) + part + was.skip(hi));
    vstd::seq_lib::lemma_multiset_commutative(was.take(lo), part);
    vstd::seq_lib::lemma_multiset_commutative(was.take(lo) + part, was.skip(hi));
    vstd::seq_lib::lemma_multiset_commutative(was.take(lo), made);
    vstd::seq_lib::lemma_multiset_commutative(was.take(lo) + made, was.skip(hi));
}

/// 2 to the 32.
spec fn two32() -> int {
    0x1_0000_0000
}

/// 2 to the 64.
spec fn two64() -> int {
    0x1_0000_0000_0000_0000
}

/// What orders the halves of a node: the rank of the key above the other end.
spec fn rest(h: Half) -> int {
    rank_of(h.key) * two32() + h.other as int
}

/// What orders the halves: the node above the rank of the key above the other end.
spec fn full(h: Half) -> int {
    h.node as int * two64() + rest(h)
}

/// The halves before `lo` are in order, each in a group before `g`.
spec fn done(s: Seq<Half>, lo: int, coarse: Digit, g: int) -> bool {
    &&& forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < lo ==> full(s[p]) <= full(s[q])
    &&& forall|p: int| 0 <= p < lo ==> #[trigger] value_of(s[p], coarse) < g
}

/// A key's rank fits in 32 bits.
proof fn lemma_rank_fits(key: Key)
    ensures
        0 <= rank_of(key) < 0x4_0000,
{
}

/// What orders the halves of a node is below 2 to the 64.
proof fn lemma_rest(h: Half)
    ensures
        0 <= rest(h) < two64(),
{
    lemma_rank_fits(h.key);
    lemma_stack_bound(rank_of(h.key), h.other as int, two32(), two32());
}

/// A number below `top` stacked over a key below `bound` is below `top * bound`.
proof fn lemma_stack_bound(x: int, k: int, top: int, bound: int)
    requires
        0 <= x < top,
        0 <= k < bound,
    ensures
        0 <= x * bound + k < top * bound,
{
    assert(0 <= x * bound + k < top * bound) by (nonlinear_arith)
        requires
            0 <= x < top,
            0 <= k < bound;
}

/// Halves that rise by one key rise by another that agrees with it on each of them.
proof fn lemma_same_key<T: Item>(s: Seq<T>, a: spec_fn(T) -> int, b: spec_fn(T) -> int)
    requires
        sorted_by(s, a),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] a(s[k]) == b(s[k]),
    ensures
        sorted_by(s, b),
{
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len() implies b(s[p]) <= b(s[q]) by {
        assert(a(s[p]) == b(s[p]) && a(s[q]) == b(s[q]));
    }
}

/// Halves whose place and then other end rise come in order.
proof fn lemma_place(x: Half, y: Half, shape: Shape)
    requires
        shape.wf(),
        shape.holds(x),
        shape.holds(y),
    ensures
        x.number_of(shape.place()) < y.number_of(shape.place()) ==> full(x) < full(y),
        x.number_of(shape.place()) == y.number_of(shape.place()) && x.other <= y.other ==> full(x) <= full(y),
{
    shape.lemma_holds(x);
    shape.lemma_holds(y);
    lemma_rest(x);
    lemma_rest(y);
    lemma_rank_fits(x.key);
    lemma_rank_fits(y.key);
    let (rx, ry) = (rank_of(x.key) as int, rank_of(y.key) as int);
    let apart = shape.apart();
    lemma_lex(x.node as int, rx, y.node as int, ry, apart);
    lemma_lex(y.node as int, ry, x.node as int, rx, apart);
    lemma_lex(rx, x.other as int, ry, y.other as int, two32());
    lemma_lex(x.node as int, rest(x), y.node as int, rest(y), two64());
}

/// A group sorted by the place's bits within it, above the other end, is in order.
proof fn lemma_group(s: Seq<Half>, shape: Shape, g: int)
    requires
        shape.wf(),
        sorted_by(s, upto(shape.place(), shape.place_bits(), upto(Word::Other, shape.other_bits(), |h: Half| 0int, 1), two(shape.other_bits()))),
        forall|k: int| 0 <= k < s.len() ==> shape.holds(#[trigger] s[k]) && value_of(s[k], shape.grouped_by()) == g,
    ensures
        sorted_by(s, |h: Half| full(h)),
{
    let (m, b) = (two(shape.place_bits()), two(shape.other_bits()));
    let key = upto(shape.place(), shape.place_bits(), upto(Word::Other, shape.other_bits(), |h: Half| 0int, 1), b);
    shape.lemma_fine();
    vstd::arithmetic::power2::lemma_pow2_pos(shape.place_bits() as nat);
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < s.len()
        implies (|h: Half| full(h))(s[p]) <= (|h: Half| full(h))(s[q]) by {
        let (x, y) = (s[p], s[q]);
        let (wx, wy) = (x.number_of(shape.place()), y.number_of(shape.place()));
        assert(key(x) <= key(y));
        shape.lemma_holds(x);
        shape.lemma_holds(y);
        vstd::arithmetic::div_mod::lemma_small_mod(x.other as nat, b as nat);
        vstd::arithmetic::div_mod::lemma_small_mod(y.other as nat, b as nat);
        assert(key(x) == wx % m * b + x.other);
        assert(key(y) == wy % m * b + y.other);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(wx, m);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(wy, m);
        assert(wx / m == g && wy / m == g);
        lemma_lex(wx % m, x.other as int, wy % m, y.other as int, b);
        lemma_place(x, y, shape);
    }
}

/// A half in an earlier group comes before one in a later group.
proof fn lemma_groups_apart(x: Half, y: Half, shape: Shape)
    requires
        shape.wf(),
        shape.holds(x),
        shape.holds(y),
        value_of(x, shape.grouped_by()) < value_of(y, shape.grouped_by()),
    ensures
        full(x) < full(y),
{
    let m = two(shape.place_bits());
    let (wx, wy) = (x.number_of(shape.place()), y.number_of(shape.place()));
    shape.lemma_fine();
    shape.lemma_holds(x);
    shape.lemma_holds(y);
    vstd::arithmetic::power2::lemma_pow2_pos(shape.place_bits() as nat);
    if wx >= wy {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(wy, wx, m);
    }
    lemma_place(x, y, shape);
}

/// Sorting the group from `lo` to `hi` into `a` extends the halves in order up to `hi`.
proof fn lemma_done_group(was: Seq<Half>, s: Seq<Half>, a: Seq<Half>, lo: int, hi: int, shape: Shape, g: int)
    requires
        0 <= lo <= hi <= was.len(),
        shape.wf(),
        forall|k: int| 0 <= k < s.len() ==> shape.holds(#[trigger] s[k]),
        done(was, lo, shape.grouped_by(), g),
        s.len() == was.len(),
        s == was.take(lo) + a + was.skip(hi),
        sorted_by(a, |h: Half| full(h)),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] value_of(a[k], shape.grouped_by()) == g,
    ensures
        done(s, hi, shape.grouped_by(), g + 1),
        forall|k: int| hi <= k < s.len() ==> #[trigger] s[k] == was[k],
{
    assert(a.len() == hi - lo);
    assert forall|k: int| 0 <= k < lo implies #[trigger] s[k] == was[k] by {}
    assert forall|k: int| lo <= k < hi implies #[trigger] s[k] == a[k - lo] by {}
    assert forall|k: int| hi <= k < s.len() implies #[trigger] s[k] == was[k] by {}
    assert forall|p: int, q: int| #![trigger s[p], s[q]] 0 <= p <= q < hi implies full(s[p]) <= full(s[q]) by {
        if q < lo {
            assert(full(was[p]) <= full(was[q]));
        } else if p >= lo {
            assert(s[p] == a[p - lo] && s[q] == a[q - lo]);
            assert((|h: Half| full(h))(a[p - lo]) <= (|h: Half| full(h))(a[q - lo]));
        } else {
            assert(value_of(was[p], shape.grouped_by()) < g);
            assert(value_of(a[q - lo], shape.grouped_by()) == g);
            lemma_groups_apart(s[p], s[q], shape);
        }
    }
    assert forall|p: int| 0 <= p < hi implies #[trigger] value_of(s[p], shape.grouped_by()) < g + 1 by {
        if p < lo {
            assert(value_of(was[p], shape.grouped_by()) < g);
        } else {
            assert(value_of(a[p - lo], shape.grouped_by()) == g);
        }
    }
}

/// Halves that rise by what orders them are in order.
proof fn lemma_full_in_order(s: Seq<Half>)
    requires
        sorted_by(s, |h: Half| full(h)),
    ensures
        in_order(seen_all(s)),
{
    let v = seen_all(s);
    assert forall|a: int, b: int| #![trigger v[a], v[b]] 0 <= a <= b < v.len() implies sorts_before(v[a], v[b]) by {
        let (x, y) = (s[a], s[b]);
        assert((|h: Half| full(h))(x) <= (|h: Half| full(h))(y));
        lemma_rest(x);
        lemma_rest(y);
        lemma_rank_fits(x.key);
        lemma_rank_fits(y.key);
        lemma_lex(x.node as int, rest(x), y.node as int, rest(y), two64());
        lemma_lex(rank_of(x.key), x.other as int, rank_of(y.key), y.other as int, two32());
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// Halves in order up to `k`, and half `k` after half `k - 1`, are in order up to `k + 1`.
proof fn lemma_in_order_push(halves: Seq<Half>, k: int)
    requires
        1 <= k < halves.len(),
        in_order(seen_all(halves.take(k))),
        sorts_before(halves[k - 1].seen(), halves[k].seen()),
    ensures
        in_order(seen_all(halves.take(k + 1))),
{
    let was = seen_all(halves.take(k));
    let s = seen_all(halves.take(k + 1));
    assert forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a <= b < s.len() implies sorts_before(s[a], s[b]) by {
        if b == k && a < k {
            assert(was[a] == s[a] && was[k - 1] == s[k - 1]);
            assert(sorts_before(s[a], s[k - 1]));
        } else if b < k {
            assert(was[a] == s[a] && was[b] == s[b]);
        }
    }
}

} // verus!

/// Whether `halves` are in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> in_order(seen_all(halves@)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn in_order_all(halves: &[Half]) -> bool {
    let mut k: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(seen_all(halves@.take(1)).len() == 1);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= k,
            k <= halves@.len() || halves@.len() == 0,
            halves@.len() > 0 ==> in_order(seen_all(halves@.take(k as int))),
        decreases halves@.len() - k,
    ))]
    while k < halves.len() {
        if !in_turn(&halves[k - 1], &halves[k]) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_in_order_push(halves@, k as int);
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(halves@.take(halves@.len() as int) =~= halves@);
        } else {
            assert(seen_all(halves@).len() == 0);
        }
    }
    true
}

/// Whether half `a` sorts no later than `b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == sorts_before(a.seen(), b.seen()),
))]
fn in_turn(a: &Half, b: &Half) -> bool {
    let (ra, rb) = (rank(a.key), rank(b.key));
    if a.node != b.node {
        a.node < b.node
    } else if ra != rb {
        ra < rb
    } else {
        a.other <= b.other
    }
}
