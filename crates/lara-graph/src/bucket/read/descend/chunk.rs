//! A chunk's edges in descending order of target: its sorted run walked back and its tail,
//! sorted aside, merged in from the back.

use super::super::ascend::Halt;
#[cfg(verus_keep_ghost)]
use super::super::ascend::kept_in;
use super::super::sink::Until;
#[cfg(verus_keep_ghost)]
use super::falling;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::lemma_tail_named;
#[cfg(verus_keep_ghost)]
use crate::bucket::merge::{ascending, indices, key_of, lemma_map_multiset, named};
#[cfg(verus_keep_ghost)]
use crate::bucket::read::targets;
use crate::bucket::{TAIL_ROOM, merge};
use crate::edge::NodeId;
use crate::store::le;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Value `k` of `n`, `width` bytes each, lies within the `width * n` bytes of them all.
proof fn lemma_value_in(width: int, k: int, n: int)
    requires
        0 <= k < n <= 1024,
        0 <= width <= 16,
    ensures
        width * k + width <= width * n <= 16 * 1024,
{
    assert(width * k + width <= width * n) by (nonlinear_arith)
        requires k < n, width >= 0;
    assert(width * n <= 16 * 1024) by (nonlinear_arith)
        requires n <= 1024, width <= 16, width >= 0;
}

/// How a chunk lies: `part`'s targets and values in `bytes` (of `bytes.2` bytes each), between
/// `bounds`, its first `sorted` ascending, and `tail` naming the rest by index, sorted.
spec fn laid(part: Seq<(u32, Seq<u8>)>, bytes: (Seq<u8>, Seq<u8>, int), tail: Seq<(u32, usize)>, sorted: int, bounds: (int, int)) -> bool {
    let (words, values, width) = bytes;
    &&& forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
        == (key_of(words, k), values.subrange(width * k, width * k + width))
    &&& forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1
    &&& forall|a: int, b: int| 0 <= a <= b < sorted ==> #[trigger] part[a].0 <= #[trigger] part[b].0
    &&& forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0
    &&& forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0
    &&& forall|k: int| 0 <= k < tail.len() ==> sorted <= #[trigger] tail[k].1 < part.len() && tail[k].0 == key_of(words, tail[k].1 as int)
}

/// The edges of `part` the indices `order` name, in that order.
spec fn picked(part: Seq<(u32, Seq<u8>)>, order: Seq<usize>) -> Seq<(u32, Seq<u8>)> {
    order.map_values(|k: usize| part[k as int])
}

/// What the walk back through a chunk keeps: the edges it has passed (`gone`) and those left,
/// the first `i` of the sorted run and the first `j` of the sorted tail, are the chunk's; the
/// edges passed descend, and none left is above the last of them.
spec fn backing(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, gone: Seq<(u32, Seq<u8>)>, i: int, j: int) -> bool {
    &&& 0 <= i && 0 <= j <= tail.len()
    &&& i + tail.len() <= part.len()
    &&& (gone + part.subrange(0, i) + picked(part, named(tail, j))).to_multiset() == part.to_multiset()
    &&& falling(targets(gone))
    &&& gone.len() > 0 ==> {
        &&& (i > 0 ==> part[i - 1].0 <= gone.last().0)
        &&& (j > 0 ==> tail[j - 1].0 <= gone.last().0)
    }
}

/// How the sink stands as the walk back through a chunk goes: it holds, past `log0`, the edges
/// passed that lie within `span`, it descends within `span`, and its last edge is no lower than
/// the last passed, or than `high`, the chunk's highest target, before any is.
spec fn handing(log0: Seq<(u32, Seq<u8>)>, log: Seq<(u32, Seq<u8>)>, gone: Seq<(u32, Seq<u8>)>, span: (int, int), high: int) -> bool {
    &&& forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
        == log0.to_multiset().count(e) + kept_in(gone, span, e)
    &&& falling(targets(log))
    &&& forall|i: int| 0 <= i < log.len() ==> span.0 <= #[trigger] log[i].0 <= span.1
    &&& log.len() > 0 ==> log.last().0 >= if gone.len() > 0 { gone.last().0 as int } else { high }
}

/// An edge passed after `gone` keeps the sink's counts as they were, or adds it when handed.
proof fn lemma_kept_push(gone: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>), span: (int, int))
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone.push(x), span, e)
            == kept_in(gone, span, e) + if e == x && span.0 <= x.0 <= span.1 { 1nat } else { 0nat },
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
}

/// A falling sequence stays falling with an edge no higher than its last.
proof fn lemma_falling_push(log: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>))
    requires
        falling(targets(log)),
        log.len() > 0 ==> x.0 <= log.last().0,
    ensures
        falling(targets(log.push(x))),
{
    assert forall|a: int, b: int| 0 <= a <= b < log.push(x).len()
        implies #[trigger] targets(log.push(x))[a] >= #[trigger] targets(log.push(x))[b] by {
        if b == log.len() && a < b {
            assert(targets(log)[a] >= targets(log)[log.len() - 1]);
        } else if b < log.len() {
            assert(targets(log)[a] >= targets(log)[b]);
        }
    }
}

/// The edges left after the walk back stopped at `x`, none above it, keep nothing to the sink
/// above `x`, and nothing at all when `x` is below the span.
proof fn lemma_left_low(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, i: int, j: int, x: int)
    requires
        0 <= i <= part.len(),
        0 <= j <= tail.len(),
        forall|a: int, b: int| 0 <= a <= b < i ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0,
        forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0,
        i > 0 ==> part[i - 1].0 <= x,
        j > 0 ==> tail[j - 1].0 <= x,
    ensures
        forall|e: (u32, Seq<u8>)| e.0 > x ==>
            #[trigger] (part.subrange(0, i) + picked(part, named(tail, j))).to_multiset().count(e) == 0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let left = part.subrange(0, i) + picked(part, named(tail, j));
    assert forall|e: (u32, Seq<u8>)| e.0 > x implies #[trigger] left.to_multiset().count(e) == 0 by {
        if left.contains(e) {
            let p = choose|p: int| 0 <= p < left.len() && left[p] == e;
            if p < i {
                assert(part[p].0 <= part[i - 1].0);
            } else {
                let k = p - i;
                assert(named(tail, j)[k] == tail[k].1);
                assert(tail[k].0 <= tail[j - 1].0);
            }
        }
    }
}

/// A step of the walk back through a chunk, to the higher of the sorted run's last edge left
/// and the tail's, keeps what the walk keeps.
proof fn lemma_back_step(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, before: Seq<(u32, Seq<u8>)>, was: (int, int), now: (int, int), from_tail: bool)
    requires
        backing(part, tail, before, was.0, was.1),
        if from_tail {
            &&& was.1 > 0 && now == (was.0, was.1 - 1)
            &&& was.0 == 0 || tail[was.1 - 1].0 >= part[was.0 - 1].0
        } else {
            &&& was.0 > 0 && now == (was.0 - 1, was.1)
            &&& was.1 == 0 || tail[was.1 - 1].0 < part[was.0 - 1].0
        },
        forall|a: int, b: int| 0 <= a <= b < was.0 ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0,
        forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0,
    ensures
        ({
            let x = if from_tail { part[tail[now.1].1 as int] } else { part[now.0] };
            &&& backing(part, tail, before.push(x), now.0, now.1)
            &&& before.len() > 0 ==> x.0 <= before.last().0
        }),
{
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (i0, j0) = was;
    let (i, j) = now;
    let x = if from_tail { part[tail[j].1 as int] } else { part[i] };
    let gone = before.push(x);
    let left = part.subrange(0, i) + picked(part, named(tail, j));
    let left0 = part.subrange(0, i0) + picked(part, named(tail, j0));
    if from_tail {
        assert(named(tail, j0) =~= named(tail, j).push(tail[j].1));
        assert(picked(part, named(tail, j0)) =~= picked(part, named(tail, j)).push(x));
        assert(left0 =~= left.push(x));
    } else {
        assert(part.subrange(0, i0) =~= part.subrange(0, i).push(x));
        assert(left0.to_multiset() == part.subrange(0, i0).to_multiset().add(picked(part, named(tail, j)).to_multiset()));
        assert(left.to_multiset() == part.subrange(0, i).to_multiset().add(picked(part, named(tail, j)).to_multiset()));
        assert(part.subrange(0, i0).to_multiset() == part.subrange(0, i).to_multiset().insert(x));
        assert(left0.to_multiset() =~= left.to_multiset().insert(x));
    }
    assert(left0.to_multiset() == left.to_multiset().insert(x));
    assert(before + left0 =~= (before + part.subrange(0, i0)) + picked(part, named(tail, j0)));
    assert(gone + left =~= (gone + part.subrange(0, i)) + picked(part, named(tail, j)));
    assert((gone + left).to_multiset() == gone.to_multiset().add(left.to_multiset()));
    assert((before + left0).to_multiset() == before.to_multiset().add(left0.to_multiset()));
    assert(gone.to_multiset() == before.to_multiset().insert(x));
    assert((gone + left).to_multiset() == (before + left0).to_multiset());
    if before.len() > 0 {
        if from_tail {
            assert(tail[j].0 <= before.last().0);
        } else {
            assert(part[i].0 <= before.last().0);
        }
    }
    lemma_falling_push(before, x);
    if i > 0 {
        if !from_tail {
            assert(part[i - 1].0 <= part[i].0);
        }
        assert(part[i - 1].0 <= x.0);
    }
    if j > 0 {
        if from_tail {
            assert(tail[j - 1].0 <= tail[j].0);
        }
        assert(tail[j - 1].0 <= x.0);
    }
}

/// The sink stands as the walk back keeps it after the walk passes `x`, handing it out or not.
proof fn lemma_handing_step(log0: Seq<(u32, Seq<u8>)>, log: Seq<(u32, Seq<u8>)>, gone: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>), span: (int, int), high: int, handed: bool)
    requires
        handing(log0, log, gone, span, high),
        gone.len() > 0 ==> x.0 <= gone.last().0,
        gone.len() == 0 ==> x.0 <= high,
        handed <==> span.0 <= x.0 <= span.1,
    ensures
        handing(log0, if handed { log.push(x) } else { log }, gone.push(x), span, high),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_kept_push(gone, x, span);
    if handed {
        lemma_falling_push(log, x);
        assert forall|i: int| 0 <= i < log.push(x).len() implies span.0 <= #[trigger] log.push(x)[i].0 <= span.1 by {
            if i < log.len() {
                assert(log.push(x)[i] == log[i]);
            }
        }
    }
}

/// What the walk back has passed of a chunk once it passed `t` keeps to the sink no more than
/// the whole chunk does, and as much above `t`.
proof fn lemma_left_out(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, gone: Seq<(u32, Seq<u8>)>, i: int, j: int, t: int, span: (int, int))
    requires
        backing(part, tail, gone, i, j),
        gone.len() > 0 && gone.last().0 == t,
        forall|a: int, b: int| 0 <= a <= b < i ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0,
        forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0,
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone, span, e) <= kept_in(part, span, e)
            && (e.0 > t ==> kept_in(gone, span, e) == kept_in(part, span, e)),
{
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_left_low(part, tail, i, j, t);
    let left = part.subrange(0, i) + picked(part, named(tail, j));
    assert(gone + left =~= gone + part.subrange(0, i) + picked(part, named(tail, j)));
    assert((gone + left).to_multiset() == gone.to_multiset().add(left.to_multiset()));
    assert forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone, span, e) <= kept_in(part, span, e)
        && (e.0 > t ==> kept_in(gone, span, e) == kept_in(part, span, e)) by {
        assert(part.to_multiset().count(e) == gone.to_multiset().count(e) + left.to_multiset().count(e));
    }
}

/// The walk back through a chunk starts as it keeps: with nothing passed, the whole sorted run
/// left and the whole tail, named by the chunk's indices past the run, and sorted aside.
proof fn lemma_walk_start(part: Seq<(u32, Seq<u8>)>, words: Seq<u8>, run: (int, int), tail0: Seq<(u32, usize)>, tail: Seq<(u32, usize)>)
    requires
        0 <= run.0 <= run.1 == part.len() <= usize::MAX,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k].0 == key_of(words, k),
        ascending(words, 0, run.0),
        tail0 == Seq::new((run.1 - run.0) as nat, |j: int| (key_of(words, run.0 + j), (run.0 + j) as usize)),
        tail.to_multiset() == tail0.to_multiset(),
    ensures
        tail.len() == run.1 - run.0,
        forall|k: int| 0 <= k < tail.len() ==> run.0 <= #[trigger] tail[k].1 < run.1 && tail[k].0 == key_of(words, tail[k].1 as int),
        (part.subrange(0, run.0) + picked(part, named(tail, tail.len() as int))).to_multiset() == part.to_multiset(),
        forall|a: int, b: int| 0 <= a <= b < run.0 ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    let (sorted, n) = run;
    lemma_tail_named(words, run, tail0, tail);
    let all = named(tail, tail.len() as int);
    assert(picked(part, indices(sorted, n)) =~= part.subrange(sorted, n));
    lemma_map_multiset(all, indices(sorted, n), |k: usize| part[k as int]);
    assert(picked(part, all) =~= all.map_values(|k: usize| part[k as int]));
    assert(picked(part, indices(sorted, n)) =~= indices(sorted, n).map_values(|k: usize| part[k as int]));
    assert(part.subrange(0, sorted) + part.subrange(sorted, n) =~= part);
    assert((part.subrange(0, sorted) + picked(part, all)).to_multiset()
        == part.subrange(0, sorted).to_multiset().add(part.subrange(sorted, n).to_multiset()));
    assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] part[a].0 <= #[trigger] part[b].0 by {
        assert(key_of(words, a) <= key_of(words, b));
    }
}

} // verus!

/// Calls the sink with each of a chunk's edges from `span.1` down to `span.0`, in descending
/// order of target, until it breaks or comes to one below `span.0`: those of `part`, whose
/// targets `words` and values `values` (of `width` bytes each) hold, the first `n_sorted.1` of
/// them ascending, and which lie between `bounds`, after those the sink holds, none below
/// `bounds.1`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        words@.len() == 4 * part.len(),
        values@.len() == width * part.len(),
        part.len() <= 1024,
        width <= 16,
        n_sorted.0 == part.len(),
        n_sorted.1 <= n_sorted.0,
        n_sorted.0 - n_sorted.1 <= TAIL_ROOM,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(width * k, width * k + width)),
        ascending(words@, 0, n_sorted.1 as int),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        old(sink).ok(),
        falling(targets(old(sink)@)),
        forall|i: int| 0 <= i < old(sink)@.len() ==> span.0 <= #[trigger] old(sink)@[i].0 <= span.1,
        old(sink)@.len() > 0 ==> old(sink)@.last().0 >= bounds.1,
    ensures
        final(sink).ok(),
        falling(targets(final(sink)@)),
        forall|i: int| 0 <= i < final(sink)@.len() ==> span.0 <= #[trigger] final(sink)@[i].0 <= span.1,
        final(sink)@.len() > 0 ==> final(sink)@.last().0 >= bounds.0,
        !(r matches Some(Halt::Broke(_))) ==> forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            == old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e),
        r matches Some(Halt::Past) ==> bounds.0 < span.0,
        r matches Some(Halt::Broke(_)) ==> final(sink)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            <= old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e)
            && (e.0 > final(sink)@.last().0 ==> final(sink)@.to_multiset().count(e)
                == old(sink)@.to_multiset().count(e) + kept_in(part, (span.0 as int, span.1 as int), e)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
pub(super) fn emit_down<B, S: Until<B>>(
    words: &[u8],
    values: &[u8],
    n_sorted: (usize, usize),
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    let (n, sorted) = n_sorted;
    let mut room = [(0_u32, 0_usize); TAIL_ROOM];
    let mut spare = [(0_u32, 0_usize); TAIL_ROOM];
    let (tail, _) = room.split_at_mut(n - sorted);
    merge::gather_tail(words, (sorted, n), tail);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost tail0 = tail@;
    }
    merge::sort_tail(tail, &mut spare);
    let tail: &[(u32, usize)] = tail;
    let mut i = sorted;
    let mut j = tail.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost sp = (span.0 as int, span.1 as int);
        let ghost log0 = sink@;
        let ghost mut gone: Seq<(u32, Seq<u8>)> = Seq::empty();
        lemma_walk_start(part, words@, (sorted as int, n as int), tail0, tail@);
        assert forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone, sp, e) == 0 by {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            broadcast use vstd::multiset::group_multiset_axioms;
        }
        assert(gone + part.subrange(0, sorted as int) + picked(part, named(tail@, j as int))
            =~= part.subrange(0, sorted as int) + picked(part, named(tail@, j as int)));
    }
    // Bound: slice: the sorted run and the tail lie in `words` and `tail`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        backing(part, tail@, gone, i as int, j as int),
        handing(log0, sink@, gone, sp, bounds.1),
        sink@.len() > 0 ==> sink@.last().0 >= bounds.0,
        forall|p: int| 0 <= p < gone.len() ==> bounds.0 <= #[trigger] gone[p].0 <= bounds.1,
        bounds.0 <= bounds.1,
        sink.ok(),
        log0 == old(sink)@,
        sp == (span.0 as int, span.1 as int),
        i <= sorted <= n && j <= tail@.len() && tail@.len() == n - sorted,
        words@.len() == 4 * part.len() && values@.len() == width * part.len() && width <= 16 && n == part.len() <= 1024,
        laid(part, (words@, values@, width as int), tail@, sorted as int, bounds),
    decreases i + j,
    ))]
    while i > 0 || j > 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (i0, j0) = (i as int, j as int);
        }
        let from_tail = j > 0 && (i == 0 || tail[j - 1].0 >= merge::key(words, i - 1));
        let k = if from_tail {
            j -= 1;
            tail[j].1
        } else {
            i -= 1;
            i
        };
        let target = merge::key(words, k);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost x = part[k as int];
            let ghost before = gone;
            assert(x.0 == target);
            assert(i0 > 0 ==> part[i0 - 1].0 == key_of(words@, i0 - 1));
            lemma_back_step(part, tail@, before, (i0, j0), (i as int, j as int), from_tail);
            if before.len() == 0 {
                assert(x.0 <= bounds.1);
            }
            lemma_handing_step(log0, sink@, before, x, sp, bounds.1, sp.0 <= x.0 <= sp.1);
            gone = gone.push(x);
            assert(k < n);
        }
        if target > span.1 {
            continue;
        }
        if target < span.0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_left_out(part, tail@, gone, i as int, j as int, target as int, sp);
            }
            return Some(Halt::Past);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_value_in(width as int, k as int, n as int);
            assert(le::window(values@, (width * k) as int, width as int) == part[k as int].1);
        }
        let value = le::slice(values, width * k, width);
        let flow = sink.meet(NodeId::new(target), value);
        if let ControlFlow::Break(stop) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_left_out(part, tail@, gone, i as int, j as int, target as int, sp);
            }
            return Some(Halt::Broke(stop));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.subrange(0, 0) + picked(part, named(tail@, 0)) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(gone + Seq::<(u32, Seq<u8>)>::empty() =~= gone);
    }
    None
}
