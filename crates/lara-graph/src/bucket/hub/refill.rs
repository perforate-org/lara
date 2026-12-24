//! Removing a sorted edge of a leaf by putting an edge of its tail in the gap.
//!
//! Closing the gap moves every later sorted edge down, half a leaf on average. The tail's edge
//! nearest the gap goes a few places from it instead, so only the edges between move, and the tail
//! is one edge shorter: a hub that gains edges as fast as it loses them hardly ever merges.

#[cfg(verus_keep_ghost)]
use super::find::_VERUS_VERIFIED_read_tail;
use super::find::{read_tail, tail_word};
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Entry, Scratch, TAIL_BYTES, values_of};
use crate::bucket::index;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::{arrays_wf, lemma_zip};
use crate::bucket::run::{insert_at, position_for, remove_at};
use crate::bucket::search::word;
use crate::edge::MAX_LEN;
use crate::store::Store;
use crate::store::memory::{Memory, Prefetch};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The leaf of `e` is a pair of arrays apart, as the runs' functions ask.
proof fn lemma_leaf_wf<M: Memory>(store: &Store<M>, e: Entry, w: int)
    requires
        leaf_ok(store, e, w),
    ensures
        arrays_wf(store, leaf_arrays(e.leaf, w), e.sorted + e.tail, w),
{
    let n = e.sorted + e.tail;
    lemma_leaf(w, n);
    let (t, v) = leaf_arrays(e.leaf, w);
    assert(0 <= w * n) by (nonlinear_arith) requires 0 <= w, 0 <= n;
    assert forall|a: int| t <= a < t + 4 * n implies #[trigger] store.owned().dom().contains(a as nat) by {
        assert(e.leaf <= a < e.leaf + PAGE);
    }
    assert forall|a: int| v <= a < v + w * n implies #[trigger] store.owned().dom().contains(a as nat) by {
        assert(e.leaf <= a < e.leaf + PAGE);
    }
}

/// A change to the first `p` of a run's `n` edges leaves the others.
proof fn lemma_front<M: Memory>(after: &Store<M>, before: &Store<M>, arrays: (u64, u64), run: (int, int), w: int)
    requires
        0 <= run.1 <= run.0,
        0 <= w,
        arrays_wf(before, arrays, run.0, w),
        kept_outside(after.owned(), before.owned(), arrays, run.1, w),
    ensures
        arrays_wf(after, arrays, run.0, w),
        run_edges(after, arrays, run.0, w) == run_edges(after, arrays, run.1, w) + run_edges(before, arrays, run.0, w).skip(run.1),
{
    let (t, v) = (arrays.0 as int, arrays.1 as int);
    let (n, p) = run;
    let (a, b) = (run_edges(after, arrays, n, w), run_edges(before, arrays, n, w));
    assert(0 <= w * p <= w * n) by (nonlinear_arith) requires 0 <= w, 0 <= p <= n;
    assert(w == 0 ==> w * p == 0) by (nonlinear_arith);
    assert forall|k: int| p <= k < n implies #[trigger] a[k] == b[k] by {
        assert(w * p <= w * k && w * k + w <= w * n) by (nonlinear_arith) requires 0 <= w, 0 <= p <= k < n;
        assert(bytes_of(after.owned(), (t + 4 * k) as nat, 4) =~= bytes_of(before.owned(), (t + 4 * k) as nat, 4)) by {
            assert forall|i: int| 0 <= i < 4 implies #[trigger] bytes_of(after.owned(), (t + 4 * k) as nat, 4)[i]
                == bytes_of(before.owned(), (t + 4 * k) as nat, 4)[i] by {
                let x = (t + 4 * k + i) as nat;
                assert(before.owned().dom().contains(x));
                assert(before.owned().contains_key(x));
            }
        }
        assert(bytes_of(after.owned(), (v + w * k) as nat, w as nat) =~= bytes_of(before.owned(), (v + w * k) as nat, w as nat)) by {
            assert forall|i: int| 0 <= i < w implies #[trigger] bytes_of(after.owned(), (v + w * k) as nat, w as nat)[i]
                == bytes_of(before.owned(), (v + w * k) as nat, w as nat)[i] by {
                let x = (v + w * k + i) as nat;
                assert(before.owned().dom().contains(x));
                assert(before.owned().contains_key(x));
            }
        }
    }
    assert(a =~= run_edges(after, arrays, p, w) + b.skip(p));
}

/// Two changes within a run's first `run.0` edges, the second within its first `run.1`, stay
/// within them.
proof fn lemma_kept_twice<M: Memory>(last: &Store<M>, mid: &Store<M>, before: &Store<M>, arrays: (u64, u64), run: (int, int), w: int)
    requires
        0 <= run.1 <= run.0,
        0 <= w,
        kept_outside(mid.owned(), before.owned(), arrays, run.0, w),
        kept_outside(last.owned(), mid.owned(), arrays, run.1, w),
    ensures
        kept_outside(last.owned(), before.owned(), arrays, run.0, w),
{
    assert(w * run.1 <= w * run.0) by (nonlinear_arith) requires 0 <= w, run.1 <= run.0;
    assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(arrays.0 <= a < arrays.0 + 4 * run.0)
        && !(arrays.1 <= a < arrays.1 + w * run.0) implies last.owned()[a] == before.owned()[a] by {
        assert(mid.owned().contains_key(a));
        assert(mid.owned()[a] == before.owned()[a]);
    }
}

/// A change within a run's first `run.1` edges is one within its first `run.0`.
proof fn lemma_kept_wider<M: Memory>(after: &Store<M>, before: &Store<M>, arrays: (u64, u64), run: (int, int), w: int)
    requires
        0 <= run.1 <= run.0,
        0 <= w,
        kept_outside(after.owned(), before.owned(), arrays, run.1, w),
    ensures
        kept_outside(after.owned(), before.owned(), arrays, run.0, w),
{
    assert(w * run.1 <= w * run.0) by (nonlinear_arith) requires 0 <= w, run.1 <= run.0;
}

/// Edges without edge `at.0`, with edge `at.2` moved to `at.1`, are the edges but one, and the
/// first `s` still ascend when that place is right.
proof fn lemma_refilled(edges: Seq<(u32, Seq<u8>)>, s: int, at: (int, int, int), last: Seq<(u32, Seq<u8>)>)
    requires
        0 <= at.0 < s <= at.2 < edges.len(),
        0 <= at.1 < s,
        last == edges.remove(at.0).insert(at.1, edges[at.2]).remove(at.2),
        forall|a: int, b: int| 0 <= a <= b < s ==> (#[trigger] edges[a]).0 <= (#[trigger] edges[b]).0,
        forall|a: int| 0 <= a < at.1 ==> (#[trigger] edges.remove(at.0)[a]).0 <= edges[at.2].0,
        forall|a: int| at.1 <= a < s - 1 ==> edges[at.2].0 <= (#[trigger] edges.remove(at.0)[a]).0,
    ensures
        last.len() == edges.len() - 1,
        last.to_multiset() == edges.to_multiset().remove(edges[at.0]),
        forall|a: int, b: int| 0 <= a <= b < s ==> (#[trigger] last[a]).0 <= (#[trigger] last[b]).0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (gap, slot, from) = at;
    let less = edges.remove(gap);
    let moved = less.insert(slot, edges[from]);
    assert(moved[from] == edges[from]);
    assert(last.to_multiset() =~= edges.to_multiset().remove(edges[gap]));
    assert forall|a: int, b: int| 0 <= a <= b < s implies (#[trigger] last[a]).0 <= (#[trigger] last[b]).0 by {
        let below = |k: int| if k < slot { k } else { k - 1 };
        let old = |k: int| if below(k) < gap { below(k) } else { below(k) + 1 };
        if a != slot {
            assert(last[a] == less[below(a)] && less[below(a)] == edges[old(a)]);
        }
        if b != slot {
            assert(last[b] == less[below(b)] && less[below(b)] == edges[old(b)]);
        }
    }
}

} // verus!

/// The fewest edges after the gap for which filling it costs less than moving them down.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FAR: u32 = 32;

/// Whether to fill the gap that sorted edge `gap` of the leaf of `entry` leaves from the tail:
/// with many edges after it, and in a memory where each read is a call that costs as much as
/// moving hundreds of bytes. One that hints its reads is mapped, and moves half a leaf in less time
/// than the tail takes to read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> gap < entry.sorted && entry.tail > 0,
))]
pub(super) fn refills<M: Memory>(store: &Store<M>, entry: &Entry, gap: u32) -> bool {
    entry.tail > 0
        && gap < entry.sorted
        && entry.sorted - gap > FAR
        && matches!(store.prefetch(entry.leaf), Prefetch::Ignored)
}

/// The index of a target near `target` among the `n` in `bytes`: the nearest when they ascend, as
/// a tail that lost no edge of its own does.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        0 < n,
        4 * n <= TAIL_BYTES,
    ensures
        r < n,
))]
fn nearest(bytes: &[u8; TAIL_BYTES], n: usize, target: u32) -> usize {
    let (mut low, mut high) = (0, n - 1);
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high < n,
            4 * n <= TAIL_BYTES,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if tail_word(bytes, mid) < target {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    if low > 0 {
        let (below, above) = (tail_word(bytes, low - 1), tail_word(bytes, low));
        if below <= target && (above < target || target - below < above - target) {
            return low - 1;
        }
    }
    low
}

/// Where `target` goes among the `sorted` ascending targets at `at` without target `gap`, which is
/// `gone`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4 * sorted),
        at + 4 * sorted <= u64::MAX,
        run_ascending(store, at as int, sorted as int),
        gap.0 < sorted,
        gap.1 == word_of(store, at + 4 * gap.0),
    ensures
        r < sorted,
        gap.1 <= target ==> gap.0 <= r,
        gap.1 > target ==> r <= gap.0,
        forall|k: int| 0 <= k < r ==> #[trigger] run_of(store, at as int, sorted as int).remove(gap.0 as int)[k] <= target,
        forall|k: int| r <= k < sorted - 1 ==> target <= #[trigger] run_of(store, at as int, sorted as int).remove(gap.0 as int)[k],
))]
fn place<M: Memory>(store: &Store<M>, at: u64, sorted: u32, gap: (u32, u32), target: u32) -> u32 {
    let (gap, gone) = gap;
    if gone > target {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| gap <= k < sorted - 1 implies target <= #[trigger] run_of(store, at as int, sorted as int).remove(gap as int)[k] by {
                assert(word_of(store, at + 4 * gap) <= word_of(store, at + 4 * (k + 1)));
            }
        }
        return position_for(store, at, gap, target);
    }
    let next = at + u64::from(gap + 1) * 4;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int, b: int| 0 <= a <= b < sorted - gap - 1 implies #[trigger] word_of(store, next + 4 * a)
            <= #[trigger] word_of(store, next + 4 * b) by {
            assert(word_of(store, at + 4 * (gap + 1 + a)) <= word_of(store, at + 4 * (gap + 1 + b)));
        }
    }
    let past = position_for(store, next, sorted - gap - 1, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < sorted - 1 implies #[trigger] run_of(store, at as int, sorted as int).remove(gap as int)[k]
            == (if k < gap { word_of(store, at + 4 * k) } else { word_of(store, next + 4 * (k - gap)) }) by {}
        assert forall|k: int| 0 <= k < gap implies #[trigger] word_of(store, at + 4 * k) <= target by {
            assert(word_of(store, at + 4 * k) <= word_of(store, at + 4 * gap));
        }
    }
    gap + past
}

/// Writes `edge` at index `at.1` of the `n` edges of `arrays`, moving those from there to the gap
/// that edge `at.0` leaves towards it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(n): Ghost<int>
    requires
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), arrays, n, edge.1@.len() as int),
        at.0 < n,
        at.1 < n,
        n < u32::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        arrays_wf(final(store), arrays, n, edge.1@.len() as int),
        kept_outside(final(store).owned(), old(store).owned(), arrays, n, edge.1@.len() as int),
        run_edges(final(store), arrays, n, edge.1@.len() as int)
            == run_edges(old(store), arrays, n, edge.1@.len() as int).remove(at.0 as int).insert(at.1 as int, (edge.0, edge.1@)),
))]
fn fill<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    at: (u32, u32),
    edge: (u32, &[u8]),
) {
    let (gap, slot) = at;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = edge.1@.len() as int;
        let ghost edges = run_edges(store, arrays, n, w);
        let ghost it = (edge.0, edge.1@);
        let ghost top: int = if gap <= slot { slot + 1 } else { gap + 1 };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_arrays_prefix(store, arrays, n, top, w);
    }
    if gap <= slot {
        remove_at(store, scratch, arrays, (slot + 1, gap), edge.1.len());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost one = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_front(store, &before, arrays, (n, top), w);
            lemma_arrays_prefix(store, arrays, n, top, w);
            lemma_zip(run_of(&before, arrays.0 as int, top), vals_of(&before, arrays.1 as int, top, w), gap as int, it);
        }
        insert_at(store, scratch, arrays, (slot, slot), edge);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_kept_twice(store, &one, &before, arrays, (top, top), w);
            lemma_zip(run_of(&one, arrays.0 as int, slot as int), vals_of(&one, arrays.1 as int, slot as int, w), slot as int, it);
        }
    } else {
        insert_at(store, scratch, arrays, (gap, slot), edge);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_zip(run_of(&before, arrays.0 as int, gap as int), vals_of(&before, arrays.1 as int, gap as int, w), slot as int, it);
            assert(run_edges(&before, arrays, gap as int, w) =~= run_edges(&before, arrays, top, w).remove(gap as int));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run_edges(store, arrays, top, w) == run_edges(&before, arrays, top, w).remove(gap as int).insert(slot as int, it));
        assert(run_edges(&before, arrays, top, w) =~= edges.take(top));
        lemma_front(store, &before, arrays, (n, top), w);
        lemma_kept_wider(store, &before, arrays, (n, top), w);
        assert(run_edges(store, arrays, n, w) =~= edges.remove(gap as int).insert(slot as int, it));
    }
}

/// Removes sorted edge `gap` of the leaf of `entry`, putting an edge of the tail among the sorted
/// ones in its place: the leaf then has as many sorted edges, and one fewer in the tail.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        leaf_ok(old(store), *entry, width as int),
        gap < entry.sorted,
        entry.tail > 0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        kept_outside(final(store).owned(), old(store).owned(), leaf_arrays(entry.leaf, width as int), entry.sorted + entry.tail, width as int),
        run_ascending(final(store), entry.leaf as int, entry.sorted as int),
        run_edges(final(store), leaf_arrays(entry.leaf, width as int), entry.sorted + entry.tail - 1, width as int).to_multiset()
            == leaf_edges(old(store), *entry, width as int).to_multiset().remove(leaf_edges(old(store), *entry, width as int)[gap as int]),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `u32::try_from(usize)`; a tail holds at most 128 edges"
)]
pub(super) fn refill<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    entry: &Entry,
    gap: u32,
    width: usize,
) {
    let arrays = (entry.leaf, values_of(entry.leaf, width));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost w = width as int;
        let ghost s = entry.sorted as int;
        let ghost n = entry.sorted + entry.tail;
        let ghost edges = leaf_edges(store, *entry, w);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_leaf(w, n);
        lemma_leaf_word(store, *entry, w);
        lemma_leaf_wf(store, *entry, w);
        assert(store.owns(entry.leaf + 4 * gap, 4));
    }
    let gone = word(store, entry.leaf + u64::from(gap) * 4);
    let mut bytes = [0; TAIL_BYTES];
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(width as int));
    read_tail(store, entry, &mut bytes);
    let k = nearest(&bytes, index(entry.tail), gone);
    let target = tail_word(&bytes, k);
    let from = entry.sorted + k as u32;
    let mut room = [0; MAX_LEN];
    let Some(value) = room.get_mut(..width) else {
        return;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0 <= w * from && w * from + w <= w * n && from * w == w * from) by (nonlinear_arith)
            requires 0 <= from < n, 0 <= w;
        assert(w > 0 ==> store.owns(arrays.1 + w * from, w));
    }
    if width > 0 {
        store.read(arrays.1 + u64::from(from) * width as u64, value);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(edges[from as int].0 == target);
        assert(edges[from as int].1 =~= value@);
    }
    let edge = (target, &*value);
    let slot = place(store, entry.leaf, entry.sorted, (gap, gone), target);
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(n));
    fill(store, scratch, arrays, (gap, slot), edge);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost two = *store;
        let ghost moved = edges[from as int];
        let ghost at = slot as int;
    }
    remove_at(store, scratch, arrays, (entry.len(), from), width);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_zip(run_of(&two, arrays.0 as int, n), vals_of(&two, arrays.1 as int, n, w), from as int, moved);
        let last = run_edges(store, arrays, n - 1, w);
        assert(last =~= edges.remove(gap as int).insert(at, moved).remove(from as int));
        assert forall|a: int, b: int| 0 <= a <= b < s implies (#[trigger] edges[a]).0 <= (#[trigger] edges[b]).0 by {
            assert(word_of(&before, entry.leaf + 4 * a) <= word_of(&before, entry.leaf + 4 * b));
        }
        let words = run_of(&before, entry.leaf as int, s).remove(gap as int);
        assert forall|a: int| 0 <= a < s - 1 implies (#[trigger] edges.remove(gap as int)[a]).0 == words[a] by {}
        lemma_refilled(edges, s, (gap as int, at, from as int), last);
        assert forall|a: int, b: int| 0 <= a <= b < s implies #[trigger] word_of(store, entry.leaf + 4 * a)
            <= #[trigger] word_of(store, entry.leaf + 4 * b) by {
            assert(last[a].0 == word_of(store, entry.leaf + 4 * a) && last[b].0 == word_of(store, entry.leaf + 4 * b));
        }
        lemma_kept_twice(store, &two, &before, arrays, (n, n), w);
    }
}
