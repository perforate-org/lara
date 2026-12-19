//! Fences: how a hub's directory sends a target to a leaf, and why a search finds every edge.
//!
//! A hub lists its leaves in order, each with a fence: the least target the leaf may hold. The
//! fences ascend; a leaf's targets are at least its fence and at most the next leaf's fence. A
//! target equal to the next fence may stay behind (parallel edges split across leaves), so a
//! search that misses in the leaf its directory names walks back while the fence equals the
//! target.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`), on a model of the hub (its fences, and each leaf's
//! targets):
//!
//! - [`entry_for`] returns the last leaf whose fence is not above the target (or the first);
//! - `lemma_walk_finds`: an edge to the target lies in that leaf or in one reached by walking back
//!   over fences equal to the target;
//! - `lemma_insert_keeps`, `lemma_remove_keeps`, `lemma_fewer_keeps` and `lemma_split_keeps`:
//!   inserting into the leaf [`entry_for`] names (lowering the first fence if the target is below
//!   it), removing, keeping only some of a leaf's targets, and splitting a sorted leaf at its
//!   middle with the upper half's least target as its fence keep the fences right;
//! - `lemma_append_keeps`: a leaf of targets past a leaf, listed after it with the least of them
//!   as its fence, keeps them right.
//!
//! The hub's code ties this model to its pages (`hub::model`).

use super::search::word;
#[cfg(verus_keep_ghost)]
use super::search::word_of;
use super::{DIRECTORY_HEADER, ENTRY};
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The fence of entry `k` of the directory at `directory`.
pub(super) open spec fn fence_of<M: Memory>(store: &Store<M>, directory: int, k: int) -> u32 {
    word_of(store, directory + DIRECTORY_HEADER + ENTRY * k)
}

/// The first `count` fences of the directory at `directory` ascend.
pub(super) open spec fn fences_ascend<M: Memory>(store: &Store<M>, directory: int, count: int) -> bool {
    forall|a: int, b: int|
        0 <= a <= b < count ==> #[trigger] fence_of(store, directory, a) <= #[trigger] fence_of(
            store,
            directory,
            b,
        )
}

/// The model's fences are right for its leaves: they ascend, and each leaf's targets are at
/// least its fence and at most the next one's.
pub(super) open spec fn fenced(fences: Seq<u32>, leaves: Seq<Seq<u32>>) -> bool {
    &&& fences.len() == leaves.len()
    &&& fences.len() > 0
    &&& forall|a: int, b: int| 0 <= a <= b < fences.len() ==> #[trigger] fences[a] <= #[trigger] fences[b]
    &&& forall|k: int, x: u32| 0 <= k < leaves.len() && #[trigger] leaves[k].contains(x) ==> {
        &&& fences[k] <= x
        &&& (k + 1 < fences.len() ==> x <= fences[k + 1])
    }
}

/// The leaf a target goes to: the last whose fence is not above it, or the first.
pub(super) open spec fn leaf_for(fences: Seq<u32>, t: u32, k: int) -> bool {
    &&& 0 <= k < fences.len()
    &&& (k == 0 || fences[k] <= t)
    &&& forall|j: int| k < j < fences.len() ==> #[trigger] fences[j] > t
}

/// An edge to `t` lies in the leaf `t` goes to, or in an earlier one with every fence after it,
/// up to that leaf, equal to `t`: walking back while the fence equals `t` reaches it.
pub(super) proof fn lemma_walk_finds(fences: Seq<u32>, leaves: Seq<Seq<u32>>, t: u32, k: int, m: int)
    requires
        fenced(fences, leaves),
        leaf_for(fences, t, k),
        0 <= m < leaves.len(),
        leaves[m].contains(t),
    ensures
        m <= k,
        forall|j: int| m < j <= k ==> #[trigger] fences[j] == t,
{
    if m > k {
        assert(fences[m] <= t);
        assert(fences[m] > t);
    }
    assert forall|j: int| m < j <= k implies #[trigger] fences[j] == t by {
        assert(t <= fences[m + 1]);
        assert(fences[m + 1] <= fences[j]);
        if k > 0 {
            assert(fences[j] <= fences[k]);
        }
    }
}

/// The fences stay right when a leaf keeps only some of its targets.
pub(super) proof fn lemma_fewer_keeps(fences: Seq<u32>, leaves: Seq<Seq<u32>>, k: int, x: Seq<u32>)
    requires
        fenced(fences, leaves),
        0 <= k < leaves.len(),
        forall|t: u32| #[trigger] x.to_multiset().count(t) <= leaves[k].to_multiset().count(t),
    ensures
        fenced(fences, leaves.update(k, x)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let l = leaves.update(k, x);
    assert forall|j: int, t: u32| 0 <= j < l.len() && #[trigger] l[j].contains(t) implies {
        &&& fences[j] <= t
        &&& (j + 1 < fences.len() ==> t <= fences[j + 1])
    } by {
        if j == k {
            assert(x.to_multiset().count(t) > 0);
            assert(leaves[k].contains(t));
        }
    }
}

/// Inserting `t` into the leaf it goes to, lowering the first fence to `t` if `t` is below it,
/// keeps the fences right.
pub(super) proof fn lemma_insert_keeps(fences: Seq<u32>, leaves: Seq<Seq<u32>>, t: u32, k: int)
    requires
        fenced(fences, leaves),
        leaf_for(fences, t, k),
    ensures
        fenced(
            if k == 0 && t < fences[0] { fences.update(0, t) } else { fences },
            leaves.update(k, leaves[k].push(t)),
        ),
{
    let f = if k == 0 && t < fences[0] { fences.update(0, t) } else { fences };
    let l = leaves.update(k, leaves[k].push(t));
    assert forall|a: int, b: int| 0 <= a <= b < f.len() implies #[trigger] f[a] <= #[trigger] f[b] by {
        assert(fences[a] <= fences[b]);
        if k == 0 && t < fences[0] && a == 0 {
            assert(fences[0] <= fences[b]);
        }
    }
    assert forall|j: int, x: u32| 0 <= j < l.len() && #[trigger] l[j].contains(x) implies {
        &&& f[j] <= x
        &&& (j + 1 < f.len() ==> x <= f[j + 1])
    } by {
        if j == k {
            if x != t {
                let i = choose|i: int| 0 <= i < l[j].len() && l[j][i] == x;
                assert(leaves[k][i] == x);
                assert(leaves[k].contains(x));
            } else if j + 1 < f.len() {
                assert(fences[j + 1] > t);
            }
        } else {
            assert(l[j] == leaves[j]);
            if j == 1 && k == 0 {
                assert(f[1] == fences[1]);
            }
        }
    }
}

/// Removing a target from a leaf keeps the fences right.
pub(super) proof fn lemma_remove_keeps(fences: Seq<u32>, leaves: Seq<Seq<u32>>, k: int, i: int)
    requires
        fenced(fences, leaves),
        0 <= k < leaves.len(),
        0 <= i < leaves[k].len(),
    ensures
        fenced(fences, leaves.update(k, leaves[k].remove(i))),
{
    let l = leaves.update(k, leaves[k].remove(i));
    assert forall|j: int, x: u32| 0 <= j < l.len() && #[trigger] l[j].contains(x) implies {
        &&& fences[j] <= x
        &&& (j + 1 < fences.len() ==> x <= fences[j + 1])
    } by {
        let p = choose|p: int| 0 <= p < l[j].len() && l[j][p] == x;
        if j == k {
            let q = if p < i { p } else { p + 1 };
            assert(leaves[k][q] == x);
        } else {
            assert(leaves[j][p] == x);
        }
        assert(leaves[j].contains(x));
    }
}

/// Splitting the sorted leaf `k` at `h` (neither half empty), the upper half becoming a leaf of
/// its own after it with its least target as fence, keeps the fences right.
pub(super) proof fn lemma_split_keeps(fences: Seq<u32>, leaves: Seq<Seq<u32>>, k: int, h: int)
    requires
        fenced(fences, leaves),
        0 <= k < leaves.len(),
        0 < h < leaves[k].len(),
        forall|a: int, b: int| 0 <= a <= b < leaves[k].len() ==> #[trigger] leaves[k][a] <= #[trigger] leaves[k][b],
    ensures
        fenced(
            fences.insert(k + 1, leaves[k][h]),
            leaves.update(k, leaves[k].take(h)).insert(k + 1, leaves[k].skip(h)),
        ),
{
    let s = leaves[k];
    let fence = s[h];
    let f = fences.insert(k + 1, fence);
    let l = leaves.update(k, s.take(h)).insert(k + 1, s.skip(h));
    assert(s.contains(fence));
    lemma_fence_inserted(fences, k, fence);
    assert forall|j: int, x: u32| 0 <= j < l.len() && #[trigger] l[j].contains(x) implies {
        &&& f[j] <= x
        &&& (j + 1 < f.len() ==> x <= f[j + 1])
    } by {
        let p = choose|p: int| 0 <= p < l[j].len() && l[j][p] == x;
        if j == k {
            assert(s[p] == x);
            assert(s.contains(x));
            assert(s[p] <= s[h]);
        } else if j == k + 1 {
            assert(s[p + h] == x);
            assert(s.contains(x));
            assert(s[h] <= s[p + h]);
        } else {
            let o = if j < k { j } else { j - 1 };
            assert(l[j] == leaves[o]);
            assert(leaves[o].contains(x));
        }
    }
}

/// A leaf of targets `ts`, none below `t` nor above the fence after leaf `k`, listed after leaf
/// `k` with `t` as its fence keeps the fences right when no target of leaf `k` is above `t`.
pub(super) proof fn lemma_append_keeps(fences: Seq<u32>, leaves: Seq<Seq<u32>>, k: int, t: u32, ts: Seq<u32>)
    requires
        fenced(fences, leaves),
        0 <= k < leaves.len(),
        fences[k] <= t,
        forall|x: u32| #[trigger] leaves[k].contains(x) ==> x <= t,
        k + 1 < fences.len() ==> t <= fences[k + 1],
        forall|x: u32| #[trigger] ts.contains(x) ==> t <= x && (k + 1 < fences.len() ==> x <= fences[k + 1]),
    ensures
        fenced(fences.insert(k + 1, t), leaves.insert(k + 1, ts)),
{
    let f = fences.insert(k + 1, t);
    let l = leaves.insert(k + 1, ts);
    lemma_fence_inserted(fences, k, t);
    assert forall|j: int, x: u32| 0 <= j < l.len() && #[trigger] l[j].contains(x) implies {
        &&& f[j] <= x
        &&& (j + 1 < f.len() ==> x <= f[j + 1])
    } by {
        if j != k + 1 {
            let o = if j <= k { j } else { j - 1 };
            assert(l[j] == leaves[o]);
            assert(leaves[o].contains(x));
        }
    }
}

/// A fence listed after fence `k`, not below it nor above the next, keeps the fences ascending.
proof fn lemma_fence_inserted(fences: Seq<u32>, k: int, t: u32)
    requires
        0 <= k < fences.len(),
        forall|a: int, b: int| 0 <= a <= b < fences.len() ==> #[trigger] fences[a] <= #[trigger] fences[b],
        fences[k] <= t,
        k + 1 < fences.len() ==> t <= fences[k + 1],
    ensures
        forall|a: int, b: int| 0 <= a <= b < fences.insert(k + 1, t).len()
            ==> #[trigger] fences.insert(k + 1, t)[a] <= #[trigger] fences.insert(k + 1, t)[b],
{
    let f = fences.insert(k + 1, t);
    assert forall|a: int, b: int| 0 <= a <= b < f.len() implies #[trigger] f[a] <= #[trigger] f[b] by {
        let (x, y) = (if a <= k { a } else { a - 1 }, if b <= k { b } else { b - 1 });
        if a != k + 1 && b != k + 1 {
            assert(fences[x] <= fences[y]);
        } else if a == k + 1 && b != k + 1 {
            assert(fences[k + 1] <= fences[y]);
        } else if a != k + 1 {
            assert(fences[x] <= fences[k]);
        }
    }
}

} // verus!

/// The entry of the `count` (at least one) of the directory at `directory` whose leaf `target`
/// goes to: the last whose fence is not above it, or the first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(directory as int, DIRECTORY_HEADER + ENTRY * count),
        count >= 1,
        directory + DIRECTORY_HEADER + ENTRY * count <= u64::MAX,
        fences_ascend(store, directory as int, count as int),
    ensures
        r < count,
        r == 0 || fence_of(store, directory as int, r as int) <= target,
        forall|j: int| r < j < count ==> #[trigger] fence_of(store, directory as int, j) > target,
))]
pub(super) fn entry_for<M: Memory>(
    store: &Store<M>,
    directory: u64,
    count: u32,
    target: u32,
) -> u32 {
    let (mut low, mut high) = (0, count);
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(directory as int, DIRECTORY_HEADER + ENTRY * count),
            low < high <= count,
            directory + DIRECTORY_HEADER + ENTRY * count <= u64::MAX,
            fences_ascend(store, directory as int, count as int),
            low == 0 || fence_of(store, directory as int, low as int) <= target,
            high == count || fence_of(store, directory as int, high as int) > target,
        decreases high - low,
    ))]
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if word(store, directory + DIRECTORY_HEADER + u64::from(mid) * ENTRY) <= target {
            low = mid;
        } else {
            high = mid;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| low < j < count implies #[trigger] fence_of(store, directory as int, j) > target by {
            assert(fence_of(store, directory as int, high as int) <= fence_of(store, directory as int, j));
        }
    }
    low
}
