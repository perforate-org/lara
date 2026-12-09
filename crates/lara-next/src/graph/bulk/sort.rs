//! Sorting the halves of the edges to load: a merge sort of the runs already in order, so that
//! halves mostly in order, as those of a hub's edges are, sort in a pass or two.

use super::Half;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::record::rank;
use alloc::vec::Vec;

/// `halves` in order: by node, the rank of the key, then the other end; none if sorting did not
/// put them in order, which it does. A merge sort of the runs already in order, so that halves
/// mostly in order, as those of a hub's edges are, sort in a pass or two.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(s) ==> s@.to_multiset() == halves@.to_multiset() && in_order(seen_all(s@)),
))]
pub(super) fn sorted_halves(halves: Vec<Half<'_>>) -> Option<Vec<Half<'_>>> {
    let mut bounds = runs_of(&halves);
    if bounds.len() <= 2 {
        return Some(halves);
    }
    let mut from = halves;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = from@;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bounded(bounds@, from@.len() as int),
            from@.to_multiset() == all.to_multiset(),
        decreases bounds@.len(),
    ))]
    while bounds.len() > 2 {
        let (to, merged) = merge_runs(&from, &bounds);
        from = to;
        bounds = merged;
    }
    if in_order_all(&from) {
        Some(from)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// `b` cuts `0..n` into runs: it rises strictly from 0 to `n`.
spec fn bounded(b: Seq<usize>, n: int) -> bool {
    &&& b.len() >= 1
    &&& b[0] == 0
    &&& b.last() == n
    &&& forall|i: int, j: int| 0 <= i < j < b.len() ==> #[trigger] b[i] < #[trigger] b[j]
}

} // verus!

/// Where the runs of `halves` already in order start, and their end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        bounded(r@, halves@.len() as int),
        r@.len() <= 2 ==> in_order(seen_all(halves@)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn runs_of(halves: &[Half<'_>]) -> Vec<usize> {
    let mut bounds = Vec::new();
    bounds.push(0);
    let mut i: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(seen_all(halves@.take(1)).len() == 1);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            i <= halves@.len() || halves@.len() == 0 && i == 1 && bounds@.len() == 1,
            bounds@.len() >= 1,
            bounds@[0] == 0,
            bounds@.last() < i,
            forall|a: int, b: int| 0 <= a < b < bounds@.len() ==> #[trigger] bounds@[a] < #[trigger] bounds@[b],
            bounds@.len() == 1 && halves@.len() > 0 ==> in_order(seen_all(halves@.take(i as int))),
        decreases halves@.len() - i,
    ))]
    while i < halves.len() {
        if in_turn(&halves[i - 1], &halves[i]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if bounds@.len() == 1 {
                    lemma_in_order_push(halves@, i as int);
                }
            }
        } else {
            bounds.push(i);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(halves@.take(halves@.len() as int) =~= halves@);
        } else {
            assert(seen_all(halves@).len() == 0);
        }
    }
    if !halves.is_empty() {
        bounds.push(halves.len());
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bounds@.last() == halves@.len());
    }
    bounds
}

#[cfg(verus_keep_ghost)]
verus! {

/// Halves in order up to `k`, and half `k` after half `k - 1`, are in order up to `k + 1`.
proof fn lemma_in_order_push<'a>(halves: Seq<Half<'a>>, k: int)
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

/// `from` with each two neighbouring runs of `bounds` merged into one, and where the merged
/// runs start, and their end: fewer runs, when there were two or more.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bounded(bounds@, from@.len() as int),
        bounds@.len() > 2,
    ensures
        r.0@.to_multiset() == from@.to_multiset(),
        r.0@.len() == from@.len(),
        bounded(r.1@, from@.len() as int),
        r.1@.len() < bounds@.len(),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn merge_runs<'a>(from: &[Half<'a>], bounds: &[usize]) -> (Vec<Half<'a>>, Vec<usize>) {
    let mut to: Vec<Half<'a>> = Vec::with_capacity(from.len());
    let mut merged = Vec::new();
    merged.push(0);
    let mut k: usize = 0;
    let runs = bounds.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(0) =~= Seq::<Half<'a>>::empty());
        assert(to@ =~= Seq::<Half<'a>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            runs == bounds@.len(),
            bounded(bounds@, from@.len() as int),
            k < bounds@.len(),
            k % 2 == 0 || k == bounds@.len() - 1,
            to@.len() == bounds@[k as int],
            to@.to_multiset() == from@.take(bounds@[k as int] as int).to_multiset(),
            merged@.len() >= 1,
            merged@.len() - 1 <= (k + 1) / 2,
            merged@[0] == 0,
            merged@.last() == bounds@[k as int],
            forall|a: int, b: int| 0 <= a < b < merged@.len() ==> #[trigger] merged@[a] < #[trigger] merged@[b],
        decreases bounds@.len() - k,
    ))]
    while k + 1 < runs {
        let lo = bounds[k];
        let mid = bounds[k + 1];
        let step = if k + 2 < runs { 2 } else { 1 };
        let hi = bounds[k + step];
        merge(from, (lo, mid, hi), &mut to);
        merged.push(hi);
        k += step;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(from@.len() as int) =~= from@);
    }
    (to, merged)
}

/// Pushes onto `to` the halves of `from` from `run.0` to `run.1` and from `run.1` to `run.2`,
/// merged: each two runs in order make one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.0 <= run.1 <= run.2 <= from@.len(),
        old(to)@.len() == run.0,
        old(to)@.to_multiset() == from@.take(run.0 as int).to_multiset(),
    ensures
        final(to)@.len() == run.2,
        final(to)@.to_multiset() == from@.take(run.2 as int).to_multiset(),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn merge<'a>(from: &[Half<'a>], run: (usize, usize, usize), to: &mut Vec<Half<'a>>) {
    let (lo, mid, hi) = run;
    let mut i = lo;
    let mut j = mid;
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(from@.subrange(lo as int, lo as int) =~= Seq::<Half<'a>>::empty());
        assert(from@.subrange(mid as int, mid as int) =~= Seq::<Half<'a>>::empty());
        Seq::<Half<'a>>::empty().to_multiset_ensures();
        vstd::multiset::lemma_multiset_empty_len(Seq::<Half<'a>>::empty().to_multiset());
        assert(Seq::<Half<'a>>::empty().to_multiset() =~= Multiset::<Half<'a>>::empty());
        assert(to@.to_multiset() =~= from@.take(lo as int).to_multiset()
            .add(from@.subrange(lo as int, i as int).to_multiset())
            .add(from@.subrange(mid as int, j as int).to_multiset()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= mid <= j <= hi <= from@.len(),
            to@.len() == lo + (i - lo) + (j - mid),
            to@.to_multiset() == from@.take(lo as int).to_multiset()
                .add(from@.subrange(lo as int, i as int).to_multiset())
                .add(from@.subrange(mid as int, j as int).to_multiset()),
        decreases (mid - i) + (hi - j),
    ))]
    while i < mid || j < hi {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = to@;
        }
        if j >= hi || i < mid && in_turn(&from[i], &from[j]) {
            to.push(from[i]);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(from@.subrange(lo as int, i + 1) =~= from@.subrange(lo as int, i as int).push(from@[i as int]));
                assert(to@.to_multiset() =~= from@.take(lo as int).to_multiset()
                    .add(from@.subrange(lo as int, i + 1).to_multiset())
                    .add(from@.subrange(mid as int, j as int).to_multiset()));
            }
            i += 1;
        } else {
            to.push(from[j]);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(from@.subrange(mid as int, j + 1) =~= from@.subrange(mid as int, j as int).push(from@[j as int]));
                assert(to@.to_multiset() =~= from@.take(lo as int).to_multiset()
                    .add(from@.subrange(lo as int, i as int).to_multiset())
                    .add(from@.subrange(mid as int, j + 1).to_multiset()));
            }
            j += 1;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::lemma_multiset_commutative;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(from@.take(hi as int) =~= from@.take(lo as int) + from@.subrange(lo as int, mid as int) + from@.subrange(mid as int, hi as int));
        assert(to@.to_multiset() =~= from@.take(hi as int).to_multiset());
    }
}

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
fn in_order_all(halves: &[Half<'_>]) -> bool {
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
fn in_turn(a: &Half<'_>, b: &Half<'_>) -> bool {
    let (ra, rb) = (rank(a.key), rank(b.key));
    if a.node != b.node {
        a.node < b.node
    } else if ra != rb {
        ra < rb
    } else {
        a.other <= b.other
    }
}
