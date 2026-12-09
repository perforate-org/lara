//! The order a load puts the halves of its edges in: by node, the rank of the key, then the
//! other end, so that each bucket's halves form a run, sorted.

use super::super::model::{Edge, edge_of, edges_from};
use super::total::total;
use crate::edge::{Direction, Key};
use crate::record::{lemma_rank_unique, rank_of};
use vstd::multiset::Multiset;
use vstd::prelude::*;

verus! {

/// A half of an edge, for the proofs: the node it is kept at, the key of its bucket there, the
/// other end and the value.
pub(super) type Seen = (u32, Key, u32, Seq<u8>);

/// `a` sorts no later than `b`: by node, the rank of the key, then the other end.
pub(super) open spec fn sorts_before(a: Seen, b: Seen) -> bool {
    ||| a.0 < b.0
    ||| a.0 == b.0 && rank_of(a.1) < rank_of(b.1)
    ||| a.0 == b.0 && rank_of(a.1) == rank_of(b.1) && a.2 <= b.2
}

/// The halves are in order.
pub(super) open spec fn in_order(s: Seq<Seen>) -> bool {
    forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a <= b < s.len() ==> sorts_before(s[a], s[b])
}

/// The halves go to the same bucket.
pub(super) open spec fn alike(a: Seen, b: Seen) -> bool {
    a.0 == b.0 && a.1 == b.1
}

/// A run of halves to one bucket starts at `p`.
pub(super) open spec fn starts(s: Seq<Seen>, p: int) -> bool {
    p == 0 || !alike(s[p - 1], s[p])
}

/// How many halves the run from `p` holds.
pub(super) open spec fn span(s: Seq<Seen>, p: int) -> int
    decreases s.len() - p,
{
    if 0 <= p && p + 1 < s.len() && alike(s[p], s[p + 1]) {
        1 + span(s, p + 1)
    } else {
        1
    }
}

/// A run holds at least one half.
pub(super) proof fn lemma_span_pos(s: Seq<Seen>, p: int)
    ensures
        span(s, p) >= 1,
    decreases s.len() - p,
{
    if 0 <= p && p + 1 < s.len() && alike(s[p], s[p + 1]) {
        lemma_span_pos(s, p + 1);
    }
}

/// How many runs before `p` are of node `m`.
pub(super) open spec fn runs_before(s: Seq<Seen>, p: int, m: u32) -> int
    decreases p,
{
    if p <= 0 || p > s.len() {
        0
    } else {
        runs_before(s, p - 1, m) + if starts(s, p - 1) && s[p - 1].0 == m { 1int } else { 0 }
    }
}

/// What a half puts in the half of the graph of direction `d`: its edge, if its key is of `d`.
pub(super) open spec fn gain(v: Seen, d: Direction) -> Multiset<Edge> {
    if v.1.direction_of() == d {
        Multiset::empty().insert(edge_of(v.0 as int, v.1, (v.2, v.3)))
    } else {
        Multiset::empty()
    }
}

/// The halves from `at` to `e`, all to one bucket, the half after them to another, are the run
/// from `at`, and add one run to `at`'s node.
pub(super) proof fn lemma_run(s: Seq<Seen>, at: int, e: int)
    requires
        0 <= at < e <= s.len(),
        forall|q: int| at <= q < e ==> alike(#[trigger] s[q], s[at]),
        e == s.len() || !alike(s[e - 1], s[e]),
    ensures
        span(s, at) == e - at,
        e == s.len() || starts(s, e),
        forall|m: u32| #[trigger] runs_before(s, e, m)
            == runs_before(s, at, m) + if starts(s, at) && s[at].0 == m { 1int } else { 0 },
    decreases e - at,
{
    if at + 1 < e {
        assert(alike(s[at + 1], s[at]));
        assert forall|q: int| at + 1 <= q < e implies alike(#[trigger] s[q], s[at + 1]) by {
            assert(alike(s[q], s[at]));
        }
        lemma_run(s, at + 1, e);
        assert(!starts(s, at + 1));
        assert forall|m: u32| #[trigger] runs_before(s, e, m)
            == runs_before(s, at, m) + if starts(s, at) && s[at].0 == m { 1int } else { 0 } by {
            assert(runs_before(s, at + 1, m) == runs_before(s, at, m) + if starts(s, at) && s[at].0 == m { 1int } else { 0 });
        }
    } else {
        assert forall|m: u32| #[trigger] runs_before(s, e, m)
            == runs_before(s, at, m) + if starts(s, at) && s[at].0 == m { 1int } else { 0 } by {}
    }
}

/// Fewer runs start before an earlier place.
pub(super) proof fn lemma_runs_rise(s: Seq<Seen>, p: int, q: int, m: u32)
    requires
        0 <= p <= q <= s.len(),
    ensures
        runs_before(s, p, m) <= runs_before(s, q, m),
    decreases q - p,
{
    if p < q {
        lemma_runs_rise(s, p, q - 1, m);
    }
}

/// No run starts before `p` at a node no half before `p` is kept at.
pub(super) proof fn lemma_runs_none(s: Seq<Seen>, p: int, m: u32)
    requires
        0 <= p <= s.len(),
        forall|i: int| 0 <= i < p ==> #[trigger] s[i].0 != m,
    ensures
        runs_before(s, p, m) == 0,
    decreases p,
{
    if p > 0 {
        lemma_runs_none(s, p - 1, m);
    }
}

/// In order, a half past the run from `at`, which ends at `e`, goes to another bucket.
pub(super) proof fn lemma_apart(s: Seq<Seen>, at: int, e: int, p: int)
    requires
        in_order(s),
        0 <= at < e <= p < s.len(),
        alike(s[e - 1], s[at]),
        !alike(s[e - 1], s[e]),
    ensures
        !alike(s[p], s[at]),
{
    if alike(s[p], s[at]) {
        assert(sorts_before(s[at], s[e]));
        assert(sorts_before(s[e], s[p]));
        assert(s[e].0 == s[at].0);
        assert(rank_of(s[e].1) == rank_of(s[at].1));
        lemma_rank_unique(s[e].1, s[at].1);
    }
}

/// The halves of a run to node `n`'s bucket of `key` add, in the half of `key`'s direction, the
/// edges the bucket holds once it holds their other ends and values, and nothing elsewhere.
pub(super) proof fn lemma_run_gain(s: Seq<Seen>, at: int, ps: Seq<(u32, Seq<u8>)>, n: u32, key: Key, d: Direction)
    requires
        0 <= at,
        at + ps.len() <= s.len(),
        forall|j: int| 0 <= j < ps.len() ==> (#[trigger] s[at + j]).0 == n && s[at + j].1 == key
            && ps[j] == (s[at + j].2, s[at + j].3),
    ensures
        total(s.subrange(at, at + ps.len()), |v: Seen| gain(v, d))
            == if key.direction_of() == d { edges_from(n as int, key, ps) } else { Multiset::empty() },
    decreases ps.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let k = ps.len() as int;
    if k > 0 {
        let rest = ps.drop_last();
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] s[at + j]).0 == n && s[at + j].1 == key
            && rest[j] == (s[at + j].2, s[at + j].3) by {
            assert(rest[j] == ps[j]);
        }
        lemma_run_gain(s, at, rest, n, key, d);
        assert(s.subrange(at, at + k).drop_last() =~= s.subrange(at, at + k - 1));
        assert(s.subrange(at, at + k).last() == s[at + k - 1]);
        assert(ps.last() == ps[k - 1]);
        assert(total(s.subrange(at, at + k), |v: Seen| gain(v, d))
            =~= if key.direction_of() == d { edges_from(n as int, key, ps) } else { Multiset::empty() });
    } else {
        assert(s.subrange(at, at) =~= Seq::<Seen>::empty());
    }
}

} // verus!
