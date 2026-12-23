//! The nodes two nodes both reach: both read whole and merged, or, when one has many more
//! edges than the other, the small one's targets looked up in the big one's bucket.

#[cfg(verus_keep_ghost)]
use super::*;
use crate::bucket::{Bucket, Seek};
use crate::edge::{Direction, Key, Label, NodeId};
use crate::graph::Graph;
use crate::store::Store;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The nodes that both `a` and `b` reach by edges of `label` in `direction`, ascending, each
    /// once, into `out` (cleared first).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            ascending(numbers(final(out)@)),
            forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
                targets(self.adjacent(a, label, direction)).contains(t)
                && targets(self.adjacent(b, label, direction)).contains(t),
    ))]
    pub(crate) fn common_neighbors_inner(
        &self,
        a: NodeId,
        b: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        let key = Key::new(label, direction);
        let (Some(x), Some(y)) = (self.bucket(a, key), self.bucket(b, key)) else {
            out.clear();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
                assert(numbers(out@) =~= Seq::<u32>::empty());
            }
            return;
        };
        let (da, db) = (x.count(), y.count());
        if u64::from(da) * LOOKUP_RATIO < u64::from(db) {
            self.common_by_lookup((a, &x), (b, &y), label, direction, out);
            return;
        }
        if u64::from(db) * LOOKUP_RATIO < u64::from(da) {
            self.common_by_lookup((b, &y), (a, &x), label, direction, out);
            return;
        }
        let (mut xs, mut ys) = self.buffer.take_lists();
        self.sorted_in(a, label, direction, &x, &mut xs);
        self.sorted_in(b, label, direction, &y, &mut ys);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert forall|t: u32| numbers(xs@).contains(t) <==> #[trigger] targets(self.adjacent(a, label, direction)).contains(t) by {
                assert(numbers(xs@).to_multiset().count(t) == targets(self.adjacent(a, label, direction)).to_multiset().count(t));
            }
            assert forall|t: u32| numbers(ys@).contains(t) <==> #[trigger] targets(self.adjacent(b, label, direction)).contains(t) by {
                assert(numbers(ys@).to_multiset().count(t) == targets(self.adjacent(b, label, direction)).to_multiset().count(t));
            }
        }
        intersect(&xs, &ys, out);
        self.buffer.put_lists((xs, ys));
    }

    /// [`Self::common_neighbors`] when the `big` node has many more edges than the `small` one,
    /// each given with its bucket: `small`'s targets, ascending, each looked up in `big`'s
    /// bucket, whose sorted leaves are searched rather than read whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
            has_key(self.heads@, small.0.number() as int, Key::of(label, direction)),
            *small.1 == bucket_at(&self.store, self.heads@, small.0.number() as int,
                key_at(self.heads@, small.0.number() as int, Key::of(label, direction))),
            has_key(self.heads@, big.0.number() as int, Key::of(label, direction)),
            *big.1 == bucket_at(&self.store, self.heads@, big.0.number() as int,
                key_at(self.heads@, big.0.number() as int, Key::of(label, direction))),
        ensures
            ascending(numbers(final(out)@)),
            forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
                targets(self.adjacent(small.0, label, direction)).contains(t)
                && targets(self.adjacent(big.0, label, direction)).contains(t),
    ))]
    fn common_by_lookup(
        &self,
        small: (NodeId, &Bucket),
        big: (NodeId, &Bucket),
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        let (mut xs, ys) = self.buffer.take_lists();
        self.sorted_in(small.0, label, direction, small.1, &mut xs);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert forall|t: u32| numbers(xs@).contains(t) <==> #[trigger] targets(self.adjacent(small.0, label, direction)).contains(t) by {
                assert(numbers(xs@).to_multiset().count(t) == targets(self.adjacent(small.0, label, direction)).to_multiset().count(t));
            }
        }
        out.clear();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = big.0.number() as int;
            let ghost key = Key::of(label, direction);
            let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
            self.lemma_bucket_of(n, key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(width));
        intersect_bucket(&xs, big.1, &self.store, out);
        self.buffer.put_lists((xs, ys));
    }
}

/// The nodes in both `xs` and `ys`, each ascending, into `out` (cleared first): ascending, each
/// once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        ordered(numbers(xs@)),
        ordered(numbers(ys@)),
    ensures
        ascending(numbers(final(out)@)),
        forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
            numbers(xs@).contains(t) && numbers(ys@).contains(t),
))]
fn intersect(xs: &[NodeId], ys: &[NodeId], out: &mut Vec<NodeId>) {
    out.clear();
    let mut j: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        ordered(numbers(xs@)),
        ordered(numbers(ys@)),
        i <= xs@.len(),
        j <= ys@.len(),
        ascending(numbers(out@)),
        i == 0 ==> out@.len() == 0,
        forall|k: int| 0 <= k < j && i < xs@.len() ==> #[trigger] ys@[k].number() < xs@[i as int].number(),
        forall|k: int| 0 <= k < out@.len() && i > 0 ==> #[trigger] out@[k].number() <= xs@[i - 1].number(),
        forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
            (exists|k: int| 0 <= k < i && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t),
    ensures
        ascending(numbers(out@)),
        forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
            (exists|k: int| 0 <= k < xs@.len() && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t),
    decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        let Some(&x) = xs.get(i) else {
            break;
        };
        j = first_from(ys, j, x);
        let met = holds(ys, j, x);
        let fresh = !is_last(out, x);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out@;
            lemma_met(ys@, j as int, x.number());
            if i > 0 {
                assert(numbers(xs@)[i - 1] <= numbers(xs@)[i as int]);
            }
        }
        if met && fresh {
            out.push(x);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_rising_step(before, out@, x, met && fresh, i, xs@);
            assert forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
                (exists|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t) by {
                if numbers(out@).contains(t) && !numbers(before).contains(t) {
                    let k = choose|k: int| 0 <= k < numbers(out@).len() && numbers(out@)[k] == t;
                    if k < before.len() {
                        assert(numbers(before)[k] == t);
                    }
                    assert(xs@[i as int].number() == t);
                }
                if (exists|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t)
                    && !(exists|k: int| 0 <= k < i && #[trigger] xs@[k].number() == t) {
                    let k = choose|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t;
                    assert(k == i);
                    assert(t == x.number());
                    if met && fresh {
                        assert(numbers(out@)[before.len() as int] == t);
                    }
                    if !fresh {
                        assert(before[before.len() - 1].number() == t);
                        assert(numbers(before)[before.len() - 1] == t);
                    }
                }
                if numbers(before).contains(t) {
                    let k = choose|k: int| 0 <= k < numbers(before).len() && numbers(before)[k] == t;
                    assert(numbers(out@)[k] == t);
                }
            }
            if i + 1 < xs@.len() {
                assert forall|k: int| 0 <= k < j implies #[trigger] ys@[k].number() < xs@[i + 1].number() by {
                    assert(numbers(xs@)[i as int] <= numbers(xs@)[i + 1]);
                }
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_in_numbers(xs@);
    }
}

/// How many times more edges one end of [`Graph::common_neighbors`] must have than the other
/// for the small end's targets to be looked up in the large end's bucket instead of both being
/// read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LOOKUP_RATIO: u64 = 16;

/// The nodes of `xs`, ascending, that `bucket` holds as targets, into `out` (cleared first):
/// ascending, each once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
        ordered(numbers(xs@)),
        old(out)@.len() == 0,
    ensures
        ascending(numbers(final(out)@)),
        forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
            numbers(xs@).contains(t) && targets(bucket.edges_in(store, width)).contains(t),
))]
fn intersect_bucket<M: Memory>(
    xs: &[NodeId],
    bucket: &Bucket,
    store: &Store<M>,
    out: &mut Vec<NodeId>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost es = bucket.edges_in(store, width);
        lemma_in_targets(es);
    }
    let mut seek = Seek::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        seek.lemma_fresh(store, *bucket, width);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        store.wf(),
        bucket.ok(store, node, width),
        seek.fits_in(store, *bucket, width),
        es == bucket.edges_in(store, width),
        forall|t: u32| #[trigger] targets(es).contains(t) <==> exists|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == t,
        ordered(numbers(xs@)),
        i <= xs@.len(),
        ascending(numbers(out@)),
        i == 0 ==> out@.len() == 0,
        forall|k: int| 0 <= k < out@.len() && i > 0 ==> #[trigger] out@[k].number() <= xs@[i - 1].number(),
        forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
            (exists|k: int| 0 <= k < i && #[trigger] xs@[k].number() == t) && targets(es).contains(t),
    ensures
        ascending(numbers(out@)),
        forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
            (exists|k: int| 0 <= k < xs@.len() && #[trigger] xs@[k].number() == t) && targets(es).contains(t),
    decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        let Some(&x) = xs.get(i) else {
            break;
        };
        let fresh = !is_last(out, x);
        let met = fresh && {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            bucket.contains_next(store, &mut seek, x.id())
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out@;
            if i > 0 {
                assert(numbers(xs@)[i - 1] <= numbers(xs@)[i as int]);
            }
        }
        if met {
            out.push(x);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_rising_step(before, out@, x, met, i, xs@);
            assert forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
                (exists|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t) && targets(es).contains(t) by {
                if numbers(out@).contains(t) && !numbers(before).contains(t) {
                    let k = choose|k: int| 0 <= k < numbers(out@).len() && numbers(out@)[k] == t;
                    if k < before.len() {
                        assert(numbers(before)[k] == t);
                    }
                    assert(xs@[i as int].number() == t);
                }
                if (exists|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t) && targets(es).contains(t)
                    && !(exists|k: int| 0 <= k < i && #[trigger] xs@[k].number() == t) {
                    let k = choose|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t;
                    assert(k == i);
                    assert(t == x.number());
                    if met {
                        assert(numbers(out@)[before.len() as int] == t);
                    }
                    if !fresh {
                        assert(before[before.len() - 1].number() == t);
                        assert(numbers(before)[before.len() - 1] == t);
                    }
                }
                if numbers(before).contains(t) {
                    let k = choose|k: int| 0 <= k < numbers(before).len() && numbers(before)[k] == t;
                    assert(numbers(out@)[k] == t);
                }
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_in_numbers(xs@);
    }
}

/// The first place from `j` on where `ys`, ascending, holds `x` or a node past it; its length if
/// none does.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ordered(numbers(ys@)),
        j <= ys@.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys@[k].number() < x.number(),
    ensures
        j <= r <= ys@.len(),
        forall|k: int| 0 <= k < r ==> #[trigger] ys@[k].number() < x.number(),
        r < ys@.len() ==> ys@[r as int].number() >= x.number(),
))]
fn first_from(ys: &[NodeId], mut j: usize, x: NodeId) -> usize {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost j0 = j;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        j0 <= j <= ys@.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys@[k].number() < x.number(),
    ensures
        j0 <= j <= ys@.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys@[k].number() < x.number(),
        j < ys@.len() ==> ys@[j as int].number() >= x.number(),
    decreases ys@.len() - j,
    ))]
    while j < ys.len() {
        let Some(&y) = ys.get(j) else {
            break;
        };
        if y.id() >= x.id() {
            break;
        }
        j += 1;
    }
    j
}

/// Whether `nodes` holds `x` at `j`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (j < nodes@.len() && nodes@[j as int].number() == x.number()),
))]
fn holds(nodes: &[NodeId], j: usize, x: NodeId) -> bool {
    match nodes.get(j) {
        Some(&y) => y.id() == x.id(),
        None => false,
    }
}

/// Whether `x` is the last of `nodes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (nodes@.len() > 0 && nodes@[nodes@.len() - 1].number() == x.number()),
))]
fn is_last(nodes: &[NodeId], x: NodeId) -> bool {
    match nodes.len().checked_sub(1) {
        Some(k) => holds(nodes, k, x),
        None => false,
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// `x` is among `ys`, ascending, exactly when it is at `j`, the first place not below it.
proof fn lemma_met(ys: Seq<NodeId>, j: int, x: u32)
    requires
        ordered(numbers(ys)),
        0 <= j <= ys.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys[k].number() < x,
        j < ys.len() ==> ys[j].number() >= x,
    ensures
        numbers(ys).contains(x) <==> j < ys.len() && ys[j].number() == x,
{
    if numbers(ys).contains(x) {
        let k = choose|k: int| 0 <= k < numbers(ys).len() && numbers(ys)[k] == x;
        if k >= j {
            assert(numbers(ys)[j] <= numbers(ys)[k]);
        }
    }
    if j < ys.len() && ys[j].number() == x {
        assert(numbers(ys)[j] == x);
    }
}

/// A number is among `es`' targets exactly when some edge of `es` has it.
proof fn lemma_in_targets(es: Seq<(u32, Seq<u8>)>)
    ensures
        forall|t: u32| #[trigger] targets(es).contains(t) <==> exists|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == t,
{
    assert forall|t: u32| #[trigger] targets(es).contains(t) <==> exists|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == t by {
        if targets(es).contains(t) {
            let k = choose|k: int| 0 <= k < targets(es).len() && targets(es)[k] == t;
            assert(es[k].0 == t);
        }
        if exists|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == t {
            let k = choose|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == t;
            assert(targets(es)[k] == t);
        }
    }
}

/// A number is among `xs`' numbers exactly when some node of `xs` has it.
proof fn lemma_in_numbers(xs: Seq<NodeId>)
    ensures
        forall|t: u32| #[trigger] numbers(xs).contains(t) <==> exists|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t,
{
    assert forall|t: u32| #[trigger] numbers(xs).contains(t) <==> exists|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t by {
        if numbers(xs).contains(t) {
            let k = choose|k: int| 0 <= k < numbers(xs).len() && numbers(xs)[k] == t;
            assert(xs[k].number() == t);
        }
        if exists|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t {
            let k = choose|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t;
            assert(numbers(xs)[k] == t);
        }
    }
}

/// Pushing `x`, at least every node of `before` and not its last, onto a rising `before` keeps it
/// rising, and every node then is at most `xs[i]`, which `x` is.
proof fn lemma_rising_step(before: Seq<NodeId>, after: Seq<NodeId>, x: NodeId, pushed: bool, i: usize, xs: Seq<NodeId>)
    requires
        i < xs.len(),
        x == xs[i as int],
        ascending(numbers(before)),
        forall|k: int| 0 <= k < before.len() && i > 0 ==> #[trigger] before[k].number() <= xs[i - 1].number(),
        i > 0 ==> xs[i - 1].number() <= xs[i as int].number(),
        i == 0 ==> before.len() == 0,
        pushed ==> after == before.push(x),
        pushed ==> before.len() == 0 || before[before.len() - 1].number() != x.number(),
        !pushed ==> after == before,
    ensures
        ascending(numbers(after)),
        forall|k: int| 0 <= k < after.len() ==> #[trigger] after[k].number() <= xs[i as int].number(),
{
    if pushed {
        assert forall|a: int, b: int| 0 <= a < b < numbers(after).len() implies #[trigger] numbers(after)[a] < #[trigger] numbers(after)[b] by {
            if b == before.len() {
                let last = before.len() - 1;
                assert(before[a].number() <= before[last].number()) by {
                    if a < last {
                        assert(numbers(before)[a] < numbers(before)[last]);
                    }
                }
            } else {
                assert(numbers(before)[a] < numbers(before)[b]);
            }
        }
    } else {
        assert(numbers(after) == numbers(before));
    }
}

} // verus!
