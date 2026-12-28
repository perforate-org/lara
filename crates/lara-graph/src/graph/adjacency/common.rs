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

/// Some of a node's edges: those of one label in one direction.
type Side = (NodeId, Label, Direction);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The nodes at the other ends of both `one`'s edges and `other`'s, ascending, each once, into
    /// `out` (cleared first).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            ascending(numbers(final(out)@)),
            forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
                targets(self.adjacent(one.0, one.1, one.2)).contains(t)
                && targets(self.adjacent(other.0, other.1, other.2)).contains(t),
    ))]
    pub(crate) fn common_neighbors_inner(&self, one: Side, other: Side, out: &mut Vec<NodeId>) {
        let found = (
            self.bucket(one.0, Key::new(one.1, one.2)),
            self.bucket(other.0, Key::new(other.1, other.2)),
        );
        let (Some(x), Some(y)) = found else {
            out.clear();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
                assert(numbers(out@) =~= Seq::<u32>::empty());
            }
            return;
        };
        let (few, many) = if x.count() <= y.count() {
            ((one, &x), (other, &y))
        } else {
            ((other, &y), (one, &x))
        };
        if u64::from(few.1.count()) * LOOKUP_RATIO < u64::from(many.1.count()) {
            self.common_by_lookup(few, many, out);
            return;
        }
        let (mut xs, mut ys) = self.buffer.take_lists();
        self.sorted_in(few.0.0, few.0.1, few.0.2, few.1, &mut xs);
        self.sorted_in(many.0.0, many.0.1, many.0.2, many.1, &mut ys);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            let (near, far) = (self.adjacent(few.0.0, few.0.1, few.0.2), self.adjacent(many.0.0, many.0.1, many.0.2));
            assert forall|t: u32| numbers(xs@).contains(t) <==> #[trigger] targets(near).contains(t) by {
                assert(numbers(xs@).to_multiset().count(t) == targets(near).to_multiset().count(t));
            }
            assert forall|t: u32| numbers(ys@).contains(t) <==> #[trigger] targets(far).contains(t) by {
                assert(numbers(ys@).to_multiset().count(t) == targets(far).to_multiset().count(t));
            }
        }
        // A canister pays for instructions, not for time, so on Wasm lists of about one length are
        // merged.
        if cfg!(target_family = "wasm") && ys.len() / 4 < xs.len() {
            merge(&xs, &ys, out);
        } else {
            intersect_blocks(&xs, &ys, out);
        }
        self.buffer.put_lists((xs, ys));
    }

    /// [`Self::common_neighbors_inner`] when the `big` node has many more edges than the `small` one,
    /// each given with its bucket: `small`'s targets, ascending, each looked up in `big`'s
    /// bucket, whose sorted leaves are searched rather than read whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
            has_key(self.heads@, small.0.0.number() as int, Key::of(small.0.1, small.0.2)),
            *small.1 == bucket_at(&self.store, self.heads@, small.0.0.number() as int,
                key_at(self.heads@, small.0.0.number() as int, Key::of(small.0.1, small.0.2))),
            has_key(self.heads@, big.0.0.number() as int, Key::of(big.0.1, big.0.2)),
            *big.1 == bucket_at(&self.store, self.heads@, big.0.0.number() as int,
                key_at(self.heads@, big.0.0.number() as int, Key::of(big.0.1, big.0.2))),
        ensures
            ascending(numbers(final(out)@)),
            forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
                targets(self.adjacent(small.0.0, small.0.1, small.0.2)).contains(t)
                && targets(self.adjacent(big.0.0, big.0.1, big.0.2)).contains(t),
    ))]
    fn common_by_lookup(
        &self,
        small: (Side, &Bucket),
        big: (Side, &Bucket),
        out: &mut Vec<NodeId>,
    ) {
        let (mut xs, ys) = self.buffer.take_lists();
        self.sorted_in(small.0.0, small.0.1, small.0.2, small.1, &mut xs);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert forall|t: u32| numbers(xs@).contains(t) <==> #[trigger] targets(self.adjacent(small.0.0, small.0.1, small.0.2)).contains(t) by {
                assert(numbers(xs@).to_multiset().count(t) == targets(self.adjacent(small.0.0, small.0.1, small.0.2)).to_multiset().count(t));
            }
        }
        out.clear();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = big.0.0.number() as int;
            let ghost key = Key::of(big.0.1, big.0.2);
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
/// once. Walked node by node, which takes the fewest instructions where they are about as long,
/// but branches on each, which a processor guesses wrong about as often as not.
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
fn merge(xs: &[NodeId], ys: &[NodeId], out: &mut Vec<NodeId>) {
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

/// The nodes in both `xs` and `ys`, each ascending, into `out` (cleared first): ascending, each
/// once.
///
/// Each of `xs`' nodes is sought in `ys` from where the one before was found: whole blocks of
/// [`BLOCK`] whose last node is below it are skipped, then the block it can be in is searched.
/// Only the skip branches on what the lists hold, so the processor seldom guesses wrong; it is
/// fastest with the shorter list as `xs`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        ordered(numbers(xs@)),
        ordered(numbers(ys@)),
    ensures
        ascending(numbers(final(out)@)),
        forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
            numbers(xs@).contains(t) && numbers(ys@).contains(t),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves: no more are found than nodes were sought"
)]
fn intersect_blocks(xs: &[NodeId], ys: &[NodeId], out: &mut Vec<NodeId>) {
    out.clear();
    out.resize(xs.len(), NodeId::new(0));
    let mut rest = ys;
    let mut found: usize = 0;
    let mut i: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut j: int = 0;
        assert(rest@ =~= ys@.skip(0));
        assert(numbers(out@.take(0)) =~= Seq::<u32>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        ordered(numbers(xs@)),
        ordered(numbers(ys@)),
        found <= i <= xs@.len(),
        out@.len() == xs@.len(),
        0 <= j <= ys@.len(),
        rest@ == ys@.skip(j),
        ascending(numbers(out@.take(found as int))),
        forall|k: int| 0 <= k < j && i < xs@.len() ==> #[trigger] ys@[k].number() < xs@[i as int].number(),
        forall|k: int| 0 <= k < found && i > 0 ==> #[trigger] out@.take(found as int)[k].number() <= xs@[i - 1].number(),
        forall|t: u32| #[trigger] numbers(out@.take(found as int)).contains(t) <==>
            among(xs@, i as int, t) && numbers(ys@).contains(t),
    ensures
        found <= xs@.len(),
        out@.len() == xs@.len(),
        ascending(numbers(out@.take(found as int))),
        forall|t: u32| #[trigger] numbers(out@.take(found as int)).contains(t) <==>
            among(xs@, xs@.len() as int, t) && numbers(ys@).contains(t),
    decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        let x = xs[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out@.take(found as int);
            let ghost was = rest@;
            lemma_rest_ordered(ys@, j);
        }
        rest = skip_below(rest, x);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_rest_ordered(was, was.len() - rest@.len());
        }
        let met = starts_with(rest, x);
        // A parallel edge's node was met, or not, as the one before.
        let fresh = i == 0 || xs[i - 1].id() != x.id();
        // Written whether it is met or not, and kept by the count: no branch to guess.
        out[found] = x;
        #[cfg(verus_keep_ghost)]
        proof! {
            let gone = was.len() - rest@.len();
            assert(rest@ =~= ys@.skip(j + gone));
            assert forall|k: int| 0 <= k < j + gone implies #[trigger] ys@[k].number() < x.number() by {
                if k >= j {
                    assert(was[k - j] == ys@[k]);
                }
            }
            j = j + gone;
            lemma_in_rest(ys@, j, rest@, x.number());
            if i > 0 {
                assert(numbers(xs@)[i - 1] <= numbers(xs@)[i as int]);
            }
        }
        if met & fresh {
            found += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let after = out@.take(found as int);
            if met && fresh {
                assert(after =~= before.push(x));
                if before.len() > 0 {
                    assert(before[before.len() - 1].number() <= xs@[i - 1].number());
                }
            } else {
                assert(after =~= before);
            }
            lemma_rising_step(before, after, x, met && fresh, i, xs@);
            lemma_found_step((xs@, i as int), ys@, before, after);
            if i + 1 < xs@.len() {
                assert(numbers(xs@)[i as int] <= numbers(xs@)[i + 1]);
            }
        }
        i += 1;
    }
    out.truncate(found);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_in_numbers(xs@);
    }
}

/// How many nodes [`intersect_blocks`] skips or searches at once: as many as a cache line holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLOCK: usize = 16;

/// What is left of `ys`, ascending, past the whole blocks at its front whose nodes are all below
/// `x`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ordered(numbers(ys@)),
    ensures
        r@.len() <= ys@.len(),
        r@ == ys@.skip(ys@.len() - r@.len()),
        forall|k: int| 0 <= k < ys@.len() - r@.len() ==> #[trigger] ys@[k].number() < x.number(),
        r@.len() >= BLOCK ==> r@[BLOCK - 1].number() >= x.number(),
))]
#[expect(clippy::indexing_slicing, reason = "in bounds, as Verus proves")]
#[inline]
fn skip_below(ys: &[NodeId], x: NodeId) -> &[NodeId] {
    let mut rest = ys;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ys@.skip(0) =~= ys@);
    }
    // Bound: slice: `rest` is shorter by a block each time.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        ordered(numbers(ys@)),
        rest@.len() <= ys@.len(),
        rest@ == ys@.skip(ys@.len() - rest@.len()),
        forall|k: int| 0 <= k < ys@.len() - rest@.len() ==> #[trigger] ys@[k].number() < x.number(),
    ensures
        rest@.len() <= ys@.len(),
        rest@ == ys@.skip(ys@.len() - rest@.len()),
        forall|k: int| 0 <= k < ys@.len() - rest@.len() ==> #[trigger] ys@[k].number() < x.number(),
        rest@.len() >= BLOCK ==> rest@[BLOCK - 1].number() >= x.number(),
    decreases rest@.len(),
    ))]
    while rest.len() >= BLOCK && rest[BLOCK - 1].id() < x.id() {
        let (_block, after) = rest.split_at(BLOCK);
        #[cfg(verus_keep_ghost)]
        proof! {
            let from = ys@.len() - rest@.len();
            assert forall|k: int| 0 <= k < from + BLOCK implies #[trigger] ys@[k].number() < x.number() by {
                if k >= from {
                    assert(numbers(ys@)[k] <= numbers(ys@)[from + BLOCK - 1]);
                    assert(rest@[BLOCK - 1] == ys@[from + BLOCK - 1]);
                }
            }
            assert(after@ =~= ys@.skip(from + BLOCK));
        }
        rest = after;
    }
    rest
}

/// Whether `x` is among the first [`BLOCK`] nodes of `ys`, ascending, the last of which is not
/// below it, or among all of them if there are fewer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ordered(numbers(ys@)),
        ys@.len() >= BLOCK ==> ys@[BLOCK - 1].number() >= x.number(),
    ensures
        r == exists|k: int| 0 <= k < ys@.len() && #[trigger] ys@[k].number() == x.number(),
))]
#[expect(clippy::indexing_slicing, reason = "in bounds, as Verus proves")]
#[inline]
fn starts_with(ys: &[NodeId], x: NodeId) -> bool {
    if ys.len() < BLOCK {
        let low = first_from(ys, 0, x);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_first_not_below(ys@, low as int, x.number());
        }
        return holds(ys, low, x);
    }
    let mut low: usize = 0;
    let mut half = BLOCK / 2;
    // The first node not below `x` is one of the `2 * half` from `low` on, or, at the end, the one
    // there.
    // Bound: constant: halves of `BLOCK`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        ordered(numbers(ys@)),
        ys@.len() >= BLOCK,
        half == 8 || half == 4 || half == 2 || half == 1 || half == 0,
        low + 2 * half <= BLOCK,
        low < BLOCK,
        forall|k: int| 0 <= k < low ==> #[trigger] ys@[k].number() < x.number(),
        half > 0 ==> ys@[low + 2 * half - 1].number() >= x.number(),
        half == 0 ==> ys@[low as int].number() >= x.number(),
    ensures
        low < BLOCK,
        forall|k: int| 0 <= k < low ==> #[trigger] ys@[k].number() < x.number(),
        ys@[low as int].number() >= x.number(),
    decreases half,
    ))]
    while half > 0 {
        let below = ys[low + half - 1].id() < x.id();
        #[cfg(verus_keep_ghost)]
        proof! {
            if below {
                assert forall|k: int| 0 <= k < low + half implies #[trigger] ys@[k].number() < x.number() by {
                    assert(numbers(ys@)[k] <= numbers(ys@)[low + half - 1]);
                }
            }
        }
        low += if below { half } else { 0 };
        half /= 2;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_first_not_below(ys@, low as int, x.number());
    }
    ys[low].id() == x.id()
}

/// How many times more edges one end of [`Graph::common_neighbors`] must have than the other
/// for the small end's targets to be looked up in the large end's bucket instead of both being
/// read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LOOKUP_RATIO: u64 = 48;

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

/// Whether one of the first `n` nodes of `xs` is numbered `t`.
spec fn among(xs: Seq<NodeId>, n: int, t: u32) -> bool {
    exists|k: int| 0 <= k < n && #[trigger] xs[k].number() == t
}

/// `after` holds what `ys` has of `xs`' first `i + 1` nodes when `before` holds what it has of the
/// first `i` and `after` is `before` with node `i` pushed, if `ys` has it and it is not the one
/// before it again.
proof fn lemma_found_step(at: (Seq<NodeId>, int), ys: Seq<NodeId>, before: Seq<NodeId>, after: Seq<NodeId>)
    requires
        0 <= at.1 < at.0.len(),
        after == if numbers(ys).contains(at.0[at.1].number())
            && (at.1 == 0 || at.0[at.1 - 1].number() != at.0[at.1].number()) { before.push(at.0[at.1]) } else { before },
        forall|t: u32| #[trigger] numbers(before).contains(t) <==> among(at.0, at.1, t) && numbers(ys).contains(t),
    ensures
        forall|t: u32| #[trigger] numbers(after).contains(t) <==> among(at.0, at.1 + 1, t) && numbers(ys).contains(t),
{
    let (xs, i) = at;
    lemma_in_numbers(before);
    lemma_in_numbers(after);
    assert forall|t: u32| #[trigger] numbers(after).contains(t) <==>
        among(xs, i + 1, t) && numbers(ys).contains(t) by {
        if numbers(after).contains(t) && !numbers(before).contains(t) {
            let k = choose|k: int| 0 <= k < after.len() && #[trigger] after[k].number() == t;
            if k < before.len() {
                assert(before[k].number() == t);
            }
            assert(xs[i].number() == t);
        }
        if numbers(before).contains(t) {
            let k = choose|k: int| 0 <= k < before.len() && #[trigger] before[k].number() == t;
            assert(after[k].number() == t);
        }
        if among(xs, i + 1, t) && numbers(ys).contains(t) && !numbers(before).contains(t) {
            let k = choose|k: int| 0 <= k < i + 1 && #[trigger] xs[k].number() == t;
            assert(k == i);
            if i > 0 && xs[i - 1].number() == t {
                assert(among(xs, i, t));
            }
            assert(after[before.len() as int].number() == t);
        }
    }
}

/// What is left of an ascending `ys` past its first `j` nodes ascends.
proof fn lemma_rest_ordered(ys: Seq<NodeId>, j: int)
    requires
        ordered(numbers(ys)),
        0 <= j <= ys.len(),
    ensures
        ordered(numbers(ys.skip(j))),
{
    assert forall|a: int, b: int| 0 <= a <= b < numbers(ys.skip(j)).len()
        implies #[trigger] numbers(ys.skip(j))[a] <= #[trigger] numbers(ys.skip(j))[b] by {
        assert(numbers(ys)[j + a] <= numbers(ys)[j + b]);
    }
}

/// `x` is among `ys`, ascending, exactly when it is at `j`, the first place not below it.
proof fn lemma_first_not_below(ys: Seq<NodeId>, j: int, x: u32)
    requires
        ordered(numbers(ys)),
        0 <= j <= ys.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys[k].number() < x,
        j < ys.len() ==> ys[j].number() >= x,
    ensures
        (exists|k: int| 0 <= k < ys.len() && #[trigger] ys[k].number() == x) == (j < ys.len() && ys[j].number() == x),
{
    lemma_met(ys, j, x);
    lemma_in_numbers(ys);
}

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

/// `x` is among `ys` exactly when it is in `rest`, which is `ys` from `j` on, everything before
/// which is below it.
proof fn lemma_in_rest(ys: Seq<NodeId>, j: int, rest: Seq<NodeId>, x: u32)
    requires
        0 <= j <= ys.len(),
        rest == ys.skip(j),
        forall|k: int| 0 <= k < j ==> #[trigger] ys[k].number() < x,
    ensures
        (exists|k: int| 0 <= k < rest.len() && #[trigger] rest[k].number() == x) == numbers(ys).contains(x),
{
    lemma_in_numbers(ys);
    if exists|k: int| 0 <= k < rest.len() && #[trigger] rest[k].number() == x {
        let k = choose|k: int| 0 <= k < rest.len() && #[trigger] rest[k].number() == x;
        assert(ys[j + k].number() == x);
    }
    if numbers(ys).contains(x) {
        let k = choose|k: int| 0 <= k < ys.len() && #[trigger] ys[k].number() == x;
        assert(rest[k - j].number() == x);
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
