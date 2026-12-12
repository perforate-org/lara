//! Reading a bucket's edges in ascending order of target, with their values, from a target on,
//! until the caller stops.
//!
//! A chunk whose targets ascend is handed out as read; a hub leaf's tail is sorted and merged
//! into the rest of its leaf first. Chunks follow one another in order of target, so the edges
//! come out in order, and when the caller stops, every edge below the last one's target has
//! come out: none is left in the chunks the cursor has yet to read.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{BUFFER, Chunk, Cursor, TARGETS, VALUES, Values, read_run};
use crate::bucket::hub::Entry;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::lemma_order_below;
use crate::bucket::merge;
#[cfg(verus_keep_ghost)]
use crate::bucket::merge::{
    by_target, copied, holds, indices, key_of, lemma_key_of, lemma_map_multiset,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::lemma_values_wide;
use crate::bucket::{Bucket, TAIL_ROOM, Tier, array, index};
use crate::edge::NodeId;
use crate::store::Store;
use crate::store::le;
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of the room a leaf with a tail is merged into: its targets, then its values.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MERGED: usize = 8192;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// How many of `es` are edge `e`, if its target is `from` or above; none otherwise.
pub open spec fn kept(es: Seq<(u32, Seq<u8>)>, from: int, e: (u32, Seq<u8>)) -> nat {
    if e.0 >= from { es.to_multiset().count(e) } else { 0 }
}

/// `log` ascends by target, from `from` on, and holds the edges of `es` to `from` or above:
/// each as often as `es` does, or, when the walk was stopped, none more often, and those below
/// the last one's target as often.
pub open spec fn rising_from(log: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, from: int, stopped: bool) -> bool {
    &&& ordered(targets(log))
    &&& forall|i: int| 0 <= i < log.len() ==> #[trigger] log[i].0 >= from
    &&& if stopped {
        &&& log.len() > 0
        &&& forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) <= kept(es, from, e)
            && (e.0 < log.last().0 ==> log.to_multiset().count(e) == kept(es, from, e))
    } else {
        forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == kept(es, from, e)
    }
}

/// [`kept`] of `a + b` adds up.
proof fn lemma_kept_add(a: Seq<(u32, Seq<u8>)>, b: Seq<(u32, Seq<u8>)>, from: int)
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(a + b, from, e) == kept(a, from, e) + kept(b, from, e),
{
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::multiset::group_multiset_axioms;
}

/// Taking more runs adds the edges of those runs, none below `low`: each edge as often or more
/// often, and those below `low` as often.
proof fn lemma_runs_above<A>(runs: Seq<Seq<(u32, A)>>, pos: int, q: int, low: int)
    requires
        0 <= pos <= q <= runs.len(),
        forall|k: int, j: int| pos <= k < runs.len() && 0 <= j < runs[k].len() ==> #[trigger] runs[k][j].0 >= low,
    ensures
        forall|e: (u32, A)| #[trigger] runs.take(q).flatten().to_multiset().count(e)
            >= runs.take(pos).flatten().to_multiset().count(e)
            && (e.0 < low ==> runs.take(q).flatten().to_multiset().count(e)
                == runs.take(pos).flatten().to_multiset().count(e)),
    decreases q - pos,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::multiset::group_multiset_axioms;
    if q > pos {
        lemma_runs_above(runs, pos, q - 1, low);
        lemma_flat_push(runs, q - 1);
        let run = runs[q - 1];
        assert forall|e: (u32, A)| e.0 < low implies #[trigger] run.to_multiset().count(e) == 0 by {
            if run.to_multiset().count(e) > 0 {
                assert(run.contains(e));
                let j = choose|j: int| 0 <= j < run.len() && run[j] == e;
                assert(runs[q - 1][j].0 >= low);
            }
        }
    }
}

impl Cursor {
    /// The edges a cursor has handed out begin its bucket's, and every edge of the bucket to a
    /// target below the cursor's floor is among them, as often.
    pub(super) proof fn lemma_rest<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
        requires
            self.wf(store, node, width, buf),
        ensures
            forall|e: (u32, Seq<u8>)| #[trigger] bucket_edges(store, self.bucket, width).to_multiset().count(e)
                >= self.done(store, width).to_multiset().count(e)
                && (e.0 < self.floor(store) ==> bucket_edges(store, self.bucket, width).to_multiset().count(e)
                    == self.done(store, width).to_multiset().count(e)),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        if self.bucket.head_of().tier is Hub {
            self.lemma_hub(store, node, width, buf);
            let (top, w) = (self.top(), width.size() as int);
            let runs = leaf_runs(store, top, w);
            let pos = self.pos(store);
            let fences = hub_fences(store, top);
            let leaves = hub_targets(store, top, w);
            let len = runs.len() as int;
            assert(runs =~= hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, w)));
            assert(runs.take(len) =~= runs);
            let low = if pos < len { fences[pos] as int } else { u32::MAX as int };
            assert forall|k: int, j: int| pos <= k < runs.len() && 0 <= j < runs[k].len() implies #[trigger] runs[k][j].0 >= low by {
                assert(leaves[k] == runs[k].map_values(|x: (u32, Seq<u8>)| x.0));
                assert(leaves[k][j] == runs[k][j].0);
                assert(leaves[k].contains(runs[k][j].0));
                assert(fences[pos] <= fences[k]);
            }
            lemma_runs_above(runs, pos, len, low);
        } else if self.leaf == 0 {
            assert(self.done(store, width) =~= Seq::<(u32, Seq<u8>)>::empty());
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cursor {
    /// Moves a cursor through a hub past the leaves of its directory whose edges all go below
    /// `from`: those the next leaf's fence is below.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, buffer@),
        ensures
            final(self).wf(store, node, width, buffer@),
            final(self).bucket == old(self).bucket,
            0 <= final(self).left(store) <= old(self).left(store),
            old(self).floor(store) <= final(self).floor(store),
            forall|e: (u32, Seq<u8>)| #[trigger] kept(final(self).done(store, width), from as int, e)
                == kept(old(self).done(store, width), from as int, e),
            old(self).done(store, width).len() <= final(self).done(store, width).len(),
            final(self).done(store, width).take(old(self).done(store, width).len() as int)
                == old(self).done(store, width),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the store")
    )]
    pub(super) fn pass_below<M: Memory>(&mut self, store: &Store<M>, buffer: &[u8], from: u32) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.done(store, width).take(self.done(store, width).len() as int) =~= self.done(store, width));
        }
        if !matches!(self.bucket.head.tier, Tier::Hub { .. }) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.left(store) >= 0);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_hub(store, node, width, buffer@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.wf(store, node, width, buffer@),
            self.bucket == old(self).bucket,
            self.bucket.head_of().tier is Hub,
            0 <= self.left(store) <= old(self).left(store),
            old(self).floor(store) <= self.floor(store),
            forall|e: (u32, Seq<u8>)| #[trigger] kept(self.done(store, width), from as int, e)
                == kept(old(self).done(store, width), from as int, e),
            old(self).done(store, width).len() <= self.done(store, width).len(),
            self.done(store, width).take(old(self).done(store, width).len() as int)
                == old(self).done(store, width),
        decreases self.leaves - self.leaf,
        ))]
        while self.leaf < self.leaves.saturating_sub(1) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev = *self;
                let ghost ahead = Cursor { leaf: (self.leaf + 1) as u32, ..*self };
                self.lemma_hub(store, node, width, buffer@);
                ahead.lemma_entry(store, node, width, buffer@);
            }
            let next = Entry::decode(le::slice(buffer, index(self.leaf + 1) * 12, 12));
            if next.fence >= from {
                break;
            }
            self.leaf += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                prev.lemma_passed(store, node, width, buffer@, from);
                let ghost had = old(self).done(store, width).len() as int;
                assert(self.done(store, width).take(had) =~= prev.done(store, width).take(had));
            }
        }
    }

    /// Moves a cursor through a hub past the leaves of its directory that hold edges to
    /// `target` alone, those whose fence and the next leaf's are both `target`, and returns
    /// how many edges they hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(self).wf(store, node, width, buffer@),
            bucket_edges(store, old(self).bucket, width).len() <= u32::MAX,
        ensures
            final(self).wf(store, node, width, buffer@),
            final(self).bucket == old(self).bucket,
            0 <= final(self).left(store) <= old(self).left(store),
            old(self).done(store, width).len() + r == final(self).done(store, width).len(),
            final(self).done(store, width).take(old(self).done(store, width).len() as int)
                == old(self).done(store, width),
            forall|i: int| old(self).done(store, width).len() <= i < final(self).done(store, width).len()
                ==> #[trigger] final(self).done(store, width)[i].0 == target,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the store")
    )]
    pub(super) fn pass_alone<M: Memory>(
        &mut self,
        store: &Store<M>,
        buffer: &[u8],
        target: u32,
    ) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.done(store, width).take(self.done(store, width).len() as int) =~= self.done(store, width));
        }
        let mut alone: usize = 0;
        if !matches!(self.bucket.head.tier, Tier::Hub { .. }) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.left(store) >= 0);
            }
            return alone;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_hub(store, node, width, buffer@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.wf(store, node, width, buffer@),
            self.bucket == old(self).bucket,
            self.bucket.head_of().tier is Hub,
            bucket_edges(store, self.bucket, width).len() <= u32::MAX,
            0 <= self.left(store) <= old(self).left(store),
            old(self).done(store, width).len() + alone == self.done(store, width).len(),
            self.done(store, width).take(old(self).done(store, width).len() as int)
                == old(self).done(store, width),
            forall|i: int| old(self).done(store, width).len() <= i < self.done(store, width).len()
                ==> #[trigger] self.done(store, width)[i].0 == target,
        decreases self.leaves - self.leaf,
        ))]
        while self.leaf < self.leaves.saturating_sub(1) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev = *self;
                let ghost ahead = Cursor { leaf: (self.leaf + 1) as u32, ..*self };
                self.lemma_hub(store, node, width, buffer@);
                self.lemma_entry(store, node, width, buffer@);
                ahead.lemma_entry(store, node, width, buffer@);
            }
            let here = Entry::decode(le::slice(buffer, index(self.leaf) * 12, 12));
            let next = Entry::decode(le::slice(buffer, index(self.leaf + 1) * 12, 12));
            if here.fence != target || next.fence != target {
                break;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                prev.lemma_alone(store, node, width, buffer@, target);
                ahead.lemma_done_bounded(store, node, width, buffer@);
            }
            alone += index(here.sorted) + index(here.tail);
            self.leaf += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                let ghost had = old(self).done(store, width).len() as int;
                assert(self.done(store, width).take(had) =~= prev.done(store, width).take(had));
                assert forall|i: int| had <= i < self.done(store, width).len()
                    implies #[trigger] self.done(store, width)[i].0 == target by {
                    if i < prev.done(store, width).len() {
                        assert(self.done(store, width)[i] == prev.done(store, width)[i]);
                    }
                }
            }
        }
        alone
    }

    /// Whether the cursor, through a hub, stands before a leaf whose fence is above `target`:
    /// then every edge it has yet to hand out goes above `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            self.wf(store, node, width, buffer@),
        ensures
            r ==> target < self.floor(store),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the store")
    )]
    pub(super) fn beyond<M: Memory>(&self, store: &Store<M>, buffer: &[u8], target: u32) -> bool {
        if !matches!(self.bucket.head.tier, Tier::Hub { .. }) || self.leaf >= self.leaves {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_entry(store, node, width, buffer@);
            assert(hub_fences(store, self.top())[self.pos(store)] == hub_leaves(store, self.top())[self.pos(store)].fence);
        }
        let entry = Entry::decode(le::slice(buffer, index(self.leaf) * 12, 12));
        entry.fence > target
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Cursor {
    /// A cursor through a hub moved past a leaf of its directory whose fence and the next
    /// leaf's are both `t`: still right, no further on, and what it has handed out grown by the
    /// leaf's edges, all to `t`.
    proof fn lemma_alone<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>, t: u32)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            self.leaf + 1 < self.leaves,
            hub_fences(store, self.top())[self.pos(store)] == t,
            hub_fences(store, self.top())[self.pos(store) + 1] == t,
        ensures
            ({
                let next = Cursor { leaf: (self.leaf + 1) as u32, ..self };
                let run = leaf_edges(store, hub_leaves(store, self.top())[self.pos(store)], width.size() as int);
                &&& next.wf(store, node, width, buf)
                &&& 0 <= next.left(store) < self.left(store)
                &&& next.done(store, width) == self.done(store, width) + run
                &&& forall|j: int| 0 <= j < run.len() ==> #[trigger] run[j].0 == t
            }),
    {
        let next = Cursor { leaf: (self.leaf + 1) as u32, ..self };
        self.lemma_hub(store, node, width, buf);
        let (top, w) = (self.top(), width.size() as int);
        let pos = self.pos(store);
        let leaves = hub_targets(store, top, w);
        assert(next.pos(store) == pos + 1);
        lemma_runs_push(store, top, w, pos);
        let run = leaf_edges(store, hub_leaves(store, top)[pos], w);
        assert(leaf_runs(store, top, w)[pos] == run);
        assert forall|j: int| 0 <= j < run.len() implies #[trigger] run[j].0 == t by {
            assert(leaves[pos] == run.map_values(|x: (u32, Seq<u8>)| x.0));
            assert(leaves[pos][j] == run[j].0);
            assert(leaves[pos].contains(run[j].0));
        }
    }

    /// A cursor through a hub moved past a leaf of its directory that the next leaf's fence,
    /// below `from`, follows: still right, no further on, its floor that fence, and the edges it
    /// has handed out to `from` or above the same.
    proof fn lemma_passed<M>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>, from: u32)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            self.leaf + 1 < self.leaves,
            hub_fences(store, self.top())[self.pos(store) + 1] < from,
        ensures
            ({
                let next = Cursor { leaf: (self.leaf + 1) as u32, ..self };
                &&& next.wf(store, node, width, buf)
                &&& 0 <= next.left(store) < self.left(store)
                &&& self.floor(store) <= next.floor(store)
                &&& forall|e: (u32, Seq<u8>)| #[trigger] kept(next.done(store, width), from as int, e)
                    == kept(self.done(store, width), from as int, e)
                &&& next.done(store, width) == self.done(store, width)
                    + leaf_edges(store, hub_leaves(store, self.top())[self.pos(store)], width.size() as int)
            }),
    {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let next = Cursor { leaf: (self.leaf + 1) as u32, ..self };
        self.lemma_hub(store, node, width, buf);
        let (top, w) = (self.top(), width.size() as int);
        let pos = self.pos(store);
        let fences = hub_fences(store, top);
        let leaves = hub_targets(store, top, w);
        assert(next.pos(store) == pos + 1);
        lemma_runs_push(store, top, w, pos);
        let run = leaf_edges(store, hub_leaves(store, top)[pos], w);
        assert(leaf_runs(store, top, w)[pos] == run);
        assert(next.done(store, width) == self.done(store, width) + run);
        lemma_kept_add(self.done(store, width), run, from as int);
        assert forall|e: (u32, Seq<u8>)| #[trigger] kept(run, from as int, e) == 0 by {
            if e.0 >= from && run.to_multiset().count(e) > 0 {
                assert(run.contains(e));
                let j = choose|j: int| 0 <= j < run.len() && run[j] == e;
                assert(leaves[pos] == run.map_values(|x: (u32, Seq<u8>)| x.0));
                assert(leaves[pos][j] == e.0);
                assert(leaves[pos].contains(e.0));
            }
        }
        assert(fences[pos] <= fences[pos + 1]);
    }
}

} // verus!

/// Calls `f` with each target to `from` or above of `bucket` and its value (of `width`
/// bytes), in ascending order of target, until it breaks, noting each in `log`; returns the
/// break value.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        sizes.0 == model.size(),
        old(log)@.len() == 0,
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        rising_from(final(log)@, bucket.edges_in(store, model), sizes.1 as int, r is Some),
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
pub(crate) fn visit_ascending<M: Memory, B>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    sizes: (usize, u32),
    f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(targets(log@) =~= Seq::<u32>::empty());
    }
    let mut merged: Vec<u8> = Vec::new();
    if let Tier::Array { .. } = bucket.head.tier {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model), Tracked(log));
        let r = visit_array(bucket, store, buffer, sizes, f);
        return r;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        width == model.size() && width == sizes.0,
        width <= 16,
        ordered(targets(log@)),
        forall|i: int| 0 <= i < log@.len() ==> sizes.1 <= #[trigger] log@[i].0 <= cursor.floor(store),
        forall|e: (u32, Seq<u8>)| #[trigger] log@.to_multiset().count(e) == kept(cursor.done(store, model), sizes.1 as int, e),
        forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
    ensures
        rising_from(log@, bucket_edges(store, *bucket, model), sizes.1 as int, false),
        forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        cursor.pass_below(store, buffer.as_slice(), sizes.1);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, model);
            let ghost low = cursor.floor(store);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let next = cursor.next(store, buffer, Values::Read(width));
        let Some(chunk) = next else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost after = cursor.done(store, model);
            let ghost part = after.skip(done.len() as int);
            assert(after =~= done + part);
            lemma_kept_add(done, part, sizes.1 as int);
            assert(VALUES + width * chunk.len <= BUFFER);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost((low, cursor.floor(store))), Tracked(log));
        let flow = emit_chunk(buffer.as_slice(), chunk, sizes, &mut merged, f);
        if let Some(stop) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                cursor.lemma_rest(store, node, model, buffer@);
                bucket.lemma_model(store, node, model);
                let all = bucket_edges(store, *bucket, model);
                let now = cursor.done(store, model);
                assert(log@.last() == log@[log@.len() - 1]);
                assert forall|e: (u32, Seq<u8>)| #[trigger] log@.to_multiset().count(e) <= kept(all, sizes.1 as int, e)
                    && (e.0 < log@.last().0 ==> log@.to_multiset().count(e) == kept(all, sizes.1 as int, e)) by {
                    assert(kept(now, sizes.1 as int, e) == kept(done, sizes.1 as int, e) + kept(part, sizes.1 as int, e));
                    assert(all.to_multiset().count(e) >= now.to_multiset().count(e));
                    if e.0 < log@.last().0 {
                        assert(e.0 < cursor.floor(store));
                    }
                }
            }
            return Some(stop);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        cursor.lemma_rest(store, node, model, buffer@);
    }
    None
}

/// What [`visit_inline`] did: read an inline bucket, the head holding its edges, or left a
/// bucket whose edges lie in the graph's bytes to [`visit_ascending`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Quick<B> {
    /// The bucket was inline; the break value, if `f` broke.
    Read(Option<B>),
    /// The bucket's edges lie elsewhere: an array's or a hub's.
    Elsewhere,
}

/// [`visit_ascending`] for an inline bucket, straight from its head with no read buffer;
/// leaves any other bucket, and `log`, alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        sizes.0 == model.size(),
        old(log)@.len() == 0,
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        r matches Quick::Read(x) ==> rising_from(final(log)@, bucket.edges_in(store, model), sizes.1 as int, x is Some),
        r is Elsewhere ==> final(log)@ == old(log)@,
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn visit_inline<M: Memory, B>(
    bucket: &Bucket,
    store: &Store<M>,
    sizes: (usize, u32),
    f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
) -> Quick<B> {
    let Tier::Inline { count, data } = bucket.head.tier else {
        return Quick::Elsewhere;
    };
    let width = sizes.0;
    let n = usize::from(count);
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
    }
    let at = bucket.slot().cap_bytes(width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost slot = bucket.place_of().slot_of();
        let ghost w = width as int;
        bucket.head_of().lemma_inline(slot, model);
        slot.lemma_room(n as int, w);
        let ghost edges = bucket.edges_of(model);
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
    }
    let words = le::slice(&data, 0, n * 4);
    let values = le::slice(&data, at, n * width);
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(edges.len() == n);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            lemma_key_of(words@, k);
            assert(words@.subrange(4 * k, 4 * k + 4) =~= data@.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4));
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(values@.subrange(w * k, w * k + w)
                =~= data@.subrange(at as int, at + n * w).subrange(w * k, w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] targets(edges)[a] <= #[trigger] targets(edges)[b] by {
            assert(edges[a].0 <= edges[b].0);
        }
        assert forall|k: int| 0 <= k < n implies 0 <= #[trigger] edges[k].0 <= u32::MAX by {}
        assert(targets(log@) =~= Seq::<u32>::empty());
        assert(edges.take(n as int) =~= edges);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)), Tracked(log));
    let r = emit(words, values, sizes, f);
    Quick::Read(r)
}

/// [`visit_inline`] for an inline bucket whose head `bytes` hold, in a slot of `shape.0`,
/// holding `shape.1` edges: straight from the head's bytes, with no decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Ghost(bucket): Ghost<Bucket>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        bucket.ok(store, node, model),
        bucket.place_of().slot_of() == crate::bucket::Slot::Fit(shape.0),
        bucket.head_of().written(crate::bucket::Slot::Fit(shape.0), bytes@),
        bucket.head_of().is_inline(),
        shape.1 == bucket.head_of().count_spec(),
        sizes.0 == model.size(),
        old(log)@.len() == 0,
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        rising_from(final(log)@, bucket.edges_in(store, model), sizes.1 as int, r is Some),
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn visit_head<M: Memory, B>(
    store: &Store<M>,
    bytes: &[u8; crate::bucket::FULL],
    shape: (u8, usize),
    sizes: (usize, u32),
    f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_head_bytes(store, node, bucket, model, bytes@, shape.0);
    }
    let (width, count) = (sizes.0, shape.1);
    let at = 3 + crate::bucket::Slot::Fit(shape.0).cap_bytes(width);
    let words = le::slice(bytes, 3, count * 4);
    let values = le::slice(bytes, at, count * width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (n, w) = (count as int, width as int);
        let ghost edges = bucket.edges_in(store, model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
        assert(words@.len() == 4 * n);
        assert(values@.len() == n * w);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            lemma_key_of(words@, k);
            assert(words@.subrange(4 * k, 4 * k + 4) =~= window(bytes@, 3 + 4 * k, 4));
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(values@.subrange(w * k, w * k + w) =~= bytes@.subrange(at + w * k, at + w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] targets(edges)[a] <= #[trigger] targets(edges)[b] by {
            assert(edges[a].0 <= edges[b].0);
        }
        assert forall|k: int| 0 <= k < n implies 0 <= #[trigger] edges[k].0 <= u32::MAX by {}
        assert(targets(log@) =~= Seq::<u32>::empty());
        assert(edges.take(n as int) =~= edges);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)), Tracked(log));
    emit(words, values, sizes, f)
}

/// [`visit_ascending`] for an array, read whole into the read buffer with no cursor.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        bucket.head_of().tier is Array,
        sizes.0 == model.size(),
        old(log)@.len() == 0,
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        rising_from(final(log)@, bucket.edges_in(store, model), sizes.1 as int, r is Some),
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
fn visit_array<M: Memory, B>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    sizes: (usize, u32),
    f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    let Tier::Array { count, class, at } = bucket.head.tier else {
        return None;
    };
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(targets(log@) =~= Seq::<u32>::empty());
    }
    let mut merged: Vec<u8> = Vec::new();
    let n = usize::from(count);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        lemma_arrays(store, bucket.head_of(), w, n as int);
        let ghost edges = bucket_edges(store, *bucket, model);
    }
    if buffer.len() != BUFFER {
        buffer.resize(BUFFER, 0);
    }
    let values_at = array::values_of(class, at, width);
    read_run(store, (at, values_at), n, Values::Read(width), buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_read(store, buffer@, arrays_of(bucket.head_of(), w), values_at, n as int, w, Values::Read(width));
        assert(VALUES + width * n <= BUFFER);
        lemma_whole_chunk(buffer@, edges, Values::Read(width));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)), Tracked(log));
    let r = emit_chunk(
        buffer.as_slice(),
        Chunk { len: n, sorted: n },
        sizes,
        &mut merged,
        f,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
    }
    r
}

/// Calls `f` with each of the chunk's edges in the read buffer to `from` or above, in ascending
/// order of target, until it breaks: those of `part`, whose targets lie between `bounds`, after
/// those of `log`, none above the lower bound. A chunk with a tail is merged in `merged` first.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        bytes@.len() == BUFFER,
        chunk.len <= 1024,
        chunk.sorted <= chunk.len,
        chunk.len - chunk.sorted <= TAIL_ROOM,
        ascends(bytes@, chunk.sorted as int),
        VALUES + sizes.0 * chunk.len <= BUFFER,
        sizes.0 <= 16,
        part.len() == chunk.len,
        holds_part(bytes@, part, Values::Read(sizes.0)),
        between(bytes@, chunk.len as int, bounds.0, bounds.1),
        bounds.0 <= bounds.1,
        ordered(targets(old(log)@)),
        forall|i: int| 0 <= i < old(log)@.len() ==> sizes.1 <= #[trigger] old(log)@[i].0 <= bounds.0,
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        ordered(targets(final(log)@)),
        forall|i: int| 0 <= i < final(log)@.len() ==> sizes.1 <= #[trigger] final(log)@[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(log)@.to_multiset().count(e)
            == old(log)@.to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(log)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(log)@.to_multiset().count(e)
            <= old(log)@.to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(log)@.last().0 ==> final(log)@.to_multiset().count(e)
                == old(log)@.to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
fn emit_chunk<B>(
    bytes: &[u8],
    chunk: Chunk,
    sizes: (usize, u32),
    merged: &mut Vec<u8>,
    f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    let (n, sorted) = (chunk.len, chunk.sorted);
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(width * n >= 0) by (nonlinear_arith)
            requires width >= 0, n >= 0;
    }
    let words = le::slice(bytes, TARGETS, n * 4);
    let values = le::slice(bytes, VALUES, width * n);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < n implies #[trigger] key_of(words@, i) == target_at(bytes@, i) by {
            lemma_key_of(words@, i);
            assert(words@.subrange(4 * i, 4 * i + 4) =~= bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * i + 4));
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] values@.subrange(width * i, width * i + width)
            == value_at(bytes@, i, width as int) by {
            assert(width * i + width <= width * n && 0 <= width * i) by (nonlinear_arith)
                requires 0 <= i < n, width >= 0;
            assert(values@.subrange(width * i, width * i + width) =~= value_at(bytes@, i, width as int));
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] part[k] == (key_of(words@, k), values@.subrange(width * k, width * k + width)) by {
            assert(target_at(bytes@, k) == part[k].0);
            assert(value_read(bytes@, k, Values::Read(width), part[k].1));
        }
        assert forall|k: int| 0 <= k < n implies bounds.0 <= #[trigger] part[k].0 <= bounds.1 by {
            assert(target_at(bytes@, k) == part[k].0);
        }
        assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(target_at(bytes@, a) <= target_at(bytes@, b));
        }
    }
    if sorted == n {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] targets(part)[a] <= #[trigger] targets(part)[b] by {
                assert(key_of(words@, a) <= key_of(words@, b));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost(bounds), Tracked(log));
        let r = emit(words, values, sizes, f);
        return r;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(part), Ghost(bounds) => Ghost(ordered_part)))]
    let (ts, vs) = merge_chunk(words, values, (n, sorted, width), merged);
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(ordered_part), Ghost(bounds), Tracked(log));
    emit(ts, vs, sizes, f)
}

/// Merges the tail of a chunk of `n` edges, `sizes.0`, the first `sizes.1` of them ascending,
/// values of `sizes.2` bytes, into the rest in `merged`: returns their targets and values, in
/// ascending order of target.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)> -> merged_part: Ghost<Seq<(u32, Seq<u8>)>>
    requires
        sizes.1 <= sizes.0 <= 1024,
        sizes.0 - sizes.1 <= TAIL_ROOM,
        sizes.2 <= 16,
        sizes.2 * sizes.0 <= MERGED / 2,
        words@.len() == 4 * sizes.0,
        values@.len() == sizes.2 * sizes.0,
        part.len() == sizes.0,
        forall|k: int| 0 <= k < sizes.0 ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.2 * k, sizes.2 * k + sizes.2)),
        forall|a: int, b: int| 0 <= a <= b < sizes.1 ==> #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b),
        forall|k: int| 0 <= k < sizes.0 ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
    ensures
        r.0@.len() == 4 * sizes.0,
        r.1@.len() == sizes.2 * sizes.0,
        merged_part@.len() == sizes.0,
        forall|k: int| 0 <= k < sizes.0 ==> #[trigger] merged_part@[k]
            == (key_of(r.0@, k), r.1@.subrange(sizes.2 * k, sizes.2 * k + sizes.2)),
        ordered(targets(merged_part@)),
        forall|k: int| 0 <= k < sizes.0 ==> bounds.0 <= #[trigger] merged_part@[k].0 <= bounds.1,
        merged_part@.to_multiset() == part.to_multiset(),
))]
fn merge_chunk<'a>(
    words: &[u8],
    values: &[u8],
    sizes: (usize, usize, usize),
    merged: &'a mut Vec<u8>,
) -> (&'a [u8], &'a [u8]) {
    let (n, sorted, width) = sizes;
    if merged.len() != MERGED {
        merged.resize(MERGED, 0);
    }
    let mut room = [(0_u32, 0_usize); TAIL_ROOM];
    let mut spare = [(0_u32, 0_usize); TAIL_ROOM];
    let (tail, _) = room.split_at_mut(n - sorted);
    merge::gather_tail(words, (sorted, n), tail);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost tail0 = tail@;
    }
    merge::sort_tail(tail, &mut spare);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_tail_named(words@, (sorted as int, n as int), tail0, tail@);
        assert forall|k: int| 0 <= k < tail.len() implies holds(words@, 4, #[trigger] tail@[k].1 as int)
            && holds(values@, width as int, tail@[k].1 as int) by {
            let i = tail@[k].1 as int;
            assert(width * i + width <= width * n) by (nonlinear_arith)
                requires 0 <= i < n, width >= 0;
        }
        assert(width * sorted <= width * n) by (nonlinear_arith)
            requires sorted <= n, width >= 0;
    }
    let (out_targets, out_values) = merged.as_mut_slice().split_at_mut(MERGED / 2);
    #[cfg_attr(verus_keep_ghost, verus_spec(with => Ghost(order)))]
    let _written = merge::merge_order(
        merge::Leaf::new(words, values, width),
        (0, sorted),
        tail,
        out_targets,
        out_values,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ordered_part = arranged(part, order);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        broadcast use vstd::seq_lib::lemma_multiset_commutative;
        assert(order.len() == n);
        lemma_order_below(order, (0, sorted as int, n as int), tail@);
        assert(indices(0, sorted as int) + indices(sorted as int, n as int) =~= indices(0, n as int));
        assert(order.to_multiset() =~= indices(0, n as int).to_multiset());
        lemma_map_multiset(order, indices(0, n as int), |i: usize| part[i as int]);
        assert(indices(0, n as int).map_values(|i: usize| part[i as int]) =~= part);
    }
    let ts: &'a [u8] = le::slice(out_targets, 0, n * 4);
    let vs: &'a [u8] = le::slice(out_values, 0, width * n);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_merged((out_targets@, out_values@), (words@, values@), (ts@, vs@), order, part, (n as int, width as int));
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] targets(ordered_part)[a] <= #[trigger] targets(ordered_part)[b] by {
            assert(key_of(words@, order[a] as int) <= key_of(words@, order[b] as int));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Ghost(ordered_part));
    (ts, vs)
}

#[cfg(verus_keep_ghost)]
verus! {

/// The edges of `part` at the indices `order` names, in that order.
spec fn arranged(part: Seq<(u32, Seq<u8>)>, order: Seq<usize>) -> Seq<(u32, Seq<u8>)> {
    order.map_values(|i: usize| part[i as int])
}

/// The edges a merge copied in `order` from `src` to `out`, read back as `read` (the first `n`
/// of `out`, values `width` bytes), are those of `part` in that order.
proof fn lemma_merged(out: (Seq<u8>, Seq<u8>), src: (Seq<u8>, Seq<u8>), read: (Seq<u8>, Seq<u8>), order: Seq<usize>, part: Seq<(u32, Seq<u8>)>, shape: (int, int))
    requires
        ({
            let (n, width) = shape;
            &&& 0 <= width
            &&& order.len() == n
            &&& src.0.len() == 4 * n && src.1.len() == width * n
            &&& 4 * n <= out.0.len() && width * n <= out.1.len()
            &&& read.0 == window(out.0, 0, 4 * n) && read.1 == window(out.1, 0, width * n)
            &&& copied(out, src, width, order)
            &&& forall|p: int| 0 <= p < order.len() ==> #[trigger] order[p] < n
            &&& part.len() == n
            &&& forall|k: int| 0 <= k < n ==> #[trigger] part[k]
                == (key_of(src.0, k), src.1.subrange(width * k, width * k + width))
        }),
    ensures
        forall|k: int| 0 <= k < shape.0 ==> #[trigger] arranged(part, order)[k]
            == (key_of(read.0, k), read.1.subrange(shape.1 * k, shape.1 * k + shape.1)),
{
    let (n, width) = shape;
    assert forall|k: int| 0 <= k < n implies #[trigger] arranged(part, order)[k]
        == (key_of(read.0, k), read.1.subrange(width * k, width * k + width)) by {
        let i = order[k] as int;
        assert(window(out.0, 4 * k, 4) == window(src.0, 4 * order[k], 4));
        assert(window(out.1, width * k, width) == window(src.1, width * order[k], width));
        lemma_key_of(read.0, k);
        lemma_key_of(src.0, i);
        assert(read.0.subrange(4 * k, 4 * k + 4) =~= window(out.0, 4 * k, 4));
        assert(src.0.subrange(4 * i, 4 * i + 4) =~= window(src.0, 4 * i, 4));
        assert(width * k + width <= width * n && 0 <= width * k) by (nonlinear_arith)
            requires 0 <= k < n, width >= 0;
        assert(width * i + width <= width * n && 0 <= width * i) by (nonlinear_arith)
            requires 0 <= i < n, width >= 0;
        assert(read.1.subrange(width * k, width * k + width) =~= window(out.1, width * k, width));
        assert(src.1.subrange(width * i, width * i + width) =~= window(src.1, width * i, width));
    }
}

} // verus!

/// Calls `f` with each of the `n` edges of `words` and `values` (of `sizes.0` bytes each) to
/// `sizes.1` or above, until it breaks: those of `part`, which ascend between `bounds`, after
/// those of `log`, none above the lower bound.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>, Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
    requires
        words@.len() == 4 * part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 1024,
        sizes.0 <= 16,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.0 * k, sizes.0 * k + sizes.0)),
        ordered(targets(part)),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        ordered(targets(old(log)@)),
        forall|i: int| 0 <= i < old(log)@.len() ==> sizes.1 <= #[trigger] old(log)@[i].0 <= bounds.0,
        forall|t: NodeId, v: &[u8]| call_requires(*old(f), (t, v)),
    ensures
        ordered(targets(final(log)@)),
        forall|i: int| 0 <= i < final(log)@.len() ==> sizes.1 <= #[trigger] final(log)@[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(log)@.to_multiset().count(e)
            == old(log)@.to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(log)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(log)@.to_multiset().count(e)
            <= old(log)@.to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(log)@.last().0 ==> final(log)@.to_multiset().count(e)
                == old(log)@.to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        forall|t: NodeId, v: &[u8]| call_requires(*final(f), (t, v)),
))]
pub(crate) fn emit<B>(
    words: &[u8],
    values: &[u8],
    sizes: (usize, u32),
    f: &mut impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    let (width, from) = sizes;
    let mut left = words;
    let mut rest = values;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = log@;
        let ghost n = part.len() as int;
        let ghost mut i: int = 0;
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(part.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(words@.subrange(0, 4 * n) =~= words@);
        assert(values@.subrange(0, width * n) =~= values@);
        assert(width * 0 == 0) by (nonlinear_arith);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        0 <= i <= n <= 1024 && width <= 16 && n == part.len() && width == sizes.0 && from == sizes.1,
        bounds.0 <= bounds.1 && log0 == old(log)@ && ordered(targets(part)) && ordered(targets(log@)),
        words@.len() == 4 * n && values@.len() == width * n,
        left@ == words@.subrange(4 * i, 4 * n) && rest@ == values@.subrange(width * i, width * n),
        forall|k: int| 0 <= k < n ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(width * k, width * k + width)),
        forall|k: int| 0 <= k < n ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        forall|j: int| 0 <= j < log@.len() ==> from <= #[trigger] log@[j].0 <= bounds.1,
        forall|j: int, k: int| 0 <= j < log@.len() && i <= k < n ==> #[trigger] log@[j].0 <= #[trigger] part[k].0,
        forall|e: (u32, Seq<u8>)| #[trigger] log@.to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part.take(i), from as int, e),
        forall|t: NodeId, v: &[u8]| call_requires(*f, (t, v)),
    ensures
        i == n,
    decreases n - i,
    ))]
    loop {
        if left.len() < 4 {
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * n) by (nonlinear_arith)
                requires i < n, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (word, others) = left.split_at(4);
        let (value, later) = rest.split_at(width);
        let t = le::u32_at(word, 0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = log@;
            lemma_key_of(words@, i);
            assert(word@ =~= words@.subrange(4 * i, 4 * i + 4));
            assert(window(word@, 0, 4) =~= word@);
            assert(value@ =~= values@.subrange(width * i, width * i + width));
            assert(part[i] == (t, value@));
            assert(part.take(i + 1) =~= part.take(i).push(part[i]));
            lemma_kept_push(part.take(i), part.take(i + 1), part[i], from as int);
        }
        let flow = if t >= from {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_pushed(log@, part, i);
                *log = Ghost(log@.push(part[i]));
            }
            f(NodeId::new(t), value)
        } else {
            ControlFlow::Continue(())
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert forall|e: (u32, Seq<u8>)| #[trigger] log@.to_multiset().count(e)
                == log0.to_multiset().count(e) + kept(part.take(i + 1), from as int, e) by {
                assert(before.to_multiset().count(e) == log0.to_multiset().count(e) + kept(part.take(i), from as int, e));
            }
            assert(others@ =~= words@.subrange(4 * (i + 1), 4 * n));
            assert(later@ =~= values@.subrange(width * (i + 1), width * n));
            i = i + 1;
        }
        left = others;
        rest = later;
        if let ControlFlow::Break(stop) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(log@ == before.push(part[i - 1]));
                lemma_emit_stopped(before, log0, part, i, from as int);
            }
            return Some(stop);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.take(n) =~= part);
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {

/// An edge `x` coming out after `seen`: [`kept`] gains it, if its target is `from` or above.
proof fn lemma_kept_push(seen: Seq<(u32, Seq<u8>)>, now: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>), from: int)
    requires
        now == seen.push(x),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(now, from, e)
            == kept(seen, from, e) + if e == x && e.0 >= from { 1nat } else { 0nat },
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(now.to_multiset() =~= seen.to_multiset().insert(x));
    assert forall|e: (u32, Seq<u8>)| #[trigger] kept(now, from, e)
        == kept(seen, from, e) + if e == x && e.0 >= from { 1nat } else { 0nat } by {
        if e == x {
            assert(now.to_multiset().count(e) == seen.to_multiset().count(e) + 1);
        } else {
            assert(now.to_multiset().count(e) == seen.to_multiset().count(e));
        }
    }
}

/// `log`, none of whose targets is above those of `part` from `i` on, with edge `i` of `part`
/// after it: it still ascends, and none of its targets is above those of `part` after `i`.
proof fn lemma_pushed(log: Seq<(u32, Seq<u8>)>, part: Seq<(u32, Seq<u8>)>, i: int)
    requires
        0 <= i < part.len(),
        ordered(targets(log)),
        ordered(targets(part)),
        forall|j: int, k: int| 0 <= j < log.len() && i <= k < part.len() ==> #[trigger] log[j].0 <= #[trigger] part[k].0,
    ensures
        ordered(targets(log.push(part[i]))),
        forall|j: int, k: int| 0 <= j <= log.len() && i + 1 <= k < part.len()
            ==> #[trigger] log.push(part[i])[j].0 <= #[trigger] part[k].0,
{
    let after = log.push(part[i]);
    assert forall|a: int, b: int| 0 <= a <= b < after.len() implies #[trigger] targets(after)[a] <= #[trigger] targets(after)[b] by {
        if b < log.len() {
            assert(targets(log)[a] <= targets(log)[b]);
        } else if a < b {
            assert(log[a].0 <= part[i].0);
        }
    }
    assert forall|j: int, k: int| 0 <= j <= log.len() && i + 1 <= k < part.len() implies #[trigger] after[j].0 <= #[trigger] part[k].0 by {
        if j < log.len() {
            assert(log[j].0 <= part[k].0);
        } else {
            assert(targets(part)[i] <= targets(part)[k]);
        }
    }
}

/// The walk stopped after edge `i - 1` of `part` came out after `before`: none has come out
/// more often than `part` holds it after `log0`, and those below its target as often.
proof fn lemma_emit_stopped(before: Seq<(u32, Seq<u8>)>, log0: Seq<(u32, Seq<u8>)>, part: Seq<(u32, Seq<u8>)>, i: int, from: int)
    requires
        0 < i <= part.len(),
        ordered(targets(part)),
        part[i - 1].0 >= from,
        forall|e: (u32, Seq<u8>)| #[trigger] before.to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part.take(i - 1), from, e),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] before.push(part[i - 1]).to_multiset().count(e)
            <= log0.to_multiset().count(e) + kept(part, from, e)
            && (e.0 < part[i - 1].0 ==> before.push(part[i - 1]).to_multiset().count(e)
                == log0.to_multiset().count(e) + kept(part, from, e)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (seen, now) = (part.take(i - 1), part.take(i));
    assert(now =~= seen.push(part[i - 1]));
    lemma_kept_push(seen, now, part[i - 1], from);
    lemma_stopped(part, i, from, part[i - 1]);
    let log = before.push(part[i - 1]);
    assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
        == log0.to_multiset().count(e) + kept(now, from, e) by {
        assert(kept(now, from, e) == kept(seen, from, e) + if e == part[i - 1] && e.0 >= from { 1nat } else { 0nat });
    }
}

/// Once the edges of `part`, which ascend, have come out up to `i`, the last one `last`, those
/// below its target have all come out, and none has more than all.
proof fn lemma_stopped(part: Seq<(u32, Seq<u8>)>, i: int, from: int, last: (u32, Seq<u8>))
    requires
        0 < i <= part.len(),
        ordered(targets(part)),
        last == part[i - 1],
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(part.take(i), from, e) <= kept(part, from, e)
            && (e.0 < last.0 ==> kept(part.take(i), from, e) == kept(part, from, e)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (head, tail) = (part.take(i), part.skip(i));
    assert(part =~= head + tail);
    assert forall|e: (u32, Seq<u8>)| e.0 < last.0 implies #[trigger] tail.to_multiset().count(e) == 0 by {
        if tail.to_multiset().count(e) > 0 {
            assert(tail.contains(e));
            let j = choose|j: int| 0 <= j < tail.len() && tail[j] == e;
            assert(targets(part)[i - 1] <= targets(part)[i + j]);
        }
    }
}

} // verus!
