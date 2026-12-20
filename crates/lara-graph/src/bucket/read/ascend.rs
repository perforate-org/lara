//! Reading a bucket's edges in ascending order of target, with their values, from a target on,
//! until the caller stops.
//!
//! A chunk whose targets ascend is handed out as read; a hub leaf's tail is sorted and merged
//! into the rest of its leaf first. Chunks follow one another in order of target, so the edges
//! come out in order, and when the caller stops, every edge below the last one's target has
//! come out: none is left in the chunks the cursor has yet to read.

use super::sink::Until;
use super::spot::lent;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{BUFFER, Chunk, Cursor, TARGETS, VALUES, Values, read_run};
use crate::bucket::hub::Entry;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::lemma_order_below;
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::lemma_tail_named;
use crate::bucket::merge;
#[cfg(verus_keep_ghost)]
use crate::bucket::merge::{
    ascending, by_target, holds, indices, key_of, lemma_key_of, lemma_map_multiset, named, tail_wf,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::lemma_values_wide;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::lemma_sorted_run;
#[cfg(verus_keep_ghost)]
use crate::bucket::search::run_ascending;
use crate::bucket::search::search;
use crate::bucket::{Bucket, TAIL_ROOM, Tier, array, index};
use crate::store::Store;
use crate::store::le;
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod halt;
mod leaf;
mod run;
mod walk;

pub(crate) use halt::{Halt, broke};
#[cfg(verus_keep_ghost)]
pub(crate) use halt::{beneath, kept_in, lemma_within, rising_within, under};
#[cfg(verus_keep_ghost)]
use run::{lemma_emit_stopped, lemma_pushed};
pub(crate) use walk::Walk;
#[cfg(verus_keep_ghost)]
pub(crate) use walk::{handed, lemma_handed_all};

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

/// The run of `count` edges at `arrays` past its first `s` is the run of the rest at `rest`,
/// `s` targets and values on.
proof fn lemma_run_skip<M: Memory>(store: &Store<M>, arrays: (u64, u64), rest: (u64, u64), count: int, s: int, width: int)
    requires
        0 <= s <= count,
        0 <= width,
        rest.0 == arrays.0 + 4 * s,
        s < count ==> rest.1 == arrays.1 + width * s,
    ensures
        run_edges(store, rest, count - s, width) == run_edges(store, arrays, count, width).skip(s),
{
    let all = run_edges(store, arrays, count, width);
    let part = run_edges(store, rest, count - s, width);
    assert forall|k: int| 0 <= k < count - s implies #[trigger] part[k] == all.skip(s)[k] by {
        assert(rest.0 + 4 * k == arrays.0 + 4 * (s + k));
        assert(rest.1 + width * k == arrays.1 + width * (s + k)) by (nonlinear_arith)
            requires rest.1 == arrays.1 + width * s;
    }
    assert(part =~= all.skip(s));
}

/// Edges past the first `s` of sorted edges are sorted.
proof fn lemma_sorted_skip(edges: Seq<(u32, Seq<u8>)>, s: int)
    requires
        sorted(edges),
        0 <= s <= edges.len(),
    ensures
        sorted(edges.skip(s)),
{
    assert forall|a: int, b: int| 0 <= a <= b < edges.len() - s implies #[trigger] edges.skip(s)[a].0 <= #[trigger] edges.skip(s)[b].0 by {
        assert(edges[s + a].0 <= edges[s + b].0);
    }
}

/// A run's edges are those of its targets and values lent where they lie.
proof fn lemma_lent<M: Memory>(store: &Store<M>, run: (u64, u64), count: int, w: int, words: Seq<u8>, values: Seq<u8>)
    requires
        0 <= count,
        0 <= w,
        sorted(run_edges(store, run, count, w)),
        words == bytes_of(store.owned(), run.0 as nat, (4 * count) as nat),
        values.len() == w * count,
        w > 0 && count > 0 ==> values == bytes_of(store.owned(), run.1 as nat, (w * count) as nat),
    ensures
        forall|k: int| 0 <= k < count ==> #[trigger] run_edges(store, run, count, w)[k]
            == (key_of(words, k), values.subrange(w * k, w * k + w)),
        ordered(targets(run_edges(store, run, count, w))),
{
    let part = run_edges(store, run, count, w);
    lemma_lent_pairs(store, run, count, w, words, values);
    assert forall|a: int, b: int| 0 <= a <= b < count implies #[trigger] targets(part)[a] <= #[trigger] targets(part)[b] by {
        assert(part[a].0 <= part[b].0);
    }
}

/// The run of `count` edges a memory lent from `run`, as `words` and `values`, is the run's
/// edges, sorted or not.
pub(super) proof fn lemma_lent_pairs<M: Memory>(store: &Store<M>, run: (u64, u64), count: int, w: int, words: Seq<u8>, values: Seq<u8>)
    requires
        0 <= count,
        0 <= w,
        words == bytes_of(store.owned(), run.0 as nat, (4 * count) as nat),
        values.len() == w * count,
        w > 0 && count > 0 ==> values == bytes_of(store.owned(), run.1 as nat, (w * count) as nat),
    ensures
        forall|k: int| 0 <= k < count ==> #[trigger] run_edges(store, run, count, w)[k]
            == (key_of(words, k), values.subrange(w * k, w * k + w)),
{
    let part = run_edges(store, run, count, w);
    assert forall|k: int| 0 <= k < count implies #[trigger] part[k]
        == (key_of(words, k), values.subrange(w * k, w * k + w)) by {
        lemma_key_of(words, k);
        assert(w * k + w <= w * count && 0 <= w * k) by (nonlinear_arith)
            requires 0 <= k < count, 0 <= w;
        assert(words.subrange(4 * k, 4 * k + 4) =~= bytes_of(store.owned(), (run.0 + 4 * k) as nat, 4));
        assert(values.subrange(w * k, w * k + w) =~= bytes_of(store.owned(), (run.1 + w * k) as nat, w as nat));
    }
}

/// Edges that all go below `from` keep none to `from` or above.
proof fn lemma_none_kept(done: Seq<(u32, Seq<u8>)>, from: int)
    requires
        forall|i: int| 0 <= i < done.len() ==> #[trigger] done[i].0 < from,
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(done, from, e) == 0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert forall|e: (u32, Seq<u8>)| #[trigger] kept(done, from, e) == 0 by {
        if e.0 >= from && done.to_multiset().count(e) > 0 {
            assert(done.contains(e));
            let j = choose|j: int| 0 <= j < done.len() && done[j] == e;
            assert(done[j].0 < from);
        }
    }
}

/// When the first `s` edges all go below `from`, the edges past them keep as many to `from` or
/// above as all of them do.
proof fn lemma_kept_below(edges: Seq<(u32, Seq<u8>)>, s: int, from: int)
    requires
        0 <= s <= edges.len(),
        forall|k: int| 0 <= k < s ==> #[trigger] edges[k].0 < from,
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(edges.skip(s), from, e) == kept(edges, from, e),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert(edges =~= edges.take(s) + edges.skip(s));
    lemma_kept_add(edges.take(s), edges.skip(s), from);
    assert forall|e: (u32, Seq<u8>)| #[trigger] kept(edges.take(s), from, e) == 0 by {
        if e.0 >= from && edges.take(s).to_multiset().count(e) > 0 {
            assert(edges.take(s).contains(e));
            let j = choose|j: int| 0 <= j < s && edges.take(s)[j] == e;
            assert(edges[j].0 < from);
        }
    }
}

/// Taking more runs adds the edges of those runs, none below `low`: each edge as often or more
/// often, and those below `low` as often.
pub(super) proof fn lemma_runs_above<A>(runs: Seq<Seq<(u32, A)>>, pos: int, q: int, low: int)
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
    pub(super) proof fn lemma_rest<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>)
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
        let last = self.leaves.saturating_sub(1);
        if self.leaf >= last {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let lo = self.last_below(store, buffer, from);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_passed_to(store, node, width, buffer@, from, lo as int);
        }
        self.leaf = lo;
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
        // Bound: constant: a hub's leaves are the low 16 bits of its directory's header.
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
    proof fn lemma_alone<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>, t: u32)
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
    /// Passing every leaf from the cursor's up to leaf `to`, whose fence is below `from`, keeps
    /// what [`Cursor::pass_below`] keeps.
    proof fn lemma_passed_to<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>, from: u32, to: int)
        requires
            self.wf(store, node, width, buf),
            self.bucket.head_of().tier is Hub,
            self.leaf <= to < self.leaves,
            to == self.leaf || hub_fences(store, self.top())[self.pos(store) + (to - self.leaf)] < from,
        ensures
            ({
                let next = Cursor { leaf: to as u32, ..self };
                &&& next.wf(store, node, width, buf)
                &&& 0 <= next.left(store) <= self.left(store)
                &&& self.floor(store) <= next.floor(store)
                &&& forall|e: (u32, Seq<u8>)| #[trigger] kept(next.done(store, width), from as int, e)
                    == kept(self.done(store, width), from as int, e)
                &&& self.done(store, width).len() <= next.done(store, width).len()
                &&& next.done(store, width).take(self.done(store, width).len() as int)
                    == self.done(store, width)
            }),
        decreases to - self.leaf,
    {
        let next = Cursor { leaf: to as u32, ..self };
        let had = self.done(store, width).len() as int;
        self.lemma_hub(store, node, width, buf);
        if to == self.leaf {
            assert(next == self);
            assert(self.done(store, width).take(had) =~= self.done(store, width));
        } else {
            let pos = self.pos(store);
            let fences = hub_fences(store, self.top());
            let step = Cursor { leaf: (self.leaf + 1) as u32, ..self };
            Cursor { leaf: to as u32, ..self }.lemma_entry(store, node, width, buf);
            assert(fences[pos + 1] <= fences[pos + (to - self.leaf)]);
            self.lemma_passed(store, node, width, buf, from);
            assert(step.pos(store) == pos + 1);
            assert(step.pos(store) + (to - step.leaf) == pos + (to - self.leaf));
            step.lemma_passed_to(store, node, width, buf, from, to);
            assert(Cursor { leaf: to as u32, ..step } == next);
            let mid = step.done(store, width).len() as int;
            assert(next.done(store, width).take(had) =~= next.done(store, width).take(mid).take(had));
            assert(step.done(store, width).take(had) =~= self.done(store, width));
        }
    }

    proof fn lemma_passed<M: Memory>(self, store: &Store<M>, node: int, width: Width, buf: Seq<u8>, from: u32)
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
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        !bucket.head_of().is_inline(),
        sizes.1 <= sizes.2,
        store.wf(),
        bucket.ok(store, node, model),
        sizes.0 == model.size(),
        old(walk).noted().len() == 0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        rising_from(final(walk).noted(), bucket.edges_in(store, model), sizes.1 as int, r is Some),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
pub(crate) fn visit_ascending<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
        bucket.head_of().lemma_tier_inline();
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(targets(walk.noted()) =~= Seq::<u32>::empty());
    }
    if let Tier::Array { .. } = bucket.head.tier {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let r = visit_array(bucket, store, buffer, sizes, walk);
        return r;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::starting(*bucket, store, buffer, sizes.1);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_none_kept(cursor.done(store, model), sizes.1 as int);
    }
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        bucket.head_of().tier is Hub,
        sizes.0 == model.size(),
        sizes.0 <= 16,
        ordered(targets(walk.noted())),
        forall|i: int| 0 <= i < walk.noted().len() ==> sizes.1 <= #[trigger] walk.noted()[i].0 <= cursor.floor(store),
        forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e) == kept(cursor.done(store, model), sizes.1 as int, e),
        beneath(walk.noted(), sizes.2 as int) && sizes.1 <= sizes.2,
        walk.ok(),
        walk.till() == sizes.2 && old(walk).till() == sizes.2,
    ensures
        rising_from(walk.noted(), bucket_edges(store, *bucket, model), sizes.1 as int, false),
        walk.ok(),
        walk.till() == sizes.2 && old(walk).till() == sizes.2,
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
        let Some(entry) = cursor.next_entry(store, buffer) else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost after = cursor.done(store, model);
            let ghost part = after.skip(done.len() as int);
            assert(after =~= done + part);
            assert(part =~= leaf_edges(store, entry, sizes.0 as int));
            lemma_kept_add(done, part, sizes.1 as int);
            let ghost before = buffer@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost((low, cursor.floor(store))));
        let flow = leaf::emit_leaf(store, buffer, entry, sizes, walk);
        #[cfg(verus_keep_ghost)]
        proof! {
            leaf::lemma_prefix_kept(before, buffer@, ENTRY * cursor.leaves);
        }
        if let Some(stop) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                cursor.lemma_rest(store, node, model, buffer@);
                bucket.lemma_model(store, node, model);
                let all = bucket_edges(store, *bucket, model);
                let now = cursor.done(store, model);
                assert(walk.noted().last() == walk.noted()[walk.noted().len() - 1]);
                assert forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e) <= kept(all, sizes.1 as int, e)
                    && (e.0 < walk.noted().last().0 ==> walk.noted().to_multiset().count(e) == kept(all, sizes.1 as int, e)) by {
                    assert(kept(now, sizes.1 as int, e) == kept(done, sizes.1 as int, e) + kept(part, sizes.1 as int, e));
                    assert(all.to_multiset().count(e) >= now.to_multiset().count(e));
                    if e.0 < walk.noted().last().0 {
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
    Read(Option<Halt<B>>),
    /// The bucket's edges lie elsewhere: an array's or a hub's.
    Elsewhere,
}

/// [`visit_ascending`] for an inline bucket, straight from its head with no read buffer;
/// leaves any other bucket, and `log`, alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        sizes.1 <= sizes.2,
        store.wf(),
        bucket.ok(store, node, model),
        sizes.0 == model.size(),
        old(walk).noted().len() == 0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        r matches Quick::Read(x) ==> rising_from(final(walk).noted(), bucket.edges_in(store, model), sizes.1 as int, x is Some),
        r is Elsewhere ==> final(walk).noted() == old(walk).noted() && !bucket.head_of().is_inline(),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        r matches Quick::Read(x) ==> under(final(walk).noted(), sizes.2 as int, x matches Some(Halt::Past)),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn visit_inline<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Quick<B> {
    let Tier::Inline { count, data } = bucket.head.tier else {
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.head_of().lemma_tier_inline();
        }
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
        assert(n * w == w * n) by (nonlinear_arith);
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
        assert(targets(walk.noted()) =~= Seq::<u32>::empty());
        assert(edges.take(n as int) =~= edges);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)));
    let r = emit(words, values, sizes, walk);
    Quick::Read(r)
}

/// [`visit_inline`] for an inline bucket whose head `bytes` hold, in a slot of `shape.0`,
/// holding `shape.1` edges: straight from the head's bytes, with no decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Ghost(bucket): Ghost<Bucket>
    requires
        sizes.1 <= sizes.2,
        bucket.ok(store, node, model),
        bucket.place_of().slot_of() == crate::bucket::Slot::Fit(shape.0),
        bucket.head_of().written(crate::bucket::Slot::Fit(shape.0), bytes@),
        bucket.head_of().is_inline(),
        shape.1 == bucket.head_of().count_spec(),
        sizes.0 == model.size(),
        old(walk).noted().len() == 0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        rising_from(final(walk).noted(), bucket.edges_in(store, model), sizes.1 as int, r is Some),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn visit_head<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    bytes: &[u8; crate::bucket::FULL],
    shape: (u8, usize),
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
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
        assert(targets(walk.noted()) =~= Seq::<u32>::empty());
        assert(edges.take(n as int) =~= edges);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)));
    emit(words, values, sizes, walk)
}

/// [`visit_ascending`] for an array, read whole into the read buffer with no cursor.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        sizes.1 <= sizes.2,
        store.wf(),
        bucket.ok(store, node, model),
        bucket.head_of().tier is Array,
        sizes.0 == model.size(),
        old(walk).noted().len() == 0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        rising_from(final(walk).noted(), bucket.edges_in(store, model), sizes.1 as int, r is Some),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
fn visit_array<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    let Tier::Array { count, class, at } = bucket.head.tier else {
        return None;
    };
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(targets(walk.noted()) =~= Seq::<u32>::empty());
    }
    let n = usize::from(count);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = width as int;
        lemma_arrays(store, bucket.head_of(), w, n as int);
        let ghost edges = bucket_edges(store, *bucket, model);
    }
    let values_at = array::values_of(class, at, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost arrays = arrays_of(bucket.head_of(), w);
        lemma_sorted_run(store, arrays, n as int, w);
        assert(arrays == (at, values_at));
    }
    let skip = if sizes.1 == 0 {
        0
    } else {
        search(store, at, u32::from(count), sizes.1 - 1)
    };
    let s = index(skip);
    let left = n - s;
    let values_from = if skip < u32::from(count) {
        array::value_at(class, at, skip, width)
    } else {
        values_at
    };
    let rest = (at + u64::from(skip) * 4, values_from);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost part = edges.skip(s as int);
        assert(edges == run_edges(store, arrays, n as int, w));
        assert forall|k: int| 0 <= k < s implies #[trigger] edges[k].0 < sizes.1 by {
            assert(edges[k].0 == word_of(store, at + 4 * k));
        }
        lemma_run_skip(store, arrays, rest, n as int, s as int, w);
        lemma_sorted_skip(edges, s as int);
        lemma_kept_below(edges, s as int, sizes.1 as int);
        assert(w * left <= w * n) by (nonlinear_arith)
            requires 0 <= w, 0 <= left <= n;
        assert(w * s + w * left == w * n) by (nonlinear_arith)
            requires left == n - s;
        assert(store.owns(rest.0 as int, 4 * left)) by {
            assert forall|a: nat| rest.0 <= a < rest.0 + 4 * left implies #[trigger] store.owned().dom().contains(a) by {
                assert(at <= a < at + 4 * n);
            }
        }
        if w > 0 && left > 0 {
            assert(store.owns(rest.1 as int, w * left)) by {
                assert forall|a: nat| rest.1 <= a < rest.1 + w * left implies #[trigger] store.owned().dom().contains(a) by {
                    assert(values_at <= a < values_at + w * n);
                }
            }
        }
    }
    if let Some((words, values)) = lent(store, rest, left, width) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent(store, rest, left as int, w, words@, values@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost((0, u32::MAX as int)));
        let r = emit(words, values, sizes, walk);
        return r;
    }
    if buffer.len() != BUFFER {
        buffer.resize(BUFFER, 0);
    }
    read_run(store, rest, left, Values::Read(width), buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_read(store, buffer@, rest, rest.1, left as int, w, Values::Read(width));
        assert(VALUES + width * left <= BUFFER);
        lemma_whole_chunk(buffer@, part, Values::Read(width));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost((0, u32::MAX as int)));
    emit_chunk(
        buffer.as_slice(),
        Chunk {
            len: left,
            sorted: left,
        },
        sizes,
        walk,
    )
}

/// Calls `f` with each of the chunk's edges in the read buffer to `from` or above, in ascending
/// order of target, until it breaks: those of `part`, whose targets lie between `bounds`, after
/// those of `log`, none above the lower bound. A chunk's tail is merged in as the edges go.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        sizes.1 <= sizes.2,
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
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= bounds.0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
        beneath(old(walk).noted(), sizes.2 as int),
    ensures
        ordered(targets(final(walk).noted())),
        forall|i: int| 0 <= i < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(walk).noted().len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            <= old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(walk).noted().last().0 ==> final(walk).noted().to_multiset().count(e)
                == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
fn emit_chunk<B, S: Until<B>>(
    bytes: &[u8],
    chunk: Chunk,
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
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
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost(bounds));
    emit_part(words, values, (n, sorted), sizes, walk)
}

/// Calls `f` with each of the edges `words` and `values` hold to `from` or above, in ascending
/// order of target, until it breaks: those of `part`, whose first `sorted` targets ascend and
/// whose targets lie between `bounds`, after those of `log`, none above the lower bound. The
/// rest, the tail, is merged in as the edges go. The bytes may be the read buffer's or those a
/// memory lends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        sizes.1 <= sizes.2,
        words@.len() == 4 * part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 1024,
        sizes.0 <= 16,
        n_sorted.0 == part.len(),
        n_sorted.1 <= n_sorted.0,
        n_sorted.0 - n_sorted.1 <= TAIL_ROOM,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.0 * k, sizes.0 * k + sizes.0)),
        ascending(words@, 0, n_sorted.1 as int),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= bounds.0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
        beneath(old(walk).noted(), sizes.2 as int),
    ensures
        ordered(targets(final(walk).noted())),
        forall|i: int| 0 <= i < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(walk).noted().len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            <= old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(walk).noted().last().0 ==> final(walk).noted().to_multiset().count(e)
                == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
fn emit_part<B, S: Until<B>>(
    words: &[u8],
    values: &[u8],
    n_sorted: (usize, usize),
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    let (n, sorted) = n_sorted;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {}
    }
    if sorted == n {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] targets(part)[a] <= #[trigger] targets(part)[b] by {
                assert(key_of(words@, a) <= key_of(words@, b));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost(bounds));
        let r = emit(words, values, sizes, walk);
        return r;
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
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost(bounds));
    emit_merging(words, values, (sorted, tail), sizes, walk)
}

#[cfg(verus_keep_ghost)]
verus! {

/// The edges of `part` at the indices `order` names, in that order.
spec fn arranged(part: Seq<(u32, Seq<u8>)>, order: Seq<usize>) -> Seq<(u32, Seq<u8>)> {
    order.map_values(|i: usize| part[i as int])
}

/// The indices the entries of `tail` from `j` on name.
spec fn named_from(tail: Seq<(u32, usize)>, j: int) -> Seq<usize> {
    tail.subrange(j, tail.len() as int).map_values(|e: (u32, usize)| e.1)
}

/// Arranging by indices that are the same as multisets gives the same edges as multisets, and
/// arranging by two lists one after the other gives the edges of each one after the other.
proof fn lemma_arranged(part: Seq<(u32, Seq<u8>)>, all: Seq<usize>, a: Seq<usize>, b: Seq<usize>)
    requires
        all.to_multiset() == (a + b).to_multiset(),
    ensures
        arranged(part, all).to_multiset() == arranged(part, a).to_multiset().add(arranged(part, b).to_multiset()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    lemma_map_multiset(all, a + b, |i: usize| part[i as int]);
    assert(arranged(part, a + b) =~= arranged(part, a) + arranged(part, b));
}

/// No edge below `low` is among those `rest` names when every one of them is `low` or above.
proof fn lemma_none_below(part: Seq<(u32, Seq<u8>)>, rest: Seq<usize>, low: int)
    requires
        forall|p: int| 0 <= p < rest.len() ==> #[trigger] part[rest[p] as int].0 >= low,
    ensures
        forall|e: (u32, Seq<u8>)| e.0 < low ==> #[trigger] arranged(part, rest).to_multiset().count(e) == 0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert forall|e: (u32, Seq<u8>)| e.0 < low implies #[trigger] arranged(part, rest).to_multiset().count(e) == 0 by {
        if arranged(part, rest).contains(e) {
            let p = choose|p: int| 0 <= p < arranged(part, rest).len() && arranged(part, rest)[p] == e;
            assert(part[rest[p] as int].0 >= low);
        }
    }
}

/// Edges `call` handed out after `done` add up: what the log holds of each stays what the edges
/// before it held plus those kept.
proof fn lemma_counts_step(log0: Seq<(u32, Seq<u8>)>, before: Seq<(u32, Seq<u8>)>, log: Seq<(u32, Seq<u8>)>, done: Seq<(u32, Seq<u8>)>, call: Seq<(u32, Seq<u8>)>, from: int)
    requires
        forall|e: (u32, Seq<u8>)| #[trigger] before.to_multiset().count(e) == log0.to_multiset().count(e) + kept(done, from, e),
        forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == before.to_multiset().count(e) + kept(call, from, e),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == log0.to_multiset().count(e) + kept(done + call, from, e),
{
    lemma_kept_add(done, call, from);
    assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == log0.to_multiset().count(e) + kept(done + call, from, e) by {
        assert(before.to_multiset().count(e) == log0.to_multiset().count(e) + kept(done, from, e));
        assert(log.to_multiset().count(e) == before.to_multiset().count(e) + kept(call, from, e));
    }
}

/// When `f` broke in a merge's call on `call`, after `done`, the log holds no edge more often
/// than `part` keeps it, and those below the last as often: the edges the merge has yet to hand
/// out, `rest`, are all `low` or above, and the last is no higher.
proof fn lemma_stopped_at(part: Seq<(u32, Seq<u8>)>, order: (Seq<usize>, Seq<usize>), logs: (Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>), done: Seq<(u32, Seq<u8>)>, call: Seq<(u32, Seq<u8>)>, from: int, low: int)
    requires
        part.len() <= 1024,
        indices(0, part.len() as int).to_multiset() == (order.0 + order.1).to_multiset(),
        arranged(part, order.0) == done + call,
        forall|e: (u32, Seq<u8>)| #[trigger] logs.1.to_multiset().count(e) == logs.0.to_multiset().count(e) + kept(done, from, e),
        logs.2.len() > 0,
        forall|e: (u32, Seq<u8>)| #[trigger] logs.2.to_multiset().count(e)
            <= logs.1.to_multiset().count(e) + kept(call, from, e)
            && (e.0 < logs.2.last().0 ==> logs.2.to_multiset().count(e)
                == logs.1.to_multiset().count(e) + kept(call, from, e)),
        forall|p: int| 0 <= p < order.1.len() ==> #[trigger] part[order.1[p] as int].0 >= low,
        logs.2.last().0 <= low,
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] logs.2.to_multiset().count(e)
            <= logs.0.to_multiset().count(e) + kept(part, from, e)
            && (e.0 < logs.2.last().0 ==> logs.2.to_multiset().count(e)
                == logs.0.to_multiset().count(e) + kept(part, from, e)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (after, rest) = order;
    let (log0, before, log) = logs;
    lemma_arranged(part, indices(0, part.len() as int), after, rest);
    assert(indices(0, part.len() as int).map_values(|k: usize| part[k as int]) =~= part);
    lemma_none_below(part, rest, low);
    lemma_kept_add(done, call, from);
    lemma_kept_add(arranged(part, after), arranged(part, rest), from);
    assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
        <= log0.to_multiset().count(e) + kept(part, from, e)
        && (e.0 < log.last().0 ==> log.to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part, from, e)) by {
        assert(before.to_multiset().count(e) == log0.to_multiset().count(e) + kept(done, from, e));
        assert(kept(done + call, from, e) == kept(done, from, e) + kept(call, from, e));
        assert(part.to_multiset().count(e) == arranged(part, after).to_multiset().count(e) + arranged(part, rest).to_multiset().count(e));
        if e.0 < log.last().0 {
            assert(arranged(part, rest).to_multiset().count(e) == 0);
        }
    }
}

/// The edges `run.0..run.1` of `part`, whose targets ascend there, are those of the slices of
/// their targets and values, `slices`, ascending from the first's target to the last's.
proof fn lemma_run_slices(part: Seq<(u32, Seq<u8>)>, bytes: (Seq<u8>, Seq<u8>), slices: (Seq<u8>, Seq<u8>), width: int, run: (int, int))
    requires
        0 <= run.0 < run.1 <= part.len() <= 1024,
        0 <= width <= 16,
        bytes.0.len() == 4 * part.len() && bytes.1.len() == width * part.len(),
        slices.0 == window(bytes.0, 4 * run.0, 4 * (run.1 - run.0)),
        slices.1 == window(bytes.1, width * run.0, width * (run.1 - run.0)),
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(bytes.0, k), bytes.1.subrange(width * k, width * k + width)),
        ascending(bytes.0, run.0, run.1),
    ensures
        forall|k: int| 0 <= k < run.1 - run.0 ==> #[trigger] part.subrange(run.0, run.1)[k]
            == (key_of(slices.0, k), slices.1.subrange(width * k, width * k + width)),
        ordered(targets(part.subrange(run.0, run.1))),
        forall|k: int| 0 <= k < run.1 - run.0 ==> key_of(bytes.0, run.0) <= #[trigger] part.subrange(run.0, run.1)[k].0 <= key_of(bytes.0, run.1 - 1),
{
    let (words, values) = bytes;
    let (words_run, values_run) = slices;
    let (i, end) = run;
    let these = part.subrange(i, end);
    assert(width * i <= width * end && width * end <= width * part.len()) by (nonlinear_arith)
        requires i <= end <= part.len(), width >= 0;
    assert(width * (end - i) == width * end - width * i) by (nonlinear_arith);
    assert forall|k: int| 0 <= k < these.len() implies #[trigger] these[k]
        == (key_of(words_run, k), values_run.subrange(width * k, width * k + width)) by {
        lemma_key_of(words, i + k);
        lemma_key_of(words_run, k);
        assert(words_run.subrange(4 * k, 4 * k + 4) =~= words.subrange(4 * (i + k), 4 * (i + k) + 4));
        assert(width * k + width <= width * (end - i) && 0 <= width * k) by (nonlinear_arith)
            requires 0 <= k < end - i, width >= 0;
        assert(width * (i + k) == width * i + width * k) by (nonlinear_arith);
        assert(values_run.subrange(width * k, width * k + width)
            =~= values.subrange(width * (i + k), width * (i + k) + width));
    }
    assert forall|a: int, b: int| 0 <= a <= b < these.len() implies #[trigger] targets(these)[a] <= #[trigger] targets(these)[b] by {
        assert(key_of(words, i + a) <= key_of(words, i + b));
    }
    assert forall|k: int| 0 <= k < these.len() implies key_of(words, i) <= #[trigger] these[k].0 <= key_of(words, end - 1) by {
        assert(key_of(words, i) <= key_of(words, i + k));
        assert(key_of(words, i + k) <= key_of(words, end - 1));
    }
}

/// Where a merge stands, the indices it handed out and those it has yet to, together, are all
/// `0..n`: the sorted part `0..sorted` and the tail's.
proof fn lemma_all_indices(out: Seq<usize>, tail: Seq<(u32, usize)>, run: (int, int, int), j: int)
    requires
        0 <= run.0 <= run.1 <= run.2,
        0 <= j <= tail.len(),
        tail.len() == run.2 - run.1,
        named(tail, tail.len() as int).to_multiset() == indices(run.1, run.2).to_multiset(),
        out.to_multiset() == indices(0, run.0).to_multiset().add(named(tail, j).to_multiset()),
    ensures
        indices(0, run.2).to_multiset() == (out + (indices(run.0, run.1) + named_from(tail, j))).to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (i, sorted, n) = run;
    assert(indices(0, i) + indices(i, sorted) =~= indices(0, sorted));
    assert(indices(0, sorted) + indices(sorted, n) =~= indices(0, n));
    assert(named(tail, j) + named_from(tail, j) =~= named(tail, tail.len() as int));
    assert(indices(i, sorted) + named_from(tail, j) =~= indices(i, sorted) + named_from(tail, j));
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// Where [`emit_merging`] stands: the edges of `part` (targets `words`, values `values` of
/// `width` bytes) handed out are the first `i` of the ascending part and the first `j` the
/// sorted `tail` names, in `out`; the log holds those kept after `log0`, none above the next.
spec fn merging(
    part: Seq<(u32, Seq<u8>)>,
    bytes: (Seq<u8>, Seq<u8>),
    width: int,
    tail: Seq<(u32, usize)>,
    sorted: int,
    bounds: (int, int),
    from: int,
    logs: (Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>),
    out: Seq<usize>,
    at: (int, int),
) -> bool {
    let (words, values) = bytes;
    let (log0, log) = logs;
    let (i, j) = at;
    let n = part.len() as int;
    &&& n <= 1024 && 0 <= width <= 16
    &&& words.len() == 4 * n && values.len() == width * n
    &&& forall|k: int| 0 <= k < n ==> #[trigger] part[k]
        == (key_of(words, k), values.subrange(width * k, width * k + width))
    &&& 0 <= sorted <= n && 0 <= i <= sorted && 0 <= j <= tail.len()
    &&& ascending(words, 0, sorted)
    &&& tail_wf(words, tail)
    &&& tail.len() == n - sorted
    &&& forall|k: int| 0 <= k < tail.len() ==> sorted <= #[trigger] tail[k].1 < n
    &&& named(tail, tail.len() as int).to_multiset() == indices(sorted, n).to_multiset()
    &&& forall|k: int| 0 <= k < n ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1
    &&& out.to_multiset() == indices(0, i).to_multiset().add(named(tail, j).to_multiset())
    &&& ordered(targets(log))
    &&& forall|p: int| 0 <= p < log.len() ==> from <= #[trigger] log[p].0 <= bounds.1
    &&& forall|p: int| 0 <= p < log.len() ==> (i < sorted ==> #[trigger] log[p].0 <= key_of(words, i))
        && (j < tail.len() ==> log[p].0 <= tail[j].0)
    &&& forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
        == log0.to_multiset().count(e) + kept(arranged(part, out), from, e)
}

/// When `f` broke, `log` holds the edges of `part` after those of `log0` as [`emit`] says.
spec fn stopped_in(part: Seq<(u32, Seq<u8>)>, from: int, log0: Seq<(u32, Seq<u8>)>, log: Seq<(u32, Seq<u8>)>) -> bool {
    &&& log.len() > 0
    &&& forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
        <= log0.to_multiset().count(e) + kept(part, from, e)
        && (e.0 < log.last().0 ==> log.to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part, from, e))
}

} // verus!

/// A chunk being merged as it goes out: its targets and values, the length of its ascending
/// part and its sorted tail.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Merge<'a> {
    words: &'a [u8],
    values: &'a [u8],
    sorted: usize,
    tail: &'a [(u32, usize)],
}

/// Whether the tail entry `at.1` goes out before the edge `at.0` of the ascending part: there is
/// one, and the ascending part is done or its next target is above the entry's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Merge<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (at.1 < self.tail@.len()
                && (at.0 >= self.sorted || self.tail@[at.1 as int].0 < key_of(self.words@, at.0 as int))),
    ))]
    fn tail_next(&self, at: (usize, usize)) -> bool {
        match self.tail.get(at.1) {
            Some(&(t, _)) => at.0 >= self.sorted || t < merge::key(self.words, at.0),
            None => false,
        }
    }
}

/// [`emit`] for one edge, to `t` with value `value`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= t,
        old(walk).ok(),
        old(walk).till() == sizes.2,
        beneath(old(walk).noted(), sizes.2 as int),
    ensures
        ordered(targets(final(walk).noted())),
        forall|i: int| 0 <= i < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[i].0 <= t,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            == old(walk).noted().to_multiset().count(e) + kept(seq![(t, value@)], sizes.1 as int, e),
        r is Some ==> final(walk).noted().len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            <= old(walk).noted().to_multiset().count(e) + kept(seq![(t, value@)], sizes.1 as int, e)
            && (e.0 < final(walk).noted().last().0 ==> final(walk).noted().to_multiset().count(e)
                == old(walk).noted().to_multiset().count(e) + kept(seq![(t, value@)], sizes.1 as int, e)),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
fn emit_edge<B, S: Until<B>>(
    t: u32,
    value: &[u8],
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = walk.noted();
        let ghost x = (t, value@);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(seq![x].to_multiset() =~= vstd::multiset::Multiset::empty().insert(x));
    }
    if t < sizes.1 {
        return None;
    }
    let flow = walk.hand(t, value, sizes.2);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(targets(walk.noted()) =~= targets(before).push(t));
        assert forall|a: int, b: int| 0 <= a <= b < walk.noted().len() implies #[trigger] targets(walk.noted())[a] <= #[trigger] targets(walk.noted())[b] by {
            if b == walk.noted().len() - 1 && a < b {
                assert(before[a].0 <= t);
            }
        }
        assert(walk.noted().to_multiset() == before.to_multiset().insert(x));
        assert(walk.noted().last() == x);
        assert(walk.noted().drop_last() =~= before);
    }
    match flow {
        ControlFlow::Break(stop) => Some(stop),
        ControlFlow::Continue(()) => None,
    }
}

/// One step of [`emit_merging`]: the tail entry `j`, below the next of the ascending part (from
/// `at.0` of `sorted`), goes to `f`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>, Ghost(log0): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(out): Ghost<Seq<usize>>, Ghost(i): Ghost<int> -> next: Ghost<Seq<usize>>
    requires
        merging(part, (pass.words@, pass.values@), sizes.0 as int, pass.tail@, pass.sorted as int, bounds, sizes.1 as int, (log0, old(walk).noted()), out, (i, j as int)),
        j < pass.tail@.len(),
        i < pass.sorted ==> pass.tail@[j as int].0 < key_of(pass.words@, i),
        old(walk).ok(),
        old(walk).till() == sizes.2,
        beneath(old(walk).noted(), sizes.2 as int),
    ensures
        r is Continue ==> merging(part, (pass.words@, pass.values@), sizes.0 as int, pass.tail@, pass.sorted as int, bounds, sizes.1 as int, (log0, final(walk).noted()), next@, (i, j + 1)),
        r is Break ==> stopped_in(part, sizes.1 as int, log0, final(walk).noted()),
        ordered(targets(final(walk).noted())),
        forall|p: int| 0 <= p < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[p].0 <= bounds.1,
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches ControlFlow::Break(Halt::Past)),
))]
fn merge_tail<B, S: Until<B>>(
    pass: Merge<'_>,
    j: usize,
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> ControlFlow<Halt<B>> {
    let (values, tail) = (pass.values, pass.tail);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost sorted = pass.sorted as int;
        let ghost words = pass.words;
    }
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = part.len() as int;
        let ghost from = sizes.1 as int;
        let ghost before = walk.noted();
        let ghost done = arranged(part, out);
    }
    let (t, at) = match tail.get(j) {
        Some(&entry) => entry,
        None => (0, 0),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(sorted <= at < n);
        assert(width * at + width <= width * n && 0 <= width * at) by (nonlinear_arith)
            requires 0 <= at < n, width >= 0;
        assert(width * n <= 16 * 1024) by (nonlinear_arith)
            requires width <= 16, n <= 1024, width >= 0;
    }
    let value = le::slice(values, width * at, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost one = seq![part[at as int]];
        assert(value@ =~= values@.subrange(width * at, width * at + width));
        assert(key_of(words@, at as int) == part[at as int].0);
        assert(t == part[at as int].0);
        assert(one =~= seq![(t, value@)]);
    }
    let flow = emit_edge(t, value, sizes, walk);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        broadcast use vstd::seq_lib::lemma_multiset_commutative;
        let ghost after = out.push(at);
        assert(after =~= out + seq![at]);
        assert(arranged(part, after) =~= done + one);
        assert(tail@[j as int] == (t, at));
        assert(named(tail@, j + 1) =~= named(tail@, j as int).push(at));
        assert(after.to_multiset() == out.to_multiset().insert(at));
        assert(named(tail@, j + 1).to_multiset() == named(tail@, j as int).to_multiset().insert(at));
        assert(after.to_multiset() =~= indices(0, i).to_multiset().add(named(tail@, j + 1).to_multiset()));
    }
    let r = if let Some(stop) = flow {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = indices(i, sorted) + named_from(tail@, j + 1);
            lemma_all_indices(after, tail@, (i, sorted, n), j + 1);
            assert forall|p: int| 0 <= p < rest.len() implies #[trigger] part[rest[p] as int].0 >= t by {
                if p < sorted - i {
                    assert(rest[p] == (i + p) as usize);
                    assert(key_of(words@, i) <= key_of(words@, i + p));
                } else {
                    let q = j + 1 + (p - (sorted - i));
                    assert(rest[p] == tail@[q].1);
                    assert(tail@[j as int].0 <= tail@[q].0);
                }
            }
            assert(walk.noted().last() == walk.noted()[walk.noted().len() - 1]);
            lemma_stopped_at(part, (after, rest), (log0, before, walk.noted()), done, one, from, t as int);
            assert(walk.noted().len() > 0);
            assert forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e)
                <= log0.to_multiset().count(e) + kept(part, from, e)
                && (e.0 < walk.noted().last().0 ==> walk.noted().to_multiset().count(e)
                    == log0.to_multiset().count(e) + kept(part, from, e)) by { assert((log0, before, walk.noted()).2 == walk.noted()); }
            assert(stopped_in(part, from, log0, walk.noted()));
        }
        ControlFlow::Break(stop)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_counts_step(log0, before, walk.noted(), done, one, from);
            assert(t <= bounds.1);
        }
        ControlFlow::Continue(())
    };
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Ghost(after));
    r
}

/// One step of [`emit_merging`]: the ascending part from `at.0` up to the tail entry `at.1`,
/// or to its end, goes to `f`; returns where it ended.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>, Ghost(log0): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(out): Ghost<Seq<usize>> -> next: Ghost<Seq<usize>>
    requires
        sizes.1 <= sizes.2,
        merging(part, (pass.words@, pass.values@), sizes.0 as int, pass.tail@, pass.sorted as int, bounds, sizes.1 as int, (log0, old(walk).noted()), out, (at.0 as int, at.1 as int)),
        at.0 < pass.sorted,
        at.1 < pass.tail@.len() ==> key_of(pass.words@, at.0 as int) <= pass.tail@[at.1 as int].0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
        beneath(old(walk).noted(), sizes.2 as int),
    ensures
        r matches ControlFlow::Continue(end) ==> at.0 < end <= pass.sorted
            && merging(part, (pass.words@, pass.values@), sizes.0 as int, pass.tail@, pass.sorted as int, bounds, sizes.1 as int, (log0, final(walk).noted()), next@, (end as int, at.1 as int)),
        r is Break ==> stopped_in(part, sizes.1 as int, log0, final(walk).noted()),
        ordered(targets(final(walk).noted())),
        forall|p: int| 0 <= p < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[p].0 <= bounds.1,
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches ControlFlow::Break(Halt::Past)),
))]
fn merge_run<B, S: Until<B>>(
    pass: Merge<'_>,
    at: (usize, usize),
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> ControlFlow<Halt<B>, usize> {
    let (words, values, sorted, tail) = (pass.words, pass.values, pass.sorted, pass.tail);
    let (i, j) = at;
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = part.len() as int;
        let ghost from = sizes.1 as int;
        let ghost before = walk.noted();
        let ghost done = arranged(part, out);
    }
    let end = match tail.get(j) {
        Some(&(t, _)) => merge::above_from(words, (i, sorted), t),
        None => sorted,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(i < end);
        assert(width * i <= width * end && width * end <= width * n) by (nonlinear_arith)
            requires i <= end <= n, width >= 0;
        assert(width * n <= 16 * 1024) by (nonlinear_arith)
            requires width <= 16, n <= 1024, width >= 0;
        assert(width * (end - i) == width * end - width * i) by (nonlinear_arith);
    }
    let words_run = le::slice(words, i * 4, (end - i) * 4);
    let values_run = le::slice(values, width * i, width * (end - i));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost these = part.subrange(i as int, end as int);
        lemma_run_slices(part, (words@, values@), (words_run@, values_run@), width as int, (i as int, end as int));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(these), Ghost((key_of(words@, i as int) as int, key_of(words@, end - 1) as int)));
    let flow = emit(words_run, values_run, sizes, walk);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        broadcast use vstd::seq_lib::lemma_multiset_commutative;
        let ghost after = out + indices(i as int, end as int);
        assert(arranged(part, indices(i as int, end as int)) =~= these);
        assert(arranged(part, after) =~= done + these);
        assert(indices(0, i as int) + indices(i as int, end as int) =~= indices(0, end as int));
        assert(after.to_multiset() =~= indices(0, end as int).to_multiset().add(named(tail@, j as int).to_multiset()));
        assert(key_of(words@, end - 1) == part[end - 1].0);
        assert(key_of(words@, end - 1) <= bounds.1);
        assert forall|p: int| 0 <= p < walk.noted().len() implies sizes.1 <= #[trigger] walk.noted()[p].0 <= bounds.1 by {}
    }
    let r = if let Some(stop) = flow {
        #[cfg(verus_keep_ghost)]
        proof! {
            let last = key_of(words@, end - 1);
            let rest = indices(end as int, sorted as int) + named_from(tail@, j as int);
            lemma_all_indices(after, tail@, (end as int, sorted as int, n), j as int);
            assert forall|p: int| 0 <= p < rest.len() implies #[trigger] part[rest[p] as int].0 >= last by {
                if p < sorted - end {
                    assert(rest[p] == (end + p) as usize);
                    assert(key_of(words@, end - 1) <= key_of(words@, end + p));
                } else {
                    let q = j + (p - (sorted - end));
                    assert(rest[p] == tail@[q].1);
                    assert(tail@[j as int].0 <= tail@[q].0);
                    assert(key_of(words@, end - 1) <= tail@[j as int].0);
                }
            }
            assert(walk.noted().last() == walk.noted()[walk.noted().len() - 1]);
            lemma_stopped_at(part, (after, rest), (log0, before, walk.noted()), done, these, from, last as int);
            assert forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e)
                <= log0.to_multiset().count(e) + kept(part, from, e)
                && (e.0 < walk.noted().last().0 ==> walk.noted().to_multiset().count(e)
                    == log0.to_multiset().count(e) + kept(part, from, e)) by { assert((log0, before, walk.noted()).2 == walk.noted()); }
            assert(stopped_in(part, from, log0, walk.noted()));
        }
        ControlFlow::Break(stop)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_counts_step(log0, before, walk.noted(), done, these, from);
            assert(key_of(words@, end - 1) == part[end - 1].0);
            assert(key_of(words@, end - 1) <= bounds.1);
            assert forall|p: int| 0 <= p < walk.noted().len() implies (end < sorted ==> #[trigger] walk.noted()[p].0 <= key_of(words@, end as int))
                && (j < tail@.len() ==> walk.noted()[p].0 <= tail@[j as int].0) by {
                if p >= before.len() {
                    if end < sorted {
                        assert(key_of(words@, end - 1) <= key_of(words@, end as int));
                    }
                    if j < tail@.len() {
                        assert(key_of(words@, end - 1) <= tail@[j as int].0);
                    }
                } else {
                    if end < sorted {
                        assert(key_of(words@, i as int) <= key_of(words@, end as int));
                    }
                }
            }
        }
        ControlFlow::Continue(end)
    };
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Ghost(after));
    r
}

/// [`emit`] for the `n` edges of `words` and `values` (of `sizes.0` bytes each) whose first
/// `run.0` ascend and whose others the sorted tail `run.1` names: the tail merges into the rest
/// as the edges go to `f`, a run of the ascending part between two tail entries at a time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        sizes.1 <= sizes.2,
        words@.len() == 4 * part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 1024,
        sizes.0 <= 16,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.0 * k, sizes.0 * k + sizes.0)),
        run.0 <= part.len(),
        ascending(words@, 0, run.0 as int),
        tail_wf(words@, run.1@),
        run.1@.len() == part.len() - run.0,
        forall|k: int| 0 <= k < run.1@.len() ==> run.0 <= #[trigger] run.1@[k].1 < part.len(),
        named(run.1@, run.1@.len() as int).to_multiset() == indices(run.0 as int, part.len() as int).to_multiset(),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= bounds.0,
        old(walk).ok(),
        old(walk).till() == sizes.2,
        beneath(old(walk).noted(), sizes.2 as int),
    ensures
        ordered(targets(final(walk).noted())),
        forall|i: int| 0 <= i < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(walk).noted().len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            <= old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(walk).noted().last().0 ==> final(walk).noted().to_multiset().count(e)
                == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
))]
fn emit_merging<B, S: Until<B>>(
    words: &[u8],
    values: &[u8],
    run: (usize, &[(u32, usize)]),
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    let (sorted, tail) = run;
    let pass = Merge {
        words,
        values,
        sorted,
        tail,
    };
    let mut i = 0;
    let mut j = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = part.len() as int;
        let ghost log0 = walk.noted();
        let ghost mut out: Seq<usize> = Seq::empty();
        let ghost width = sizes.0 as int;
        let ghost from = sizes.1 as int;
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(indices(0, 0) =~= Seq::<usize>::empty());
        assert(named(tail@, 0) =~= Seq::<usize>::empty());
        assert(arranged(part, out) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert forall|k: int| 0 <= k < n implies #[trigger] key_of(words@, k) == part[k].0 by {}
        assert forall|k: int| 0 <= k < tail@.len() implies #[trigger] tail@[k].0 >= bounds.0 by {
            assert(tail@[k].0 == key_of(words@, tail@[k].1 as int));
            assert(part[tail@[k].1 as int].0 >= bounds.0);
        }
        assert(out.to_multiset() =~= indices(0, 0).to_multiset().add(named(tail@, 0).to_multiset()));
        assert forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(arranged(part, out), from, e) by {
            assert(arranged(part, out).to_multiset().count(e) == 0);
        }
        assert(merging(part, (words@, values@), width, tail@, sorted as int, bounds, from, (log0, walk.noted()), out, (0, 0)));
    }
    // Bound: slice: the sorted run and the tail lie in the buffer and `tail`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        merging(part, (words@, values@), width, tail@, sorted as int, bounds, from, (log0, walk.noted()), out, (i as int, j as int)),
        log0 == old(walk).noted() && width == sizes.0 && from == sizes.1 as int,
        beneath(walk.noted(), sizes.2 as int) && sizes.1 <= sizes.2,
        pass.words@ == words@ && pass.values@ == values@ && pass.sorted == sorted && pass.tail@ == tail@,
        walk.ok(),
        walk.till() == sizes.2 && old(walk).till() == sizes.2,
    decreases sorted - i + tail@.len() - j,
    ))]
    while i < sorted || j < tail.len() {
        if pass.tail_next((i, j)) {
            #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(part), Ghost(bounds), Ghost(log0), Ghost(out), Ghost(i as int) => Ghost(next)))]
            let flow = merge_tail(pass, j, sizes, walk);
            if let ControlFlow::Break(stop) = flow {
                return Some(stop);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                out = next;
            }
            j += 1;
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(part), Ghost(bounds), Ghost(log0), Ghost(out) => Ghost(next)))]
            let flow = merge_run(pass, (i, j), sizes, walk);
            match flow {
                ControlFlow::Break(stop) => return Some(stop),
                ControlFlow::Continue(end) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        out = next;
                    }
                    i = end;
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_all_indices(out, tail@, (sorted as int, sorted as int, n), tail@.len() as int);
        assert(indices(sorted as int, sorted as int) + named_from(tail@, tail@.len() as int) =~= Seq::<usize>::empty());
        assert(out + Seq::<usize>::empty() =~= out);
        lemma_arranged(part, indices(0, n), out, Seq::empty());
        assert(arranged(part, Seq::<usize>::empty()) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(indices(0, n).map_values(|k: usize| part[k as int]) =~= part);
    }
    None
}

/// Calls `f` with each of the edges of `words` and `values` (of `sizes.0` bytes each) from
/// `sizes.1` to `sizes.2`, until it breaks or comes to one past `sizes.2`: those of `part`,
/// which ascend between `bounds`, after those of `log`, none above the lower bound. The edges
/// up to `sizes.2` are found first, so the walk through them compares no target with it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        words@.len() == 4 * part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 1024,
        sizes.0 <= 16,
        sizes.1 <= sizes.2,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.0 * k, sizes.0 * k + sizes.0)),
        ordered(targets(part)),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        ordered(targets(old(walk).noted())),
        forall|i: int| 0 <= i < old(walk).noted().len() ==> sizes.1 <= #[trigger] old(walk).noted()[i].0 <= bounds.0,
        beneath(old(walk).noted(), sizes.2 as int),
        old(walk).ok(),
        old(walk).till() == sizes.2,
    ensures
        ordered(targets(final(walk).noted())),
        forall|i: int| 0 <= i < final(walk).noted().len() ==> sizes.1 <= #[trigger] final(walk).noted()[i].0 <= bounds.1,
        r is None ==> forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e),
        r is Some ==> final(walk).noted().len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(walk).noted().to_multiset().count(e)
            <= old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)
            && (e.0 < final(walk).noted().last().0 ==> final(walk).noted().to_multiset().count(e)
                == old(walk).noted().to_multiset().count(e) + kept(part, sizes.1 as int, e)),
        under(final(walk).noted(), sizes.2 as int, r matches Some(Halt::Past)),
        final(walk).ok(),
        final(walk).till() == old(walk).till(),
))]
pub(crate) fn emit<B, S: Until<B>>(
    words: &[u8],
    values: &[u8],
    sizes: (usize, u32, u32),
    walk: &mut Walk<S>,
) -> Option<Halt<B>> {
    let (width, from, till) = sizes;
    let n = words.len() / 4;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = walk.noted();
        let ghost w = width as int;
        assert(n == part.len());
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(targets(part)[a] <= targets(part)[b]);
        }
    }
    let m = if n == 0 || merge::key(words, n - 1) <= till {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int| 0 <= a < n implies #[trigger] key_of(words@, a) <= till by {
                assert(key_of(words@, a) <= key_of(words@, n - 1));
            }
        }
        n
    } else {
        merge::first_above(words, n, till)
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept_prefix(part, m as int, from as int);
        assert(part.take(n as int) =~= part);
        assert(w * m <= w * n) by (nonlinear_arith)
            requires 0 <= w, m <= n;
        assert(width * m <= 16 * 1024) by (nonlinear_arith)
            requires width <= 16, m <= 1024;
        assert(m > 0 ==> key_of(words@, m - 1) <= till);
    }
    if m > 0 {
        let head = (le::slice(words, 0, m * 4), le::slice(values, 0, width * m));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost these = part.subrange(0, m as int);
            assert(these =~= part.take(m as int));
            assert(width * m == w * m);
            assert(m * 4 == 4 * m);
            lemma_run_slices(part, (words@, values@), (head.0@, head.1@), w, (0, m as int));
            assert(key_of(words@, m - 1) == part[m - 1].0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(these), Ghost((bounds.0, key_of(words@, m - 1) as int)));
        let r = run::emit_run(head.0, head.1, (width, from), walk);
        if let Some(stop) = r {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(walk.noted().last() == walk.noted()[walk.noted().len() - 1]);
            }
            return Some(Halt::Broke(stop));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert forall|e: (u32, Seq<u8>)| #[trigger] walk.noted().to_multiset().count(e)
            == log0.to_multiset().count(e) + kept(part.take(m as int), from as int, e) by {
            if m == 0 {
                assert(part.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
            }
        }
        assert(beneath(walk.noted(), till as int));
    }
    if m < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = walk.noted();
            assert(key_of(words@, m as int) == part[m as int].0);
            assert forall|j: int, k: int| 0 <= j < before.len() && m <= k < part.len() implies #[trigger] before[j].0 <= #[trigger] part[k].0 by {
                assert(targets(part)[m as int] <= targets(part)[k]);
            }
            lemma_pushed(before, part, m as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part[m as int]));
        walk.passed();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(walk.noted().drop_last() =~= before);
            assert(part.take(m + 1) =~= part.take(m as int).push(part[m as int]));
            lemma_emit_stopped(before, log0, part, m + 1, from as int);
        }
        return Some(Halt::Past);
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {

/// The edges of `part`, which ascend, up to `m`: none kept more often than in all of them, and
/// those below edge `m`'s target as often.
proof fn lemma_kept_prefix(part: Seq<(u32, Seq<u8>)>, m: int, from: int)
    requires
        0 <= m <= part.len(),
        ordered(targets(part)),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept(part.take(m), from, e) <= kept(part, from, e)
            && (m < part.len() && e.0 < part[m].0 ==> kept(part.take(m), from, e) == kept(part, from, e)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (head, tail) = (part.take(m), part.skip(m));
    assert(part =~= head + tail);
    assert forall|e: (u32, Seq<u8>)| m < part.len() && e.0 < part[m].0 implies #[trigger] tail.to_multiset().count(e) == 0 by {
        if tail.to_multiset().count(e) > 0 {
            assert(tail.contains(e));
            let j = choose|j: int| 0 <= j < tail.len() && tail[j] == e;
            assert(targets(part)[m] <= targets(part)[m + j]);
        }
    }
}

} // verus!
