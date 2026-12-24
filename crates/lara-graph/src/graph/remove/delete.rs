//! Deleting a node (DETACH DELETE): its edges removed a bounded step at a time, then the node
//! marked deleted.

use super::unlink::{Far, Near};
#[cfg(verus_keep_ghost)]
use super::unlink::{far_in, flipped, near_in, near_run};
use crate::bucket::{Bucket, Spot, read};
use crate::edge::Key;
use crate::edge::{Direction, Label, NodeId};
use crate::error::Error;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::count::lemma_in_state_has;
#[cfg(verus_keep_ghost)]
use crate::graph::model::stake::{lemma_drain_most, lemma_stake_most, stake};
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::neighbors::Neighbors;
#[cfg(verus_keep_ghost)]
use crate::node::columns::Column;
use crate::node::{NodeState, Progress};
use crate::record::{MARK, Record};
#[cfg(verus_keep_ghost)]
use crate::record::{places, same_front};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// `now` has the edges of `was` but for some at node `n`: none it lacks has another end, and
/// none it has more of.
pub open spec fn shrunk_at(now: Multiset<(u32, Label, u32, Seq<u8>)>, was: Multiset<(u32, Label, u32, Seq<u8>)>, n: u32) -> bool {
    forall|x: (u32, Label, u32, Seq<u8>)| {
        &&& #[trigger] now.count(x) <= was.count(x)
        &&& now.count(x) < was.count(x) ==> x.0 == n || x.2 == n
    }
}

/// Shrinking at `n` twice shrinks at `n`.
proof fn lemma_shrunk_then(now: Multiset<(u32, Label, u32, Seq<u8>)>, mid: Multiset<(u32, Label, u32, Seq<u8>)>, was: Multiset<(u32, Label, u32, Seq<u8>)>, n: u32)
    requires
        shrunk_at(now, mid, n),
        shrunk_at(mid, was, n),
    ensures
        shrunk_at(now, was, n),
{
    assert forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] now.count(x) <= was.count(x)
        && (now.count(x) < was.count(x) ==> x.0 == n || x.2 == n) by {
        assert(now.count(x) <= mid.count(x));
        assert(mid.count(x) <= was.count(x));
    }
}

/// No edge of `m` has node `n` at an end.
pub open spec fn none_at(m: Multiset<(u32, Label, u32, Seq<u8>)>, n: u32) -> bool {
    forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] m.count(x) > 0 ==> x.0 != n && x.2 != n
}

impl<M: Memory> Graph<M> {
    /// The graph has the edges, directed and undirected, of `before` but for some of `node`'s.
    pub open spec fn drained(&self, before: &Self, node: NodeId) -> bool {
        &&& shrunk_at(self.edges(), before.edges(), node.number())
        &&& shrunk_at(self.undirected(), before.undirected(), node.number())
    }

    /// How many halves of edges the graph holds: each directed edge once, each undirected one
    /// from each end, a self-loop once. Deleting a node's edges brings it down.
    pub open spec fn held_halves(&self) -> nat {
        self.edges().len() + self.undirected().len()
    }

    /// No edge, directed or undirected, has `node` at an end.
    pub open spec fn bare(&self, node: NodeId) -> bool {
        &&& none_at(self.edges(), node.number())
        &&& none_at(self.undirected(), node.number())
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Where `v` is in its life.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(s) ==> v.number() < self.nodes() && s == self.state(v),
            r is Err ==> v.number() >= self.nodes() && r == Err::<NodeState, Error>(Error::UnknownNode),
    ))]
    pub(crate) fn node_state(&self, v: NodeId) -> Result<NodeState, Error> {
        let Some(record) = Record::read(&self.store, v.id()) else {
            return Err(Error::UnknownNode);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            record.lemma_mark(&self.store);
        }
        Ok(NodeState::of(record.mark()))
    }

    /// Starts deleting `v` (DETACH DELETE): from now on it takes no new edges, and
    /// [`Self::delete_step`] removes its edges, then marks it deleted. Calling it again while it
    /// is deleting changes nothing.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).state(n) == old(self).state(n),
            r is Ok ==> v.number() < old(self).nodes() && old(self).state(v) != NodeState::Deleted
                && final(self).state(v) == NodeState::Deleting,
            r is Err ==> final(self).state(v) == old(self).state(v),
            forall|n: NodeId| n.number() < old(self).nodes() ==> #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
            v.number() >= old(self).nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
            v.number() < old(self).nodes() && old(self).state(v) == NodeState::Deleted
                ==> r == Err::<(), Error>(Error::Deleted),
    ))]
    pub(crate) fn begin_delete(&mut self, v: NodeId) -> Result<(), Error> {
        let Some(record) = Record::read(&self.store, v.id()) else {
            return Err(Error::UnknownNode);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            record.lemma_mark(&self.store);
        }
        match NodeState::of(record.mark()) {
            NodeState::Deleted => Err(Error::Deleted),
            NodeState::Deleting => Ok(()),
            NodeState::Live => {
                self.mark(v, NodeState::Live, NodeState::Deleting);
                Ok(())
            }
        }
    }

    /// Deletes `v` and every edge at it in one call, with its labels and its value of every
    /// property, which a deleted node does not take again:
    /// [`crate::low_level::LowLevelMut::begin_delete`], then
    /// [`crate::low_level::LowLevelMut::delete_step`] until it is done. Deleting a node of many
    /// edges in steps, as on the IC, where a message has an instruction limit, takes those two
    /// calls instead.
    ///
    /// Each step removes at least one edge, so it returns, and then `v` is deleted.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|c: Column| #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            forall|c: Column| #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).state(n) == old(self).state(n),
            final(self).drained(old(self), v),
            r is Ok ==> final(self).state(v) == NodeState::Deleted && final(self).bare(v),
            r is Ok ==> forall|c: Column| #[trigger] final(self).value_of(v, c) is None,
            v.number() >= old(self).nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
    ))]
    pub fn remove_node(&mut self, v: NodeId) -> Result<(), Error> {
        let begun = self.begin_delete(v);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_keeps_columns(old(self));
        }
        begun?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_drained_refl(v);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
        }
        // Each step takes away as many halves of edges as the fuel it burns, and a right graph
        // has fewer to take than there is fuel: bytes it did not write (opened on trust) that
        // would keep the deletion going run it out.
        let fuel0 = self.deleting(v)?;
        let mut fuel = fuel0;
        // Bound: fuel: set from the memory's size by `deleting`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start.inv(),
            v.number() < start.nodes(),
            self.drained(&start, v),
            fuel <= fuel0,
            2 * start.stake_of(v) < fuel0,
            self.held_halves() + (fuel0 - fuel) <= start.held_halves(),
            self.inv(),
            self.nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] self.state(n) == old(self).state(n),
            self.drained(old(self), v),
            forall|c: Column| #[trigger] self.column_width_of(c) == old(self).column_width_of(c),
            forall|c: Column| #[trigger] self.column_kind_of(c) == old(self).column_kind_of(c),
            v.number() < self.nodes(),
            self.state(v) == NodeState::Deleting,
        decreases fuel,
        ))]
        loop {
            if fuel == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_drained_most(&start, v);
                }
                return Err(Error::Corrupt);
            }
            let budget = capped(fuel, u32::MAX);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
            }
            let step = self.drain_node(v, budget)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_drained_then(&before, old(self), v);
                self.lemma_drained_then(&before, &start, v);
            }
            match step {
                Progress::Done => return Ok(()),
                Progress::Remaining => {}
            }
            fuel -= u64::from(budget);
        }
    }

    /// Removes up to `budget` of a deleting node's edges, both halves of each. Between steps the
    /// graph is whole: every edge is at both ends or gone. When `v` has no edges left it is
    /// [`NodeState::Deleted`], without labels or property values, and the step is
    /// [`Progress::Done`], with any budget, 0 too.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::NotDeleting`] unless
    /// [`Self::begin_delete`] started deleting it. [`Error::Corrupt`] when a bucket that counts
    /// edges lists none, which only bytes the graph did not write (opened on trust) can bring
    /// about.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|c: Column| #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            forall|c: Column| #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).state(n) == old(self).state(n),
            final(self).drained(old(self), v),
            r is Ok ==> v.number() < old(self).nodes() && old(self).state(v) == NodeState::Deleting,
            r == Ok::<Progress, Error>(Progress::Done) ==> final(self).state(v) == NodeState::Deleted
                && final(self).labels_of(v).len() == 0 && final(self).bare(v),
            r == Ok::<Progress, Error>(Progress::Done) ==> forall|c: Column| #[trigger] final(self).value_of(v, c) is None,
            r != Ok::<Progress, Error>(Progress::Done) ==> final(self).labels_of(v) == old(self).labels_of(v),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
            r == Ok::<Progress, Error>(Progress::Remaining) ==> final(self).state(v) == NodeState::Deleting,
            r == Ok::<Progress, Error>(Progress::Remaining)
                ==> final(self).held_halves() + budget <= old(self).held_halves(),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).state(v) == old(self).state(v),
            v.number() >= old(self).nodes() ==> r == Err::<Progress, Error>(Error::UnknownNode),
            v.number() < old(self).nodes() && old(self).state(v) != NodeState::Deleting
                ==> r == Err::<Progress, Error>(Error::NotDeleting),
    ))]
    pub(crate) fn delete_step(&mut self, v: NodeId, budget: u32) -> Result<Progress, Error> {
        let fuel = self.deleting(v)?;
        // A right graph runs out of edges before it runs out of fuel, so the fuel caps the
        // budget only for bytes the graph did not write (opened on trust), which could otherwise
        // keep a step going for as long as any budget lasts.
        let capped = capped(fuel, budget);
        let step = self.drain_node(v, capped);
        #[cfg(verus_keep_ghost)]
        proof! {
            if step == Ok::<Progress, Error>(Progress::Remaining) && capped < budget {
                self.lemma_drained_most(old(self), v);
            }
        }
        step
    }

    /// [`Self::delete_step`] once `v` is known to be a node being deleted.
    ///
    /// # Errors
    ///
    /// [`Error::Corrupt`] when a bucket that counts edges lists none, which only bytes the graph
    /// did not write (opened on trust) can bring about.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            old(self).state(v) == NodeState::Deleting,
        ensures
            forall|c: Column| #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            forall|c: Column| #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).state(n) == old(self).state(n),
            final(self).drained(old(self), v),
            r == Ok::<Progress, Error>(Progress::Done) ==> final(self).state(v) == NodeState::Deleted
                && final(self).labels_of(v).len() == 0 && final(self).bare(v),
            r == Ok::<Progress, Error>(Progress::Done) ==> forall|c: Column| #[trigger] final(self).value_of(v, c) is None,
            r != Ok::<Progress, Error>(Progress::Done) ==> final(self).labels_of(v) == old(self).labels_of(v),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
            r == Ok::<Progress, Error>(Progress::Remaining) ==> final(self).state(v) == NodeState::Deleting,
            r == Ok::<Progress, Error>(Progress::Remaining)
                ==> final(self).held_halves() + budget <= old(self).held_halves(),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).state(v) == old(self).state(v),
    ))]
    fn drain_node(&mut self, v: NodeId, budget: u32) -> Result<Progress, Error> {
        self.stain();
        let mut left = budget;
        let mut others = Neighbors::new();
        // Bound: argument: the caller's budget, which `delete_step` caps by the fuel.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            self.spills == old(self).spills,
            self.postings == old(self).postings,
            self.columns == old(self).columns,
            self.nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l),
            self.keeps_nodes(old(self)),
            self.drained(old(self), v),
            v.number() < self.nodes(),
            self.state(v) == NodeState::Deleting,
            old(self).state(v) == NodeState::Deleting,
            old(self).inv(),
            left <= budget,
            self.held_halves() + (budget - left) <= old(self).held_halves(),
        decreases left,
        ))]
        loop {
            let Some(bucket) = self.first_full(v) else {
                self.unlabel(v);
                self.mark(v, NodeState::Deleting, NodeState::Deleted);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_keeps_columns(old(self));
                }
                self.clear_node_values(v);
                return Ok(Progress::Done);
            };
            if left == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_keeps_columns(old(self));
                }
                return Ok(Progress::Remaining);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = v.number() as int;
                let ghost j = choose|j: int| is_at(self.heads@, n, j)
                    && bucket == bucket_at(&self.store, self.heads@, n, j)
                    && bucket_at(&self.store, self.heads@, n, j).edges_in(&self.store, width_at(&self.labels, self.heads@, n, j)).len() > 0;
                let ghost width = width_at(&self.labels, self.heads@, n, j);
                lemma_key_at(&self.store, &self.labels, self.heads@, n, j);
                self.lemma_bucket_of(n, self.heads@[n][j].spec_key());
            }
            others.clear();
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(width));
            let last = read::first::first_targets(&bucket, &self.store, &mut buffer, &mut others);
            self.buffer.put(buffer);
            let key = bucket.key();
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost mid = *self;
                Key::lemma_of(key.label_of(), key.direction_of());
                Bucket::lemma_of(places(&self.store, n)[j], self.heads@[n][j]);
                assert(key == self.heads@[n][j].spec_key());
                assert(key_at(self.heads@, n, key) == j);
                assert(width == self.labels.width_of(key.label_of()));
                assert(bucket == bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key)));
                assert(key == Key::of(key.label_of(), key.direction_of()));
                if let Some(s) = last {
                    bucket.lemma_run_to(&self.store, s, width);
                    assert(others@ =~= near_run(&self.store, Some((bucket, s)), width));
                }
            }
            // A bucket that counts edges yet lists no targets is damaged: nothing would be removed
            // and the step would ask again for ever.
            let Some(spot) = last else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_keeps_columns(old(self));
                }
                return Err(Error::Corrupt);
            };
            left = self.remove_listed(
                v,
                (key.label(), key.direction()),
                (&others, (bucket, spot)),
                left,
            );
            if !bucket.in_head() {
                self.settle(v, key, 0);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_drained_then(&mid, old(self), v);
            }
        }
    }

    /// Removes the edges of label `key.0` between `v` and each node of `run.0`, in direction
    /// `key.1` from `v`, while the budget `left` lasts, returning what is left of it. The nodes
    /// are the other ends of a run of edges in `v`'s bucket, the last of them at the spot of
    /// `run.1`: removed from the last on, each leaves those before it where they were, so none is
    /// looked up or read again there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            old(self).state(v) == NodeState::Deleting,
            near_in(&old(self).store, &old(self).labels, old(self).heads@, v.number() as int, Key::of(key.0, key.1), Some(run.1)),
            near_run(&old(self).store, Some(run.1), old(self).labels.width_of(key.0)) == run.0@,
            left > 0,
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).drained(old(self), v),
            final(self).state(v) == NodeState::Deleting,
            r < left,
            final(self).held_halves() + (left - r) <= old(self).held_halves(),
    ))]
    fn remove_listed(
        &mut self,
        v: NodeId,
        key: (Label, Direction),
        run: (&Neighbors, (Bucket, Spot)),
        left: u32,
    ) -> u32 {
        let key = Key::new(key.0, key.1);
        let others = run.0;
        let mut left = left;
        let mut k = 0;
        let mut spots: (Near, Far) = (Some(run.1), None);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost left0 = left;
            let ghost w = self.labels.width_of(key.label_of());
            run.1.0.lemma_run_to(&self.store, run.1.1, w);
            assert(others@.take(others@.len() as int) =~= others@);
            self.lemma_drained_refl(v);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            self.nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l),
            self.keeps_nodes(old(self)),
            self.drained(old(self), v),
            v.number() < self.nodes(),
            self.state(v) == NodeState::Deleting,
            old(self).state(v) == NodeState::Deleting,
            near_in(&self.store, &self.labels, self.heads@, v.number() as int, key, spots.0),
            far_in(&self.store, &self.labels, self.heads@, flipped(key), spots.1),
            others@.len() > 0,
            k <= others@.len(),
            left <= left0,
            k > 0 ==> left < left0,
            left0 > 0,
            self.spills == old(self).spills,
            self.postings == old(self).postings,
            self.columns == old(self).columns,
            self.held_halves() + (left0 - left) <= old(self).held_halves(),
            w == self.labels.width_of(key.label_of()),
            near_run(&self.store, spots.0, w) == others@.take(others@.len() - k),
        invariant_except_break
            left > 0,
        ensures
            left < left0,
            self.held_halves() + (left0 - left) <= old(self).held_halves(),
        decreases others@.len() - k,
        ))]
        while k < others.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(near_run(&self.store, spots.0, w).len() == others@.len() - k);
            }
            let (Some(other), Some(near)) = (others.get(others.len() - 1 - k), spots.0) else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
            }
            if let Some((far, bucket, spot)) = apart(spots.1, (other, v)) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    bucket.lemma_spot_lists(&self.store, spot, self.labels.width_of(flipped(key).label_of()));
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost((v, spots.0)));
                self.settle_far((far, key), (bucket, spot));
                spots.1 = None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                near.0.lemma_run_to(&self.store, near.1, w);
                assert(others@.take(others@.len() - k).last() == other.number());
                assert(others@.take(others@.len() - k).drop_last() =~= others@.take(others@.len() - (k + 1)));
            }
            spots = self.unlink((v, key, other), (near, spots.1));
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_drained_then(&before, old(self), v);
            }
            left -= 1;
            k += 1;
            if left == 0 {
                break;
            }
        }
        if let Some((far, bucket, spot)) = apart(spots.1, (v, v)) {
            #[cfg(verus_keep_ghost)]
            proof! {
                bucket.lemma_spot_lists(&self.store, spot, self.labels.width_of(flipped(key).label_of()));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost((v, spots.0)));
            self.settle_far((far, key), (bucket, spot));
        }
        left
    }

    /// Marks `v`, in state `from`, as in `state`; deleted only once no edge has it at an end.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            old(self).state(v) == from,
            state == NodeState::Deleted ==> old(self).bare(v),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).state(n) == old(self).state(n),
            final(self).state(v) == state,
            forall|n: NodeId| n.number() < old(self).nodes() ==> #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
    ))]
    fn mark(&mut self, v: NodeId, from: NodeState, state: NodeState) {
        self.stain();
        let id = u64::from(v.id());
        let at = self.store.record_at(id);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost were = self.census_of();
            let ghost g0 = *self;
            let ghost s0 = self.store;
            let ghost n = v.number() as int;
            s0.lemma_record_len(n);
        }
        let mark = state.mark();
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(id));
        self.store.write_record(at, MARK, &[mark]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(g0.store == s0 && g0.state(v) == from);
            if from != NodeState::Live {
                lemma_in_state_has(&s0, s0.nodes(), n, from);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(were));
        let moved = self.tally.moved(from, state);
        self.tally = moved;
        #[cfg(verus_keep_ghost)]
        proof! {
            let heads = self.heads@;
            self.store.lemma_record_len(n);
            assert forall|i: int| 0 <= i < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(i), s0.record_bytes(i)) by {
                if i == n {
                    assert(forall|k: int| 0 <= k < crate::record::RECORD ==> #[trigger] self.store.record_bytes(i)[k] == s0.record_bytes(i)[k]);
                }
            }
            lemma_store_kept(&self.store, &s0, &self.labels, heads);
            assert(mark_of(&self.store, n) == mark);
            assert(gone(&self.store, n) ==> state == NodeState::Deleted);
            assert(g0.edges() == half(&s0, &self.labels, heads, Direction::Outgoing));
            lemma_alive_marked(&self.store, &s0, &self.labels, heads, n);
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] word_of(&self.store, m) == word_of(&s0, m) by {
                if m == n {
                    assert(tail_of(&self.store, m).subrange(1, 8) =~= tail_of(&s0, m).subrange(1, 8));
                }
            }
            lemma_rise_kept(&self.store, &s0, self.spills@, &self.postings);
            assert forall|m: NodeId| m.number() < s0.nodes() implies #[trigger] self.labels_of(m) == old(self).labels_of(m) by {
                assert(word_of(&self.store, m.number() as int) == word_of(&s0, m.number() as int));
                assert(g0.labels_of(m) == old(self).labels_of(m));
            }
            assert forall|m: NodeId| m.number() < s0.nodes() && m.number() != v.number() implies #[trigger] self.state(m) == old(self).state(m) by {
                assert(mark_of(&self.store, m.number() as int) == mark_of(&s0, m.number() as int));
                assert(g0.state(m) == old(self).state(m));
            }
            self.lemma_census_moved(&g0, n);
        }
    }

    /// The first of `v`'s buckets holding an edge, if one does.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            v.number() < self.nodes(),
        ensures
            r matches Some(b) ==> exists|j: int| is_at(self.heads@, v.number() as int, j)
                && b == bucket_at(&self.store, self.heads@, v.number() as int, j)
                && #[trigger] bucket_at(&self.store, self.heads@, v.number() as int, j)
                    .edges_in(&self.store, width_at(&self.labels, self.heads@, v.number() as int, j)).len() > 0,
            r is None ==> self.bare(v),
    ))]
    fn first_full(&self, v: NodeId) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            let ghost heads = self.heads@;
        }
        let Some(record) = Record::read(&self.store, v.id()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(node_ok(&self.store, &self.labels, heads, n));
            record.lemma_heads(&self.store, &self.labels, heads[n]);
            record.lemma_count(&self.store);
        }
        let len = record.len();
        let mut i: u32 = 0;
        let mut walk = crate::record::Walk::new();
        // Bound: constant: as in `edge_labels_inner`, `nth_on` finds no head past a record's u16
        // leaves.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            record.read_from(&self.store),
            record.lists_owned(&self.store),
            walk.unstarted() || walk.on(&self.store, record.front()),
            record.node_of() == n,
            n == v.number(),
            heads == self.heads@,
            0 <= n < heads.len(),
            len == heads[n].len(),
            len == record.count(),
            i <= len,
            forall|j: int| 0 <= j < i ==> #[trigger] bucket_at(&self.store, heads, n, j)
                .edges_in(&self.store, width_at(&self.labels, heads, n, j)).len() == 0,
        decreases len - i,
        ))]
        while i < len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(node_ok(&self.store, &self.labels, heads, n));
                record.lemma_heads(&self.store, &self.labels, heads[n]);
                Bucket::lemma_of(places(&self.store, n)[i as int], heads[n][i as int]);
                assert(crate::record::held(&self.store, n, bucket_at(&self.store, heads, n, i as int)));
            }
            let Some(b) = record.nth_on(&self.store, i, &mut walk) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return None;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_held_at(&self.store, &self.labels, heads, n, i as int, b);
                lemma_key_at(&self.store, &self.labels, heads, n, i as int);
                self.lemma_bucket_of(n, heads[n][i as int].spec_key());
                b.lemma_count(&self.store, n, width_at(&self.labels, heads, n, i as int));
            }
            if b.count() > 0 {
                return Some(b);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] self.edges().count(x) > 0
                implies x.0 != v.number() && x.2 != v.number() by {
                lemma_bare(&self.store, &self.labels, heads, n, x);
            }
            assert forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] self.undirected().count(x) > 0
                implies x.0 != v.number() && x.2 != v.number() by {
                lemma_bare_undirected(&self.store, &self.labels, heads, n, x);
            }
        }
        None
    }

    /// Whether `v` is a node being deleted, and if so, more halves of edges than draining it
    /// can take away: half the memory's bytes, ten for each of the node's heads, and one.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::NotDeleting`] when it is not
    /// being deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r is Ok ==> v.number() < self.nodes() && self.state(v) == NodeState::Deleting,
            r matches Ok(fuel) ==> 2 * self.stake_of(v) < fuel,
            v.number() >= self.nodes() ==> r == Err::<u64, Error>(Error::UnknownNode),
            v.number() < self.nodes() && self.state(v) != NodeState::Deleting
                ==> r == Err::<u64, Error>(Error::NotDeleting),
    ))]
    fn deleting(&self, v: NodeId) -> Result<u64, Error> {
        let Some(record) = Record::read(&self.store, v.id()) else {
            return Err(Error::UnknownNode);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = v.number() as int;
            record.lemma_mark(&self.store);
            assert(node_ok(&self.store, &self.labels, self.heads@, n));
            record.lemma_heads(&self.store, &self.labels, self.heads@[n]);
            record.lemma_count(&self.store);
            self.store.lemma_owned_backed();
            lemma_stake_most(&self.store, &self.labels, self.heads@, n);
        }
        match NodeState::of(record.mark()) {
            NodeState::Deleting => {
                Ok(self.store.backed_len() / 2 + u64::from(record.len()) * 10 + 1)
            }
            NodeState::Live | NodeState::Deleted => Err(Error::NotDeleting),
        }
    }
}

/// `budget`, or `fuel` should it be less.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as int == if fuel < budget { fuel as int } else { budget as int },
))]
fn capped(fuel: u64, budget: u32) -> u32 {
    match u32::try_from(fuel) {
        Ok(f) if f < budget => f,
        Ok(_) | Err(_) => budget,
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// The edges node `v`'s buckets hold.
    spec fn stake_of(&self, v: NodeId) -> nat {
        stake(&self.store, &self.labels, self.heads@, v.number() as int, self.heads@[v.number() as int].len() as int)
    }

    /// Draining `v` from a right graph takes away no more halves of edges than twice what its
    /// buckets held.
    proof fn lemma_drained_most(&self, before: &Self, v: NodeId)
        requires
            before.inv(),
            self.drained(before, v),
            v.number() < before.nodes(),
        ensures
            before.held_halves() <= self.held_halves() + 2 * before.stake_of(v),
    {
        lemma_drain_most(&before.store, &before.labels, before.heads@, v.number() as int, (self.edges(), self.undirected()));
    }

    /// A graph drains any node from itself.
    proof fn lemma_drained_refl(&self, v: NodeId)
        ensures
            self.drained(self, v),
    {
    }

    /// Draining `v` from `mid`, drained of it from `before`, drains it from `before`.
    proof fn lemma_drained_then(&self, mid: &Self, before: &Self, v: NodeId)
        requires
            self.drained(mid, v),
            mid.drained(before, v),
        ensures
            self.drained(before, v),
    {
        lemma_shrunk_then(self.edges(), mid.edges(), before.edges(), v.number());
        lemma_shrunk_then(self.undirected(), mid.undirected(), before.undirected(), v.number());
    }
}

} // verus!

/// The node, bucket and spot of `far`, if it is neither of `nodes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some((n, b, s)) ==> {
            &&& far matches Some(p) && p.0 == n && p.1 == b && p.2 == s
            &&& n.number() != nodes.0.number()
            &&& n.number() != nodes.1.number()
        },
))]
#[inline]
fn apart(far: Far, nodes: (NodeId, NodeId)) -> Option<(NodeId, Bucket, Spot)> {
    match far {
        Some((n, b, s)) if n.id() != nodes.0.id() && n.id() != nodes.1.id() => {
            #[cfg(verus_keep_ghost)]
            proof! {
                NodeId::lemma_numbered(n, nodes.0);
                NodeId::lemma_numbered(n, nodes.1);
            }
            Some((n, b, s))
        }
        Some(_) | None => None,
    }
}
