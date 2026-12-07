//! Removing edges: both halves of each, with the value they carried.

use crate::bucket::LabelBucketKey;
use crate::bucket::slots;
use crate::bucket::store::BucketStore;
use crate::edge::remove_pair;
use crate::error::{BatchError, Error};
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::graph::locate::Found;
use crate::graph::locate::Pair;
use crate::id::{Adjacency, EdgeRef, NodeId};
use crate::input::Order;
use crate::node::layout::Layout;
use crate::outcome::Removal;
use alloc::vec::Vec;
use core::ops::ControlFlow;

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Removes the edge `half` belongs to: both its halves. Other edges keep their positions.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`]. A removal never fails for want of memory: the target index it
    /// may build for a hub (see `Graph::ready_for_lookups`) is built only when memory allows.
    pub fn remove_edge(&mut self, half: EdgeRef) -> Result<Removal, Error> {
        let key = LabelBucketKey::of(half);
        let Some(mut own) = self.find_label_bucket(half.node(), key)? else {
            return Ok(Removal::Absent);
        };
        let other = {
            let view = self.bucket_view().pages();
            slots::get(&own.bucket.slots, half.position(), &view)
        };
        let Some(other) = other else {
            return Ok(Removal::Absent);
        };
        let their_key = key.opposite();
        self.ready_for_lookups(&mut own);
        // An undirected self-loop's one half is in `own`: readying a copy of it again would
        // build an index that publishing `own` then leaks.
        let theirs = if (other, their_key) == (half.node(), key) {
            own
        } else {
            let mut theirs = self.present(other, their_key);
            self.ready_for_lookups(&mut theirs);
            theirs
        };
        let pair = self.pair_with_theirs(half, own, other, their_key, theirs);
        let (removal, own_after, theirs_after) = self.take_removal(half, pair);
        self.publish(own_after.entry, own_after.bucket);
        if let Some(theirs) = theirs_after {
            self.publish(theirs.entry, theirs.bucket);
        }
        Ok(removal)
    }

    /// Removes every edge between `u` and `v` in `u`'s `adjacency` bucket, parallel edges
    /// included, and returns how many it removed. The edges are found as
    /// [`Self::visit_edges_between`] finds them, then removed one by one.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for `u` or `v`, before anything is removed. A removal never fails
    /// for want of memory.
    pub fn remove_edges_between(
        &mut self,
        u: NodeId,
        adjacency: Adjacency,
        v: NodeId,
    ) -> Result<u32, Error> {
        let mut between = Vec::new();
        self.visit_edges_between(u, adjacency, v, Order::Ascending, |half| {
            between.push(half);
            ControlFlow::<()>::Continue(())
        })?;
        let mut removed = 0;
        for half in between {
            if let Removal::Removed(_) = self.remove_edge(half)? {
                removed += 1;
            }
        }
        Ok(removed)
    }

    /// Removes every edge identified by `halves`, in order. All halves are checked before the
    /// first removal; if a check fails, the graph is unchanged, so the batch is all-or-none.
    /// Once the checks pass, no removal can fail. A half whose edge is already gone yields
    /// [`Removal::Absent`].
    ///
    /// The batch keeps the last edge's two buckets unpublished: a half in either, from either
    /// end, reuses it, so consecutive halves in one bucket, parallel edges and paths read each
    /// bucket once.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for any half at or past [`Graph::node_count`].
    pub fn remove_edges(&mut self, halves: &[EdgeRef]) -> Result<Vec<Removal>, BatchError> {
        for (index, half) in halves.iter().enumerate() {
            self.check(half.node())
                .map_err(|error| BatchError::unchanged(index, error))?;
        }
        let mut out = Vec::with_capacity(halves.len());
        let mut pending = BatchBuckets::default();
        for (index, &half) in halves.iter().enumerate() {
            match self.remove_pending(half, &mut pending) {
                Ok(removal) => out.push(removal),
                Err(error) => {
                    // The removals before it stand.
                    self.publish_kept(&mut pending);
                    return Err(BatchError::after_prefix(index, error));
                }
            }
        }
        self.publish_kept(&mut pending);
        Ok(out)
    }

    /// Removes the edge `half` belongs to, keeping both changed buckets in `pending` and
    /// publishing a pending bucket only when the batch moves on from it.
    fn remove_pending(
        &mut self,
        half: EdgeRef,
        pending: &mut BatchBuckets<Found>,
    ) -> Result<Removal, Error> {
        let node = half.node();
        let key = LabelBucketKey::of(half);
        let own = match pending.take(node, key) {
            Some(found) => Some(found),
            None => self.find_label_bucket(node, key)?,
        };
        let Some(mut own) = own else {
            return Ok(Removal::Absent);
        };
        let other = {
            let view = self.bucket_view().pages();
            slots::get(&own.bucket.slots, half.position(), &view)
        };
        let Some(other) = other else {
            if let Some(pushed) = pending.put(node, key, own) {
                self.publish(pushed.entry, pushed.bucket);
            }
            return Ok(Removal::Absent);
        };
        let their_key = key.opposite();
        self.ready_for_lookups(&mut own);
        // As in `remove_edge`: an undirected self-loop's one half is in `own`.
        let theirs = if (other, their_key) == (node, key) {
            own
        } else {
            let mut theirs = pending
                .take(other, their_key)
                .unwrap_or_else(|| self.present(other, their_key));
            self.ready_for_lookups(&mut theirs);
            theirs
        };
        // The batch moved on from whatever else it kept.
        self.publish_kept(pending);
        let pair = self.pair_with_theirs(half, own, other, their_key, theirs);
        let (removal, own_after, theirs_after) = self.take_removal(half, pair);
        let _: Option<Found> = pending.put(node, key, own_after);
        if let Some(found) = theirs_after {
            let _: Option<Found> = pending.put(other, their_key, found);
        }
        Ok(removal)
    }

    /// Publishes every bucket `pending` keeps.
    fn publish_kept(&mut self, pending: &mut BatchBuckets<Found>) {
        while let Some(found) = pending.take_any() {
            self.publish(found.entry, found.bucket);
        }
    }

    fn take_removal(
        &mut self,
        half: EdgeRef,
        Pair {
            mut own,
            other,
            mut theirs,
        }: Pair,
    ) -> (Removal, Found, Option<Found>) {
        let schema = self.widths.schema(half.label());
        let edge = remove_pair(
            &mut BucketStore::new(&mut self.pages),
            (&mut own.bucket, half),
            (&mut theirs.bucket, other),
            schema,
        );
        (
            Removal::Removed(edge),
            own,
            (other != half).then_some(theirs),
        )
    }
}

/// The buckets a removal batch keeps unpublished between its edges: at most two, and never two
/// copies of one bucket, since a copy goes stale once the other changes. An edge takes the
/// buckets it needs out, so each is in one place while it changes, and puts them back after.
struct BatchBuckets<T>([Option<(NodeId, LabelBucketKey, T)>; 2]);

impl<T> Default for BatchBuckets<T> {
    fn default() -> Self {
        Self([None, None])
    }
}

impl<T> BatchBuckets<T> {
    /// Takes out the bucket kept for `(node, key)`, if it is kept.
    #[inline]
    fn take(&mut self, node: NodeId, key: LabelBucketKey) -> Option<T> {
        self.0
            .iter_mut()
            .find(|kept| matches!(kept, Some((n, k, _)) if *n == node && *k == key))
            .and_then(Option::take)
            .map(|(_, _, found)| found)
    }

    /// Takes out any bucket still kept.
    fn take_any(&mut self) -> Option<T> {
        self.0
            .iter_mut()
            .find_map(Option::take)
            .map(|(_, _, found)| found)
    }

    /// Keeps `found` for `(node, key)`, which is not kept, in a free place, else in place of the
    /// first bucket, which it returns.
    #[inline]
    fn put(&mut self, node: NodeId, key: LabelBucketKey, found: T) -> Option<T> {
        let [first, second] = &mut self.0;
        let place = if first.is_some() && second.is_none() {
            second
        } else {
            first
        };
        place
            .replace((node, key, found))
            .map(|(_, _, pushed)| pushed)
    }
}
