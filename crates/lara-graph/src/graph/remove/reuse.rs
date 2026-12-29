//! Taking a deleted node into use again under the id it had: the record a deleted node leaves is
//! the one the new node takes, so a graph whose nodes come and go need not grow.

use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::{Direction, Label};
use crate::error::Error;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
#[cfg(verus_keep_ghost)]
use crate::node::columns::Column;
use crate::node::{NodeState, NodeState::Deleted, NodeState::Live};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Takes the deleted node `v` into use again, under the id it had, as a new node: live, with
    /// no edges, labels or property values. [`Self::add_node`] never does so by itself: it gives
    /// each node an id no node had.
    ///
    /// An id kept from before the deletion names the new node from then on, so whether anything
    /// still holds one is for the caller to know.
    ///
    /// ```
    /// use lara_graph::{EdgeLabel, Error, Graph};
    ///
    /// const KNOWS: EdgeLabel = EdgeLabel::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let a = graph.add_node()?;
    /// let b = graph.add_node()?;
    /// graph.add_edge(a, b, KNOWS)?;
    /// assert_eq!(graph.reuse_node(b), Err(Error::NotDeleted));
    /// graph.remove_node(b)?;
    /// graph.reuse_node(b)?;
    /// assert_eq!(graph.degree(b, KNOWS, lara_graph::Direction::Incoming), 0);
    /// graph.add_edge(b, a, KNOWS)?;
    /// assert_eq!(graph.node_count(), 2);
    /// # Ok::<(), Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::NotDeleted`] when it is live or
    /// being deleted. Nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|c: Column| #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            forall|c: Column| #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).state(n) == old(self).state(n),
            forall|n: NodeId| n.number() < old(self).nodes() && n.number() != v.number()
                ==> #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
            forall|c: Column, n: NodeId| n != v ==> #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            r is Ok ==> v.number() < old(self).nodes() && old(self).state(v) == Deleted
                && final(self).state(v) == Live && final(self).labels_of(v).len() == 0 && final(self).bare(v),
            r is Ok ==> forall|c: Column| #[trigger] final(self).value_of(v, c) is None,
            r is Err ==> *final(self) == *old(self),
            v.number() >= old(self).nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
            v.number() < old(self).nodes() && old(self).state(v) != Deleted
                ==> r == Err::<(), Error>(Error::NotDeleted),
    ))]
    pub fn reuse_node(&mut self, v: NodeId) -> Result<(), Error> {
        match self.node_state(v)? {
            Deleted => {}
            Live | NodeState::Deleting => return Err(Error::NotDeleted),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_deleted_bare(v);
        }
        self.mark(v, Deleted, Live);
        // A deleted node keeps no label or value, but for one in bytes the graph did not write:
        // a new node has none whatever they hold.
        self.unlabel(v);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_keeps_columns(old(self));
        }
        self.clear_node_values(v);
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// A deleted node has no edges.
    proof fn lemma_deleted_bare(&self, v: NodeId)
        requires
            self.inv(),
            v.number() < self.nodes(),
            self.state(v) == Deleted,
        ensures
            self.bare(v),
    {
        assert(gone(&self.store, v.number() as int));
        assert(alive(&self.store, half(&self.store, &self.labels, self.heads@, Direction::Outgoing)));
        assert(alive(&self.store, half(&self.store, &self.labels, self.heads@, Direction::Undirected)));
    }
}

} // verus!
