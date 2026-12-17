//! The graph's lower layer: values as bytes, the fast paths that reuse buffers or take
//! closures, batches of [`Edge`]s, and deleting a node in steps.
//!
//! [`LowLevel::new`] lends a graph to read through and [`LowLevelMut::new`] to write through.
//! Everything here is also reachable through the typed methods on [`Graph`] but for its speed or
//! its control: a canister that must stay under the IC's instruction limit deletes a node in steps,
//! and a traversal that reads millions of buckets reuses one buffer.
//!
//! A value here is the bytes its label's [`Width`] says, which [`LowLevelMut::declare_width`]
//! fixes; [`Graph`]'s typed methods fix it from the label's type at the first value written. A
//! node's property is likewise as wide as [`LowLevelMut::declare_column`] says, and kept as the
//! bytes [`Value::to_sortable_bytes`] gives when written through [`Graph::set_property`].

use super::{EdgeLabel, Property, Value, decoded};
use crate::edge::{Direction, NodeId, ValueKind};
use crate::error::{BatchError, Error};
use crate::graph::Graph;
use crate::neighbors::Neighbors;
use crate::node::label::NodeLabel;
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::ops::{ControlFlow, RangeBounds};

pub use crate::edge::{Edge, Width};
pub use crate::graph::LabelEdges;
pub use crate::node::{NodeState, Progress};

/// Writes `LowLevelMut::add_edge_among` and `LowLevelMut::add_undirected_edge_among`, which call
/// the core method of their own name and are the same otherwise: written out twice, the pair
/// reads as a copy to the gate's duplication check.
macro_rules! among {
    ($($(#[$doc:meta])* $name:ident;)*) => {$(
        $(#[$doc])*
        pub fn $name<V>(
            &mut self,
            a: NodeId,
            b: NodeId,
            label: EdgeLabel<V>,
            value: &[u8],
            out: &mut Vec<u8>,
        ) -> Result<usize, Error> {
            self.graph.$name(a, label.label(), b, value, out)
        }
    )*};
}

/// A graph lent to read through its lower layer ([`LowLevel::new`]).
#[derive(Debug)]
pub struct LowLevel<'g, M: Memory> {
    graph: &'g Graph<M>,
}

/// A graph lent to write through its lower layer ([`LowLevelMut::new`]).
#[derive(Debug)]
pub struct LowLevelMut<'g, M: Memory> {
    graph: &'g mut Graph<M>,
}

impl<M: Memory> Clone for LowLevel<'_, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: Memory> Copy for LowLevel<'_, M> {}

impl<'g, M: Memory> LowLevel<'g, M> {
    /// Lends `graph` to read through its lower layer: values as bytes, reads into reused
    /// buffers, reads by closure.
    #[must_use]
    pub const fn new(graph: &'g Graph<M>) -> Self {
        Self { graph }
    }

    /// The memory the graph lives in, to read: its size, say.
    #[must_use]
    pub const fn memory(self) -> &'g M {
        self.graph.memory()
    }

    /// The width of `label`'s values: none until a value is written under it or
    /// [`LowLevelMut::declare_width`] declares one.
    #[must_use]
    pub fn width<V>(self, label: EdgeLabel<V>) -> Width {
        self.graph.width(label.label())
    }

    /// The kind of `label`'s values: raw bytes until a value of a type is written under it or
    /// [`Graph::declare_label`] declares one.
    #[must_use]
    pub fn kind<V>(self, label: EdgeLabel<V>) -> ValueKind {
        self.graph.kind(label.label())
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction`, in
    /// storage order: ascending, except within large buckets, where recent edges follow.
    pub fn visit<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        f: impl FnMut(NodeId),
    ) {
        self.graph.visit(node, label.label(), direction, f);
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value, in storage order.
    pub fn visit_values<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        f: impl FnMut(NodeId, &[u8]),
    ) {
        self.graph.visit_values(node, label.label(), direction, f);
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value as a `V`, in storage order. A label whose width is not `V`'s calls
    /// nothing, nor one whose values are of another kind.
    pub fn visit_valued<V: Value>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        mut f: impl FnMut(NodeId, V),
    ) {
        if !self.graph.keeps(label) {
            return;
        }
        self.graph
            .visit_values(node, label.label(), direction, |other, bytes| {
                if let Some(value) = decoded(bytes) {
                    f(other, value);
                }
            });
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction`,
    /// from `from` on, and the edge's value, in ascending order of node (the edges to one node in
    /// storage order), until it breaks; returns the break value.
    ///
    /// Slower than [`Self::visit_values`] on large buckets: each leaf sorts its recent edges and
    /// merges them in, several times the cost per edge. Use it only where the order matters,
    /// such as to start from a node or to meet parallel edges together.
    pub fn visit_ascending<V, B>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        from: NodeId,
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Option<B> {
        self.graph.visit_ascending(
            node,
            label.label(),
            direction,
            (from, NodeId::new(u32::MAX)),
            f,
        )
    }

    /// [`Graph::neighbors_directed`] into `out`, cleared first, so that a loop of reads
    /// allocates once.
    pub fn neighbors_into<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Neighbors,
    ) {
        self.graph
            .neighbors_into(node, label.label(), direction, out);
    }

    /// [`Graph::sorted_neighbors`] into `out`, cleared first, so that a loop of reads allocates
    /// once.
    pub fn sorted_neighbors_into<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        out.clear();
        self.graph
            .sorted_neighbors_inner(node, label.label(), direction, out);
    }

    /// [`Graph::neighbors_in_range`] into `out`, cleared first, so that a loop of reads
    /// allocates once.
    pub fn neighbors_in_range_into<V>(
        self,
        node: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        range: impl RangeBounds<NodeId>,
        out: &mut Vec<NodeId>,
    ) {
        out.clear();
        self.graph
            .visit_in_range(node, label.label(), direction, &range, |other, _| {
                out.push(other);
            });
    }

    /// [`Graph::common_neighbors`] into `out`, cleared first, so that a loop of reads allocates
    /// once.
    pub fn common_neighbors_into<V>(
        self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        out.clear();
        self.graph
            .common_neighbors_inner(a, b, label.label(), direction, out);
    }

    /// [`Self::neighbors_into`] for each of `nodes`, into one list: `out` gets the neighbours of
    /// each node after those of the one before, and `ends` the length of `out` after each node,
    /// so that node `i`'s are `out[ends[i - 1]..ends[i]]` (from 0 for the first). Both are cleared
    /// first.
    ///
    /// On a memory that prefetches ([`Memory::prefetch`]), the nodes are read a few at a time,
    /// each step hinting the next one's reads: their memory waits overlap, where a loop of
    /// [`Self::neighbors_into`] waits on each in turn. Nodes with many edges gain nothing: their
    /// reads are long enough to hide the wait, and the one list grows with all of them, so a
    /// caller reading hubs is better served by [`Self::neighbors_into`] or by short slices of
    /// `nodes`.
    pub fn neighbors_each<V>(
        self,
        nodes: &[NodeId],
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Neighbors,
        ends: &mut Vec<usize>,
    ) {
        self.graph
            .neighbors_each(nodes, label.label(), direction, out, ends);
    }

    /// Every label and direction of `node`'s edges, each once with how many edges it has, in
    /// the order the node keeps them: one read of the node, where [`Graph::edge_labels`] and
    /// [`Graph::degree`] read it once per call.
    #[must_use]
    pub fn edge_degrees(self, node: NodeId) -> Vec<(EdgeLabel, Direction, u32)> {
        self.graph
            .edge_degrees(node)
            .into_iter()
            .map(|(label, direction, count)| (EdgeLabel::of(label), direction, count))
            .collect()
    }

    /// Each label of `node`'s edges in `direction`, once, with its edges, in ascending label,
    /// into `out` (cleared first): one walk of the node, where [`Graph::edge_labels`] and a
    /// [`Self::visit`] per label look each label up again.
    pub fn label_edges(self, node: NodeId, direction: Direction, out: &mut Vec<LabelEdges<'g, M>>) {
        self.graph.label_edges(node, direction, out);
    }

    /// Appends the values of `node`'s edges of `label` in `direction` whose other end is `other`
    /// to `out`, one after another, returning how many there are: the parallel edges between the
    /// two, each with its value. The values are in storage order; edges with the same value
    /// cannot be told apart.
    pub fn edges_between<V>(
        self,
        node: NodeId,
        other: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
        out: &mut Vec<u8>,
    ) -> usize {
        self.graph
            .edges_between(node, label.label(), direction, other, out)
    }

    /// Reads the value of an edge from `a` to `b` into `out`, returning whether there is such
    /// an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label`'s values.
    pub fn edge_bytes<V>(
        self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.graph.edge_value_inner(a, label.label(), b, out)
    }

    /// Reads the value of an undirected edge between `a` and `b` into `out`, returning whether
    /// there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label`'s values.
    pub fn undirected_edge_bytes<V>(
        self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.graph
            .undirected_edge_value_inner(a, label.label(), b, out)
    }

    /// Where `v` is in its life: live, being deleted in steps, or deleted.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node.
    pub fn node_state(self, v: NodeId) -> Result<NodeState, Error> {
        self.graph.node_state(v)
    }

    /// The width of `property`'s values in bytes, 1 to 16, or `None` while it is not declared.
    #[must_use]
    pub fn column_width<V>(self, property: Property<V>) -> Option<u8> {
        self.graph.column_width(property.column())
    }

    /// The kind of `property`'s values: raw bytes unless a value of a type was written under it
    /// first or [`Graph::declare_property`] declared one.
    #[must_use]
    pub fn column_kind<V>(self, property: Property<V>) -> ValueKind {
        self.graph
            .column_shape(property.column())
            .map_or(ValueKind::RawBytes, |(_, kind)| kind)
    }

    /// Fills `out` with `v`'s value of `property`, as bytes; whether it has one. `out` is
    /// unchanged when it has none.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::UndeclaredColumn`], or [`Error::WrongWidth`] when `out`
    /// is not as wide as the property.
    pub fn node_value<V>(
        self,
        v: NodeId,
        property: Property<V>,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.graph.node_value(v, property.column(), out)
    }

    /// Calls `f` with each node that has a value of `property`, and the value as bytes,
    /// ascending, after `after` (from the first node for `None`), until it breaks; returns the
    /// break value.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`].
    pub fn visit_node_values<V, B>(
        self,
        property: Property<V>,
        after: Option<NodeId>,
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        self.graph.visit_node_values(property.column(), after, f)
    }

    /// As [`Self::visit_node_values`], for the values from `low` to `high`, both kept, compared
    /// byte by byte.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`], or [`Error::WrongWidth`] when a bound is not as wide as the
    /// property.
    pub fn visit_node_values_in<V, B>(
        self,
        property: Property<V>,
        after: Option<NodeId>,
        bounds: (&[u8], &[u8]),
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        self.graph
            .visit_node_values_in(property.column(), after, bounds, f)
    }

    /// Calls `f` with each node that has `label`, ascending, after `after` (from the first node
    /// for `None`), until it breaks; returns the break value. A node keeps its labels while it
    /// is being deleted and loses them once deleted.
    pub fn visit_nodes_with_label<B>(
        self,
        label: NodeLabel,
        after: Option<NodeId>,
        f: impl FnMut(NodeId) -> ControlFlow<B>,
    ) -> Option<B> {
        self.graph.visit_nodes_with_label(label, after, f)
    }

    /// `v`'s labels into `out`, cleared first, ascending, so that a loop of reads allocates
    /// once.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`].
    pub fn node_labels_into(self, v: NodeId, out: &mut Vec<NodeLabel>) -> Result<(), Error> {
        self.graph.node_labels_into(v, out)
    }
}

impl<'g, M: Memory> LowLevelMut<'g, M> {
    /// Lends `graph` to write through its lower layer: values as bytes, batches, deleting in
    /// steps.
    #[must_use]
    pub const fn new(graph: &'g mut Graph<M>) -> Self {
        Self { graph }
    }

    /// Writes the counts of the edges and of the live nodes back to the memory, so that a graph
    /// opened from it knows them without walking every node. [`Graph::into_memory`] and
    /// [`Graph::save`] do so too; a graph kept in a memory it does not give back, such as a
    /// canister's stable memory, calls this before it stops (`pre_upgrade`). Without it the
    /// graph still opens right, and counts its edges once, at the first [`Graph::edge_count`].
    pub fn sync(&mut self) {
        self.graph.sync();
    }

    /// Counts the edges and the live nodes again by walking every node, and keeps the counts.
    pub fn recount(&mut self) {
        self.graph.recount();
    }

    /// Declares that `label`'s edges carry values of `width` bytes (none until declared): raw
    /// bytes, unless the label's values are of that width already, whose kind it keeps.
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width,
    /// [`Error::OutOfMemory`] when the label table needs a page the memory cannot hold.
    pub fn declare_width<V>(&mut self, label: EdgeLabel<V>, width: Width) -> Result<(), Error> {
        self.graph.declare_width(label.label(), width)
    }

    /// Adds an edge from `a` to `b` carrying `value`. The edges are as they were when it fails.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values,
    /// [`Error::UnknownNode`] when an end is not a node, and [`Graph::add_edge`]'s errors.
    pub fn add_edge_with<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<(), Error> {
        self.graph.add_edge_with(a, label.label(), b, value)
    }

    /// Adds an undirected edge between `a` and `b` carrying `value`, seen from each end (once
    /// when `a` is `b`). The edges are as they were when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    pub fn add_undirected_edge_with<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<(), Error> {
        self.graph
            .add_undirected_edge_with(a, label.label(), b, value)
    }

    among! {
        /// Adds an edge from `a` to `b` carrying `value`, as [`Self::add_edge_with`] does, and
        /// appends the values of the edges of `label` from `a` to `b` there were before to
        /// `out`, returning how many: [`LowLevel::edges_between`] and the add in one step, which
        /// finds both ends once. `out` is as it was when it fails.
        ///
        /// # Errors
        ///
        /// As [`Self::add_edge_with`].
        add_edge_among;
        /// Adds an undirected edge between `a` and `b` carrying `value`, as
        /// [`Self::add_undirected_edge_with`] does, and appends the values of the undirected
        /// edges of `label` between them there were before to `out`, returning how many, as
        /// [`Self::add_edge_among`] does for a directed edge.
        ///
        /// # Errors
        ///
        /// As [`Self::add_edge_with`].
        add_undirected_edge_among;
    }

    /// Adds `edges` in order, each as [`Self::add_edge_with`] adds one, or with a value of zeros
    /// when it has none. An edge that fails leaves the edges before it added and none after it.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`], for the edge at the error's index.
    pub fn add_edges(&mut self, edges: &[Edge<'_>]) -> Result<(), BatchError> {
        self.graph.add_edges(edges)
    }

    /// Adds `edges` all at once, as [`Self::add_edges`] would, into nodes that have no edges of
    /// their labels and directions yet: each node's edges of a label are written at once,
    /// sorted, rather than edge by edge. Nothing changes when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edges`], for the edge at the error's index, and [`Error::NotEmpty`] when a
    /// node already has edges of an edge's label in its direction. An error of the load as a
    /// whole, such as the memory failing to grow, has the index `edges.len()`.
    /// [`Error::TooManyEdges`], at index `u32::MAX`, when there are that many edges or more.
    pub fn bulk_load(&mut self, edges: &[Edge<'_>]) -> Result<(), BatchError> {
        self.graph.bulk_load(edges)
    }

    /// Sets the value of an edge from `a` to `b`, at both ends, returning whether there is
    /// such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    pub fn set_edge_bytes<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph.set_edge_value_inner(a, label.label(), b, value)
    }

    /// Sets the value of an undirected edge between `a` and `b`, at both of its ends, returning
    /// whether there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    pub fn set_undirected_edge_bytes<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph
            .set_undirected_edge_value_inner(a, label.label(), b, value)
    }

    /// Removes one edge from `a` to `b` carrying `value`, at both ends, returning whether there
    /// was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    pub fn remove_edge_carrying<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph.remove_edge_carrying(a, label.label(), b, value)
    }

    /// Removes one undirected edge between `a` and `b` carrying `value`, at both of its ends,
    /// returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label`'s values.
    pub fn remove_undirected_edge_carrying<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &[u8],
    ) -> Result<bool, Error> {
        self.graph
            .remove_undirected_edge_carrying(a, label.label(), b, value)
    }

    /// Sets the value of one edge from `a` to `b` carrying `values.0` to `values.1`, at both
    /// ends, returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when either value is not as wide as `label`'s values.
    pub fn replace_edge_value<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        values: (&[u8], &[u8]),
    ) -> Result<bool, Error> {
        self.graph.replace_edge_value(a, label.label(), b, values)
    }

    /// Sets the value of one undirected edge between `a` and `b` carrying `values.0` to
    /// `values.1`, at both of its ends, returning whether there was one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when either value is not as wide as `label`'s values.
    pub fn replace_undirected_edge_value<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        values: (&[u8], &[u8]),
    ) -> Result<bool, Error> {
        self.graph
            .replace_undirected_edge_value(a, label.label(), b, values)
    }

    /// Starts deleting `v` (DETACH DELETE): from now on it takes no new edges, and
    /// [`Self::delete_step`] removes its edges, then marks it deleted. Calling it again while it
    /// is deleting changes nothing. [`Graph::remove_node`] does both in one call.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted.
    pub fn begin_delete(&mut self, v: NodeId) -> Result<(), Error> {
        self.graph.begin_delete(v)
    }

    /// Removes up to `budget` of a deleting node's edges, both halves of each. Between steps the
    /// graph is whole: every edge is at both ends or gone. When `v` has no edges left it is
    /// [`NodeState::Deleted`], without labels or property values, and the step is
    /// [`Progress::Done`], with any budget, 0 too.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::NotDeleting`] unless
    /// [`Self::begin_delete`] started deleting it.
    pub fn delete_step(&mut self, v: NodeId, budget: u32) -> Result<Progress, Error> {
        self.graph.delete_step(v, budget)
    }

    /// Declares `property` with values `width` bytes wide, 1 to 16 (none until declared), as raw
    /// bytes; declaring it again with the same width does nothing, and leaves its kind.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] for a width of 0 or past 16, [`Error::ColumnWidthConflict`] when it
    /// is declared with another width, [`Error::OutOfMemory`] when its page cannot be held.
    pub fn declare_column<V>(&mut self, property: Property<V>, width: u8) -> Result<(), Error> {
        self.graph.declare_column(property.column(), width)
    }

    /// Gives `v` the value `value` of `property`, as bytes.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Deleted`] when `v` is deleted, [`Error::UndeclaredColumn`], [`Error::WrongWidth`] when `value` is
    /// not as wide as the property, [`Error::OutOfMemory`], or [`Error::AddressSpaceExhausted`]
    /// when there is no room for it. Nothing changes then.
    pub fn set_node_value<V>(
        &mut self,
        v: NodeId,
        property: Property<V>,
        value: &[u8],
    ) -> Result<(), Error> {
        self.graph.set_node_value(v, property.column(), value)
    }

    /// Takes away `v`'s value of `property`; whether it had one.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::UndeclaredColumn`].
    pub fn clear_node_value<V>(&mut self, v: NodeId, property: Property<V>) -> Result<bool, Error> {
        self.graph.clear_node_value(v, property.column())
    }

    /// Gives `v` exactly the labels in `labels`, in any order, repeats counted once.
    ///
    /// # Errors
    ///
    /// [`Graph::add_node_label`]'s errors. Nothing changes then.
    pub fn set_node_labels(&mut self, v: NodeId, labels: &[NodeLabel]) -> Result<(), Error> {
        self.graph.set_node_labels(v, labels)
    }
}

impl<'a> Edge<'a> {
    /// An edge from `a` to `b`, with a value of zeros if `label` carries values.
    #[must_use]
    pub const fn new<V>(a: NodeId, b: NodeId, label: EdgeLabel<V>) -> Self {
        Self::new_inner(a, label.label(), b)
    }

    /// An edge from `a` to `b` carrying `value`.
    #[must_use]
    pub const fn with<V>(a: NodeId, b: NodeId, label: EdgeLabel<V>, value: &'a [u8]) -> Self {
        Self::with_inner(a, label.label(), b, value)
    }

    /// An undirected edge between `a` and `b`, with a value of zeros if `label` carries values.
    #[must_use]
    pub const fn undirected<V>(a: NodeId, b: NodeId, label: EdgeLabel<V>) -> Self {
        Self::undirected_inner(a, label.label(), b)
    }

    /// An undirected edge between `a` and `b` carrying `value`.
    #[must_use]
    pub const fn undirected_with<V>(
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: &'a [u8],
    ) -> Self {
        Self::undirected_with_inner(a, label.label(), b, value)
    }
}

impl<M: Memory> LabelEdges<'_, M> {
    /// The label of the edges.
    #[must_use]
    pub const fn label(&self) -> EdgeLabel {
        EdgeLabel::of(self.label_inner())
    }
}
