//! The graph's top layer: nodes and edges as a caller names them, with edges given as
//! `(a, b, label)` the way `petgraph` gives them and values of a type rather than bytes.
//!
//! A thin layer over the methods the proofs cover, which keep their own order of arguments
//! (source, label, target) and their bytes; it adds no state and nothing the proofs rely on. A
//! label's width and kind are its values' type's, registered at the first value written under it,
//! so a value of the wrong width, or of another kind as wide, cannot be written through it.

use super::{EdgeLabel, Value, read_into, values_of, width_of};
use crate::edge::{Direction, Edge, Label, NodeId, ValueKind, Width};
use crate::error::{BatchError, Error};
use crate::graph::Graph;
use crate::graph::bulk::Plain;
use crate::neighbors::Neighbors;
use crate::node::NodeState;
use crate::store::memory::{HeapMemory, Memory};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

/// A core method that writes an edge's value: `(a, label, b, value)`, in the proofs' order.
type Write<G, R> = fn(&mut G, NodeId, Label, NodeId, &[u8]) -> Result<R, Error>;

/// Whether a label's values were of a write's type before it, or the write declared it.
#[derive(Clone, Copy)]
enum Typed {
    /// The label's values were of the width and kind already.
    Already,
    /// The write declared the width and kind, for its value as the label's first: the label's
    /// values were raw bytes of this width until then.
    First(Width),
}

/// What a write of a label's first value checks before it declares the label's width and kind:
/// `(a, b, label)`. An error, or `Some` answer, is the write's own without writing: a write that
/// cannot land then declares nothing, so takes no page for a label past the table's first.
type Ready<G, V, R> = fn(&G, NodeId, NodeId, EdgeLabel<V>) -> Result<Option<R>, Error>;

/// A core method that reads an edge's value into a buffer: `(a, label, b, out)`.
type Read<G> = fn(&G, NodeId, Label, NodeId, &mut [u8]) -> Result<bool, Error>;

/// A top-layer method that says whether an edge is there: `(a, b, label)`.
type Exists<G, V> = fn(&G, NodeId, NodeId, EdgeLabel<V>) -> bool;

impl NodeId {
    /// The node's number, as an index: nodes are numbered from 0 in the order they were added.
    #[must_use]
    pub fn index(self) -> usize {
        usize::try_from(self.id()).unwrap_or(usize::MAX)
    }
}

impl From<u32> for NodeId {
    fn from(index: u32) -> Self {
        Self::new(index)
    }
}

impl<M: Memory> fmt::Debug for Graph<M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Graph")
            .field("node_count", &self.node_count())
            .finish_non_exhaustive()
    }
}

/// A count the graph keeps as a `u64`, as a `usize`: `usize::MAX` where it does not fit.
fn length(count: u64) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}

impl<M: Memory> Graph<M> {
    /// An empty graph in `memory`, which it overwrites: the IC's stable memory, say, or a file's.
    /// [`Graph::init`] opens the graph a memory already holds instead.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when the memory cannot grow to hold the graph's first pages.
    pub fn new_in(memory: M) -> Result<Self, Error> {
        Self::create_in(memory)
    }

    /// How many nodes there are, deleted ones too: node ids are never reused.
    #[must_use]
    pub fn node_count(&self) -> usize {
        length(self.node_count_inner())
    }

    /// How many nodes are live: neither deleted nor being deleted. The graph keeps the count
    /// as it keeps its edges', so this reads no node, but for a graph opened from a memory whose
    /// counts were not written back ([`LowLevelMut::sync`](crate::low_level::LowLevelMut::sync)): that one reads every node's record
    /// until [`LowLevelMut::recount`](crate::low_level::LowLevelMut::recount).
    #[must_use]
    pub fn live_node_count(&self) -> usize {
        length(self.live_node_count_inner())
    }

    /// Adds `count` nodes, returning their ids: from the range's start up to, not including, its
    /// end.
    ///
    /// # Errors
    ///
    /// [`Error::NodeIdsExhausted`] when there are not `count` ids left, [`Error::OutOfMemory`]
    /// when the memory cannot grow to hold them. No node is added when it fails.
    pub fn add_nodes(&mut self, count: u32) -> Result<Range<NodeId>, Error> {
        let first = self.add_nodes_inner(count)?;
        let end = first.id().saturating_add(count);
        Ok(first..NodeId::new(end))
    }

    /// Adds an edge from `a` to `b`. Edges are a multiset: adding one that exists adds another.
    ///
    /// ```
    /// use lara_graph::{EdgeLabel, Graph};
    ///
    /// const KNOWS: EdgeLabel = EdgeLabel::new(0);
    ///
    /// let mut graph = Graph::new();
    /// let a = graph.add_node()?;
    /// let b = graph.add_node()?;
    /// graph.add_edge(a, b, KNOWS)?;
    /// assert!(graph.contains_edge(a, b, KNOWS));
    /// assert_eq!(graph.neighbors(a, KNOWS).get(0), Some(b));
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when an end is not a node, [`Error::Deleted`] or
    /// [`Error::Deleting`] when an end is deleted or being deleted, [`Error::TooManyKeys`] or
    /// [`Error::BucketFull`] when a node holds as many edges as it can, [`Error::OutOfMemory`]
    /// when the memory cannot grow. The edges are as they were when it fails.
    pub fn add_edge(&mut self, a: NodeId, b: NodeId, label: EdgeLabel) -> Result<(), Error> {
        self.add_edge_inner(a, label.label(), b)
    }

    /// Adds an undirected edge between `a` and `b`, seen from each end (once when `a` is `b`).
    /// Undirected and directed edges of one label are kept apart.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge`].
    pub fn add_undirected_edge(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel,
    ) -> Result<(), Error> {
        self.add_undirected_edge_inner(a, label.label(), b)
    }

    /// Adds an edge from `a` to `b` carrying `value`.
    ///
    /// ```
    /// use lara_graph::{EdgeLabel, Graph};
    ///
    /// const WEIGHT: EdgeLabel<f32> = EdgeLabel::new(1);
    ///
    /// let mut graph = Graph::new();
    /// let a = graph.add_node()?;
    /// let b = graph.add_node()?;
    /// graph.add_edge_with_value(a, b, WEIGHT, 0.5)?;
    /// assert_eq!(graph.edge_value(a, b, WEIGHT)?, Some(0.5));
    /// # Ok::<(), lara_graph::Error>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `label`'s values were written as another type, or `V` is wider
    /// than [`crate::MAX_WIDTH`]; [`Error::LabelInUse`] when edges of `label` were added without
    /// values; and [`Self::add_edge`]'s errors.
    pub fn add_edge_with_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<(), Error> {
        self.write(a, b, label, value, (Self::takes_edge, Self::add_edge_with))
    }

    /// Adds an undirected edge between `a` and `b` carrying `value`.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with_value`].
    pub fn add_undirected_edge_with_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<(), Error> {
        self.write(
            a,
            b,
            label,
            value,
            (Self::takes_edge, Self::add_undirected_edge_with),
        )
    }

    /// Adds each `(a, b, label)` edge in order, adding nodes first as `petgraph` does: as many as
    /// it takes for the largest id named to be a node.
    ///
    /// # Errors
    ///
    /// The index of the edge that failed and why, as [`Self::add_edge`] fails; the edges before
    /// it were added. An error adding the nodes has the index of the edges' count.
    pub fn extend_with_edges<I>(&mut self, edges: I) -> Result<(), BatchError>
    where
        I: IntoIterator<Item = (NodeId, NodeId, EdgeLabel)>,
    {
        let edges = self.edges_with_nodes(edges, Edge::new_inner)?;
        self.add_edges(&edges)
    }

    /// The edges of `edges`, each as `make` makes one of its source, label and target, after
    /// adding the nodes they name that the graph lacks. When those nodes cannot be added, the
    /// error names the first edge that names the highest of them.
    fn edges_with_nodes<I, E>(
        &mut self,
        edges: I,
        make: impl Fn(NodeId, Label, NodeId) -> E,
    ) -> Result<Vec<E>, BatchError>
    where
        I: IntoIterator<Item = (NodeId, NodeId, EdgeLabel)>,
    {
        let mut top: Option<(u32, usize)> = None;
        let edges: Vec<E> = edges
            .into_iter()
            .enumerate()
            .map(|(index, (a, b, label))| {
                let high = a.id().max(b.id());
                if top.is_none_or(|(t, _)| high > t) {
                    top = Some((high, index));
                }
                make(a, label.label(), b)
            })
            .collect();
        if let Some((top, index)) = top {
            let have = self.node_count_inner();
            let need = u64::from(top).saturating_add(1);
            if need > have {
                let more = u32::try_from(need.saturating_sub(have))
                    .map_err(|_| BatchError::new(index, Error::NodeIdsExhausted))?;
                self.add_nodes_inner(more)
                    .map_err(|e| BatchError::new(index, e))?;
            }
        }
        Ok(edges)
    }

    /// Removes one edge from `a` to `b`, returning whether there was one.
    pub fn remove_edge<V>(&mut self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.remove_edge_inner(a, label.label(), b)
    }

    /// Removes one undirected edge between `a` and `b`, returning whether there was one.
    pub fn remove_undirected_edge<V>(&mut self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.remove_undirected_edge_inner(a, label.label(), b)
    }

    /// Removes every edge of `label` from `a` to `b`, returning how many there were.
    pub fn remove_edges_between<V>(&mut self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> u32 {
        self.remove_edges_between_inner(a, label.label(), b)
    }

    /// Removes every undirected edge of `label` between `a` and `b`, returning how many there
    /// were.
    pub fn remove_undirected_edges_between<V>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> u32 {
        self.remove_undirected_edges_between_inner(a, label.label(), b)
    }

    /// Whether there is an edge of `label` from `a` to `b`.
    #[must_use]
    pub fn contains_edge<V>(&self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.contains_edge_inner(a, label.label(), b)
    }

    /// Whether there is an undirected edge of `label` between `a` and `b`.
    #[must_use]
    pub fn contains_undirected_edge<V>(&self, a: NodeId, b: NodeId, label: EdgeLabel<V>) -> bool {
        self.contains_undirected_edge_inner(a, label.label(), b)
    }

    /// How many edges there are, each undirected edge once.
    #[must_use]
    pub fn edge_count(&self) -> usize {
        length(self.edge_count_inner())
    }

    /// The nodes `a`'s edges of `label` lead to: [`Self::neighbors_directed`] outgoing.
    #[must_use]
    pub fn neighbors<V>(&self, a: NodeId, label: EdgeLabel<V>) -> Neighbors {
        self.neighbors_inner(a, label.label(), Direction::Outgoing)
    }

    /// The nodes at the other end of `a`'s edges of `label` in `direction`, once for each edge,
    /// in storage order: ascending, except within nodes with many edges, where recent edges
    /// follow. [`Self::sorted_neighbors`] sorts them.
    #[must_use]
    pub fn neighbors_directed<V>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Neighbors {
        self.neighbors_inner(a, label.label(), direction)
    }

    /// How many edges of `label` `a` has in `direction`.
    #[must_use]
    pub fn degree<V>(&self, a: NodeId, label: EdgeLabel<V>, direction: Direction) -> u32 {
        self.degree_inner(a, label.label(), direction)
    }

    /// Whether `a` has edges of `label` in `direction`.
    #[must_use]
    pub fn has_edges<V>(&self, a: NodeId, label: EdgeLabel<V>, direction: Direction) -> bool {
        self.has_edges_inner(a, label.label(), direction)
    }

    /// [`Self::neighbors_directed`] in ascending order.
    #[must_use]
    pub fn sorted_neighbors<V>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Vec<NodeId> {
        let mut out = Vec::new();
        self.sorted_neighbors_inner(a, label.label(), direction, &mut out);
        out
    }

    /// The nodes that both `a` and `b` have edges of `label` to in `direction`, each once, in
    /// ascending order.
    #[must_use]
    pub fn common_neighbors<V>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> Vec<NodeId> {
        let mut out = Vec::new();
        self.common_neighbors_inner(a, b, label.label(), direction, &mut out);
        out
    }

    /// The labels of `a`'s edges in `direction`, each once, in no set order.
    #[must_use]
    pub fn edge_labels(&self, a: NodeId, direction: Direction) -> Vec<EdgeLabel> {
        self.edge_labels_inner(a, direction)
            .into_iter()
            .map(EdgeLabel::of)
            .collect()
    }

    /// The value of an edge from `a` to `b`, if there is one; of the first found, where there
    /// are several.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `label`'s values were written as another type.
    pub fn edge_value<V: Value>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> Result<Option<V>, Error> {
        self.read(a, b, label, Self::contains_edge, Self::edge_value_inner)
    }

    /// The value of an undirected edge between `a` and `b`, if there is one.
    ///
    /// # Errors
    ///
    /// As [`Self::edge_value`].
    pub fn undirected_edge_value<V: Value>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> Result<Option<V>, Error> {
        self.read(
            a,
            b,
            label,
            Self::contains_undirected_edge,
            Self::undirected_edge_value_inner,
        )
    }

    /// Sets the value of an edge from `a` to `b` (the first found, where there are several), at
    /// both ends, returning whether there is such an edge.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with_value`] for a value of the wrong type.
    pub fn set_edge_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<bool, Error> {
        self.write(
            a,
            b,
            label,
            value,
            (Self::has_edge_to_set, Self::set_edge_value_inner),
        )
    }

    /// Sets the value of an undirected edge between `a` and `b`, at both of its ends, returning
    /// whether there is such an edge.
    ///
    /// # Errors
    ///
    /// As [`Self::set_edge_value`].
    pub fn set_undirected_edge_value<V: Value>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
    ) -> Result<bool, Error> {
        self.write(
            a,
            b,
            label,
            value,
            (
                Self::has_undirected_edge_to_set,
                Self::set_undirected_edge_value_inner,
            ),
        )
    }

    /// The nodes at the other end of `a`'s edges of `label` in `direction`, each with its edge's
    /// value, in storage order. Nothing when `label`'s values were written as another type.
    pub fn edges_directed<V: Value>(
        &self,
        a: NodeId,
        label: EdgeLabel<V>,
        direction: Direction,
    ) -> vec::IntoIter<(NodeId, V)> {
        if !self.keeps(label) {
            return Vec::new().into_iter();
        }
        values_of(|f| self.visit_values(a, label.label(), direction, f))
    }

    /// Declares that `label`'s edges carry values of type `V`, as the first value written
    /// under it does: for a label whose edges are then loaded as bytes
    /// ([`LowLevelMut::bulk_load`](crate::low_level::LowLevelMut::bulk_load) and the rest of
    /// the low-level interface), which keep the kind declared.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] or [`Error::WrongKind`] when `label`'s values are of another
    /// width or kind, [`Error::LabelInUse`] when edges of it were added without values, and
    /// [`Error::OutOfMemory`] when the label table needs a page the memory cannot hold.
    pub fn declare_label<V: Value>(&mut self, label: EdgeLabel<V>) -> Result<(), Error> {
        self.typed(label, self.width(label.label())).map(|_| ())
    }

    /// Declares that `label`'s edges carry values of `width` bytes (none until declared), as
    /// raw bytes: [`Self::declare_kind`], which keeps the kind of a label already as wide.
    pub(crate) fn declare_width(&mut self, label: Label, width: Width) -> Result<(), Error> {
        self.declare_kind(label, width, ValueKind::RawBytes)
    }

    /// The kind of `label`'s values.
    pub(crate) fn kind(&self, label: Label) -> ValueKind {
        self.labels.kind(label)
    }

    /// Whether `label`'s values are read as `V`s: they are of `V`'s kind, or `V` is raw bytes,
    /// which any kind is read as.
    pub(crate) fn keeps<V: Value>(&self, label: EdgeLabel<V>) -> bool {
        V::KIND == ValueKind::RawBytes || self.kind(label.label()) == V::KIND
    }

    /// Writes `value` through `core` once `label`'s values are `V`'s width, asking `ready` first
    /// when it is the label's first value: what [`Self::add_edge_with_value`],
    /// [`Self::set_edge_value`] and their undirected twins share.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "a value is taken as petgraph takes a weight"
    )]
    fn write<V: Value, R>(
        &mut self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        value: V,
        (ready, core): (Ready<Self, V, R>, Write<Self, R>),
    ) -> Result<R, Error> {
        let have = self.width(label.label());
        if have == Width::none() {
            width_of::<V>().ok_or(Error::WrongWidth)?;
            if let Some(answer) = ready(self, a, b, label)? {
                return Ok(answer);
            }
        }
        let typed = self.typed(label, have)?;
        let written = core(self, a, label.label(), b, value.to_bytes().as_ref());
        if let Typed::First(was) = typed {
            self.untype(label.label(), was);
        }
        written
    }

    /// Fails as adding an edge between `a` and `b` does for want of ends that take edges: an end
    /// is not a node, or is deleted, or else being deleted.
    fn takes_edge<V>(&self, a: NodeId, b: NodeId, _: EdgeLabel<V>) -> Result<Option<()>, Error> {
        let ends = (self.node_state(a)?, self.node_state(b)?);
        match ends {
            (NodeState::Live, NodeState::Live) => Ok(None),
            (NodeState::Deleted, _) | (_, NodeState::Deleted) => Err(Error::Deleted),
            _ => Err(Error::Deleting),
        }
    }

    /// No edge from `a` to `b` of `label` to set a value of, when there is none: setting one finds
    /// nothing.
    #[expect(
        clippy::unnecessary_wraps,
        reason = "the shape of `Ready`, whose check for adding fails"
    )]
    fn has_edge_to_set<V>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> Result<Option<bool>, Error> {
        Ok((!self.contains_edge(a, b, label)).then_some(false))
    }

    /// As [`Self::has_edge_to_set`], for an undirected edge between `a` and `b`.
    #[expect(
        clippy::unnecessary_wraps,
        reason = "the shape of `Ready`, whose check for adding fails"
    )]
    fn has_undirected_edge_to_set<V>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
    ) -> Result<Option<bool>, Error> {
        Ok((!self.contains_undirected_edge(a, b, label)).then_some(false))
    }

    /// Takes back the width and kind [`Self::typed`] declared for a first value, unless that
    /// value was written: a label with edges keeps them, as declaring another width is refused
    /// and raw bytes of its width leave its kind, so a write that failed leaves the label as it
    /// `was`, raw bytes of that width.
    fn untype(&mut self, label: Label, was: Width) {
        self.declare_width(label, Width::none()).unwrap_or(());
        if was != Width::none() {
            self.declare_width(label, was).unwrap_or(());
        }
    }

    /// Reads the value of the edge between `a` and `b` that `exists` and `core` find: what
    /// [`Self::edge_value`] and [`Self::undirected_edge_value`] share.
    fn read<V: Value>(
        &self,
        a: NodeId,
        b: NodeId,
        label: EdgeLabel<V>,
        exists: Exists<Self, V>,
        core: Read<Self>,
    ) -> Result<Option<V>, Error> {
        if self.unwritten(label, || exists(self, a, b, label))? {
            return Ok(None);
        }
        read_into(|out| core(self, a, label.label(), b, out))
    }

    /// Makes `label`'s values `V`'s width and kind: declares them at the first value written,
    /// also over raw bytes of that width declared without edges, and fails when the label's
    /// values are of another width or kind. Raw bytes are written under any kind of their
    /// width, which the label keeps.
    /// `have` is the label's width.
    fn typed<V: Value>(&mut self, label: EdgeLabel<V>, have: Width) -> Result<Typed, Error> {
        let want = width_of::<V>().ok_or(Error::WrongWidth)?;
        let kind = self.kind(label.label());
        if have == want && (kind == V::KIND || V::KIND == ValueKind::RawBytes) {
            Ok(Typed::Already)
        } else if have == Width::none() || (have == want && kind == ValueKind::RawBytes) {
            self.declare_kind(label.label(), want, V::KIND)?;
            if self.kind(label.label()) == V::KIND {
                Ok(Typed::First(have))
            } else {
                Err(Error::WrongKind)
            }
        } else if have == want {
            Err(Error::WrongKind)
        } else {
            Err(Error::WrongWidth)
        }
    }

    /// Whether a read of `label`'s values as `V` finds none for want of a first value: no value
    /// was written under `label` and the edge read is not there (`exists`). An edge there
    /// without a value cannot be read as `V`.
    fn unwritten<V: Value>(
        &self,
        label: EdgeLabel<V>,
        exists: impl FnOnce() -> bool,
    ) -> Result<bool, Error> {
        let want = width_of::<V>().ok_or(Error::WrongWidth)?;
        let have = self.width(label.label());
        if have == want && !self.keeps(label) {
            if have == Width::none() && !exists() {
                Ok(true)
            } else {
                Err(Error::WrongKind)
            }
        } else if have == want || have != Width::none() {
            Ok(false)
        } else if exists() {
            Err(Error::WrongWidth)
        } else {
            Ok(true)
        }
    }
}

impl Graph<HeapMemory> {
    /// A graph on the heap with the `(a, b, label)` edges of `edges` and the nodes they name,
    /// as `petgraph`'s `Graph::from_edges` makes one: all at once, each node's edges of a label
    /// written sorted rather than edge by edge.
    ///
    /// ```
    /// use lara_graph::{Direction, EdgeLabel, Graph, NodeId};
    ///
    /// const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
    ///
    /// let (a, b, c) = (NodeId::new(0), NodeId::new(1), NodeId::new(2));
    /// let graph = Graph::from_edges([(a, b, FOLLOWS), (a, c, FOLLOWS)])?;
    /// assert_eq!(graph.node_count(), 3);
    /// assert_eq!(graph.degree(a, FOLLOWS, Direction::Outgoing), 2);
    /// # Ok::<(), lara_graph::BatchError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// The index of the edge that failed and why: [`Error::TooManyKeys`] or
    /// [`Error::BucketFull`] when a node would hold more edges than it can, or an error of the
    /// whole, such as the memory failing to grow, at the index of the edges' count.
    pub fn from_edges<I>(edges: I) -> Result<Self, BatchError>
    where
        I: IntoIterator<Item = (NodeId, NodeId, EdgeLabel)>,
    {
        let mut graph = Self::new();
        // Plain edges, twelve bytes each: the load keeps them beside the halves it sorts.
        let edges = graph.edges_with_nodes(edges, Plain::new)?;
        graph.load_plain(&edges)?;
        Ok(graph)
    }
}
