//! Inserting edges: every half or none, each with its value when the label has a width.
//!
//! [`append`] takes the common insert of two halves on a short path; otherwise [`admit`] checks an
//! insert before anything changes, [`apply`] plans, reserves and writes its halves, [`batch`] runs
//! [`Graph::add_edges`] edge by edge, with the hub buckets [`held`] keeps.

mod admit;
mod append;
mod apply;
mod batch;
mod held;

use held::{Beside, GeneralPath};

use crate::bucket::LabelBucketKey;
use crate::bucket::stored::Stored;
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{Adjacency, Halves, NodeId, NodeState};
use crate::input::{Edge, EdgeKind, Placement};
use crate::node::label_bucket_list::{EntryAt, Listed};
use crate::node::layout::{Inline, Layout};
use crate::node::record::Record;

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Adds one edge, with its value in both halves: a [`Edge::directed`] edge
    /// `from -[label]-> to`, or a [`Edge::undirected`] one, which is normalized by node id. A
    /// directed self-loop has two halves; an undirected self-loop has one. Each half goes into the
    /// first hole its bucket can reuse, else after every position ([`Placement::ReuseHoles`]);
    /// [`Edge::placement`] chooses otherwise, and [`Self::add_edges`] takes edges in a batch.
    /// Parallel edges keep their relative order either way.
    ///
    /// The value is exactly the label's width ([`Self::declare_width`]) long, or empty for a label
    /// without one.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] for either endpoint, [`Error::Deleting`] or [`Error::Deleted`]
    /// for an endpoint being or already deleted, [`Error::WrongValueLength`],
    /// [`Error::TooManyLabelBuckets`], [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`].
    /// On error the graph is unchanged.
    pub fn add_edge(&mut self, edge: Edge<'_>) -> Result<Halves, Error> {
        add_edge(self, &edge)
    }
}

/// Inserts `edge`'s halves, every one or none.
fn add_edge<S: GraphMemories, L: Layout>(
    graph: &mut Graph<S, L>,
    edge: &Edge<'_>,
) -> Result<Halves, Error> {
    match edge.kind() {
        EdgeKind::Directed => insert_directed(graph, edge, GeneralPath::new(None)),
        EdgeKind::Undirected => insert_undirected(graph, edge, GeneralPath::new(None)),
    }
}

/// Inserts a directed edge's halves ([`insert_pair`]).
fn insert_directed<S: GraphMemories, L: Layout>(
    graph: &mut Graph<S, L>,
    edge: &Edge<'_>,
    beside: impl Beside,
) -> Result<Halves, Error> {
    insert_pair(graph, &Half::directed(edge), edge, beside)
}

/// Inserts an undirected edge's halves, normalized by node id: two by [`insert_pair`], like a
/// directed edge's, or one for a self-loop, by the general path.
fn insert_undirected<S: GraphMemories, L: Layout>(
    graph: &mut Graph<S, L>,
    edge: &Edge<'_>,
    mut beside: impl Beside,
) -> Result<Halves, Error> {
    match Half::undirected(edge) {
        (at_high, None) => {
            if let Some(held) = beside.held() {
                graph.release_halves(held, &[at_high, at_high]);
            }
            let [half] = graph.insert_halves_with([at_high], edge.bytes(), &[None], None)?;
            Ok(Halves::new(half, half))
        }
        (at_high, Some(at_low)) => insert_pair(graph, &[at_high, at_low], edge, beside),
    }
}

/// Inserts an edge's two halves, each on its own node's bucket: by the short path when it takes
/// them (a label without values, each half appended at its bucket's end), else the general one,
/// from the places the short path read. The half the short path cannot place goes `beside` it;
/// the general path first writes the headers of the buckets `beside` holds for the halves, for
/// it to read them.
fn insert_pair<S: GraphMemories, L: Layout>(
    graph: &mut Graph<S, L>,
    halves: &[Half; 2],
    edge: &Edge<'_>,
    mut beside: impl Beside,
) -> Result<Halves, Error> {
    let mut places = [None; 2];
    if edge.bytes().is_empty()
        && graph.value_schema(edge.label(), edge.bytes()) == Ok(None)
        && let Some([first, second]) = graph.append_short(halves, &mut places, &mut beside)
    {
        return Ok(Halves::of(first, second));
    }
    if let Some(held) = beside.held() {
        graph.release_halves(held, halves);
    }
    let cursor = beside.holes().map(|cursor| (0, cursor));
    let [first, second] = graph.insert_halves_with(*halves, edge.bytes(), &places, cursor)?;
    Ok(Halves::of(first, second))
}

/// Where a half goes: its bucket, or where the bucket belongs in its node's list. Kept within
/// 64 bytes, which a move copies inline on wasm: a larger one is a `memory.copy`, and an 80-byte
/// place (a whole inline record beside a present bucket) cost a batch of hub inserts about a
/// third more instructions on the IC.
#[derive(Clone, Copy)]
enum Place<L: Layout> {
    /// The bucket's list entry, resolved only where its header matters, and the node's state
    /// when the half was admitted, which inserts leave. The descriptor stays as the entry
    /// holds it: an append that needs only its bytes decodes nothing.
    Present(NodeState, EntryAt, Listed),
    /// Where the bucket belongs, and the node's record, whose list it joins.
    Absent(EntryAt, Record<L>),
}

const _: () = assert!(size_of::<Option<Place<Inline>>>() <= 64);

impl<L: Layout> Place<L> {
    /// The node's state when the half was admitted.
    const fn state(&self) -> NodeState {
        match self {
            Self::Present(state, _, _) => *state,
            Self::Absent(_, record) => record.state,
        }
    }

    /// The place with its descriptor decoded once, for the general path, which reads it
    /// several times.
    #[inline]
    fn decoded(self) -> Self {
        match self {
            Self::Present(state, entry, listed) => {
                Self::Present(state, entry, Listed::held(listed.stored()))
            }
            Self::Absent(..) => self,
        }
    }

    /// The bucket's descriptor, when it exists.
    #[inline]
    fn stored(&self) -> Option<Stored> {
        match self {
            Self::Present(_, _, listed) => Some(listed.stored()),
            Self::Absent(_, _) => None,
        }
    }
}

/// One half to insert: an entry to `target` in `node`'s bucket `key`.
#[derive(Clone, Copy)]
struct Half {
    node: NodeId,
    key: LabelBucketKey,
    target: NodeId,
    placement: Placement,
}

impl Half {
    /// A directed edge's halves: outgoing at `from`, then incoming at `to`.
    const fn directed(edge: &Edge<'_>) -> [Self; 2] {
        let placement = edge.placement_of();
        [
            Self::new(edge.from(), edge.label().outgoing(), edge.to(), placement),
            Self::new(edge.to(), edge.label().incoming(), edge.from(), placement),
        ]
    }

    /// An undirected edge's halves, normalized by node id: at the high end, then at the low end
    /// unless the edge is a self-loop, which has one half.
    fn undirected(edge: &Edge<'_>) -> (Self, Option<Self>) {
        let placement = edge.placement_of();
        let (low, high) = (edge.from().min(edge.to()), edge.from().max(edge.to()));
        let at_high = Self::new(high, edge.label().undirected(), low, placement);
        if low == high {
            return (at_high, None);
        }
        let at_low = Self::new(low, edge.label().undirected(), high, placement);
        (at_high, Some(at_low))
    }

    const fn new(node: NodeId, adjacency: Adjacency, target: NodeId, placement: Placement) -> Self {
        let (label, direction) = (adjacency.label(), adjacency.direction());
        Self {
            node,
            key: LabelBucketKey { label, direction },
            target,
            placement,
        }
    }
}
