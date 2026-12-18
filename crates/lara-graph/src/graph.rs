//! The graph: nodes, and labeled edges kept in buckets sorted by their other end.

use crate::bucket::read::room::Buffer;
use crate::bucket::{Bucket, PAGES_PER_EDGE, Scratch, Spot};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Head, Held, numbers, ordered, targets};
#[cfg(verus_keep_ghost)]
use crate::edge::ValueKind;
use crate::edge::{Direction, Key, Label, NodeId, Width};
#[cfg(all(feature = "std", not(verus_keep_ghost)))]
use crate::error::LoadError;
use crate::error::{Error, OpenError};
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::labels::area_grown;
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::node::columns::Column;
use crate::node::columns::Columns;
use crate::node::postings::Postings;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{
    contents, held, lemma_place, lemma_ranked, made_as, places, room_of, same_front, tidy,
};
#[cfg(verus_keep_ghost)]
use crate::store::le::lemma_u64_zero;
#[cfg(all(feature = "std", not(verus_keep_ghost)))]
use crate::store::memory::Durable;
#[cfg(all(feature = "std", any(unix, windows), not(verus_keep_ghost)))]
use crate::store::memory::FileMemory;
use crate::store::memory::{HeapMemory, Memory, Prefetch};
#[cfg(verus_keep_ghost)]
use crate::store::{GRAPH_AREA, GRAPH_ROOTS};
#[cfg(verus_keep_ghost)]
use crate::store::{Saved, Span, is_rest, view};
use crate::store::{Store, one_page};
use alloc::vec::Vec;
use count::{Counts, Mark, Tally, link_counts};
#[cfg(verus_keep_ghost)]
use count::{in_state, lemma_in_state_same, lemma_states_kept};
#[cfg(verus_keep_ghost)]
use count::{lemma_loops_insert, lemma_no_loops, lemma_pair_added};
#[cfg(verus_keep_ghost)]
use model::counted::*;
#[cfg(verus_keep_ghost)]
use model::indexed::*;
#[cfg(verus_keep_ghost)]
use model::relisted::lemma_widened;
#[cfg(verus_keep_ghost)]
use model::*;
#[cfg(verus_keep_ghost)]
use nodes::{kind_in, value_in, width_in};
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A labeled multigraph on one memory.
///
/// Every directed edge is kept twice, as an out-edge of its source and an in-edge of its target,
/// and every undirected edge as an undirected edge of each of its ends (once for a self-loop),
/// each in the bucket of its node, label and direction, sorted by the other end. Parallel edges are a
/// multiset: removing an edge removes one of them. Edges have no ids or positions; a caller that
/// tells parallel edges apart keeps that apart (a key-value store, or a discriminator at the start
/// of the edge's value).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub struct Graph<M: Memory = HeapMemory> {
    store: Store<M>,
    labels: Labels,
    scratch: Scratch,
    buffer: Buffer,
    /// Each node's heads, in the order its record names them.
    #[cfg(verus_keep_ghost)]
    heads: Ghost<Seq<Seq<Head>>>,
    /// The tokens of the extents held aside for the labels that do not fit their node's record,
    /// by node.
    #[cfg(verus_keep_ghost)]
    spills: Tracked<Map<int, Span>>,
    /// For each node label, the nodes that have it.
    postings: Postings,
    /// The nodes' values in columns.
    columns: Columns,
    /// How many edges there are, if known.
    tally: Tally,
    /// Whether the counts the memory holds still hold.
    mark: Mark,
}

/// Whether adding an edge also gathers the parallel edges already between its ends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Parallel {
    /// Leaves them.
    Skip,
    /// Appends their values to the caller's buffer and counts them.
    Gather,
}

/// How [`Graph::change_edge`] changes an edge.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Change<'a> {
    /// Removes it, its label's values of this width.
    Remove(Width),
    /// Sets its value.
    Set(&'a [u8]),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Change<'_> {
    /// What a change of an edge of direction `d` between `ends` takes from the counts: a removal
    /// the directed edge, or the undirected edge's ends (one end and a loop for a self-loop); a new
    /// value nothing.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            self is Set ==> r.directed_of() == 0 && r.ends_of() == 0 && r.loops_of() == 0,
            self is Remove && d != Direction::Undirected ==> r.directed_of() == 1 && r.ends_of() == 0 && r.loops_of() == 0,
            self is Remove && d == Direction::Undirected && ends.0.number() == ends.1.number()
                ==> r.directed_of() == 0 && r.ends_of() == 1 && r.loops_of() == 1,
            self is Remove && d == Direction::Undirected && ends.0.number() != ends.1.number()
                ==> r.directed_of() == 0 && r.ends_of() == 2 && r.loops_of() == 0,
    ))]
    #[inline]
    fn gone(&self, d: Direction, ends: (NodeId, NodeId)) -> Counts {
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(ends.0, ends.1);
        }
        match (self, d) {
            (Change::Set(_), _) => Counts::new(0, 0, 0),
            (Change::Remove(_), Direction::Undirected) => {
                if ends.0.id() == ends.1.id() {
                    Counts::new(0, 1, 1)
                } else {
                    Counts::new(0, 2, 0)
                }
            }
            (Change::Remove(_), _) => Counts::new(1, 0, 0),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The width of `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.width_of(label),
    ))]
    #[must_use]
    pub(crate) fn width(&self, label: Label) -> Width {
        self.labels.width(label)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

/// What a graph saves of itself when it gives its memory back: what the store saves, and the
/// graph the memory holds. [`Graph::open`] takes it back.
#[verifier::reject_recursive_types(M)]
pub tracked struct Kept<M> {
    tracked saved: Saved,
    ghost store: Store<M>,
    ghost labels: Labels,
    ghost heads: Seq<Seq<Head>>,
    tracked tokens: Map<int, Span>,
    tracked spills: Map<int, Span>,
    ghost postings: Postings,
    tracked index: (Map<int, Span>, Map<int, Span>),
    ghost columns: Columns,
    tracked values: (Map<int, Span>, Map<int, Span>),
}

impl<M: Memory> Kept<M> {
    /// The graph saved it when it gave back `memory`, which holds what it held then.
    pub closed spec fn holds(self, memory: &M) -> bool {
        &&& self.saved.holds(view(memory))
        &&& self.saved.was(&self.store)
        &&& whole(&self.store, &self.labels, self.heads)
        &&& self.labels.at(self.store.id())
        &&& self.tokens == self.labels.tokens()
        &&& labels_rise(&self.store, self.spills)
        &&& indexed(&self.store, self.spills, &self.postings)
        &&& self.index == self.postings.parts()
        &&& self.values == self.columns.parts()
        &&& self.columns.held(self.store.id())
        &&& self.store.tally_fields().3 <= 1
        &&& self.store.tally_fields().3 == 0 ==> {
            let u = half(&self.store, &self.labels, self.heads, Direction::Undirected);
            &&& self.store.tally_fields().0 == half(&self.store, &self.labels, self.heads, Direction::Outgoing).len()
            &&& self.store.tally_fields().1 == u.len()
            &&& self.store.tally_fields().2 == loops(u)
            &&& self.store.census_fields().0 == in_state(&self.store, self.store.nodes(), NodeState::Deleting)
            &&& self.store.census_fields().1 == in_state(&self.store, self.store.nodes(), NodeState::Deleted)
        }
    }

    /// How many nodes the graph had.
    pub closed spec fn nodes(self) -> nat {
        self.store.nodes()
    }

    /// The graph's edges.
    pub closed spec fn edges(self) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        half(&self.store, &self.labels, self.heads, Direction::Outgoing)
    }

    /// The graph's undirected edges, as [`Graph::undirected`] has them.
    pub closed spec fn undirected(self) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        half(&self.store, &self.labels, self.heads, Direction::Undirected)
    }

    /// Where node `node` was in its life.
    pub closed spec fn state(self, node: NodeId) -> NodeState {
        NodeState::of_mark(mark_of(&self.store, node.number() as int))
    }

    /// The width of `label`'s values.
    pub closed spec fn width_of(self, label: Label) -> Width {
        self.labels.width_of(label)
    }

    /// `graph` is the graph this saved: the same nodes, edges, label widths, node states, node
    /// labels, columns and property values.
    pub open spec fn describes(self, graph: &Graph<M>) -> bool {
        &&& graph.nodes() == self.nodes()
        &&& graph.edges() == self.edges()
        &&& graph.undirected() == self.undirected()
        &&& forall|l: Label| #[trigger] graph.width_of(l) == self.width_of(l)
        &&& forall|n: NodeId| n.number() < self.nodes() ==> #[trigger] graph.state(n) == self.state(n)
        &&& forall|n: NodeId| n.number() < self.nodes() ==> #[trigger] graph.labels_of(n) == self.labels_of(n)
        &&& forall|v: NodeId, c: Column| #[trigger] graph.value_of(v, c) == self.value_of(v, c)
        &&& forall|c: Column| #[trigger] graph.column_width_of(c) == self.column_width_of(c)
        &&& forall|c: Column| #[trigger] graph.column_kind_of(c) == self.column_kind_of(c)
    }

    /// Node `node`'s labels, as [`Graph::labels_of`] has them.
    pub closed spec fn labels_of(self, node: NodeId) -> Seq<u16> {
        node_labels(&self.store, self.spills, node.number() as int)
    }

    /// Node `v`'s value in `column`, as [`Graph::value_of`] has it.
    pub closed spec fn value_of(self, v: NodeId, column: Column) -> Option<Seq<u8>> {
        value_in(&self.columns, v, column)
    }

    /// The width of `column`'s values, as [`Graph::column_width_of`] has it.
    pub closed spec fn column_width_of(self, column: Column) -> u32 {
        width_in(&self.columns, column)
    }

    /// The kind of `column`'s values, as [`Graph::column_kind_of`] has it.
    pub closed spec fn column_kind_of(self, column: Column) -> ValueKind {
        kind_in(&self.columns, column)
    }
}

/// A bucket to make: 1 when none was found.
spec fn lacking(found: Option<Bucket>) -> int {
    if found is None { 1 } else { 0 }
}

impl Change<'_> {
    /// The change suits values of `width`.
    spec fn fits(self, width: Width) -> bool {
        match self {
            Change::Remove(w) => w == width,
            Change::Set(v) => v@.len() == width.size(),
        }
    }

    /// What a bucket holds in place of `e` after the change, if anything.
    spec fn after_of(self, e: (u32, Seq<u8>)) -> Option<(u32, Seq<u8>)> {
        match self {
            Change::Remove(_) => None,
            Change::Set(v) => Some((e.0, v@)),
        }
    }

    /// What the graph holds in place of edge `x` after the change, if anything.
    spec fn after(self, x: (u32, Label, u32, Seq<u8>)) -> Option<(u32, Label, u32, Seq<u8>)> {
        match self {
            Change::Remove(_) => None,
            Change::Set(v) => Some((x.0, x.1, x.2, v@)),
        }
    }
}

impl<M: Memory> Graph<M> {
    /// The graph is right: its store holds every node's buckets, right and apart, and the
    /// out-buckets hold the edges the in-buckets do.
    pub closed spec fn inv(&self) -> bool {
        &&& self.fit()
        &&& self.tallied(self.tally)
    }

    /// The graph is right but maybe for its tally.
    pub(crate) closed spec fn fit(&self) -> bool {
        &&& self.shaped()
        &&& indexed(&self.store, self.spills@, &self.postings)
    }

    /// How many edges there are, directed and undirected, each once.
    pub open spec fn edge_total(&self) -> nat {
        self.edges().len() + pairs(self.undirected())
    }

    /// The counts of the graph's edges: directed ones, undirected ends and self-loops.
    pub(crate) open spec fn counts(&self) -> (nat, nat, nat) {
        (self.edges().len(), self.undirected().len(), loops(self.undirected()))
    }

    /// The graph is right but maybe for its label postings.
    pub(crate) closed spec fn shaped(&self) -> bool {
        &&& whole(&self.store, &self.labels, self.heads@)
        &&& self.labels.at(self.store.id())
        &&& self.columns.held(self.store.id())
        &&& self.scratch.ready()
        &&& labels_rise(&self.store, self.spills@)
    }

    /// The edges, as often as each was added and not removed: source, label, target and value.
    pub closed spec fn edges(&self) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        half(&self.store, &self.labels, self.heads@, Direction::Outgoing)
    }

    /// The undirected edges, each seen from both of its ends: an edge between `a` and `b` is
    /// here as `(a, label, b, value)` and as `(b, label, a, value)`, a self-loop once.
    pub closed spec fn undirected(&self) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        half(&self.store, &self.labels, self.heads@, Direction::Undirected)
    }

    /// What `node`'s bucket of `label` in `direction` holds, in storage order: each edge's other
    /// end and value. Empty when it has none.
    pub closed spec fn adjacent(&self, node: NodeId, label: Label, direction: Direction) -> Seq<(u32, Seq<u8>)> {
        if has_key(self.heads@, node.number() as int, Key::of(label, direction)) {
            bucket_at(&self.store, self.heads@, node.number() as int, key_at(self.heads@, node.number() as int, Key::of(label, direction)))
                .edges_in(&self.store, width_at(&self.labels, self.heads@, node.number() as int,
                    key_at(self.heads@, node.number() as int, Key::of(label, direction))))
        } else {
            Seq::empty()
        }
    }

    /// How many nodes there are.
    pub closed spec fn nodes(&self) -> nat {
        self.store.nodes()
    }

    /// The width of `label`'s values.
    pub closed spec fn width_of(&self, label: Label) -> Width {
        self.labels.width_of(label)
    }

    /// All the label table says of `label`: its width, its kind and whether edges were added.
    pub(crate) closed spec fn entry_of(&self, label: Label) -> u8 {
        self.labels.entry_of(label)
    }

    /// The kind of `label`'s values: raw bytes until another is declared.
    pub(crate) open spec fn kind_of(&self, label: Label) -> ValueKind {
        ValueKind::tagged(((self.entry_of(label) & 0x7fu8) / 17) as u8)
    }

    /// Whether edges of `label` were added, so that its width is fixed.
    pub(crate) closed spec fn label_used(&self, label: Label) -> bool {
        self.labels.used(label)
    }

    /// Whether `label`'s byte in the label table has a place.
    pub(crate) closed spec fn label_ready(&self, label: Label) -> bool {
        self.labels.ready(label)
    }

    /// Where node `node` is in its life.
    pub closed spec fn state(&self, node: NodeId) -> NodeState {
        NodeState::of_mark(mark_of(&self.store, node.number() as int))
    }

    /// Node `node`'s labels, in rising order.
    pub closed spec fn labels_of(&self, node: NodeId) -> Seq<u16> {
        node_labels(&self.store, self.spills@, node.number() as int)
    }

    /// Every node of `before` is where it was in its life and has the labels it had.
    pub open spec fn keeps_nodes(&self, before: &Self) -> bool {
        forall|n: NodeId|
            #![trigger self.state(n)]
            #![trigger self.labels_of(n)]
            n.number() < before.nodes() ==> self.state(n) == before.state(n) && self.labels_of(n) == before.labels_of(n)
    }

    /// No edge has a deleted end.
    pub proof fn lemma_alive(&self, x: (u32, Label, u32, Seq<u8>))
        requires
            self.inv(),
            self.edges().count(x) > 0,
        ensures
            self.state(NodeId::numbered(x.0)) != NodeState::Deleted,
            self.state(NodeId::numbered(x.2)) != NodeState::Deleted,
            x.0 < self.nodes(),
            x.2 < self.nodes(),
    {
        NodeId::lemma_number(x.0);
        NodeId::lemma_number(x.2);
        lemma_ends(&self.store, &self.labels, self.heads@, x);
    }

    /// There is an edge of `label` from `source` to `target`.
    pub open spec fn linked(&self, source: NodeId, label: Label, target: NodeId) -> bool {
        exists|v: Seq<u8>| #[trigger] self.edges().count((source.number(), label, target.number(), v)) > 0
    }

    /// There is an undirected edge of `label` between `a` and `b`.
    pub open spec fn joins(&self, a: NodeId, label: Label, b: NodeId) -> bool {
        exists|v: Seq<u8>| #[trigger] self.undirected().count((a.number(), label, b.number(), v)) > 0
    }

    /// `self` is `before` with edge `x` added in direction `d`: directed for `Out`, from both
    /// of its ends (a self-loop once) for `Undirected`.
    spec fn joined(&self, before: &Self, x: (u32, Label, u32, Seq<u8>), d: Direction) -> bool {
        if d == Direction::Undirected {
            &&& self.edges() == before.edges()
            &&& self.undirected() == paired(before.undirected(), x)
        } else {
            &&& self.edges() == before.edges().insert(x)
            &&& self.undirected() == before.undirected()
        }
    }

    /// `self` is `before` with `e` put in node `n`'s bucket of `key`: the rest of the store,
    /// the labels and the node records as they were.
    spec fn put_half(&self, before: &Self, n: int, key: Key, e: (u32, Seq<u8>)) -> bool {
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& self.scratch.ready()
        &&& self.labels == before.labels
        &&& self.store.id() == before.store.id()
        &&& labeled(&self.labels, self.heads@)
        &&& self.store.nodes() == before.store.nodes()
        &&& forall|i: int| #[trigger] self.store.spec_record_at(i) == before.store.spec_record_at(i)
        &&& forall|m: int| 0 <= m < before.heads@.len() && m != n
            ==> #[trigger] places(&self.store, m) == places(&before.store, m)
                && self.store.record_bytes(m) == before.store.record_bytes(m)
        &&& stays(&self.store, &before.store, self.heads@, before.heads@, n, key)
        &&& half(&self.store, &self.labels, self.heads@, key.direction_of())
            == half(&before.store, &before.labels, before.heads@, key.direction_of()).insert(edge_of(n, key, e))
        &&& rest_kept(&self.store, &before.store, &self.labels, self.heads@, before.heads@, key.direction_of())
        &&& marks_kept(&self.store, &before.store)
    }

    /// `found` is node `n`'s bucket of `key`, with room for an edge more, or the node has none.
    spec fn found_ok(&self, n: int, key: Key, found: Option<Bucket>) -> bool {
        match found {
            Some(b) => has_key(self.heads@, n, key)
                && b == bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key))
                && b.roomy_in(&self.store),
            None => !has_key(self.heads@, n, key),
        }
    }

    /// What the bucket of `key` at node `n`, if it has one, is: right, of the key, and of its
    /// label's width.
    /// The graph is as `before` was once only the header's fields for the graph were written.
    proof fn lemma_rewritten(&self, before: &Self)
        requires
            before.inv(),
            self.labels == before.labels,
            self.heads == before.heads,
            self.spills == before.spills,
            self.postings == before.postings,
            self.columns == before.columns,
            self.scratch == before.scratch,
            self.tally == before.tally,
            self.store.wf(),
            self.store.id() == before.store.id(),
            self.store.owned() == before.store.owned(),
            self.store.nodes() == before.store.nodes(),
            forall|i: int| #[trigger] self.store.spec_record_at(i) == before.store.spec_record_at(i),
            forall|i: int| #[trigger] self.store.record_bytes(i) == before.store.record_bytes(i),
        ensures
            self.inv(),
            self.edges() == before.edges(),
            self.undirected() == before.undirected(),
            self.nodes() == before.nodes(),
            forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l),
            forall|n: NodeId| #[trigger] self.state(n) == before.state(n),
            forall|n: NodeId| #[trigger] self.labels_of(n) == before.labels_of(n),
    {
        lemma_room(&self.store, &before.store, &self.labels, self.heads@, self.spills@);
        lemma_rise_same(&self.store, &before.store, self.spills@, &self.postings);
        assert forall|n: NodeId| #[trigger] self.state(n) == before.state(n) by {
            if 0 <= n.number() < before.nodes() {
                assert(mark_of(&self.store, n.number() as int) == mark_of(&before.store, n.number() as int));
            } else {
                assert(mark_of(&self.store, n.number() as int) == mark_of(&before.store, n.number() as int));
            }
        }
        self.lemma_census_same(before);
    }

    proof fn lemma_bucket_of(&self, n: int, key: Key)
        requires
            sound(&self.store, &self.labels, self.heads@),
            has_key(self.heads@, n, key),
        ensures
            is_at(self.heads@, n, key_at(self.heads@, n, key)),
            self.heads@[n][key_at(self.heads@, n, key)].spec_key() == key,
            bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key))
                .ok(&self.store, n, width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key))),
            width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key)) == self.labels.width_of(key.label_of()),
            n <= u32::MAX,
            bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key)).stored_in(&self.store, n),
            !(bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key)).place_of() is Packed)
                ==> bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key)).place_of().slot_of().size() >= 11,
    {
        let j = key_at(self.heads@, n, key);
        assert(is_at(self.heads@, n, j) && self.heads@[n][j].spec_key() == key);
        assert(node_ok(&self.store, &self.labels, self.heads@, n));
        assert(crate::record::entry_ok(&self.store, &self.labels, n, self.heads@[n], j));
        lemma_place(&self.store, &self.labels, n, self.heads@[n], j);
        let b = bucket_at(&self.store, self.heads@, n, j);
        Bucket::lemma_of(places(&self.store, n)[j], self.heads@[n][j]);
        b.lemma_stored(&self.store, n);
        crate::record::lemma_wide_place(self.store.record_bytes(n), self.store.spec_record_at(n) as u64, self.store.owned(), j);
    }

}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Graph {
    /// An empty graph on the heap.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.inv() && r.nodes() == 0 && r.edges() == Multiset::<(u32, Label, u32, Seq<u8>)>::empty(),
    ))]
    #[must_use]
    pub fn new() -> Self {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(area)))]
        let store = Store::format_page(one_page());
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area));
        Self::formatted(store)
    }
}

/// Snapshots: a graph on the heap saved whole to a file or stream and read back.
#[cfg(all(feature = "std", not(verus_keep_ghost)))]
impl Graph {
    /// Saves the graph to the file at `path`, replacing it at once: a crash leaves the old
    /// snapshot or the new one. The edge counts are written back first
    /// ([`crate::low_level::LowLevelMut::sync`]), so the loaded graph knows them.
    ///
    /// # Errors
    ///
    /// The errors of writing, syncing and renaming the file.
    pub fn save(&mut self, path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
        self.sync();
        self.memory().save(path)
    }

    /// Writes the graph to `out`, as [`Self::save`] writes a file.
    ///
    /// # Errors
    ///
    /// The errors of writing to `out`.
    pub fn write_to(&mut self, out: impl std::io::Write) -> std::io::Result<()> {
        self.sync();
        self.memory().write_to(out)
    }

    /// The graph [`Self::save`] saved to the file at `path`.
    ///
    /// The file is checked through, as [`Self::open_checked`] checks a memory: a file comes from
    /// outside the graph, and may have been damaged or made by something else.
    ///
    /// # Errors
    ///
    /// [`LoadError::Io`] when the file cannot be read or is not whole pages, and
    /// [`LoadError::Open`] when its bytes are not a graph's.
    pub fn load(path: impl AsRef<std::path::Path>) -> Result<Self, LoadError> {
        Self::open_checked(HeapMemory::load(path).map_err(LoadError::Io)?).map_err(LoadError::Open)
    }

    /// The graph [`Self::write_to`] wrote to `input`, read to its end.
    ///
    /// # Errors
    ///
    /// As [`Self::load`].
    pub fn read_from(input: impl std::io::Read) -> Result<Self, LoadError> {
        Self::open_checked(HeapMemory::read_from(input).map_err(LoadError::Io)?)
            .map_err(LoadError::Open)
    }
}

/// A graph in a file, read and written in place ([`FileMemory`]): not crash-safe.
#[cfg(all(feature = "std", any(unix, windows), not(verus_keep_ghost)))]
impl Graph<FileMemory> {
    /// The graph the file at `path` holds, checked through as [`Self::open_checked`] checks a
    /// memory, or an empty one in a new or empty file.
    ///
    /// # Errors
    ///
    /// [`LoadError::Io`] when the file cannot be opened or is not whole pages, and
    /// [`LoadError::Open`] when it holds something else, is damaged, or cannot be formatted.
    pub fn open_file(path: impl AsRef<std::path::Path>) -> Result<Self, LoadError> {
        let memory = FileMemory::open(path).map_err(LoadError::Io)?;
        if memory.size() == 0 {
            Self::create_in(memory).map_err(|failed| LoadError::Open(OpenError::Format(failed)))
        } else {
            Self::open_checked(memory).map_err(LoadError::Open)
        }
    }
}

/// A graph in a file ([`FileMemory`], or `MmapMemory` with the `mmap` feature).
#[cfg(all(feature = "std", not(verus_keep_ghost)))]
impl<M: Durable> Graph<M> {
    /// Writes the edge counts back ([`crate::low_level::LowLevelMut::sync`]) and syncs the file to
    /// its device.
    ///
    /// # Errors
    ///
    /// The first read or write of the file that failed since it was opened, after which the
    /// graph is not to be trusted, and the errors of syncing.
    pub fn flush(&mut self) -> std::io::Result<()> {
        self.sync();
        self.memory().flush()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Graph {
    fn default() -> Self {
        Self::new()
    }
}

/// A copy of a graph on the heap: its memory copied and every field beside it, so that the copy
/// shares nothing with the graph and changing one leaves the other as it was. Copying takes time
/// in proportion to the memory, free pages included.
///
/// Outside the proofs: Verus cannot copy the tokens a graph holds of its memory, which belong to
/// the memory they were made for. The copy is the same bytes and the same values the graph's
/// own methods read.
#[cfg(not(verus_keep_ghost))]
impl Clone for Graph {
    fn clone(&self) -> Self {
        Self {
            store: self.store.clone(),
            labels: self.labels.clone(),
            scratch: Scratch::new(),
            buffer: Buffer::new(),
            postings: self.postings.clone(),
            columns: self.columns.clone(),
            tally: self.tally,
            mark: self.mark,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The graph `memory` holds, or an empty one when the memory is empty: the call for a
    /// canister's state, the same on the first install and on every upgrade. A memory that holds
    /// something else is refused, not overwritten.
    ///
    /// The graph is opened as [`Self::open`] opens it, on the same trust; a memory the graph gave
    /// back always opens.
    ///
    /// # Errors
    ///
    /// [`OpenError::Format`] when an empty memory cannot be formatted, and [`Self::open`]'s errors
    /// otherwise.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(kept): Tracked<Option<Kept<M>>>
        requires
            memory@.len() > 0 ==> (kept matches Some(k) && k.holds(&memory)),
        ensures
            r matches Ok(g) ==> g.inv(),
            memory@.len() > 0 ==> r is Ok,
            memory@.len() > 0 ==> (r matches Ok(g) && kept->Some_0.describes(&g)),
    ))]
    pub fn init(memory: M) -> Result<Self, OpenError> {
        if memory.size() == 0 {
            match Self::create_in(memory) {
                Ok(graph) => Ok(graph),
                Err(error) => Err(OpenError::Format(error)),
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let tracked kept = kept.tracked_unwrap();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(kept));
            Self::open(memory)
        }
    }

    /// The graph a memory holds: one that [`Self::into_memory`] gave back, unchanged since.
    ///
    /// That is the precondition: the proofs take back what the graph saved of itself. Unproved
    /// callers, such as a canister reopening its stable memory after an upgrade, take it on
    /// trust; the header is still checked, cheaply, so that a memory holding something else is
    /// refused.
    /// Bytes from anywhere else open with [`Self::open_checked`], which checks them through.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`] when the memory does not hold one, [`OpenError::Corrupt`] when its
    /// header is inconsistent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(kept): Tracked<Kept<M>>
        requires
            kept.holds(&memory),
        ensures
            r matches Ok(g) ==> g.inv() && kept.describes(&g),
            r is Ok,
    ))]
    pub fn open(memory: M) -> Result<Self, OpenError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut kept = kept;
            kept.lemma_opens(&memory);
            let ghost before = kept.store;
            let ghost was = kept.labels;
            let ghost heads = kept.heads;
            let ghost kept_postings = kept.postings;
            let ghost kept_columns = kept.columns;
            let tracked Kept { saved, tokens, spills, index, values, .. } = kept;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(saved), Ghost(before));
        let store = Store::open(memory)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(tokens), Ghost(was));
        let labels = Labels::load(&store);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_store_kept(&store, &before, &was, heads);
            assert forall|m: int, j: int| is_at(heads, m, j)
                implies #[trigger] width_at(&labels, heads, m, j) == width_at(&was, heads, m, j) by {}
            lemma_labels_kept(&store, &labels, &was, heads);
            assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] labels.used(heads[n][i].spec_key().label_of()) by {
                assert(was.used(heads[n][i].spec_key().label_of()));
            }
            lemma_alive_same((&store, &labels, heads), (&before, &was, heads));
            lemma_rise_same(&store, &before, spills, &kept_postings);
            lemma_in_state_same(&store, &before, store.nodes(), NodeState::Deleting);
            lemma_in_state_same(&store, &before, store.nodes(), NodeState::Deleted);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            kept_postings.lemma_slot_of(&before);
            kept_postings.lemma_slot(before.id());
            kept_columns.lemma_slot_of(&before);
            kept_columns.lemma_slot(before.id());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(index));
        let postings = Postings::load(&store);
        #[cfg(verus_keep_ghost)]
        proof! {
            postings.lemma_same_parts(&kept_postings, &store);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(values));
        let columns = Columns::load(&store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            columns.lemma_same_parts(&kept_columns, &store);
            columns.lemma_same_kinds(&kept_columns);
            let ghost loaded = columns;
        }
        let (fields, census) = (store.read_tally(), store.read_census());
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost((
                half(&store, &labels, heads, Direction::Outgoing).len(),
                half(&store, &labels, heads, Direction::Undirected).len(),
                loops(half(&store, &labels, heads, Direction::Undirected)),
            )),
            Ghost((
                in_state(&store, store.nodes(), NodeState::Deleting),
                in_state(&store, store.nodes(), NodeState::Deleted)
            ))
        );
        let tally = Tally::read(fields, census);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads), Tracked(spills));
        let graph = Self::assemble(store, labels, (postings, columns), tally);
        #[cfg(verus_keep_ghost)]
        proof! {
            graph.lemma_columns_are(&loaded);
        }
        Ok(graph)
    }

    /// A graph of `store` and `labels`, with fresh room for reads and the given ghost state.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(heads): Ghost<Seq<Seq<Head>>>, Tracked(spills): Tracked<Map<int, Span>>
        ensures
            r.store == store,
            r.labels == labels,
            r.heads@ == heads,
            r.spills@ == spills,
            r.postings == indexes.0,
            r.columns == indexes.1,
            r.tally == tally.0,
            r.scratch.ready(),
    ))]
    fn assemble(
        store: Store<M>,
        labels: Labels,
        indexes: (Postings, Columns),
        tally: (Tally, Mark),
    ) -> Self {
        let (postings, columns) = indexes;
        #[cfg(verus_keep_ghost_body)]
        proof_with! {heads: Ghost(heads), spills: Tracked(spills)}
        Self {
            store,
            labels,
            scratch: Scratch::new(),
            buffer: Buffer::new(),
            postings,
            columns,
            tally: tally.0,
            mark: tally.1,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            heads: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            spills: erased!(Tracked),
        }
    }

    /// The memory back, with the label table written once more so that [`Self::open`] reads
    /// back the same graph.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> kept: Tracked<Kept<M>>
        requires
            self.inv(),
        ensures
            kept@.holds(&r),
            kept@.describes(&self),
    ))]
    pub fn into_memory(self) -> M {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost counts = self.counts();
            let ghost census = self.census_of();
            self.lemma_columns_are(&self.columns);
        }
        #[cfg(verus_keep_ghost)]
        let Self {
            mut store,
            labels,
            heads,
            spills,
            postings,
            columns,
            tally,
            ..
        } = self;
        #[cfg(not(verus_keep_ghost))]
        let Self {
            mut store,
            labels,
            postings,
            columns,
            tally,
            ..
        } = self;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = store;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost st = store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(counts), Ghost(census));
        let (fields, nodes) = tally.stored();
        store.write_tally(fields, nodes);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_room(&store, &st, &labels, heads@, spills@);
            lemma_rise_same(&store, &st, spills@, &postings);
            let ghost snapshot = store;
            let ghost table = labels;
            assert(half(&snapshot, &labels, heads@, Direction::Outgoing) == half(&s0, &labels, heads@, Direction::Outgoing));
            assert(half(&snapshot, &labels, heads@, Direction::Undirected) == half(&s0, &labels, heads@, Direction::Undirected));
            lemma_in_state_same(&snapshot, &s0, s0.nodes(), NodeState::Deleting);
            lemma_in_state_same(&snapshot, &s0, s0.nodes(), NodeState::Deleted);
            let ghost index_view = postings;
            let ghost column_view = columns;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(index)))]
        let () = postings.release();
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(values)))]
        let () = columns.release();
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(tokens)))]
        let () = labels.release();
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(saved)))]
        let memory = store.into_memory();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked kept = Kept {
                saved, store: snapshot, labels: table, heads: heads@, tokens, spills: spills.get(), postings: index_view, index,
                columns: column_view, values,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(kept));
        memory
    }

    /// An empty graph in `memory`, which it formats.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] when an empty memory cannot grow to its first page,
    /// [`Error::AddressSpaceExhausted`] when the memory holds more bytes than page ids reach.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(g) ==> g.inv() && g.nodes() == 0 && g.edges() == Multiset::<(u32, Label, u32, Seq<u8>)>::empty(),
    ))]
    pub(crate) fn create_in(memory: M) -> Result<Self, Error> {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(area)))]
        let made = Store::format(memory);
        let store = made?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area));
        let graph = Self::formatted(store);
        Ok(graph)
    }

    /// The empty graph of the empty `store`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(rest): Tracked<Span>
        requires
            store.wf(),
            store.nodes() == 0,
            is_rest(rest, store.id()),
        ensures
            r.inv() && r.nodes() == 0 && r.edges() == Multiset::<(u32, Label, u32, Seq<u8>)>::empty(),
    ))]
    fn formatted(mut store: Store<M>) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked (roots, area) = rest.split((GRAPH_AREA - GRAPH_ROOTS) as nat);
            let tracked (index_slot, roots) = roots.split(8);
            let tracked (column_slot, gap) = roots.split(8);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area), Tracked(gap));
        let labels = Labels::format(&mut store);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(index_slot));
        let postings = Postings::new(&mut store);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(column_slot));
        let columns = Columns::new(&mut store);
        #[cfg(verus_keep_ghost)]
        proof! {
            columns.lemma_none(&store);
            postings.lemma_none(&store);
            assert forall|l: int| 0 <= l < 65536 implies #[trigger] postings.spec_count(l) as int
                == with_label(store.nodes(), has_label(&store, Map::empty()), l).len() by {
                assert(with_label(store.nodes(), has_label(&store, Map::empty()), l) =~= Set::empty());
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(half(&store, &labels, Seq::empty(), Direction::Undirected) =~= Multiset::empty());
            lemma_no_loops(half(&store, &labels, Seq::empty(), Direction::Undirected));
            assert(half(&store, &labels, Seq::empty(), Direction::Outgoing) =~= Multiset::empty());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(Seq::empty()), Tracked(Map::tracked_empty()));
        Self::assemble(
            store,
            labels,
            (postings, columns),
            (Tally::empty(), Mark::Clean),
        )
    }

    /// The memory the graph lives in, to read: its size, say.
    #[must_use]
    pub(crate) const fn memory(&self) -> &M {
        self.store.memory()
    }

    /// Adds a node, returning its id.
    ///
    /// # Errors
    ///
    /// [`Error::NodeIdsExhausted`] when every id is taken, [`Error::OutOfMemory`] when the memory
    /// cannot grow.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r matches Ok(id) ==> id.number() == old(self).nodes() && final(self).nodes() == old(self).nodes() + 1
                && final(self).state(id) == NodeState::Live,
            r is Err ==> final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
    ))]
    pub fn add_node(&mut self) -> Result<NodeId, Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
        }
        let added = self.store.add_node();
        let id = match added {
            Ok(id) => id,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_store_unchanged(&self.store, &s0, &self.labels, self.heads@, self.spills@, &self.postings);
                    lemma_states_kept(&self.store, &s0);
                }
                return Err(e);
            }
        };
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "the store's ids fit a u32 (proved); Verus has no `u32::try_from`"
        )]
        let node = id as u32;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.store.lemma_record_len(id as int);
            assert(self.store.record_bytes(id as int)[0] == 0);
            assert(0u8 & 3u8 == 0) by (bit_vector);
            lemma_node_added(&self.store, &s0, &self.labels, self.heads@);
            lemma_states_kept(&self.store, &s0);
            let h0 = self.heads@;
            self.heads@ = h0.push(Seq::empty());
            lemma_alive_same((&self.store, &self.labels, self.heads@), (&s0, &self.labels, h0));
            assert forall|n: int| 0 <= n < s0.nodes() implies #[trigger] word_of(&self.store, n) == word_of(&s0, n) by {
                assert(tail_of(&self.store, n) == tail_of(&s0, n));
            }
            assert(tail_of(&self.store, id as int).subrange(1, 8).push(0) =~= Seq::new(8, |i: int| 0u8));
            lemma_u64_zero();
            lemma_rise_kept(&self.store, &s0, self.spills@, &self.postings);
            assert forall|n: int, i: int| is_at(self.heads@, n, i)
                implies #[trigger] self.labels.used(self.heads@[n][i].spec_key().label_of()) by {
                assert(n < h0.len());
                assert(self.heads@[n] == h0[n]);
                assert(is_at(h0, n, i));
            }
        }
        Ok(NodeId::new(node))
    }

    /// Adds `count` nodes, returning the id of the first: theirs follow it. Cheaper than as many
    /// [`Self::add_node`], it writes the node count once for each page of nodes.
    ///
    /// # Errors
    ///
    /// As [`Self::add_node`]; no node is added then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r matches Ok(first) ==> first.number() == old(self).nodes() && final(self).nodes() == old(self).nodes() + count
                && forall|v: NodeId| old(self).nodes() <= v.number() < final(self).nodes() ==> #[trigger] final(self).state(v) == NodeState::Live,
            r is Err ==> final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
    ))]
    pub(crate) fn add_nodes_inner(&mut self, count: u32) -> Result<NodeId, Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
        }
        let added = self.store.add_nodes(u64::from(count));
        let first = match added {
            Ok(first) => first,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_store_unchanged(&self.store, &s0, &self.labels, self.heads@, self.spills@, &self.postings);
                    lemma_states_kept(&self.store, &s0);
                }
                return Err(e);
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = count as nat;
            assert forall|i: int| #![trigger self.store.record_bytes(i)] #![trigger word_of(&self.store, i)] #![trigger mark_of(&self.store, i)]
                s0.nodes() <= i < self.store.nodes() implies self.store.record_bytes(i).len() == crate::store::NODE_RECORD
                && crate::record::shape_of(self.store.record_bytes(i)) == 0 && word_of(&self.store, i) == 0
                && mark_of(&self.store, i) == 0 by {
                self.store.lemma_record_len(i);
                assert(self.store.record_bytes(i)[0] == 0);
                assert(0u8 & 3u8 == 0) by (bit_vector);
                assert(tail_of(&self.store, i).subrange(1, 8).push(0) =~= Seq::new(8, |_j: int| 0u8));
                lemma_u64_zero();
            }
            lemma_nodes_added(&self.store, &s0, &self.labels, self.heads@, n);
            lemma_states_kept(&self.store, &s0);
            let h0 = self.heads@;
            self.heads@ = grown(h0, n);
            lemma_alive_same((&self.store, &self.labels, self.heads@), (&s0, &self.labels, h0));
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] word_of(&self.store, m) == word_of(&s0, m) by {
                assert(tail_of(&self.store, m) == tail_of(&s0, m));
            }
            lemma_rise_kept(&self.store, &s0, self.spills@, &self.postings);
            assert forall|m: int, i: int| is_at(self.heads@, m, i)
                implies #[trigger] self.labels.used(self.heads@[m][i].spec_key().label_of()) by {
                assert(m < h0.len());
                assert(self.heads@[m] == h0[m]);
                assert(is_at(h0, m, i));
            }
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "the store's ids fit a u32 (proved); Verus has no `u32::try_from`"
        )]
        let first = first as u32;
        Ok(NodeId::new(first))
    }

    /// Adds an edge from `source` to `target`, with a value of zeros if `label` carries values.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).edges() == old(self).edges().insert((source.number(), label, target.number(),
                Seq::new(old(self).width_of(label).size() as nat, |i: int| 0u8))),
            r is Err ==> final(self).edges() == old(self).edges(),
            final(self).keeps_nodes(old(self)),
            old(self).state(source) != NodeState::Live || old(self).state(target) != NodeState::Live ==> r is Err,
    ))]
    pub(crate) fn add_edge_inner(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
    ) -> Result<(), Error> {
        let room = [0; 16];
        let value = self.zeros(label, &room)?;
        self.add_edge_with(source, label, target, value)
    }

    /// Adds an edge from `source` to `target` carrying `value`. Its edges are as they were when
    /// it fails.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares,
    /// [`Error::UnknownNode`] when an end is not a node, [`Error::TooManyKeys`] when an end has
    /// buckets of as many keys as a node can, [`Error::BucketFull`] when a bucket can grow no more,
    /// and [`Error::OutOfMemory`] when the memory cannot grow.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).edges() == old(self).edges().insert((source.number(), label, target.number(), value@)),
            r is Err ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<(), Error>(Error::WrongWidth),
            source.number() >= old(self).nodes() || target.number() >= old(self).nodes() ==> r is Err,
            r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            r is Ok ==> final(self).label_used(label) && forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            r is Ok ==> final(self).kind_of(label) == old(self).kind_of(label),
            forall|l: Label| old(self).label_ready(l) ==> #[trigger] final(self).label_ready(l),
            final(self).keeps_nodes(old(self)),
            old(self).state(source) != NodeState::Live || old(self).state(target) != NodeState::Live ==> r is Err,
    ))]
    pub(crate) fn add_edge_with(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
    ) -> Result<(), Error> {
        self.stain();
        let mut none = Vec::new();
        let linked = self.add_link(
            (source, label, target),
            value,
            Direction::Outgoing,
            &mut none,
            Parallel::Skip,
        );
        match linked {
            Ok(_) => {
                self.count_on(link_counts(Direction::Outgoing, source, target));
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    /// Adds an undirected edge between `a` and `b` with a value of zeros.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).edges() == old(self).edges(),
            r is Ok ==> {
                let z = Seq::new(old(self).width_of(label).size() as nat, |i: int| 0u8);
                final(self).undirected() == if a == b {
                    old(self).undirected().insert((a.number(), label, b.number(), z))
                } else {
                    old(self).undirected().insert((a.number(), label, b.number(), z)).insert((b.number(), label, a.number(), z))
                }
            },
            r is Err ==> final(self).undirected() == old(self).undirected(),
            final(self).keeps_nodes(old(self)),
            old(self).state(a) != NodeState::Live || old(self).state(b) != NodeState::Live ==> r is Err,
    ))]
    pub(crate) fn add_undirected_edge_inner(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
    ) -> Result<(), Error> {
        let room = [0; 16];
        let value = self.zeros(label, &room)?;
        self.add_undirected_edge_with(a, label, b, value)
    }

    /// Adds an undirected edge between `a` and `b` carrying `value`, seen from each end (once
    /// when `a` is `b`). Its edges are as they were when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).edges() == old(self).edges(),
            r is Ok ==> final(self).undirected() == if a == b {
                old(self).undirected().insert((a.number(), label, b.number(), value@))
            } else {
                old(self).undirected().insert((a.number(), label, b.number(), value@)).insert((b.number(), label, a.number(), value@))
            },
            r is Err ==> final(self).undirected() == old(self).undirected(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<(), Error>(Error::WrongWidth),
            a.number() >= old(self).nodes() || b.number() >= old(self).nodes() ==> r is Err,
            r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            r is Ok ==> final(self).label_used(label) && forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            r is Ok ==> final(self).kind_of(label) == old(self).kind_of(label),
            forall|l: Label| old(self).label_ready(l) ==> #[trigger] final(self).label_ready(l),
            final(self).keeps_nodes(old(self)),
            old(self).state(a) != NodeState::Live || old(self).state(b) != NodeState::Live ==> r is Err,
    ))]
    pub(crate) fn add_undirected_edge_with(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        value: &[u8],
    ) -> Result<(), Error> {
        self.stain();
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
        }
        let mut none = Vec::new();
        let linked = self.add_link(
            (a, label, b),
            value,
            Direction::Undirected,
            &mut none,
            Parallel::Skip,
        );
        match linked {
            Ok(_) => {
                self.count_on(link_counts(Direction::Undirected, a, b));
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    /// A value of zeros as wide as `label`'s, out of `room`.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] if the label's values are wider than `room`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|i: int| 0 <= i < room@.len() ==> room@[i] == 0u8,
        ensures
            r matches Ok(z) ==> z@ == Seq::new(self.width_of(label).size() as nat, |i: int| 0u8),
    ))]
    fn zeros<'z>(&self, label: Label, room: &'z [u8; 16]) -> Result<&'z [u8], Error> {
        match room.get(..self.labels.width(label).len()) {
            Some(z) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(z@ =~= Seq::new(self.labels.width_of(label).size() as nat, |i: int| 0u8));
                }
                Ok(z)
            }
            None => Err(Error::WrongWidth),
        }
    }

    /// Adds an edge between `source` and `target` carrying `value`: a directed one for
    /// `Direction::Outgoing`, an undirected one for `Direction::Undirected`. Its edges are as they
    /// were when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            direction != Direction::Incoming,
        ensures
            final(self).fit(),
            final(self).tally == old(self).tally,
            r is Ok ==> final(self).linked_counts(old(self), direction, ends.0.number(), ends.2.number()),
            r is Err ==> final(self).inv(),
            r is Ok ==> final(self).census_of() == old(self).census_of(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).joined(old(self), (ends.0.number(), ends.1, ends.2.number(), value@), direction),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            value@.len() != old(self).width_of(ends.1).size() ==> r == Err::<usize, Error>(Error::WrongWidth),
            ends.0.number() >= old(self).nodes() || ends.2.number() >= old(self).nodes() ==> r is Err,
            r is Err ==> forall|l: Label| #[trigger] final(self).labels.entry_of(l) == old(self).labels.entry_of(l),
            r is Ok ==> final(self).labels.used(ends.1) && forall|l: Label| l != ends.1 ==> #[trigger] final(self).labels.entry_of(l) == old(self).labels.entry_of(l),
            r is Ok ==> final(self).labels.kind_of(ends.1) == old(self).labels.kind_of(ends.1),
            forall|l: Label| old(self).labels.ready(l) ==> #[trigger] final(self).labels.ready(l),
            final(self).keeps_nodes(old(self)),
            old(self).state(ends.0) != NodeState::Live || old(self).state(ends.2) != NodeState::Live ==> r is Err,
            r is Ok && parallel is Skip ==> final(values)@ == old(values)@,
            final(values)@.len() >= old(values)@.len(),
            final(values)@.subrange(0, old(values)@.len() as int) == old(values)@,
            parallel is Gather ==> (r matches Ok(c) ==> exists|vs: Seq<Seq<u8>>| #![trigger vs.flatten()] {
                &&& c == vs.len()
                &&& final(values)@ == old(values)@ + vs.flatten()
                &&& forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).len() == old(self).width_of(ends.1).size()
                &&& forall|v: Seq<u8>| #[trigger] vs.to_multiset().count(v)
                    == old(self).half_in(direction).count((ends.0.number(), ends.1, ends.2.number(), v))
            }),
    ))]
    #[inline]
    fn add_link(
        &mut self,
        ends: (NodeId, Label, NodeId),
        value: &[u8],
        direction: Direction,
        values: &mut Vec<u8>,
        parallel: Parallel,
    ) -> Result<usize, Error> {
        let (source, label, target) = ends;
        if value.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        let out = Key::new(label, direction);
        let into = Key::new(label, direction.opposite());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost h0 = self.heads@;
            let ghost sn = source.number() as int;
            let ghost tn = target.number() as int;
            Key::lemma_of(label, direction);
            Key::lemma_of(label, direction.opposite_of());
            NodeId::lemma_numbered(source, target);
            let ghost x = (source.number(), label, target.number(), value@);
        }
        let Some(from) = Record::read(&self.store, source.id()) else {
            return Err(Error::UnknownNode);
        };
        let Some(to) = Record::read(&self.store, target.id()) else {
            return Err(Error::UnknownNode);
        };
        if from.mark() != 0 || to.mark() != 0 {
            return Err(Self::refused(from.mark() | to.mark()));
        }
        let (found_out, found_in) =
            self.found_both((&from, &to), (source, target), label, direction)?;
        self.hint_both(found_out, found_in);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(direction));
        let gathered = self.gather(ends, (found_out, found_in), values, parallel);
        self.reach(label)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost l0 = self.labels;
            self.labels.lemma_narrow(label);
            assert(old(self).store == before.store);
            lemma_ends_kept((&s0, &before.store), &before.labels, h0, (&from, &to), ((sn, out), (tn, into)));
        }
        let ensured = self.store.ensure(PAGES_PER_EDGE);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ends_kept((&self.store, &s0), &self.labels, h0, (&from, &to), ((sn, out), (tn, into)));
            lemma_rise_same(&s0, &before.store, self.spills@, &self.postings);
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            lemma_states_kept(&self.store, &s0);
        }
        ensured?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost sa = self.store;
        }
        self.labels.use_label(&mut self.store, label);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_ends_kept((&self.store, &sa), &l0, h0, (&from, &to), ((sn, out), (tn, into)));
            lemma_label_used(&self.store, &self.labels, &l0, h0, label);
            let ghost sb = self.store;
        }
        self.insert_half((source, from), found_out, out, target, value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost sc = self.store;
            let ghost hc = self.heads@;
            if out != into || sn != tn {
                lemma_next_half(&self.store, &sb, &self.labels, (self.heads@, h0), sn, (out, into), tn);
            }
        }
        if source.id() != target.id() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(places(&self.store, tn) == places(&sb, tn));
                to.lemma_read_kept(&self.store, &sb);
            }
            self.insert_half((target, to), found_in, into, source, value);
        } else if !matches!(direction, Direction::Undirected) {
            let Some(again) = Record::read(&self.store, target.id()) else {
                return Err(Error::Corrupt);
            };
            let found = self.find_key(&again, into);
            self.insert_half((target, again), found, into, source, value);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_link_up((&s0, &l0, h0), (&sc, &sb), (&from, &to), x, direction);
            if direction == Direction::Undirected && sn != tn {
                assert(edge_of(tn, into, (source.number(), value@)) == mirror(x));
            }
            if direction == Direction::Undirected {
                lemma_pair_added(before.undirected(), x, self.undirected());
            } else {
                lemma_loops_insert(before.edges(), x);
            }
            self.lemma_census_same(&before);
        }
        Ok(gathered)
    }

    /// Applies `change` to the edge at `spot` of `bucket`, node `node`'s bucket of `key`,
    /// returning the bucket as it is after.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>, Ghost(keep): Ghost<(int, Key, Spot)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            bucket.spot_in(&old(self).store, spot, old(self).labels.width_of(key.label_of())),
            change.fits(old(self).labels.width_of(key.label_of())),
        ensures
            final(self).tally == old(self).tally,
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            sound(&final(self).store, &final(self).labels, final(self).heads@),
            final(self).scratch.ready(),
            final(self).labels == old(self).labels,
            final(self).store.id() == old(self).store.id(),
            labeled(&old(self).labels, old(self).heads@) ==> labeled(&final(self).labels, final(self).heads@),
            half(&old(self).store, &old(self).labels, old(self).heads@, key.direction_of())
                .count(edge_of(node, key, bucket.edge_in(&old(self).store, spot, old(self).labels.width_of(key.label_of())))) > 0,
            half(&final(self).store, &final(self).labels, final(self).heads@, key.direction_of())
                == swapped(half(&old(self).store, &old(self).labels, old(self).heads@, key.direction_of()),
                    edge_of(node, key, bucket.edge_in(&old(self).store, spot, old(self).labels.width_of(key.label_of()))),
                    edge_opt(node, key, change.after_of(bucket.edge_in(&old(self).store, spot, old(self).labels.width_of(key.label_of()))))),
            rest_kept(&final(self).store, &old(self).store, &old(self).labels, final(self).heads@, old(self).heads@, key.direction_of()),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
            has_key(final(self).heads@, node, key),
            key_at(final(self).heads@, node, key) == key_at(old(self).heads@, node, key),
            r == bucket_at(&final(self).store, final(self).heads@, node, key_at(final(self).heads@, node, key)),
            change matches Change::Remove(_) ==> r.edges_in(&final(self).store, old(self).labels.width_of(key.label_of())).len() + 1
                == bucket.edges_in(&old(self).store, old(self).labels.width_of(key.label_of())).len(),
            change is Remove ==> (spot.earlier_of() matches Some(s)
                ==> r.spot_in(&final(self).store, s, old(self).labels.width_of(key.label_of()))),
            change is Remove ==> r.lists(&final(self).store, spot),
            kept_spot(&final(self).store, &old(self).store, &old(self).labels, (final(self).heads@, old(self).heads@), (node, key), keep),
    ))]
    #[inline]
    fn apply(&mut self, bucket: Bucket, spot: Spot, change: Change<'_>) -> Bucket {
        let mut bucket = bucket;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost h0 = self.heads@;
            let ghost s0 = self.store;
            let ghost i = key_at(h0, node, key);
            let ghost width = self.labels.width_of(key.label_of());
            let ghost e = bucket.edge_in(&self.store, spot, width);
            self.lemma_bucket_of(node, key);
            bucket.lemma_spot(&self.store, node, spot, width);
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
        }
        match change {
            Change::Remove(width) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node));
                bucket.remove(&mut self.store, &mut self.scratch, spot, width);
                #[cfg(verus_keep_ghost)]
                proof! {
                    if let Some(s) = spot.earlier_of() {
                        assert(bucket.spot_in(&self.store, s, self.labels.width_of(key.label_of())));
                    }
                }
            }
            Change::Set(value) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(width));
                bucket.set(&mut self.store, spot, value);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_edit_edges(&self.store, &s0, &self.labels, h0, (node, i), bucket, e, change.after_of(e));
            self.heads@ = edit(h0, node, i, bucket.head_of());
            if labeled(&self.labels, h0) {
                assert forall|n: int, j: int| is_at(self.heads@, n, j)
                    implies #[trigger] self.labels.used(self.heads@[n][j].spec_key().label_of()) by {
                    assert(is_at(h0, n, j));
                    assert(self.heads@[n][j].spec_key() == h0[n][j].spec_key());
                }
            }
            lemma_key_at(&self.store, &self.labels, self.heads@, node, i);
            lemma_edit(&self.store, &s0, &self.labels, h0, node, i, bucket);
            lemma_kept_spot(&self.store, &s0, &self.labels, h0, (node, i), bucket, keep);
        }
        bucket
    }

    /// Makes sure `label`'s byte in the label table has a place, changing nothing the graph
    /// shows.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).inv(),
            final(self).tally == old(self).tally,
            final(self).heads@ == old(self).heads@,
            final(self).nodes() == old(self).nodes(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_nodes(old(self)),
            area_grown(&final(self).store, &old(self).store),
            forall|l: Label| #[trigger] final(self).labels.width_of(l) == old(self).labels.width_of(l),
            forall|l: Label| #[trigger] final(self).label_used(l) == old(self).label_used(l),
            forall|l: Label| #[trigger] final(self).labels.entry_of(l) == old(self).labels.entry_of(l),
            r is Ok ==> final(self).labels.ready(label),
            forall|l: Label| old(self).labels.ready(l) ==> #[trigger] final(self).labels.ready(l),
    ))]
    #[inline]
    fn reach(&mut self, label: Label) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        let reached = self.labels.reach(&mut self.store, label);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_relabeled((&self.store, &self.labels), (&before.store, &before.labels), self.heads@);
            assert(old(self).store == before.store);
            lemma_rise_same(&self.store, &before.store, self.spills@, &self.postings);
            lemma_states_kept(&self.store, &before.store);
        }
        reached
    }

    /// The bucket of `key` at `node`, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
        ensures
            r matches Some(b) ==> has_key(self.heads@, node.number() as int, key)
                && b == bucket_at(&self.store, self.heads@, node.number() as int, key_at(self.heads@, node.number() as int, key)),
            r is None ==> !has_key(self.heads@, node.number() as int, key),
    ))]
    fn bucket(&self, node: NodeId, key: Key) -> Option<Bucket> {
        let Some(record) = Record::read(&self.store, node.id()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if has_key(self.heads@, node.number() as int, key) {
                    let j = choose|j: int| is_at(self.heads@, node.number() as int, j) && #[trigger] self.heads@[node.number() as int][j].spec_key() == key;
                }
            }
            return None;
        };
        self.find_key(&record, key)
    }

    /// Why an edge cannot have an end that is not live, given the ends' marks or-ed:
    /// an end is deleted, or else being deleted.
    #[cold]
    const fn refused(marks: u8) -> Error {
        match NodeState::of(marks) {
            NodeState::Deleting => Error::Deleting,
            NodeState::Live | NodeState::Deleted => Error::Deleted,
        }
    }

    /// The bucket of `key` at `record`'s node, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
            record.read_from(&self.store),
        ensures
            r matches Some(b) ==> has_key(self.heads@, record.node_of(), key)
                && b == bucket_at(&self.store, self.heads@, record.node_of(), key_at(self.heads@, record.node_of(), key)),
            r is None ==> !has_key(self.heads@, record.node_of(), key),
    ))]
    #[inline]
    fn find_key(&self, record: &Record, key: Key) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = record.node_of();
            record.lemma_node(&self.store);
            assert(node_ok(&self.store, &self.labels, self.heads@, n));
            record.lemma_heads(&self.store, &self.labels, self.heads@[n]);
            lemma_ranked(&self.store, &self.labels, n, self.heads@[n]);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.heads@[record.node_of()]));
        let found = record.find(&self.store, key);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = record.node_of();
            let heads = self.heads@;
            let store = &self.store;
            match found {
                Some(b) => {
                    let i = choose|i: int| 0 <= i < heads[n].len() && places(store, n)[i] == b.place_of() && heads[n][i] == b.head_of();
                    b.lemma_parts();
                    lemma_key_at(store, &self.labels, heads, n, i);
                }
                None => {
                    if has_key(heads, n, key) {
                        let j = key_at(heads, n, key);
                        Bucket::lemma_of(places(store, n)[j], heads[n][j]);
                        assert(record.names(store, places(store, n)[j]));
                        assert(held(store, n, bucket_at(store, heads, n, j)));
                    }
                }
            }
        }
        found
    }

    /// Whether `found`, node `n`'s bucket of `key` if any, can take no edge more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            sound(&self.store, &self.labels, self.heads@),
            found matches Some(b) ==> has_key(self.heads@, n, key)
                && b == bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key)),
        ensures
            r == (found matches Some(b) && !b.roomy_in(&self.store)),
    ))]
    fn full(&self, found: Option<Bucket>) -> bool {
        match found {
            Some(b) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    self.lemma_bucket_of(n, key);
                    let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(width));
                let room = b.has_room(&self.store);
                !room
            }
            None => false,
        }
    }

    /// Hints the memory at `node`'s record. Changing an edge works on one end and then looks
    /// for the other; hinted first, the other end's record is fetched meanwhile.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
    ))]
    #[inline]
    pub(super) fn hint_record(&self, node: NodeId) {
        // Asked first, a memory that takes no hints has all of this compiled away.
        if matches!(self.store.prefetch(0), Prefetch::Hinted) {
            let id = u64::from(node.id());
            if id < self.store.node_count() {
                let _hinted = self.store.prefetch(self.store.record_at(id));
            }
        }
    }

    /// Hints the memory at the two buckets an edge's halves go into, so that both are fetched
    /// while the first is worked on.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
    ))]
    #[inline]
    fn hint_both(&self, found_out: Option<Bucket>, found_in: Option<Bucket>) {
        if let Some(bucket) = found_in {
            bucket.hint(&self.store);
        }
        if let Some(bucket) = found_out {
            bucket.hint(&self.store);
        }
    }

    /// The buckets of `label` at `ends.0` in `direction` and at `ends.1` the other way, whose
    /// records are `records`, if there are: each with room for an edge more, and the nodes with
    /// room for those missing (one bucket for an undirected self-loop).
    ///
    /// # Errors
    ///
    /// [`Error::TooManyKeys`] when an end lacks room for a bucket more, [`Error::BucketFull`] when
    /// a bucket can take no edge more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
            records.0.read_from(&self.store),
            records.1.read_from(&self.store),
            records.0.node_of() == ends.0.number(),
            records.1.node_of() == ends.1.number(),
        ensures
            r matches Ok(found) ==> {
                &&& self.found_ok(ends.0.number() as int, Key::of(label, direction), found.0)
                &&& self.found_ok(ends.1.number() as int, Key::of(label, direction.opposite_of()), found.1)
                &&& ends.0 == ends.1 && direction != Direction::Undirected
                    ==> lacking(found.0) + lacking(found.1) <= room_of(self.store.record_bytes(ends.0.number() as int))
                &&& ends.0 == ends.1 && direction == Direction::Undirected
                    ==> lacking(found.0) <= room_of(self.store.record_bytes(ends.0.number() as int))
                &&& ends.0 != ends.1 ==> lacking(found.0) <= room_of(self.store.record_bytes(ends.0.number() as int))
                    && lacking(found.1) <= room_of(self.store.record_bytes(ends.1.number() as int))
            },
    ))]
    fn found_both(
        &self,
        records: (&Record, &Record),
        ends: (NodeId, NodeId),
        label: Label,
        direction: Direction,
    ) -> Result<(Option<Bucket>, Option<Bucket>), Error> {
        let (out, into) = (
            Key::new(label, direction),
            Key::new(label, direction.opposite()),
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost h0 = self.heads@;
            let ghost sn = ends.0.number() as int;
            let ghost tn = ends.1.number() as int;
            Key::lemma_of(label, direction);
            Key::lemma_of(label, direction.opposite_of());
            records.0.lemma_node(&self.store);
            records.1.lemma_node(&self.store);
            NodeId::lemma_numbered(ends.0, ends.1);
        }
        let loop_edge = ends.0.id() == ends.1.id();
        let found_out = self.find_key(records.0, out);
        let found_in = if loop_edge {
            self.find_key(records.0, into)
        } else {
            self.find_key(records.1, into)
        };
        let lack_out: usize = match found_out {
            Some(_) => 0,
            None => 1,
        };
        // An undirected self-loop has one half, in the bucket `found_out` names.
        let lone = loop_edge && matches!(direction, Direction::Undirected);
        let lack_in: usize = match found_in {
            Some(_) => 0,
            None if lone => 0,
            None => 1,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(node_ok(&self.store, &self.labels, h0, sn));
            assert(node_ok(&self.store, &self.labels, h0, tn));
            records.0.lemma_room(&self.store);
            records.1.lemma_room(&self.store);
        }
        let room = if loop_edge {
            records.0.has_room_for(lack_out + lack_in)
        } else {
            records.0.has_room_for(lack_out) && records.1.has_room_for(lack_in)
        };
        if !room {
            return Err(Error::TooManyKeys);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(sn), Ghost(out));
        let full_out = self.full(found_out);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(tn), Ghost(into));
        let full_in = self.full(found_in);
        if full_out || full_in {
            return Err(Error::BucketFull);
        }
        Ok((found_out, found_in))
    }

    /// Inserts one half of an edge: `other` into the bucket of `key` at node `at.0`, whose record
    /// is `at.1`, `found` there or made.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            old(self).label_used(key.label_of()),
            at.1.read_from(&old(self).store),
            at.1.node_of() == at.0.number(),
            found matches Some(b) ==> has_key(old(self).heads@, at.1.node_of(), key)
                && b == bucket_at(&old(self).store, old(self).heads@, at.1.node_of(), key_at(old(self).heads@, at.1.node_of(), key))
                && b.roomy_in(&old(self).store),
            found is None ==> !has_key(old(self).heads@, at.1.node_of(), key)
                && room_of(old(self).store.record_bytes(at.1.node_of())) >= 1,
            value@.len() == old(self).labels.width_of(key.label_of()).size(),
            old(self).store.spare() >= 9,
        ensures
            final(self).put_half(old(self), at.1.node_of(), key, (other.number(), value@)),
            final(self).tally == old(self).tally,
            final(self).store.spare() + 9 >= old(self).store.spare(),
            room_of(final(self).store.record_bytes(at.1.node_of())) + lacking(found)
                >= room_of(old(self).store.record_bytes(at.1.node_of())),
            found is Some ==> final(self).heads@[at.1.node_of()].len() == old(self).heads@[at.1.node_of()].len(),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn insert_half(
        &mut self,
        at: (NodeId, Record),
        found: Option<Bucket>,
        key: Key,
        other: NodeId,
        value: &[u8],
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = at.1.node_of();
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            at.1.lemma_node(&s0);
            at.1.lemma_room(&s0);
            assert(node_ok(&s0, &self.labels, h0, n));
            self.labels.lemma_narrow(key.label_of());
            let ghost mut relaid = false;
        }
        let mut bucket = if let Some(b) = found {
            let width = self.labels.width(key.label());
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_bucket_of(n, key);
            }
            if let Some(size) = b.widening(width) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost j = key_at(h0, n, key);
                    assert(crate::record::entry_ok(&s0, &self.labels, n, h0[n], j));
                    Bucket::lemma_of(places(&s0, n)[j], h0[n][j]);
                    crate::bucket::lemma_fitted(b.head_of(), b.place_of().slot_of());
                    b.head_of().lemma_laid_full(b.place_of().slot_of(), width);
                }
                let mut record = at.1;
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(h0[n]), Ghost(j));
                let wide = record.widen(&mut self.store, &self.labels, &b, size);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(is_at(h0, n, j));
                    let later = lemma_widened(&self.store, &s0, &self.labels, h0, (n, j), key, wide);
                    self.heads@ = h0.update(n, later);
                    relaid = true;
                }
                wide
            } else {
                b
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < h0[n].len() implies #[trigger] h0[n][i].spec_key() != key by {
                    assert(is_at(h0, n, i));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(h0[n]));
            let made = at.1.make(&mut self.store, &self.labels, key, 1);
            let Some(b) = made else {
                return;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let put = choose|put: (Seq<Head>, int)| #[trigger] made_as(&self.store, &s0, &self.labels, n, h0[n], b, put);
                lemma_made(&self.store, &s0, &self.labels, h0, n, b, put);
                self.heads@ = h0.update(n, put.0);
                lemma_key_at(&self.store, &self.labels, self.heads@, n, put.1);
            }
            b
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
            let ghost i = key_at(h1, n, key);
            let ghost width = width_at(&self.labels, h1, n, i);
            self.lemma_bucket_of(n, key);
        }
        let edges_were = bucket.edges_at();
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(width));
        bucket.insert(&mut self.store, &mut self.scratch, other.id(), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_took(&self.store, &s1, &self.labels, h1, (n, i), bucket, (other.number(), value@));
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {
                assert(mark_of(&s1, m) == mark_of(&s0, m) && tail_of(&s1, m) == tail_of(&s0, m));
            }
            self.heads@ = edit(h1, n, i, bucket.head_of());
            if found is None || relaid {
                lemma_stays_then((&s0, &s1, &self.store), (h0, h1, self.heads@), n, key);
            }
            lemma_regrown_kept(&self.store, &s1, &self.labels, h1, (n, i), bucket);
            assert(h1[n][i].spec_key() == key);
            assert forall|o: Direction| o != key.direction_of()
                implies #[trigger] half(&self.store, &self.labels, self.heads@, o) == half(&s0, &self.labels, h0, o) by {
                assert(half(&s1, &self.labels, h1, o) == half(&s0, &self.labels, h0, o));
            }
            assert(forall|m: int| 0 <= m < h0.len() && m != n ==> #[trigger] places(&self.store, m) == places(&s0, m) && self.store.record_bytes(m) == s0.record_bytes(m));
            Self::lemma_put_half(self, old(self), n, key, (other.number(), value@));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(key), Ghost(*old(self)), Ghost((other.number(), value@)));
        self.pair_heads(at.0, &bucket, edges_were);
    }
}

mod bulk;
mod count;
#[cfg(verus_keep_ghost)]
mod kept;
#[cfg(verus_keep_ghost)]
pub use adjacency::ascending;
#[cfg(verus_keep_ghost)]
pub use count::{looped, loops, pairs};
#[cfg(verus_keep_ghost)]
pub use remove::{between, none_at, shrunk_at, unjoined, without};
mod adjacency;
pub use adjacency::LabelEdges;
#[cfg(verus_keep_ghost)]
pub use adjacency::labels_of;
#[cfg(verus_keep_ghost)]
mod model;
mod nodes;
mod remove;
mod single;
#[cfg(test)]
mod tests;
mod typed;
// The typed layer: the proofs cover it but for the closures the README lists.
mod valued;
pub use valued::low_level;
#[cfg(feature = "petgraph")]
pub use valued::petgraph;
#[cfg(verus_keep_ghost)]
pub use valued::within;
pub use valued::{EdgeLabel, Property, Value};
