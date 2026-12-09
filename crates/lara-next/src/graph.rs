//! The graph: nodes, and labeled edges kept in buckets sorted by their other end.

use crate::bucket::read;
use crate::bucket::{BUFFER, Bucket, PAGES_PER_EDGE, Scratch, Spot, Want};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Head, Held, numbers, ordered, targets};
use crate::edge::{Direction, Key, Label, NodeId, Width};
use crate::error::{Error, OpenError};
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::labels::area_grown;
use crate::neighbors::Neighbors;
use crate::node::NodeState;
use crate::node::postings::Postings;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{
    contents, held, lemma_place, lemma_ranked, made_as, places, room_of, same_front, tidy,
};
#[cfg(verus_keep_ghost)]
use crate::store::le::lemma_u64_zero;
use crate::store::{NODE_RECORD, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{Saved, Span, view};
use alloc::vec;
use alloc::vec::Vec;
use core::cell::Cell;
#[cfg(verus_keep_ghost)]
use indexed::*;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use model::*;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A labeled multigraph on one memory.
///
/// Every edge is kept twice, as an out-edge of its source and an in-edge of its target, each in
/// the bucket of its node, label and direction, sorted by the other end. Parallel edges are a
/// multiset: removing an edge removes one of them. Edges have no ids or positions; a caller that
/// tells parallel edges apart keeps that apart (a key-value store, or a discriminator at the start
/// of the edge's value).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub struct Graph<M: Memory> {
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
}

/// Pages a read moves leaves through, taken while a read runs.
///
/// Opaque to the proofs, which nothing they check reads: a read only borrows it as room.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
struct Buffer(Cell<Vec<u8>>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Buffer {
    /// A buffer with room for a read, made up front so that no read allocates it.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn new() -> Self {
        Self(Cell::new(vec![0; BUFFER]))
    }

    /// The buffer's room, leaving it empty until [`Self::put`] returns it.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn take(&self) -> Vec<u8> {
        self.0.take()
    }

    /// Returns the room [`Self::take`] took.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn put(&self, buffer: Vec<u8>) {
        self.0.set(buffer);
    }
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

/// Out-buckets this small are searched without reading the target's record.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SMALL_SIDE: u32 = 32;

impl<M: Memory> Graph<M> {
    /// The width of `label`'s values.
    #[must_use]
    pub fn width(&self, label: Label) -> Width {
        self.labels.width(label)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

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
}

impl<M> Kept<M> {
    /// The graph saved it when it gave back `memory`, which holds what it held then.
    pub closed spec fn holds(self, memory: &M) -> bool {
        &&& self.saved.holds(view(memory))
        &&& self.saved.was(&self.store)
        &&& whole(&self.store, &self.labels, self.heads)
        &&& self.labels.stored_in(&self.store)
        &&& self.tokens == self.labels.tokens()
        &&& labels_rise(&self.store, self.spills)
        &&& indexed(&self.store, self.spills, &self.postings)
        &&& self.store.aside_root() == self.postings.root_of()
        &&& self.index == self.postings.parts()
    }

    /// How many nodes the graph had.
    pub closed spec fn nodes(self) -> nat {
        self.store.nodes()
    }

    /// The graph's edges.
    pub closed spec fn edges(self) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        half(&self.store, &self.labels, self.heads, Direction::Out)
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
        &&& self.shaped()
        &&& indexed(&self.store, self.spills@, &self.postings)
    }

    /// The graph is right but maybe for its label postings.
    pub(crate) closed spec fn shaped(&self) -> bool {
        &&& whole(&self.store, &self.labels, self.heads@)
        &&& self.labels.at(self.store.id())
        &&& self.scratch.ready()
        &&& labels_rise(&self.store, self.spills@)
    }

    /// The edges, as often as each was added and not removed: source, label, target and value.
    pub closed spec fn edges(&self) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        half(&self.store, &self.labels, self.heads@, Direction::Out)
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

    /// The edges of direction `d`: the undirected ones for `Undirected`, else the directed ones.
    spec fn half_in(&self, d: Direction) -> Multiset<(u32, Label, u32, Seq<u8>)> {
        if d == Direction::Undirected {
            self.undirected()
        } else {
            self.edges()
        }
    }

    /// There is an edge of `label` from `source` to `target` among those of direction `d`.
    spec fn linked_in(&self, source: NodeId, label: Label, target: NodeId, d: Direction) -> bool {
        if d == Direction::Undirected {
            self.joins(source, label, target)
        } else {
            self.linked(source, label, target)
        }
    }

    /// `self` is `before` with `e` put in node `n`'s bucket of `key`: the rest of the store,
    /// the labels and the node records as they were.
    spec fn joined(&self, before: &Self, x: (u32, Label, u32, Seq<u8>), d: Direction) -> bool {
        if d == Direction::Undirected {
            &&& self.edges() == before.edges()
            &&& self.undirected() == paired(before.undirected(), x)
        } else {
            &&& self.edges() == before.edges().insert(x)
            &&& self.undirected() == before.undirected()
        }
    }

    /// `self` is `before` with edge `x` of direction `d` changed as `change` does.
    spec fn edited(&self, before: &Self, x: (u32, Label, u32, Seq<u8>), change: Change<'_>, d: Direction) -> bool {
        if d == Direction::Undirected {
            &&& self.edges() == before.edges()
            &&& self.undirected() == reswapped(before.undirected(), x, change.after(x))
        } else {
            &&& self.edges() == swapped(before.edges(), x, change.after(x))
            &&& self.undirected() == before.undirected()
        }
    }

    /// The graph, `was` with edge `x` added in direction `d` between the nodes of records `ends`,
    /// whose marks are 0, keeps them live and its labels right.
    proof fn lemma_link_up(&self, was: (&Store<M>, &Labels, Seq<Seq<Head>>), mids: (&Store<M>, &Store<M>), ends: (&Record, &Record), x: (u32, Label, u32, Seq<u8>), d: Direction)
        requires
            whole(was.0, was.1, was.2),
            labels_rise(was.0, self.spills@),
            self.store.id() == was.0.id(),
            self.store.nodes() == was.0.nodes(),
            marks_kept(&self.store, mids.0),
            marks_kept(mids.0, mids.1),
            marks_kept(mids.1, was.0),
            mids.0.nodes() == was.0.nodes(),
            mids.1.nodes() == was.0.nodes(),
            ends.0.read_from(was.0),
            ends.1.read_from(was.0),
            ends.0.mark_spec() == 0,
            ends.1.mark_spec() == 0,
            ends.0.node_of() == x.0,
            ends.1.node_of() == x.2,
            x.0 < was.0.nodes(),
            x.2 < was.0.nodes(),
        ensures
            d != Direction::Undirected ==> alive(&self.store, half(was.0, was.1, was.2, Direction::Out).insert(x))
                && undirected_ok(&self.store, half(was.0, was.1, was.2, Direction::Undirected)),
            d == Direction::Undirected ==> alive(&self.store, half(was.0, was.1, was.2, Direction::Out))
                && undirected_ok(&self.store, paired(half(was.0, was.1, was.2, Direction::Undirected), x)),
            labels_rise(&self.store, self.spills@),
            indexed(was.0, self.spills@, &self.postings) ==> indexed(&self.store, self.spills@, &self.postings),
            mark_of(was.0, x.0 as int) == 0,
            mark_of(was.0, x.2 as int) == 0,
    {
        assert forall|m: int| 0 <= m < was.0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(was.0, m) && tail_of(&self.store, m) == tail_of(was.0, m) by {
            assert(mark_of(mids.1, m) == mark_of(was.0, m) && tail_of(mids.1, m) == tail_of(was.0, m));
            assert(mark_of(mids.0, m) == mark_of(mids.1, m) && tail_of(mids.0, m) == tail_of(mids.1, m));
        }
        ends.0.lemma_mark(was.0);
        ends.1.lemma_mark(was.0);
        lemma_link_added(&self.store, was.0, was.1, was.2, x, d);
        lemma_rise_same(&self.store, was.0, self.spills@, &self.postings);
    }

    /// The graph is right again once edge `x` of direction `d` became `y`, if any, in each half
    /// that holds it.
    proof fn lemma_edited(&self, before: &Self, x: (u32, Label, u32, Seq<u8>), y: Option<(u32, Label, u32, Seq<u8>)>, d: Direction)
        requires
            before.inv(),
            self.labels == before.labels,
            self.spills == before.spills,
            self.postings == before.postings,
            self.store.id() == before.store.id(),
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            labeled(&self.labels, self.heads@),
            marks_kept(&self.store, &before.store),
            self.store.nodes() == before.store.nodes(),
            half(&before.store, &before.labels, before.heads@, d).count(x) > 0,
            y matches Some(e) ==> e.0 == x.0 && e.1 == x.1 && e.2 == x.2,
            d == Direction::Undirected ==> {
                &&& half(&self.store, &self.labels, self.heads@, d) == reswapped(half(&before.store, &before.labels, before.heads@, d), x, y)
                &&& half(&self.store, &self.labels, self.heads@, Direction::Out) == half(&before.store, &before.labels, before.heads@, Direction::Out)
                &&& half(&self.store, &self.labels, self.heads@, Direction::In) == half(&before.store, &before.labels, before.heads@, Direction::In)
            },
            d != Direction::Undirected ==> {
                &&& half(&self.store, &self.labels, self.heads@, Direction::Out) == swapped(half(&before.store, &before.labels, before.heads@, Direction::Out), x, y)
                &&& half(&self.store, &self.labels, self.heads@, Direction::In) == swapped(half(&before.store, &before.labels, before.heads@, Direction::In), x, y)
                &&& half(&self.store, &self.labels, self.heads@, Direction::Undirected) == half(&before.store, &before.labels, before.heads@, Direction::Undirected)
            },
        ensures
            self.inv(),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
            d == Direction::Undirected ==> self.edges() == before.edges()
                && self.undirected() == reswapped(before.undirected(), x, y),
            d != Direction::Undirected ==> self.edges() == swapped(before.edges(), x, y)
                && self.undirected() == before.undirected(),
    {
        let s0 = before.store;
        let h0 = before.heads@;
        let u = Direction::Undirected;
        if d == u {
            lemma_ends_same(before.edges());
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            lemma_reswapped(&self.store, &s0, before.undirected(), x, y);
        } else {
            lemma_ends_swapped(before.edges(), x, y);
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            lemma_undirected_kept(&self.store, &s0, before.undirected());
        }
        lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
        }
    }

    spec fn put_half(&self, before: &Self, n: int, key: Key, e: (u32, Seq<u8>)) -> bool {
        &&& self.spills == before.spills
        &&& self.postings == before.postings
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

    /// The node and key of a bucket [`Self::smaller_side`] gave.
    spec fn side_of(&self, ends: (NodeId, Label, NodeId), d: Direction, b: Bucket, other: NodeId) -> (int, Key) {
        if has_key(self.heads@, ends.0.number() as int, Key::of(ends.1, d))
            && b == bucket_at(&self.store, self.heads@, ends.0.number() as int,
                key_at(self.heads@, ends.0.number() as int, Key::of(ends.1, d)))
            && other.number() == ends.2.number() {
            (ends.0.number() as int, Key::of(ends.1, d))
        } else {
            (ends.2.number() as int, Key::of(ends.1, d.opposite_of()))
        }
    }

    /// A bucket [`Self::smaller_side`] gave is right, of the label, at the source and looking for
    /// the target or at the target and looking for the source.
    proof fn lemma_side(&self, ends: (NodeId, Label, NodeId), d: Direction, b: Bucket, other: NodeId)
        requires
            sound(&self.store, &self.labels, self.heads@),
            on_side(&self.store, self.heads@, (ends.0.number() as int, ends.2.number() as int),
                (Key::of(ends.1, d), Key::of(ends.1, d.opposite_of())), b, other.number() as int),
        ensures
            ({
                let n = self.side_of(ends, d, b, other).0;
                let key = self.side_of(ends, d, b, other).1;
                let j = key_at(self.heads@, n, key);
                &&& has_key(self.heads@, n, key)
                &&& is_at(self.heads@, n, j)
                &&& b == bucket_at(&self.store, self.heads@, n, j)
                &&& b.ok(&self.store, n, width_at(&self.labels, self.heads@, n, j))
                &&& width_at(&self.labels, self.heads@, n, j) == self.labels.width_of(ends.1)
                &&& self.store.wf()
                &&& key == Key::of(ends.1, d) && n == ends.0.number() as int && other.number() == ends.2.number()
                    || key == Key::of(ends.1, d.opposite_of()) && n == ends.2.number() as int && other.number() == ends.0.number()
            }),
    {
        let n = self.side_of(ends, d, b, other).0;
        let key = self.side_of(ends, d, b, other).1;
        let j = key_at(self.heads@, n, key);
        assert(is_at(self.heads@, n, j) && self.heads@[n][j].spec_key() == key);
        assert(node_ok(&self.store, &self.labels, self.heads@, n));
        Key::lemma_of(ends.1, d);
        Key::lemma_of(ends.1, d.opposite_of());
    }

    /// What the bucket of `key` at node `n`, if it has one, is: right, of the key, and of its
    /// label's width.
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
    {
        let j = key_at(self.heads@, n, key);
        assert(is_at(self.heads@, n, j) && self.heads@[n][j].spec_key() == key);
        assert(node_ok(&self.store, &self.labels, self.heads@, n));
        assert(crate::record::entry_ok(&self.store, &self.labels, n, self.heads@[n], j));
        lemma_place(&self.store, &self.labels, n, self.heads@[n], j);
        let b = bucket_at(&self.store, self.heads@, n, j);
        Bucket::lemma_of(places(&self.store, n)[j], self.heads@[n][j]);
        b.lemma_stored(&self.store, n);
    }

    /// An edge of direction `d` is the graph's when the bucket of its label in `d` at its first
    /// end holds it, and when the one the other way at its other end does.
    proof fn lemma_linked(&self, ends: (NodeId, Label, NodeId), v: Seq<u8>, d: Direction)
        requires
            self.inv(),
            d != Direction::In,
        ensures
            self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0 <==> holds_at(&self.store, &self.labels, self.heads@,
                ends.0.number() as int, Key::of(ends.1, d), (ends.2.number(), v)),
            self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0 <==> holds_at(&self.store, &self.labels, self.heads@,
                ends.2.number() as int, Key::of(ends.1, d.opposite_of()), (ends.0.number(), v)),
    {
        lemma_edge_in(&self.store, &self.labels, self.heads@, (ends.0.number(), ends.1, ends.2.number(), v), d);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The graph a memory holds: one that [`Self::into_memory`] gave back, unchanged since.
    ///
    /// That is the precondition: the proofs take back what the graph saved of itself. Unproved
    /// callers, such as a canister reopening its stable memory after an upgrade, take it on
    /// trust; the header is still checked, cheaply, so that a memory holding something else is
    /// refused.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`] when the memory does not hold one, [`OpenError::Corrupt`] when its
    /// header is inconsistent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(kept): Tracked<Kept<M>>
        requires
            kept.holds(&memory),
        ensures
            r matches Ok(g) ==> g.inv() && g.nodes() == kept.nodes() && g.edges() == kept.edges()
                && (forall|l: Label| #[trigger] g.width_of(l) == kept.width_of(l))
                && forall|n: NodeId| n.number() < kept.nodes() ==> #[trigger] g.state(n) == kept.state(n),
    ))]
    pub fn open(memory: M) -> Result<Self, OpenError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = kept.store;
            let ghost was = kept.labels;
            let ghost heads = kept.heads;
            let ghost kept_postings = kept.postings;
            let tracked Kept { saved, tokens, spills, index, .. } = kept;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(saved), Ghost(before));
        let store = Store::open(memory)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            was.lemma_stored(&store, &before);
        }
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
        }
        let root = store.read_aside_root();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(index));
        let postings = Postings::load(root);
        #[cfg(verus_keep_ghost)]
        proof! {
            postings.lemma_same_parts(&kept_postings, &store);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads), Tracked(spills));
        let graph = Self::assemble(store, labels, postings);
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
            r.postings == postings,
            r.scratch.ready(),
    ))]
    fn assemble(store: Store<M>, labels: Labels, postings: Postings) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {heads: Ghost(heads), spills: Tracked(spills)}
        Self {
            store,
            labels,
            scratch: Scratch::new(),
            buffer: Buffer::new(),
            postings,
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
            kept@.nodes() == self.nodes(),
            kept@.edges() == self.edges(),
            forall|l: Label| #[trigger] kept@.width_of(l) == self.width_of(l),
            forall|n: NodeId| n.number() < self.nodes() ==> #[trigger] kept@.state(n) == self.state(n),
    ))]
    pub fn into_memory(self) -> M {
        #[cfg(verus_keep_ghost)]
        let Self {
            mut store,
            labels,
            heads,
            spills,
            postings,
            ..
        } = self;
        #[cfg(not(verus_keep_ghost))]
        let Self {
            mut store,
            labels,
            postings,
            ..
        } = self;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = store;
        }
        labels.save(&mut store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_store_kept(&store, &s0, &labels, heads@);
            lemma_alive_same((&store, &labels, heads@), (&s0, &labels, heads@));
            lemma_rise_same(&store, &s0, spills@, &postings);
            let ghost s1 = store;
        }
        store.write_aside_root(postings.root());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_room(&store, &s1, &labels, heads@, spills@);
            lemma_rise_same(&store, &s1, spills@, &postings);
            labels.lemma_stored(&store, &s1);
            let ghost snapshot = store;
            let ghost table = labels;
            let ghost index_view = postings;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(index)))]
        let () = postings.release();
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(tokens)))]
        let () = labels.release();
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(saved)))]
        let memory = store.into_memory();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked kept = Kept {
                saved, store: snapshot, labels: table, heads: heads@, tokens, spills: spills.get(), postings: index_view, index,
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
    pub fn new(memory: M) -> Result<Self, Error> {
        let mut store = Store::format(memory)?;
        let labels = Labels::format(&mut store);
        let postings = Postings::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            postings.lemma_none(&store);
            assert forall|l: int| 0 <= l < 65536 implies #[trigger] postings.spec_count(l) as int
                == with_label(store.nodes(), has_label(&store, Map::empty()), l).len() by {
                assert(with_label(store.nodes(), has_label(&store, Map::empty()), l) =~= Set::empty());
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(Seq::empty()), Tracked(Map::tracked_empty()));
        let graph = Self::assemble(store, labels, postings);
        Ok(graph)
    }

    /// How many nodes there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.nodes(),
    ))]
    #[must_use]
    pub const fn node_count(&self) -> u64 {
        self.store.node_count()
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
                    lemma_store_kept(&self.store, &s0, &self.labels, self.heads@);
                    lemma_alive_same((&self.store, &self.labels, self.heads@), (&s0, &self.labels, self.heads@));
                    lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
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
        let at = self.store.record_at(id);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(id));
        self.store.write_record(at, 0, &[0; NODE_RECORD]);
        #[cfg(verus_keep_ghost)]
        proof! {
            s1.lemma_record_len(id as int);
            self.store.lemma_record_len(id as int);
            assert(self.store.record_bytes(id as int)[0] == 0);
            assert(0u8 & 3u8 == 0) by (bit_vector);
            lemma_node_added(&self.store, &s0, &self.labels, self.heads@);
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
    pub fn add_edge(&mut self, source: NodeId, label: Label, target: NodeId) -> Result<(), Error> {
        let zeros = [0; 16];
        let width = self.labels.width(label).len();
        match zeros.get(..width) {
            Some(value) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(value@ =~= Seq::new(self.labels.width_of(label).size() as nat, |i: int| 0u8));
                }
                self.add_edge_with(source, label, target, value)
            }
            None => Err(Error::WrongWidth),
        }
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
            final(self).keeps_nodes(old(self)),
            old(self).state(source) != NodeState::Live || old(self).state(target) != NodeState::Live ==> r is Err,
    ))]
    pub fn add_edge_with(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
    ) -> Result<(), Error> {
        self.add_link(source, label, target, value, Direction::Out)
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
    pub fn add_undirected_edge(&mut self, a: NodeId, label: Label, b: NodeId) -> Result<(), Error> {
        let zeros = [0; 16];
        let width = self.labels.width(label).len();
        match zeros.get(..width) {
            Some(value) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(value@ =~= Seq::new(self.labels.width_of(label).size() as nat, |i: int| 0u8));
                }
                self.add_undirected_edge_with(a, label, b, value)
            }
            None => Err(Error::WrongWidth),
        }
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
            final(self).keeps_nodes(old(self)),
            old(self).state(a) != NodeState::Live || old(self).state(b) != NodeState::Live ==> r is Err,
    ))]
    pub fn add_undirected_edge_with(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        value: &[u8],
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
        }
        self.add_link(a, label, b, value, Direction::Undirected)
    }

    /// Adds an edge between `source` and `target` carrying `value`: a directed one for
    /// `Direction::Out`, an undirected one for `Direction::Undirected`. Its edges are as they
    /// were when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            direction != Direction::In,
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).joined(old(self), (source.number(), label, target.number(), value@), direction),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<(), Error>(Error::WrongWidth),
            source.number() >= old(self).nodes() || target.number() >= old(self).nodes() ==> r is Err,
            final(self).keeps_nodes(old(self)),
            old(self).state(source) != NodeState::Live || old(self).state(target) != NodeState::Live ==> r is Err,
    ))]
    #[inline]
    fn add_link(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
        direction: Direction,
    ) -> Result<(), Error> {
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
        let Some(from) = Record::read(&self.store, source.index()) else {
            return Err(Error::UnknownNode);
        };
        let Some(to) = Record::read(&self.store, target.index()) else {
            return Err(Error::UnknownNode);
        };
        if from.mark() != 0 || to.mark() != 0 {
            return Err(Self::refused(from.mark() | to.mark()));
        }
        let (found_out, found_in) =
            self.found_both((&from, &to), (source, target), label, direction)?;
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
        }
        ensured?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost sa = self.store;
        }
        self.labels.use_label(&mut self.store, label);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ends_kept((&self.store, &sa), &l0, h0, (&from, &to), ((sn, out), (tn, into)));
            lemma_label_used(&self.store, &self.labels, &l0, h0, label);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost sb = self.store;
        }
        self.insert_half(from, found_out, out, target, value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost sc = self.store;
            let ghost hc = self.heads@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if out != into || sn != tn {
                lemma_next_half(&self.store, &sb, &self.labels, (self.heads@, h0), sn, (out, into), tn);
            }
        }
        if source.index() == target.index() {
            if matches!(direction, Direction::Undirected) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_link_up((&s0, &l0, h0), (&sb, &sb), (&from, &to), x, direction);
                }
                return Ok(());
            }
            let Some(again) = Record::read(&self.store, target.index()) else {
                return Err(Error::Corrupt);
            };
            let found = self.find_key(&again, into);
            self.insert_half(again, found, into, source, value);
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(places(&self.store, tn) == places(&sb, tn));
                to.lemma_read_kept(&self.store, &sb);
            }
            self.insert_half(to, found_in, into, source, value);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_link_up((&s0, &l0, h0), (&sc, &sb), (&from, &to), x, direction);
            if direction == Direction::Undirected {
                assert(edge_of(tn, into, (source.number(), value@)) == mirror(x));
            }
        }
        Ok(())
    }

    /// Whether there is an edge from `source` to `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.linked(source, label, target),
    ))]
    #[must_use]
    pub fn contains_edge(&self, source: NodeId, label: Label, target: NodeId) -> bool {
        self.contains_in(source, label, target, Direction::Out)
    }

    /// Whether there is an undirected edge between `a` and `b`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.joins(a, label, b),
    ))]
    #[must_use]
    pub fn contains_undirected_edge(&self, a: NodeId, label: Label, b: NodeId) -> bool {
        self.contains_in(a, label, b, Direction::Undirected)
    }

    /// Whether there is an edge from `source` to `target` among those of direction `d`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            d != Direction::In,
        ensures
            r == self.linked_in(source, label, target, d),
    ))]
    #[inline]
    fn contains_in(&self, source: NodeId, label: Label, target: NodeId, d: Direction) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ends = (source, label, target);
            let ghost t = target.number();
        }
        match self.smaller_side(source, label, target, d) {
            Some((bucket, other)) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost n = self.side_of(ends, d, bucket, other).0;
                    let ghost key = self.side_of(ends, d, bucket, other).1;
                    let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                    self.lemma_side(ends, d, bucket, other);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(width));
                let found = bucket.contains(&self.store, other.index());
                #[cfg(verus_keep_ghost)]
                proof! {
                    let es = bucket.edges_in(&self.store, width);
                    if found {
                        let k = choose|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == other.number();
                        self.lemma_linked(ends, es[k].1, d);
                        assert(es[k] == (other.number(), es[k].1));
                        assert(self.half_in(d).count((source.number(), label, t, es[k].1)) > 0);
                    }
                    if self.linked_in(source, label, target, d) {
                        let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                        self.lemma_linked(ends, v, d);
                        let k = choose|k: int| 0 <= k < es.len() && es[k] == (other.number(), v);
                        assert(es[k].0 == other.number());
                    }
                }
                found
            }
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if self.linked_in(source, label, target, d) {
                        let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                        self.lemma_linked(ends, v, d);
                    }
                }
                false
            }
        }
    }

    /// Reads the value of an edge from `source` to `target` into `out`, returning whether there
    /// is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            old(out)@.len() != self.width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.width_of(label).size() ==> r == Ok::<bool, Error>(self.linked(source, label, target)),
            r == Ok::<bool, Error>(true) ==> self.edges().count((source.number(), label, target.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    pub fn edge_value(
        &self,
        source: NodeId,
        label: Label,
        target: NodeId,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.value_in((source, label, target), out, Direction::Out)
    }

    /// Reads the value of an undirected edge between `a` and `b` into `out`, returning whether
    /// there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            old(out)@.len() != self.width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.width_of(label).size() ==> r == Ok::<bool, Error>(self.joins(a, label, b)),
            r == Ok::<bool, Error>(true) ==> self.undirected().count((a.number(), label, b.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    pub fn undirected_edge_value(
        &self,
        a: NodeId,
        label: Label,
        b: NodeId,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        self.value_in((a, label, b), out, Direction::Undirected)
    }

    /// Reads the value of an edge of direction `d` from `ends.0` to `ends.2` into `out`,
    /// returning whether there is such an edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            d != Direction::In,
        ensures
            old(out)@.len() != self.width_of(ends.1).size() ==> r == Err::<bool, Error>(Error::WrongWidth) && final(out)@ == old(out)@,
            old(out)@.len() == self.width_of(ends.1).size() ==> r == Ok::<bool, Error>(self.linked_in(ends.0, ends.1, ends.2, d)),
            r == Ok::<bool, Error>(true) ==> self.half_in(d).count((ends.0.number(), ends.1, ends.2.number(), final(out)@)) > 0,
            r != Ok::<bool, Error>(true) ==> final(out)@ == old(out)@,
    ))]
    #[inline]
    fn value_in(
        &self,
        ends: (NodeId, Label, NodeId),
        out: &mut [u8],
        d: Direction,
    ) -> Result<bool, Error> {
        let source = ends.0;
        let label = ends.1;
        let target = ends.2;
        if out.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost t = target.number();
        }
        let Some((bucket, other)) = self.smaller_side(source, label, target, d) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.linked_in(source, label, target, d) {
                    let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                    self.lemma_linked(ends, v, d);
                }
            }
            return Ok(false);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = self.side_of(ends, d, bucket, other).0;
            let ghost key = self.side_of(ends, d, bucket, other).1;
            let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
            self.lemma_side(ends, d, bucket, other);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(width));
        let found = bucket.value(&self.store, other.index(), out);
        #[cfg(verus_keep_ghost)]
        proof! {
            let es = bucket.edges_in(&self.store, width);
            if found {
                let e = choose|e: (u32, Seq<u8>)| #[trigger] es.contains(e) && e.0 == other.number() && e.1 == out@;
                assert(e == (other.number(), out@));
                self.lemma_linked(ends, out@, d);
            }
            if self.linked_in(source, label, target, d) {
                let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, t, v)) > 0;
                self.lemma_linked(ends, v, d);
                let k = choose|k: int| 0 <= k < es.len() && es[k] == (other.number(), v);
                assert(es[k].0 == other.number());
            }
        }
        Ok(found)
    }

    /// Removes one edge from `source` to `target`, returning whether there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r == old(self).linked(source, label, target),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).edges().count((source.number(), label, target.number(), v)) > 0
                && final(self).edges() == old(self).edges().remove((source.number(), label, target.number(), v)),
            !r ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub fn remove_edge(&mut self, source: NodeId, label: Label, target: NodeId) -> bool {
        let width = self.labels.width(label);
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return false;
        };
        let change = Change::Remove(width);
        let r = self.change_edge((source, label, target), (was, change), Direction::Out);
        #[cfg(verus_keep_ghost)]
        proof! {
            if r {
                let v = choose|v: Seq<u8>| #[trigger] old(self).half_in(Direction::Out).count((source.number(), label, target.number(), v)) > 0
                    && self.edited(old(self), (source.number(), label, target.number(), v), change, Direction::Out);
                assert(old(self).edges().count((source.number(), label, target.number(), v)) > 0);
            }
        }
        r
    }

    /// Removes one undirected edge between `a` and `b`, at both of its ends, returning whether
    /// there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r == old(self).joins(a, label, b),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).undirected().count((a.number(), label, b.number(), v)) > 0
                && final(self).undirected() == if a == b {
                    old(self).undirected().remove((a.number(), label, b.number(), v))
                } else {
                    old(self).undirected().remove((a.number(), label, b.number(), v)).remove((b.number(), label, a.number(), v))
                },
            !r ==> final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub fn remove_undirected_edge(&mut self, a: NodeId, label: Label, b: NodeId) -> bool {
        let width = self.labels.width(label);
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return false;
        };
        let change = Change::Remove(width);
        let r = self.change_edge((a, label, b), (was, change), Direction::Undirected);
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
            if r {
                let v = choose|v: Seq<u8>| #[trigger] old(self).half_in(Direction::Undirected).count((a.number(), label, b.number(), v)) > 0
                    && self.edited(old(self), (a.number(), label, b.number(), v), change, Direction::Undirected);
                assert(old(self).undirected().count((a.number(), label, b.number(), v)) > 0);
            }
        }
        r
    }

    /// Sets the value of an edge from `source` to `target`, at both ends, returning whether there
    /// is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).width_of(label).size() ==> r == Ok::<bool, Error>(old(self).linked(source, label, target)),
            r == Ok::<bool, Error>(true) ==> exists|v: Seq<u8>| #[trigger] old(self).edges().count((source.number(), label, target.number(), v)) > 0
                && final(self).edges() == old(self).edges().remove((source.number(), label, target.number(), v))
                    .insert((source.number(), label, target.number(), value@)),
            r != Ok::<bool, Error>(true) ==> final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub fn set_edge_value(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
        value: &[u8],
    ) -> Result<bool, Error> {
        let width = self.labels.width(label);
        if value.len() != width.len() {
            return Err(Error::WrongWidth);
        }
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return Ok(false);
        };
        let change = Change::Set(value);
        let r = self.change_edge((source, label, target), (was, change), Direction::Out);
        #[cfg(verus_keep_ghost)]
        proof! {
            if r {
                let v = choose|v: Seq<u8>| #[trigger] old(self).half_in(Direction::Out).count((source.number(), label, target.number(), v)) > 0
                    && self.edited(old(self), (source.number(), label, target.number(), v), change, Direction::Out);
                assert(old(self).edges().count((source.number(), label, target.number(), v)) > 0);
            }
        }
        Ok(r)
    }

    /// Sets the value of an undirected edge between `a` and `b`, at both of its ends, returning
    /// whether there is such an edge.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `value` is not as wide as `label` declares.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            value@.len() != old(self).width_of(label).size() ==> r == Err::<bool, Error>(Error::WrongWidth),
            value@.len() == old(self).width_of(label).size() ==> r == Ok::<bool, Error>(old(self).joins(a, label, b)),
            r == Ok::<bool, Error>(true) ==> exists|v: Seq<u8>| #[trigger] old(self).undirected().count((a.number(), label, b.number(), v)) > 0
                && final(self).undirected() == if a == b {
                    old(self).undirected().remove((a.number(), label, b.number(), v)).insert((a.number(), label, b.number(), value@))
                } else {
                    old(self).undirected().remove((a.number(), label, b.number(), v)).insert((a.number(), label, b.number(), value@))
                        .remove((b.number(), label, a.number(), v)).insert((b.number(), label, a.number(), value@))
                },
            r != Ok::<bool, Error>(true) ==> final(self).undirected() == old(self).undirected(),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub fn set_undirected_edge_value(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
        value: &[u8],
    ) -> Result<bool, Error> {
        let width = self.labels.width(label);
        if value.len() != width.len() {
            return Err(Error::WrongWidth);
        }
        let mut room = [0; 16];
        let Some(was) = room.get_mut(..width.len()) else {
            return Ok(false);
        };
        let change = Change::Set(value);
        let r = self.change_edge((a, label, b), (was, change), Direction::Undirected);
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(a, b);
            if r {
                let v = choose|v: Seq<u8>| #[trigger] old(self).half_in(Direction::Undirected).count((a.number(), label, b.number(), v)) > 0
                    && self.edited(old(self), (a.number(), label, b.number(), v), change, Direction::Undirected);
                assert(old(self).undirected().count((a.number(), label, b.number(), v)) > 0);
            }
        }
        Ok(r)
    }

    /// Changes one edge of direction `d` from `ends.0` to `ends.2` at both ends (once for an
    /// undirected self-loop), its value read into `edit.0`, returning whether there was one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            d != Direction::In,
            old(edit.0)@.len() == old(self).width_of(ends.1).size(),
            edit.1.fits(old(self).width_of(ends.1)),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).inv(),
            r == old(self).linked_in(ends.0, ends.1, ends.2, d),
            r ==> exists|v: Seq<u8>| #[trigger] old(self).half_in(d).count((ends.0.number(), ends.1, ends.2.number(), v)) > 0
                && final(self).edited(old(self), (ends.0.number(), ends.1, ends.2.number(), v), edit.1, d),
            !r ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "inlined into each caller, the change folds away: set_edge_value is 1.3 % cheaper (canbench)"
    )]
    #[inline(always)]
    fn change_edge(
        &mut self,
        ends: (NodeId, Label, NodeId),
        edit: (&mut [u8], Change<'_>),
        d: Direction,
    ) -> bool {
        let (source, label, target) = ends;
        let (was, change) = edit;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = source.number() as int;
            let ghost t = target.number() as int;
            let ghost kout = Key::of(label, d);
            let ghost kin = Key::of(label, d.opposite_of());
            Key::lemma_of(label, d);
            Key::lemma_of(label, d.opposite_of());
            NodeId::lemma_numbered(source, target);
            let ghost h0 = self.heads@;
            let ghost s0 = self.store;
            let ghost u = Direction::Undirected;
        }
        let Some((out, spot)) = self.find_near(source, label, target, d) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_bucket_of(s, kout);
            let ghost width = self.labels.width_of(label);
            out.lemma_spot(&self.store, s, spot, width);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s), Ghost(width));
        out.read(&self.store, spot, was);
        let was: &[u8] = was;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost x = (source.number(), label, target.number(), was@);
            let ghost y = edge_of(t, kin, (source.number(), was@));
            let ghost e = out.edge_in(&self.store, spot, width);
            assert(edge_of(s, kout, e) == x);
            self.lemma_linked(ends, was@, d);
            assert(half(&s0, &self.labels, h0, d).count(y) > 0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s), Ghost(kout), Ghost((t, kin, spot)));
        self.apply(out, spot, change);
        if matches!(d, Direction::Undirected) && source.index() == target.index() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(edge_opt(s, kout, change.after_of(e)) == change.after(x));
                self.lemma_edited(old(self), x, change.after(x), d);
            }
            return true;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(half(&self.store, &self.labels, self.heads@, kin.direction_of()).count(y) > 0);
            lemma_half_has(&self.store, &self.labels, self.heads@, t, kin, (source.number(), was@));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost h1 = self.heads@;
            let ghost s1 = self.store;
        }
        let Some(into) = self.bucket(target, Key::new(label, d.opposite())) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return true;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_bucket_of(t, kin);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(width));
        let found = into.find(&self.store, source.index(), Want::Edge(was));
        let Some(spot) = found else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let es = into.edges_in(&self.store, width);
                let k = choose|k: int| 0 <= k < es.len() && es[k] == (source.number(), was@);
                assert(!Want::Edge(was).admits(es[k], source.number()));
            }
            return true;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let e2 = into.edge_in(&self.store, spot, width);
            assert(edge_of(t, kin, e2) == y);
            assert(edge_opt(t, kin, change.after_of(e2)) == if d == u { mirror_opt(change.after(x)) } else { change.after(x) });
            assert(edge_opt(s, kout, change.after_of(e)) == change.after(x));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(kin), Ghost((s, kout, spot)));
        self.apply(into, spot, change);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {
                assert(mark_of(&s1, m) == mark_of(&s0, m) && tail_of(&s1, m) == tail_of(&s0, m));
            }
            self.lemma_edited(old(self), x, change.after(x), d);
        }
        true
    }

    /// The bucket of `label` in `d` at `source` and the spot of an edge to `target` in it, if
    /// there is such an edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            d != Direction::In,
        ensures
            match r {
                Some((b, spot)) => {
                    &&& has_key(self.heads@, source.number() as int, Key::of(label, d))
                    &&& b == bucket_at(&self.store, self.heads@, source.number() as int,
                        key_at(self.heads@, source.number() as int, Key::of(label, d)))
                    &&& b.spot_in(&self.store, spot, self.labels.width_of(label))
                    &&& b.edge_in(&self.store, spot, self.labels.width_of(label)).0 == target.number()
                    &&& b.edges_in(&self.store, self.labels.width_of(label)).contains(b.edge_in(&self.store, spot, self.labels.width_of(label)))
                },
                None => !self.linked_in(source, label, target, d),
            },
    ))]
    #[inline]
    fn find_near(
        &self,
        source: NodeId,
        label: Label,
        target: NodeId,
        d: Direction,
    ) -> Option<(Bucket, Spot)> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = source.number() as int;
            let ghost kout = Key::of(label, d);
            Key::lemma_of(label, d);
            let ghost width = self.labels.width_of(label);
        }
        let Some(out) = self.bucket(source, Key::new(label, d)) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.linked_in(source, label, target, d) {
                    let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, target.number(), v)) > 0;
                    self.lemma_linked((source, label, target), v, d);
                }
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_bucket_of(s, kout);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(s), Ghost(width));
        let found = out.find(&self.store, target.index(), Want::Target);
        let Some(spot) = found else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.linked_in(source, label, target, d) {
                    let v = choose|v: Seq<u8>| #[trigger] self.half_in(d).count((source.number(), label, target.number(), v)) > 0;
                    self.lemma_linked((source, label, target), v, d);
                    let es = out.edges_in(&self.store, width);
                    let k = choose|k: int| 0 <= k < es.len() && es[k] == (target.number(), v);
                    assert(!Want::Target.admits(es[k], target.number()));
                }
            }
            return None;
        };
        Some((out, spot))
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
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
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

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction`, in
    /// storage order: ascending, except within large buckets, where recent edges follow. The
    /// proofs note each node in `log`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            self.inv(),
            forall|t: NodeId| call_requires(f, (t,)),
        ensures
            final(log)@ == old(log)@ + targets(self.adjacent(node, label, direction)),
    ))]
    pub fn visit(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId),
    ) {
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(width), Tracked(log));
            read::visit(&bucket, &self.store, &mut buffer, &mut f);
            self.buffer.put(buffer);
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(old(log)@ + targets(Seq::empty()) =~= old(log)@);
            }
        }
    }

    /// The nodes at the other end of `node`'s edges of `label` in `direction`, in storage order,
    /// into `out` (cleared first).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            final(out)@ == targets(self.adjacent(node, label, direction)),
    ))]
    pub fn neighbors(&self, node: NodeId, label: Label, direction: Direction, out: &mut Neighbors) {
        out.clear();
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
                bucket.lemma_count(&self.store, n, width);
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(width));
            read::neighbors(&bucket, &self.store, &mut buffer, out);
            self.buffer.put(buffer);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(Seq::<u32>::empty() + targets(bucket.edges_in(&self.store, width)) =~= targets(bucket.edges_in(&self.store, width)));
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(out@ =~= targets(Seq::empty()));
            }
        }
    }

    /// The nodes at the other end of `node`'s edges of `label` in `direction`, ascending, into
    /// `out` (cleared first).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            ordered(numbers(final(out)@)),
            numbers(final(out)@).to_multiset() == targets(self.adjacent(node, label, direction)).to_multiset(),
    ))]
    pub fn sorted_neighbors(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        out.clear();
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
                bucket.lemma_count(&self.store, n, width);
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(width));
            read::sorted_neighbors(&bucket, &self.store, &mut buffer, out);
            self.buffer.put(buffer);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(numbers(out@).skip(0) =~= numbers(out@));
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(numbers(out@) =~= Seq::<u32>::empty());
                assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
            }
        }
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value, in storage order. The proofs note each in `log`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
        requires
            self.inv(),
            forall|t: NodeId, v: &[u8]| call_requires(f, (t, v)),
        ensures
            final(log)@ == old(log)@ + self.adjacent(node, label, direction),
    ))]
    pub fn visit_values(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId, &[u8]),
    ) {
        let width = self.labels.width(label).len();
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost model = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(model), Tracked(log));
            read::visit_values(&bucket, &self.store, &mut buffer, width, &mut f);
            self.buffer.put(buffer);
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(old(log)@ + Seq::<(u32, Seq<u8>)>::empty() =~= old(log)@);
            }
        }
    }

    /// How many edges of `label` `node` has in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.adjacent(node, label, direction).len(),
    ))]
    #[must_use]
    pub fn degree(&self, node: NodeId, label: Label, direction: Direction) -> u32 {
        match self.bucket(node, Key::new(label, direction)) {
            Some(b) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let n = node.number() as int;
                    let key = Key::of(label, direction);
                    self.lemma_bucket_of(n, key);
                    b.lemma_count(&self.store, n, width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key)));
                }
                b.count()
            }
            None => 0,
        }
    }

    /// Declares that `label`'s edges carry values of `width` bytes (none until declared).
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width,
    /// [`Error::OutOfMemory`] when the label table needs a page the memory cannot hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            r is Ok ==> final(self).width_of(label) == width,
            r is Err ==> final(self).width_of(label) == old(self).width_of(label),
            forall|l: Label| l != label ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
    ))]
    pub fn declare_width(&mut self, label: Label, width: Width) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost l0 = self.labels;
        }
        let declared = self.labels.declare(&mut self.store, label, width);
        #[cfg(verus_keep_ghost)]
        proof! {
            let heads = self.heads@;
            assert forall|n: int| 0 <= n < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(n), s0.record_bytes(n)) by {
                assert(self.store.record_bytes(n) == s0.record_bytes(n));
            }
            lemma_store_kept(&self.store, &s0, &l0, heads);
            assert forall|m: int, j: int| is_at(heads, m, j)
                implies #[trigger] width_at(&self.labels, heads, m, j) == width_at(&l0, heads, m, j) by {
                assert(l0.used(heads[m][j].spec_key().label_of()));
            }
            lemma_labels_kept(&self.store, &self.labels, &l0, heads);
            assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] self.labels.used(heads[n][i].spec_key().label_of()) by {
                assert(l0.used(heads[n][i].spec_key().label_of()));
            }
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {}
            lemma_alive_same((&self.store, &self.labels, heads), (&s0, &l0, heads));
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        }
        declared
    }

    /// Makes sure `label`'s byte in the label table has a place, changing nothing the graph
    /// shows.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).inv(),
            final(self).heads@ == old(self).heads@,
            final(self).nodes() == old(self).nodes(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_nodes(old(self)),
            area_grown(&final(self).store, &old(self).store),
            forall|l: Label| #[trigger] final(self).labels.width_of(l) == old(self).labels.width_of(l),
            forall|l: Label| #[trigger] final(self).labels.used(l) == old(self).labels.used(l),
            r is Ok ==> final(self).labels.ready(label),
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
        }
        reached
    }

    /// The cheaper end to search for an edge from `source` to `target` of direction `d`, with
    /// the node to look for there; `None` when either end lacks a bucket of `label` for it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
        ensures
            match r {
                Some((b, other)) => on_side(&self.store, self.heads@, (source.number() as int, target.number() as int),
                    (Key::of(label, d), Key::of(label, d.opposite_of())), b, other.number() as int),
                None => !has_key(self.heads@, source.number() as int, Key::of(label, d))
                    || !has_key(self.heads@, target.number() as int, Key::of(label, d.opposite_of())),
            },
    ))]
    #[inline]
    fn smaller_side(
        &self,
        source: NodeId,
        label: Label,
        target: NodeId,
        d: Direction,
    ) -> Option<(Bucket, NodeId)> {
        let out = self.bucket(source, Key::new(label, d))?;
        if out.count() <= SMALL_SIDE {
            return Some((out, target));
        }
        let into = self.bucket(target, Key::new(label, d.opposite()))?;
        Some(if out.count() <= into.count() {
            (out, target)
        } else {
            (into, source)
        })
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
        let Some(record) = Record::read(&self.store, node.index()) else {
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
        let loop_edge = ends.0.index() == ends.1.index();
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

    /// Inserts one half of an edge: `other` into the bucket of `key` at `record`'s node, `found`
    /// there or made.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            old(self).labels.used(key.label_of()),
            record.read_from(&old(self).store),
            found matches Some(b) ==> has_key(old(self).heads@, record.node_of(), key)
                && b == bucket_at(&old(self).store, old(self).heads@, record.node_of(), key_at(old(self).heads@, record.node_of(), key))
                && b.roomy_in(&old(self).store),
            found is None ==> !has_key(old(self).heads@, record.node_of(), key)
                && room_of(old(self).store.record_bytes(record.node_of())) >= 1,
            value@.len() == old(self).labels.width_of(key.label_of()).size(),
            old(self).store.spare() >= 7,
        ensures
            final(self).put_half(old(self), record.node_of(), key, (other.number(), value@)),
            final(self).store.spare() + 7 >= old(self).store.spare(),
            room_of(final(self).store.record_bytes(record.node_of())) + lacking(found)
                >= room_of(old(self).store.record_bytes(record.node_of())),
            found is Some ==> final(self).heads@[record.node_of()].len() == old(self).heads@[record.node_of()].len(),
    ))]
    fn insert_half(
        &mut self,
        record: Record,
        found: Option<Bucket>,
        key: Key,
        other: NodeId,
        value: &[u8],
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = record.node_of();
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            assert(old(self).store == s0 && old(self).heads@ == h0);
            record.lemma_node(&s0);
            record.lemma_room(&s0);
            assert(node_ok(&s0, &self.labels, h0, n));
            self.labels.lemma_narrow(key.label_of());
        }
        let mut bucket = if let Some(b) = found {
            b
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < h0[n].len() implies #[trigger] h0[n][i].spec_key() != key by {
                    assert(is_at(h0, n, i));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(h0[n]));
            let made = record.make(&mut self.store, &self.labels, key);
            let Some(b) = made else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let put = choose|put: (Seq<Head>, int)| #[trigger] made_as(&self.store, &s0, &self.labels, n, h0[n], b, put);
                lemma_made(&self.store, &s0, &self.labels, h0, n, b, put);
                self.heads@ = h0.update(n, put.0);
                lemma_key_at(&self.store, &self.labels, self.heads@, n, put.1);
                assert forall|m: int, i: int| is_at(self.heads@, m, i)
                    implies #[trigger] self.labels.used(self.heads@[m][i].spec_key().label_of()) by {
                    if m != n {
                        assert(self.heads@[m] == h0[m]);
                        assert(is_at(h0, m, i));
                    } else if i != put.1 {
                        assert(is_at(h0, m, back_from(i, put.1)));
                    }
                }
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
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(width));
        bucket.insert(&mut self.store, &mut self.scratch, other.index(), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_took(&self.store, &s1, &self.labels, h1, (n, i), bucket, (other.number(), value@));
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {
                assert(mark_of(&s1, m) == mark_of(&s0, m) && tail_of(&s1, m) == tail_of(&s0, m));
            }
            self.heads@ = edit(h1, n, i, bucket.head_of());
            if found is None {
                lemma_stays_then((&s0, &s1, &self.store), (h0, h1, self.heads@), n, key);
            }
            assert forall|m: int, j: int| is_at(self.heads@, m, j)
                implies #[trigger] self.labels.used(self.heads@[m][j].spec_key().label_of()) by {
                assert(is_at(h1, m, j));
                assert(self.heads@[m][j].spec_key() == h1[m][j].spec_key());
            }
            assert(h1[n][i].spec_key() == key);
            assert forall|o: Direction| o != key.direction_of()
                implies #[trigger] half(&self.store, &self.labels, self.heads@, o) == half(&s0, &self.labels, h0, o) by {
                assert(half(&self.store, &self.labels, self.heads@, o) == half(&s1, &self.labels, h1, o));
                assert(half(&s1, &self.labels, h1, o) == half(&s0, &self.labels, h0, o));
            }
        }
    }
}

mod batch;
mod between;
#[cfg(verus_keep_ghost)]
pub use between::{between, without};
mod delete;
#[cfg(verus_keep_ghost)]
pub use delete::{none_at, shrunk_at};
#[cfg(verus_keep_ghost)]
mod indexed;
#[cfg(verus_keep_ghost)]
mod model;
mod node_labels;
#[cfg(test)]
mod tests;
mod unlink;
