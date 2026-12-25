//! [`Graph::add_edges`]: many edges in order, holding the bucket out of the source while edges
//! keep leaving it, and the buckets into the targets they went to.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
use crate::bucket::{Bucket, PAGES_PER_EDGE};
use crate::edge::{Direction, Edge, Key, Label, MAX_LEN, NodeId};
use crate::error::{BatchError, Error};
#[cfg(verus_keep_ghost)]
use crate::graph::bulk::plain::{Plain, whole_of};
use crate::graph::bulk::{Rows, Way};
#[cfg(verus_keep_ghost)]
use crate::graph::count::lemma_states_kept;
use crate::graph::count::{Counts, link_counts};
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_insert, lemma_no_loops, lemma_pair_added, loops};
#[cfg(verus_keep_ghost)]
use crate::graph::model::relisted::lemma_relisted;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::graph::{Graph, Parallel};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{places, relisted, room_of, same_front};
#[cfg(verus_keep_ghost)]
use crate::store::Store;
#[cfg(verus_keep_ghost)]
use crate::store::ids::Ids;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How many buckets into targets a batch keeps at hand: a target's bucket sits at its number
/// modulo this.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TARGETS: u32 = 16;

/// Edges a batch looks ahead at a time: enough for their memory waits to overlap, few enough for
/// what they hint to stay in the cache until they are added.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const AHEAD: usize = 16;

/// A bucket into a target at hand, put there while the edges at index `round` on left by one
/// node: it counts only while they still do.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Slot {
    node: NodeId,
    round: usize,
    bucket: Bucket,
}

/// The buckets into targets at hand.
type Targets = [Option<Slot>; 16];

/// The node and label the edges from index `round` on left by, and once a second edge leaves by
/// them, their bucket.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Held {
    node: NodeId,
    label: Label,
    round: usize,
    bucket: Option<Bucket>,
}

/// The bucket of the label into the target: one at hand, or the target's record read and its
/// bucket found there, if it has one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Into {
    Hand(Bucket),
    Read(Record, Option<Bucket>),
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

/// Node `m` keeps its buckets where another node took an edge: its bucket of `key`, if any, is
/// the same and as roomy.
proof fn lemma_elsewhere<M: Memory>(
    after: &Store<M>,
    before: &Store<M>,
    labels: &Labels,
    hs: (Seq<Seq<Head>>, Seq<Seq<Head>>),
    put: (int, Key),
    m: int,
    key: Key,
)
    requires
        sound(before, labels, hs.1),
        sound(after, labels, hs.0),
        0 <= m < hs.1.len(),
        m != put.0,
        stays(after, before, hs.0, hs.1, put.0, put.1),
        places(after, m) == places(before, m),
    ensures
        has_key(hs.0, m, key) == has_key(hs.1, m, key),
        has_key(hs.1, m, key) ==> key_at(hs.0, m, key) == key_at(hs.1, m, key)
            && bucket_at(after, hs.0, m, key_at(hs.0, m, key)) == bucket_at(before, hs.1, m, key_at(hs.1, m, key))
            && bucket_at(after, hs.0, m, key_at(hs.0, m, key)).roomy_in(after)
                == bucket_at(before, hs.1, m, key_at(hs.1, m, key)).roomy_in(before),
{
    let (h, h0) = hs;
    let p = choose|p: int| #[trigger] stays_at(after, before, h, h0, put.0, put.1, p);
    assert(h[m] == h0[m]);
    if has_key(h0, m, key) {
        let j = key_at(h0, m, key);
        assert(is_at(h0, m, j) && h0[m][j].spec_key() == key);
        assert(is_at(h, m, j) && h[m][j].spec_key() == key);
        lemma_key_at(after, labels, h, m, j);
        assert(moved_to(h, h0, (m, j), (put.0, p)) == j);
        assert(roomy_moved(after, before, h, h0, (m, j), j));
    } else if has_key(h, m, key) {
        let i = key_at(h, m, key);
        assert(is_at(h, m, i) && h[m][i].spec_key() == key);
        assert(is_at(h0, m, i));
    }
}

/// A store grown by pages, its records as they were, holds the graph as it did.
pub(super) proof fn lemma_grown<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>)
    requires
        sound(before, labels, heads),
        after.wf(),
        after.owned() == before.owned(),
        after.nodes() == before.nodes(),
        forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i),
    ensures
        sound(after, labels, heads),
        forall|d: Direction| #[trigger] half(after, labels, heads, d) == half(before, labels, heads, d),
        forall|m: int, j: int| is_at(heads, m, j) ==> #[trigger] roomy_kept(after, before, heads, heads, m, j)
            && bucket_at(after, heads, m, j) == bucket_at(before, heads, m, j),
        forall|m: int| #[trigger] places(after, m) == places(before, m),
        marks_kept(after, before),
{
    assert forall|i: int| 0 <= i < before.nodes() implies same_front(#[trigger] after.record_bytes(i), before.record_bytes(i)) by {
        assert(after.record_bytes(i) == before.record_bytes(i));
    }
    lemma_store_kept(after, before, labels, heads);
    assert forall|m: int| #[trigger] places(after, m) == places(before, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
        assert(after.spec_record_at(m) == before.spec_record_at(m));
    }
}

impl<M: Memory> Graph<M> {
    /// The edge `e` adds: its ends and label, and its value, or zeros as wide as its label's.
    pub closed spec fn edge_from<'a>(&self, e: Edge<'a>) -> (u32, Label, u32, Seq<u8>) {
        (
            e.source_of().number(),
            e.label_of(),
            e.target_of().number(),
            match e.value_of() {
                Some(v) => v,
                None => Seq::new(self.width_of(e.label_of()).size() as nat, |i: int| 0u8),
            },
        )
    }

    /// The directed edges `es` add.
    pub closed spec fn added<'a>(&self, es: Seq<Edge<'a>>) -> Multiset<(u32, Label, u32, Seq<u8>)>
        decreases es.len(),
    {
        if es.len() == 0 {
            Multiset::empty()
        } else if es.last().direction_of() == Direction::Undirected {
            self.added(es.drop_last())
        } else {
            self.added(es.drop_last()).insert(self.edge_from(es.last()))
        }
    }

    /// The undirected edges `es` add, each from both of its ends (a self-loop once).
    pub closed spec fn added_undirected<'a>(&self, es: Seq<Edge<'a>>) -> Multiset<(u32, Label, u32, Seq<u8>)>
        decreases es.len(),
    {
        if es.len() == 0 {
            Multiset::empty()
        } else if es.last().direction_of() == Direction::Undirected {
            paired(self.added_undirected(es.drop_last()), self.edge_from(es.last()))
        } else {
            self.added_undirected(es.drop_last())
        }
    }

    /// Plain edges are directed: each adds one directed edge and no undirected one.
    pub(super) proof fn lemma_plain_added(&self, plain: Seq<Plain>)
        ensures
            self.added(whole_of(plain)).len() == plain.len(),
            self.added_undirected(whole_of(plain)) == Multiset::<(u32, Label, u32, Seq<u8>)>::empty(),
        decreases plain.len(),
    {
        let es = whole_of(plain);
        self.lemma_added_last(es);
        if plain.len() > 0 {
            plain.last().lemma_edge();
            assert(es.drop_last() =~= whole_of(plain.drop_last()));
            self.lemma_plain_added(plain.drop_last());
        }
    }

    /// Directed edges add no undirected one.
    pub(in crate::graph) proof fn lemma_directed_added<'a>(&self, es: Seq<Edge<'a>>)
        requires
            forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k]).direction_of() == Direction::Outgoing,
        ensures
            self.added_undirected(es) == Multiset::<(u32, Label, u32, Seq<u8>)>::empty(),
        decreases es.len(),
    {
        if es.len() > 0 {
            assert(es.last() == es[es.len() - 1]);
            self.lemma_directed_added(es.drop_last());
        }
    }

    /// Graphs whose labels' values are as wide add the same edges from `es`.
    pub(super) proof fn lemma_added_same<'a>(&self, other: &Self, es: Seq<Edge<'a>>)
        requires
            forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l),
        ensures
            self.added(es) == other.added(es),
            self.added_undirected(es) == other.added_undirected(es),
        decreases es.len(),
    {
        if es.len() > 0 {
            self.lemma_added_same(other, es.drop_last());
            assert(self.width_of(es.last().label_of()) == other.width_of(es.last().label_of()));
            assert(self.edge_from(es.last()) == other.edge_from(es.last()));
        }
    }

    /// What [`Self::edge_from`] is, and what [`Self::added`] and [`Self::added_undirected`] add
    /// for the last of `es`.
    pub(super) proof fn lemma_added_last<'a>(&self, es: Seq<Edge<'a>>)
        ensures
            self.edge_from(es.last()) == (es.last().source_of().number(), es.last().label_of(), es.last().target_of().number(),
                self.edge_from(es.last()).3),
            es.len() == 0 ==> self.added(es) == Multiset::<(u32, Label, u32, Seq<u8>)>::empty()
                && self.added_undirected(es) == Multiset::<(u32, Label, u32, Seq<u8>)>::empty(),
            es.len() > 0 && es.last().direction_of() == Direction::Undirected ==> self.added(es) == self.added(es.drop_last())
                && self.added_undirected(es) == paired(self.added_undirected(es.drop_last()), self.edge_from(es.last())),
            es.len() > 0 && es.last().direction_of() != Direction::Undirected
                ==> self.added(es) == self.added(es.drop_last()).insert(self.edge_from(es.last()))
                && self.added_undirected(es) == self.added_undirected(es.drop_last()),
    {
    }

    /// A graph whose labels have the widths they do here gives every edge the same value.
    pub(super) proof fn lemma_edge_from_same<'a>(&self, other: &Self, e: Edge<'a>)
        requires
            forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l),
        ensures
            self.edge_from(e) == other.edge_from(e),
    {
        assert(self.width_of(e.label_of()) == other.width_of(e.label_of()));
    }

    /// An edge given no value, of a label that carries none, has an empty one.
    pub(super) proof fn lemma_bare_edge<'a>(&self, e: Edge<'a>)
        requires
            e.value_of() is None,
            self.width_of(e.label_of()).size() == 0,
        ensures
            self.edge_from(e).3.len() == 0,
    {
    }

    /// `b` is node `n`'s bucket of `key`.
    spec fn holds_bucket(&self, n: NodeId, key: Key, b: Bucket) -> bool {
        &&& has_key(self.heads@, n.number() as int, key)
        &&& b == bucket_at(&self.store, self.heads@, n.number() as int, key_at(self.heads@, n.number() as int, key))
    }

    /// Node `n` is a node and live.
    pub(super) open spec fn live(&self, n: NodeId) -> bool {
        &&& n.number() < self.store.nodes()
        &&& mark_of(&self.store, n.number() as int) == 0
    }

    /// `h` names a live node and, if it holds one, its bucket out by its label.
    spec fn held_ok(&self, h: Held) -> bool {
        &&& self.live(h.node)
        &&& h.bucket matches Some(b) ==> self.holds_bucket(h.node, Key::of(h.label, Direction::Outgoing), b)
    }

    /// Every bucket at hand was put there for edges before index `round`.
    spec fn targets_before(ts: Seq<Option<Slot>>, round: int) -> bool {
        forall|k: int| 0 <= k < ts.len() ==> (#[trigger] ts[k] matches Some(x) ==> x.round < round)
    }

    /// What an edge out of `h`'s node into `at.0` carrying `at.1` leaves of the graph, put by
    /// [`Self::add_beside`]: `before` grown by pages to `mid`, the out half put to make `one`
    /// with `at.2` the bucket out, and the in half put to make `self`, its bucket at hand at
    /// `k` if `ts.1` has one there.
    proof fn lemma_beside(&self, before: &Self, mid: &Self, one: &Self, h: Held, at: (NodeId, Seq<u8>, Bucket), ts: (Seq<Option<Slot>>, Seq<Option<Slot>>), k: int)
        requires
            before.inv(),
            before.live(h.node),
            before.live(at.0),
            before.targets_ok(h, ts.0),
            at.0.number() != h.node.number(),
            at.1.len() == before.width_of(h.label).size(),
            mid.spills == before.spills,
            mid.postings == before.postings,
            mid.columns == before.columns,
            mid.labels == before.labels,
            mid.heads@ == before.heads@,
            mid.scratch.ready(),
            mid.store.id() == before.store.id(),
            mid.store.nodes() == before.store.nodes(),
            sound(&mid.store, &mid.labels, mid.heads@),
            half(&mid.store, &mid.labels, mid.heads@, Direction::Outgoing) == half(&before.store, &before.labels, before.heads@, Direction::Outgoing),
            half(&mid.store, &mid.labels, mid.heads@, Direction::Incoming) == half(&before.store, &before.labels, before.heads@, Direction::Incoming),
            half(&mid.store, &mid.labels, mid.heads@, Direction::Undirected)
                == half(&before.store, &before.labels, before.heads@, Direction::Undirected),
            forall|m: int| #[trigger] places(&mid.store, m) == places(&before.store, m),
            marks_kept(&mid.store, &before.store),
            one.put_half(mid, h.node.number() as int, Key::of(h.label, Direction::Outgoing), (at.0.number(), at.1)),
            has_key(one.heads@, h.node.number() as int, Key::of(h.label, Direction::Outgoing)),
            at.2 == bucket_at(&one.store, one.heads@, h.node.number() as int,
                key_at(one.heads@, h.node.number() as int, Key::of(h.label, Direction::Outgoing))),
            self.put_half(one, at.0.number() as int, Key::of(h.label, Direction::Incoming), (h.node.number(), at.1)),
            ts.1.len() == TARGETS,
            k == at.0.number() % TARGETS,
            forall|j: int| 0 <= j < TARGETS && j != k ==> #[trigger] ts.1[j] == ts.0[j],
            ts.1[k] matches Some(x) ==> x.node == at.0 && x.round == h.round
                && self.holds_bucket(at.0, Key::of(h.label, Direction::Incoming), x.bucket),
        ensures
            self.census_of() == before.census_of(),
            self.fit(),
            self.nodes() == before.nodes(),
            forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l),
            self.keeps_nodes(before),
            self.live(h.node),
            self.holds_bucket(h.node, Key::of(h.label, Direction::Outgoing), at.2),
            self.targets_ok(h, ts.1),
            self.edges() == before.edges().insert((h.node.number(), h.label, at.0.number(), at.1)),
            self.undirected() == before.undirected(),
    {
        let sn = h.node.number() as int;
        let tn = at.0.number() as int;
        let out = Key::of(h.label, Direction::Outgoing);
        let into = Key::of(h.label, Direction::Incoming);
        let x = (h.node.number(), h.label, at.0.number(), at.1);
        Key::lemma_of(h.label, Direction::Outgoing);
        Key::lemma_of(h.label, Direction::Incoming);
        assert(flip(Direction::Outgoing) == Direction::Incoming && flip(Direction::Incoming) == Direction::Outgoing);
        assert(edge_of(sn, out, (at.0.number(), at.1)) == x);
        assert(edge_of(tn, into, (h.node.number(), at.1)) == x);
        let hb = before.heads@;
        assert(whole(&before.store, &before.labels, hb));
        // The halves.
        assert(self.edges() == before.edges().insert(x));
        assert(half(&self.store, &self.labels, self.heads@, Direction::Incoming) == before.edges().insert(x));
        // Marks and labels of nodes.
        assert forall|m: int| 0 <= m < before.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&before.store, m)
            && tail_of(&self.store, m) == tail_of(&before.store, m) by {
            assert(mark_of(&mid.store, m) == mark_of(&before.store, m) && tail_of(&mid.store, m) == tail_of(&before.store, m));
            assert(mark_of(&one.store, m) == mark_of(&mid.store, m) && tail_of(&one.store, m) == tail_of(&mid.store, m));
        }
        lemma_alive_added(&self.store, &before.store, &before.labels, hb, x);
        assert(half(&one.store, &self.labels, one.heads@, Direction::Undirected)
            == half(&before.store, &self.labels, hb, Direction::Undirected)) by {
            assert(half(&one.store, &self.labels, one.heads@, Direction::Undirected)
                == half(&mid.store, &self.labels, mid.heads@, Direction::Undirected));
        }
        lemma_undirected_through((&self.store, self.heads@), (&one.store, one.heads@), (&before.store, hb), &self.labels);
        lemma_rise_same(&self.store, &before.store, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&before.store, n.number() as int));
        }
        lemma_states_kept(&self.store, &before.store);
        // The bucket out, after the in half.
        lemma_elsewhere(&self.store, &one.store, &self.labels, (self.heads@, one.heads@), (tn, into), sn, out);
        // The buckets at hand.
        assert forall|j: int| 0 <= j < ts.1.len() implies (#[trigger] ts.1[j] matches Some(y) ==> {
            &&& y.round <= h.round
            &&& y.round == h.round ==> {
                &&& y.node.number() % TARGETS == j
                &&& y.node.number() != h.node.number()
                &&& self.live(y.node)
                &&& self.holds_bucket(y.node, into, y.bucket)
            }
        }) by {
            if j != k {
                assert(ts.1[j] == ts.0[j]);
                if let Some(y) = ts.0[j] {
                    if y.round == h.round {
                        let m = y.node.number() as int;
                        assert(m != tn);
                        lemma_elsewhere(&one.store, &mid.store, &self.labels, (one.heads@, hb), (sn, out), m, into);
                        lemma_elsewhere(&self.store, &one.store, &self.labels, (self.heads@, one.heads@), (tn, into), m, into);
                        assert(mark_of(&self.store, m) == mark_of(&before.store, m));
                    }
                }
            } else if let Some(y) = ts.1[k] {
                assert(mark_of(&self.store, tn) == mark_of(&before.store, tn));
            }
        }
    }

    /// The buckets at hand of `h`'s round are buckets of its label into live nodes but its,
    /// each at its node's number modulo [`TARGETS`]; none is of a later round.
    spec fn targets_ok(&self, h: Held, ts: Seq<Option<Slot>>) -> bool {
        &&& ts.len() == TARGETS
        &&& forall|k: int| 0 <= k < ts.len() ==> (#[trigger] ts[k] matches Some(x) ==> {
            &&& x.round <= h.round
            &&& x.round == h.round ==> {
                &&& x.node.number() % TARGETS == k
                &&& x.node.number() != h.node.number()
                &&& self.live(x.node)
                &&& self.holds_bucket(x.node, Key::of(h.label, Direction::Incoming), x.bucket)
            }
        })
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The counts of the edges `edges` add, or `None` should one pass a `u64`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(c) ==> c.directed_of() == self.added(edges@).len()
                && c.ends_of() == self.added_undirected(edges@).len()
                && c.loops_of() == loops(self.added_undirected(edges@)),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the specification reads the graph's labels"
    )]
    pub(super) fn added_counts(&self, edges: &[Edge<'_>]) -> Option<Counts> {
        let (mut directed, mut ends, mut looped) = (0_u64, 0_u64, 0_u64);
        let mut i: usize = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(edges@.take(0) =~= Seq::<Edge<'_>>::empty());
            lemma_no_loops(self.added_undirected(edges@.take(0)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= edges@.len(),
            directed == self.added(edges@.take(i as int)).len(),
            ends == self.added_undirected(edges@.take(i as int)).len(),
            looped == loops(self.added_undirected(edges@.take(i as int))),
        decreases edges@.len() - i,
        ))]
        while i < edges.len() {
            let edge = edges.get(i)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost es = edges@.take(i as int + 1);
                assert(es.drop_last() =~= edges@.take(i as int));
                assert(es.last() == *edge);
                let ghost x = self.edge_from(*edge);
                NodeId::lemma_numbered(edge.source_of(), edge.target_of());
            }
            if matches!(edge.kind(), Direction::Undirected) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_pair_added(self.added_undirected(edges@.take(i as int)), x, self.added_undirected(es));
                }
                let (more_ends, more_loops) = if edge.source().id() == edge.target().id() {
                    (1, 1)
                } else {
                    (2, 0)
                };
                let (Some(e), Some(l)) =
                    (ends.checked_add(more_ends), looped.checked_add(more_loops))
                else {
                    return None;
                };
                ends = e;
                looped = l;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_loops_insert(self.added(edges@.take(i as int)), x);
                }
                directed = directed.checked_add(1)?;
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(edges@.take(edges@.len() as int) =~= edges@);
        }
        Some(Counts::new(directed, ends, looped))
    }

    /// Adds `edges` in order, each as [`Self::add_edge_with`] adds one, or with a value of zeros
    /// as [`Self::add_edge`] does when it has none. An edge that fails leaves the edges before it
    /// added and none after it.
    ///
    /// Edges worth sorting ([`Self::sorts`]) are merged into the buckets they go to, a bucket at
    /// a time; when that fails nothing changed, and they are added one at a time, up to the one
    /// that fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`], for the edge at the error's index.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            match r {
                Ok(()) => final(self).edges() == old(self).edges().add(old(self).added(edges@))
                    && final(self).undirected() == old(self).undirected().add(old(self).added_undirected(edges@)),
                Err(e) => e.spec_index() < edges@.len()
                    && final(self).edges() == old(self).edges().add(old(self).added(edges@.take(e.spec_index() as int)))
                    && final(self).undirected() == old(self).undirected().add(old(self).added_undirected(edges@.take(e.spec_index() as int))),
            },
    ))]
    pub(crate) fn add_edges(&mut self, edges: &[Edge<'_>]) -> Result<(), BatchError> {
        if self.sorts(edges) && self.load_rows(Rows::Whole(edges), Way::Join).is_ok() {
            return Ok(());
        }
        self.stain();
        let mut held: Option<Held> = None;
        let mut targets: Targets = [None; 16];
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= edges@.len(),
                self.inv(),
                self.keeps_columns(old(self)),
                self.nodes() == old(self).nodes(),
                forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l),
                self.keeps_nodes(old(self)),
                self.edges() == old(self).edges().add(old(self).added(edges@.take(i as int))),
                self.undirected() == old(self).undirected().add(old(self).added_undirected(edges@.take(i as int))),
                targets@.len() == TARGETS,
                Self::targets_before(targets@, i as int),
                held matches Some(h) ==> h.round < i && self.held_ok(h) && self.targets_ok(h, targets@),
            decreases edges@.len() - i,
        ))]
        while i < edges.len() {
            let Some(edge) = edges.get(i) else {
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
            }
            self.hint_ahead(edges, i);
            match self.add_held(edge, held, i, &mut targets) {
                Ok(h) => held = Some(h),
                Err(error) => return Err(BatchError::new(i, error)),
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let es = edges@.take(i as int + 1);
                assert(es.drop_last() =~= edges@.take(i as int));
                assert(es.last() == *edge);
                assert(before.edge_from(*edge) == old(self).edge_from(*edge));
                assert(self.edges() =~= old(self).edges().add(old(self).added(es)));
                assert(self.undirected() =~= old(self).undirected().add(old(self).added_undirected(es)));
                assert(self.keeps_nodes(old(self)));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(edges@.take(edges@.len() as int) =~= edges@);
        }
        Ok(())
    }

    /// Hints the memory at what adding the [`AHEAD`] edges of `edges` from index `from` reads, if
    /// `from` is where the next so many begin: first the records of their ends, then, found in
    /// those, the buckets they go into. Waited for one edge after another, these are most of the
    /// time a large graph takes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
            from < edges@.len(),
    ))]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `usize::is_multiple_of`"
    )]
    #[inline]
    fn hint_ahead(&self, edges: &[Edge<'_>], from: usize) {
        if from % AHEAD != 0 || !self.far() {
            return;
        }
        let end = if edges.len() - from < AHEAD {
            edges.len()
        } else {
            from + AHEAD
        };
        let mut i = from;
        // Bound: constant: `AHEAD` edges.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
                end <= edges@.len(),
            decreases end - i,
        ))]
        while i < end {
            if let Some(edge) = edges.get(i) {
                self.hint_record(edge.source());
                self.hint_record(edge.target());
            }
            i += 1;
        }
        let mut i = from;
        // Bound: constant: `AHEAD` edges.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
                end <= edges@.len(),
            decreases end - i,
        ))]
        while i < end {
            if let Some(edge) = edges.get(i) {
                let (label, kind) = (edge.label(), edge.kind());
                let out = self.bucket(edge.source(), Key::new(label, kind));
                let into = self.bucket(edge.target(), Key::new(label, kind.opposite()));
                self.hint_both(out, into);
            }
            i += 1;
        }
    }

    /// Adds `edge`, the edge at index `round`, leaving by `held` if it is the node and label the
    /// edge leaves by.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            old(targets)@.len() == TARGETS,
            Self::targets_before(old(targets)@, round as int),
            held matches Some(h) ==> h.round < round && old(self).held_ok(h) && old(self).targets_ok(h, old(targets)@),
        ensures
            final(self).keeps_columns(old(self)),
            Self::targets_before(final(targets)@, round + 1),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(targets)@.len() == TARGETS,
            match r {
                Ok(h) => h.round <= round && final(self).held_ok(h) && final(self).targets_ok(h, final(targets)@)
                    && if edge.direction_of() == Direction::Undirected {
                        final(self).edges() == old(self).edges()
                            && final(self).undirected() == paired(old(self).undirected(), old(self).edge_from(*edge))
                    } else {
                        final(self).edges() == old(self).edges().insert(old(self).edge_from(*edge))
                            && final(self).undirected() == old(self).undirected()
                    },
                Err(_) => final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            },
    ))]
    fn add_held(
        &mut self,
        edge: &Edge<'_>,
        held: Option<Held>,
        round: usize,
        targets: &mut Targets,
    ) -> Result<Held, Error> {
        let source = edge.source();
        let label = edge.label();
        let target = edge.target();
        let width = self.labels.width(label).len();
        let zeros = [0; MAX_LEN];
        let value = self.value_for(edge, &zeros)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(value@ == self.edge_from(*edge).3);
        }
        if let Some((h, out)) = self.held_out(held, edge) {
            if value.len() != width {
                return Err(Error::WrongWidth);
            }
            let bucket = self.add_beside(h, out, target, value, targets)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| 0 <= j < targets@.len()
                    implies (#[trigger] targets@[j] matches Some(x) ==> x.round < round + 1) by {}
            }
            return Ok(Held {
                node: h.node,
                label: h.label,
                round: h.round,
                bucket: Some(bucket),
            });
        }
        let mut none = Vec::new();
        self.add_link(
            (source, label, target),
            value,
            edge.kind(),
            &mut none,
            Parallel::Skip,
        )?;
        self.count_on(link_counts(edge.kind(), source, target));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.state(source) == old(self).state(source));
        }
        Ok(Held {
            node: source,
            label,
            round,
            bucket: None,
        })
    }

    /// `held` and its node's bucket out by its label, if `edge` is a directed edge leaving by
    /// them for another node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
            held matches Some(h) ==> self.held_ok(h),
        ensures
            r matches Some((h, b)) ==> {
                &&& held == Some(h)
                &&& h.node == edge.source_of()
                &&& h.label == edge.label_of()
                &&& edge.target_of().number() != h.node.number()
                &&& edge.direction_of() != Direction::Undirected
                &&& self.holds_bucket(h.node, Key::of(h.label, Direction::Outgoing), b)
            },
    ))]
    fn held_out(&self, held: Option<Held>, edge: &Edge<'_>) -> Option<(Held, Bucket)> {
        let h = held?;
        let source = edge.source();
        let label = edge.label();
        if h.node.id() != source.id()
            || h.label.id() != label.id()
            || edge.target().id() == source.id()
            || !matches!(edge.kind(), Direction::Outgoing)
        {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            NodeId::lemma_numbered(h.node, source);
            Label::lemma_numbered(h.label, label);
        }
        let out = match h.bucket {
            Some(b) => b,
            None => self.bucket(source, Key::new(label, Direction::Outgoing))?,
        };
        Some((h, out))
    }

    /// The value `edge` carries: its own, or else zeros of its label's width out of `zeros`.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] if the label's values are wider than `zeros`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|i: int| 0 <= i < zeros@.len() ==> zeros@[i] == 0u8,
        ensures
            r matches Ok(v) ==> v@ == self.edge_from(*edge).3,
    ))]
    pub(super) fn value_for<'a>(
        &self,
        edge: &Edge<'a>,
        zeros: &'a [u8; MAX_LEN],
    ) -> Result<&'a [u8], Error> {
        let label = edge.label();
        match edge.value() {
            Some(v) => Ok(v),
            None => self.zeros(label, zeros),
        }
    }

    /// Adds an edge out of `h`'s node into `target`, its out half into `out`, `h`'s node's
    /// bucket of its label, and its in half into the target's bucket at hand if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            old(self).live(h.node),
            old(self).holds_bucket(h.node, Key::of(h.label, Direction::Outgoing), out),
            old(self).targets_ok(h, old(targets)@),
            target.number() != h.node.number(),
            value@.len() == old(self).width_of(h.label).size(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(targets)@.len() == TARGETS,
            match r {
                Ok(b) => final(self).live(h.node)
                    && final(self).holds_bucket(h.node, Key::of(h.label, Direction::Outgoing), b)
                    && final(self).targets_ok(h, final(targets)@)
                    && final(self).edges() == old(self).edges().insert((h.node.number(), h.label, target.number(), value@)),
                Err(_) => final(self).edges() == old(self).edges() && final(targets)@ == old(targets)@,
            },
            final(self).undirected() == old(self).undirected(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "a node number modulo 16 indexes the 16 buckets at hand; Verus proves it"
    )]
    fn add_beside(
        &mut self,
        h: Held,
        out: Bucket,
        target: NodeId,
        value: &[u8],
        targets: &mut Targets,
    ) -> Result<Bucket, Error> {
        let label = h.label;
        let into = Key::new(label, Direction::Incoming);
        let k = (target.id() % TARGETS) as usize;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost out_key = Key::of(label, Direction::Outgoing);
            let ghost before = *self;
            let ghost h0 = self.heads@;
            let ghost sn = h.node.number() as int;
            let ghost tn = target.number() as int;
            Key::lemma_of(label, Direction::Outgoing);
            Key::lemma_of(label, Direction::Incoming);
            assert(whole(&self.store, &self.labels, h0));
        }
        let slot = targets[k];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(targets@[k as int] == slot);
        }
        let side = self.side_for(h, target, slot)?;
        let found_in = match &side {
            Into::Hand(b) => Some(*b),
            Into::Read(_, found) => *found,
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(sn), Ghost(out_key));
        let full_out = self.full(Some(out));
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(tn), Ghost(into));
        let full_in = self.full(found_in);
        if full_out || full_in {
            return Err(Error::BucketFull);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
        }
        let ensured = self.store.ensure(PAGES_PER_EDGE);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown(&self.store, &s0, &self.labels, h0);
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            lemma_states_kept(&self.store, &before.store);
            if let Into::Read(to, _) = &side {
                to.lemma_read_kept(&self.store, &s0);
            }
            assert(self.live(target));
            assert(has_key(h0, sn, out_key));
            assert(roomy_kept(&self.store, &s0, h0, h0, sn, key_at(h0, sn, out_key)));
            if has_key(h0, tn, into) {
                assert(roomy_kept(&self.store, &s0, h0, h0, tn, key_at(h0, tn, into)));
            }
        }
        ensured?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
            self.labels.lemma_narrow(label);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(sn), Ghost(out_key));
        let bucket = self.put_into(out, (h.node, target), value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost one = *self;
            lemma_elsewhere(&self.store, &mid.store, &self.labels, (self.heads@, h0), (sn, out_key), tn, into);
            assert(edge_of(sn, out_key, (target.number(), value@)) == edge_of(tn, into, (h.node.number(), value@)));
        }
        match (found_in, side) {
            (Some(b), _) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(tn), Ghost(into));
                let b = self.put_into(b, (target, h.node), value);
                targets[k] = Some(Slot {
                    node: target,
                    round: h.round,
                    bucket: b,
                });
            }
            (None, Into::Read(to, _)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(places(&self.store, tn) == places(&mid.store, tn));
                    to.lemma_read_kept(&self.store, &mid.store);
                    assert(is_at(self.heads@, sn, key_at(self.heads@, sn, out_key)));
                    assert(self.labels.used(self.heads@[sn][key_at(self.heads@, sn, out_key)].spec_key().label_of()));
                }
                self.insert_half((target, to), None, into, h.node, value);
                targets[k] = None;
            }
            (None, Into::Hand(_)) => {}
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_beside(&before, &mid, &one, h, (target, value@, bucket), (old(targets)@, targets@), k as int);
            lemma_loops_insert(before.edges(), (h.node.number(), h.label, target.number(), value@));
        }
        self.count_on(Counts::new(1, 0, 0));
        Ok(bucket)
    }

    /// The bucket of `h`'s label into `target`: the one at hand in `slot` if it is of `h`'s
    /// round and `target`'s, or else the one found reading `target`'s record.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edge_with`] when `target` cannot take the edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
            match slot {
                Some(x) => x.round == h.round && x.node.number() == target.number()
                    ==> self.live(x.node) && self.holds_bucket(x.node, Key::of(h.label, Direction::Incoming), x.bucket),
                None => true,
            },
        ensures
            match r {
                Ok(Into::Hand(b)) => self.live(target) && self.holds_bucket(target, Key::of(h.label, Direction::Incoming), b),
                Ok(Into::Read(to, found)) => {
                    &&& self.live(target)
                    &&& to.read_from(&self.store)
                    &&& to.node_of() == target.number()
                    &&& found matches Some(b) ==> self.holds_bucket(target, Key::of(h.label, Direction::Incoming), b)
                    &&& found is None ==> !has_key(self.heads@, target.number() as int, Key::of(h.label, Direction::Incoming))
                        && room_of(self.store.record_bytes(target.number() as int)) >= 1
                },
                Err(_) => true,
            },
    ))]
    fn side_for(&self, h: Held, target: NodeId, slot: Option<Slot>) -> Result<Into, Error> {
        let hand = match slot {
            Some(x) => {
                if x.round == h.round && x.node.id() == target.id() {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        NodeId::lemma_numbered(x.node, target);
                    }
                    Some(x.bucket)
                } else {
                    None
                }
            }
            None => None,
        };
        if let Some(b) = hand {
            return Ok(Into::Hand(b));
        }
        let Some(to) = Record::read(&self.store, target.id()) else {
            return Err(Error::UnknownNode);
        };
        if to.mark() != 0 {
            return Err(Self::refused(to.mark()));
        }
        let found = self.find_key(&to, Key::new(h.label, Direction::Incoming));
        #[cfg(verus_keep_ghost)]
        proof! {
            to.lemma_room(&self.store);
            to.lemma_mark(&self.store);
            to.lemma_node(&self.store);
        }
        if found.is_none() && !to.has_room_for(1) {
            return Err(Error::TooManyKeys);
        }
        Ok(Into::Read(to, found))
    }

    /// Puts an edge to `other` carrying `value` in `bucket`, node `n`'s bucket of `key`,
    /// returning the bucket as it is then. Not inlined, so that inserting into a bucket is
    /// inlined into one more caller only, which keeps [`Self::add_edge`] as fast as it was.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            0 <= n < old(self).heads@.len(),
            n == ends.0.number(),
            has_key(old(self).heads@, n, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, n, key_at(old(self).heads@, n, key)),
            bucket.roomy_in(&old(self).store),
            value@.len() == old(self).labels.width_of(key.label_of()).size(),
            old(self).store.spare() >= 8,
        ensures
            final(self).tally == old(self).tally,
            final(self).put_half(old(self), n, key, (ends.1.number(), value@)),
            final(self).store.spare() + 8 >= old(self).store.spare(),
            final(self).heads@[n].len() == old(self).heads@[n].len(),
            has_key(final(self).heads@, n, key),
            r == bucket_at(&final(self).store, final(self).heads@, n, key_at(final(self).heads@, n, key)),
    ))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the edge goes in and the bucket stays right"
    )]
    #[inline(never)]
    pub(super) fn put_into(
        &mut self,
        bucket: Bucket,
        ends: (NodeId, NodeId),
        value: &[u8],
    ) -> Bucket {
        let (owner, other) = ends;
        let width = self.labels.width(bucket.key().label());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost mut relaid = false;
            self.lemma_bucket_of(n, key);
            self.labels.lemma_narrow(key.label_of());
        }
        let mut bucket = match bucket.widening(width, other.id()) {
            Some(size) => {
                let Some(mut record) = Record::read(&self.store, owner.id()) else {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(false);
                    }
                    return bucket;
                };
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost j = key_at(h0, n, key);
                    assert(node_ok(&s0, &self.labels, h0, n));
                    assert(crate::record::entry_ok(&s0, &self.labels, n, h0[n], j));
                    Bucket::lemma_of(places(&s0, n)[j], h0[n][j]);
                    crate::bucket::lemma_fitted(bucket.head_of(), bucket.place_of().slot_of());
                    bucket.head_of().lemma_laid_full(bucket.place_of().slot_of(), width);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(
                    Ghost(h0[n]),
                    Ghost(j),
                    Ghost(Ids::holding_spec(other.number()))
                );
                let wide = record.widen(
                    &mut self.store,
                    &mut self.scratch,
                    &self.labels,
                    &bucket,
                    size,
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    let later = choose|later: Seq<Head>| {
                        &&& #[trigger] relisted(&self.store, &s0, &self.labels, n, h0[n], later)
                        &&& later[j] == wide.head_of()
                        &&& places(&self.store, n)[j] == wide.place_of()
                    };
                    lemma_relisted(&self.store, &s0, &self.labels, h0, n, later, key);
                    self.heads@ = h0.update(n, later);
                    relaid = true;
                    assert(is_at(h0, n, j));
                    assert(carried(&self.store, &s0, &self.labels, self.heads@, h0, n, j, j));
                    lemma_key_at(&self.store, &self.labels, self.heads@, n, j);
                    wide.lemma_parts();
                }
                wide
            }
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let j = key_at(h0, n, key);
                    Bucket::lemma_of(places(&s0, n)[j], h0[n][j]);
                    assert(bucket.head_of().spec_key() == key);
                }
                bucket
            }
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
            let ghost i = key_at(h1, n, key);
            let ghost width = width_at(&self.labels, h1, n, i);
            self.lemma_bucket_of(n, key);
            self.labels.lemma_narrow(key.label_of());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(width));
        bucket.insert(&mut self.store, &mut self.scratch, other.id(), value);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_took(&self.store, &s1, &self.labels, h1, (n, i), bucket, (other.number(), value@));
            self.heads@ = edit(h1, n, i, bucket.head_of());
            lemma_key_at(&self.store, &self.labels, self.heads@, n, i);
            assert forall|m: int, j: int| is_at(self.heads@, m, j)
                implies #[trigger] self.labels.used(self.heads@[m][j].spec_key().label_of()) by {
                assert(is_at(h1, m, j));
                assert(self.heads@[m][j].spec_key() == h1[m][j].spec_key());
            }
            if relaid {
                lemma_stays_then((&s0, &s1, &self.store), (h0, h1, self.heads@), n, key);
                assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {
                    assert(mark_of(&s1, m) == mark_of(&s0, m) && tail_of(&s1, m) == tail_of(&s0, m));
                }
                assert forall|o: Direction| o != key.direction_of()
                    implies #[trigger] half(&self.store, &self.labels, self.heads@, o) == half(&s0, &self.labels, h0, o) by {
                    assert(half(&self.store, &self.labels, self.heads@, o) == half(&s1, &self.labels, h1, o));
                    assert(half(&s1, &self.labels, h1, o) == half(&s0, &self.labels, h0, o));
                }
                assert(half(&s1, &self.labels, h1, key.direction_of()) == half(&s0, &self.labels, h0, key.direction_of()));
            }
        }
        bucket
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// The value an edge adds is its own, or else zeros.
    pub(super) proof fn lemma_edge_value<'a>(&self, e: Edge<'a>)
        ensures
            match e.value_of() {
                Some(v) => self.edge_from(e).3 == v,
                None => forall|i: int| 0 <= i < self.edge_from(e).3.len() ==> self.edge_from(e).3[i] == 0u8,
            },
    {
    }
}

} // verus!
