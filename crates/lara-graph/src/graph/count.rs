//! How many edges a graph holds, kept up to date as it changes so that counting them walks
//! nothing.
//!
//! A [`Tally`] knows the count, or knows that it does not: a graph reopened from a memory whose
//! count was not written back after its last change has to walk its buckets once to learn it.
//!
//! How many nodes the graph is deleting and has deleted rides in the tally too, so that the
//! nodes that are live are counted without reading their records: known together with the
//! edges' counts, written back with them and counted again with them.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::bucket::read;
use crate::edge::{Direction, NodeId};
use crate::neighbors::Neighbors;
use crate::node::NodeState;
use crate::record::Record;
use crate::store::memory::Memory;

#[cfg(verus_keep_ghost)]
verus! {

/// An edge as the graph's halves hold it: source, label, target and value.
type Seen = (u32, Label, u32, Seq<u8>);

/// Whether `x` joins a node to itself.
pub open spec fn looped(x: Seen) -> bool {
    x.0 == x.2
}

/// The self-loops `m` holds.
pub closed spec fn loops(m: Multiset<Seen>) -> nat {
    m.filter(|x: Seen| looped(x)).len()
}

/// How many undirected edges `m` holds when it holds each from both of its ends: a self-loop is
/// there once, every other edge twice.
pub open spec fn pairs(m: Multiset<Seen>) -> nat {
    ((m.len() + loops(m)) / 2) as nat
}

/// An empty multiset has no loops.
pub(crate) proof fn lemma_no_loops(m: Multiset<Seen>)
    requires
        m.len() == 0,
    ensures
        loops(m) == 0,
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(m =~= Multiset::empty());
    assert(m.filter(|x: Seen| looped(x)) =~= Multiset::empty());
}

/// One more `x` adds one end, and one loop when it is one.
pub(crate) proof fn lemma_loops_insert(m: Multiset<Seen>, x: Seen)
    ensures
        m.insert(x).len() == m.len() + 1,
        loops(m.insert(x)) == loops(m) + if looped(x) { 1nat } else { 0nat },
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let f = |y: Seen| looped(y);
    if looped(x) {
        assert(m.insert(x).filter(f) =~= m.filter(f).insert(x));
    } else {
        assert(m.insert(x).filter(f) =~= m.filter(f));
    }
}

/// One `x` fewer, of those `m` holds, takes one end, and one loop when it is one.
pub(crate) proof fn lemma_loops_remove(m: Multiset<Seen>, x: Seen)
    requires
        m.count(x) > 0,
    ensures
        m.remove(x).len() + 1 == m.len(),
        loops(m.remove(x)) + if looped(x) { 1nat } else { 0nat } == loops(m),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(m.remove(x).insert(x) =~= m);
    lemma_loops_insert(m.remove(x), x);
}

/// No more of `m` are self-loops than `m` holds.
pub(crate) proof fn lemma_loops_most(m: Multiset<Seen>)
    ensures
        loops(m) <= m.len(),
    decreases m.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if m.len() == 0 {
        lemma_no_loops(m);
    } else {
        let x = m.choose();
        lemma_loops_remove(m, x);
        lemma_loops_most(m.remove(x));
    }
}

/// Adding an undirected edge at both ends, `x` and its mirror when `x` is no loop, adds two
/// ends, or one end and one loop.
pub(crate) proof fn lemma_pair_added(m: Multiset<Seen>, x: Seen, now: Multiset<Seen>)
    requires
        now == if looped(x) { m.insert(x) } else { m.insert(x).insert((x.2, x.1, x.0, x.3)) },
    ensures
        now.len() == m.len() + if looped(x) { 1nat } else { 2nat },
        loops(now) == loops(m) + if looped(x) { 1nat } else { 0nat },
{
    lemma_loops_insert(m, x);
    if !looped(x) {
        lemma_loops_insert(m.insert(x), (x.2, x.1, x.0, x.3));
    }
}

/// Taking an undirected edge from both ends, `x` and its mirror when `x` is no loop, takes two
/// ends, or one end and one loop.
pub(crate) proof fn lemma_pair_removed(m: Multiset<Seen>, x: Seen, now: Multiset<Seen>)
    requires
        m.count(x) > 0,
        m.count(x) == m.count((x.2, x.1, x.0, x.3)),
        now == if looped(x) { m.remove(x) } else { m.remove(x).remove((x.2, x.1, x.0, x.3)) },
    ensures
        now.len() + if looped(x) { 1nat } else { 2nat } == m.len(),
        loops(now) + if looped(x) { 1nat } else { 0nat } == loops(m),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_loops_remove(m, x);
    if !looped(x) {
        assert(m.remove(x).count((x.2, x.1, x.0, x.3)) == m.count((x.2, x.1, x.0, x.3)));
        lemma_loops_remove(m.remove(x), (x.2, x.1, x.0, x.3));
    }
}

/// Changing what `x` holds to `y`, of the same ends, keeps the ends and the loops.
pub(crate) proof fn lemma_loops_swap(m: Multiset<Seen>, x: Seen, y: Seen)
    requires
        m.count(x) > 0,
        y.0 == x.0,
        y.2 == x.2,
    ensures
        m.remove(x).insert(y).len() == m.len(),
        loops(m.remove(x).insert(y)) == loops(m),
{
    lemma_loops_remove(m, x);
    lemma_loops_insert(m.remove(x), y);
}

/// The ends and loops of a sum are those of its parts.
pub(crate) proof fn lemma_loops_add(a: Multiset<Seen>, b: Multiset<Seen>)
    ensures
        a.add(b).len() == a.len() + b.len(),
        loops(a.add(b)) == loops(a) + loops(b),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let f = |y: Seen| looped(y);
    assert(a.add(b).filter(f) =~= a.filter(f).add(b.filter(f)));
}

} // verus!

/// The count a [`Tally`] keeps when it knows it: the directed edges, and the undirected
/// edges' ends and self-loops, from which the undirected edges follow.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Counts {
    directed: u64,
    ends: u64,
    loops: u64,
}

/// Whether the counts the memory holds still hold: they are written back by `sync`, and marked
/// stale before the first change after that, so that a graph reopened after a crash counts again.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mark {
    /// The memory's counts hold, until the graph changes.
    Clean,
    /// The memory's counts are marked as not holding.
    Stale,
}

/// What a graph knows of how many edges it holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tally {
    /// It holds as many edges as the first says, and is deleting and has deleted as many nodes
    /// as the second.
    Known(Counts, Census),
    /// It has to count them.
    Unknown,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Counts {
    /// The directed edges.
    pub(crate) closed spec fn directed_of(self) -> nat {
        self.directed as nat
    }

    /// The undirected edges' ends, a self-loop's once.
    pub(crate) closed spec fn ends_of(self) -> nat {
        self.ends as nat
    }

    /// The undirected self-loops.
    pub(crate) closed spec fn loops_of(self) -> nat {
        self.loops as nat
    }
}

impl Tally {
    /// The tally is right for a graph of `directed` directed edges and undirected ones of
    /// `ends` ends and `loops` self-loops: it says so, or it does not know.
    pub(crate) open spec fn holds(self, directed: nat, ends: nat, loops: nat) -> bool {
        match self {
            Tally::Known(c, _) => c.directed_of() == directed && c.ends_of() == ends && c.loops_of() == loops,
            Tally::Unknown => true,
        }
    }

    /// The tally is right for a graph deleting `nodes.0` nodes that has deleted `nodes.1`: it
    /// says so, or it does not know.
    pub(crate) open spec fn counts(self, nodes: (nat, nat)) -> bool {
        match self {
            Tally::Known(_, n) => n.deleting_of() == nodes.0 && n.deleted_of() == nodes.1,
            Tally::Unknown => true,
        }
    }

    /// `after` says of the edges what the tally does, where `after` knows.
    pub(crate) open spec fn edges_as(self, after: Self) -> bool {
        forall|d: nat, e: nat, l: nat| self.holds(d, e, l) ==> #[trigger] after.holds(d, e, l)
    }

    /// `after` says of the nodes what the tally does, where `after` knows.
    pub(crate) open spec fn nodes_as(self, after: Self) -> bool {
        forall|n: (nat, nat)| self.counts(n) ==> #[trigger] after.counts(n)
    }
}

impl<M: Memory> Graph<M> {
    /// The graph holds the edges, nodes, label widths, node states and node labels `before`
    /// does.
    pub open spec fn same_as(&self, before: &Self) -> bool {
        &&& self.edges() == before.edges()
        &&& self.undirected() == before.undirected()
        &&& self.nodes() == before.nodes()
        &&& forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l)
        &&& forall|n: NodeId| #[trigger] self.state(n) == before.state(n)
        &&& forall|n: NodeId| #[trigger] self.labels_of(n) == before.labels_of(n)
    }

    /// The graph's counts are `before`'s with one edge from node `s` to node `t` added in
    /// direction `d`: a directed edge, or an undirected one's two ends, or a self-loop's one end.
    pub(super) open spec fn linked_counts(&self, before: &Self, d: Direction, s: u32, t: u32) -> bool {
        let (c, b) = (self.counts(), before.counts());
        if d != Direction::Undirected {
            c == (b.0 + 1, b.1, b.2)
        } else if s == t {
            c == (b.0, b.1 + 1, b.2 + 1)
        } else {
            c == (b.0, b.1 + 2, b.2)
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Counts {
    /// A count of `directed` directed edges, and undirected ones of `ends` ends and `loops`
    /// self-loops.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.directed_of() == directed,
            r.ends_of() == ends,
            r.loops_of() == loops,
    ))]
    pub(crate) const fn new(directed: u64, ends: u64, loops: u64) -> Self {
        Self {
            directed,
            ends,
            loops,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tally {
    /// The tally of an empty graph.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.holds(0, 0, 0),
            r.counts((0, 0)),
    ))]
    pub(crate) const fn empty() -> Self {
        Self::Known(Counts::new(0, 0, 0), Census::new(0, 0))
    }

    /// The tally of `counts`' edges and `nodes`' nodes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.holds(counts.directed_of(), counts.ends_of(), counts.loops_of()),
            r.counts((nodes.deleting_of(), nodes.deleted_of())),
    ))]
    const fn known(counts: Counts, nodes: Census) -> Self {
        Self::Known(counts, nodes)
    }

    /// The tally once edges of `by`'s counts are added; unknown should a count pass a `u64`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>
        requires
            self.holds(was.0, was.1, was.2),
        ensures
            r.holds(was.0 + by.directed_of(), was.1 + by.ends_of(), was.2 + by.loops_of()),
            self.nodes_as(r),
    ))]
    pub(crate) fn grown(self, by: Counts) -> Self {
        let Self::Known(c, nodes) = self else {
            return Self::Unknown;
        };
        let (Some(directed), Some(ends), Some(loops)) = (
            c.directed.checked_add(by.directed),
            c.ends.checked_add(by.ends),
            c.loops.checked_add(by.loops),
        ) else {
            return Self::Unknown;
        };
        Self::Known(Counts::new(directed, ends, loops), nodes)
    }

    /// The tally once edges of `by`'s counts, of those it holds, are removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>
        requires
            self.holds(was.0, was.1, was.2),
            by.directed_of() <= was.0,
            by.ends_of() <= was.1,
            by.loops_of() <= was.2,
        ensures
            r.holds((was.0 - by.directed_of()) as nat, (was.1 - by.ends_of()) as nat, (was.2 - by.loops_of()) as nat),
            self.nodes_as(r),
    ))]
    pub(crate) fn shrunk(self, by: Counts) -> Self {
        match self {
            Self::Known(c, nodes) => Self::Known(
                Counts::new(
                    c.directed - by.directed,
                    c.ends - by.ends,
                    c.loops - by.loops,
                ),
                nodes,
            ),
            Self::Unknown => Self::Unknown,
        }
    }

    /// How many edges, when the tally knows: the directed ones and the undirected ones, each
    /// once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>
        requires
            self.holds(was.0, was.1, was.2),
        ensures
            r matches Some(t) ==> t == was.0 + (was.1 + was.2) / 2,
            r is None <==> self is Unknown,
    ))]
    pub(crate) fn total(self) -> Option<u128> {
        match self {
            Self::Known(c, _) => Some(joined(
                u128::from(c.directed),
                u128::from(c.ends),
                u128::from(c.loops),
            )),
            Self::Unknown => None,
        }
    }

    /// The tally as the memory's header keeps it: the edges' counts and 0, or 1 when they are
    /// unknown, and the nodes' counts.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>, Ghost(were): Ghost<(nat, nat)>
        requires
            self.holds(was.0, was.1, was.2),
            self.counts(were),
        ensures
            r.0.3 == 0 ==> r.0.0 == was.0 && r.0.1 == was.1 && r.0.2 == was.2,
            r.0.3 == 0 ==> r.1.0 == were.0 && r.1.1 == were.1,
            r.0.3 == 0 <==> self is Known,
            r.0.3 <= 1,
    ))]
    pub(crate) const fn stored(self) -> ((u64, u64, u64, u64), (u64, u64)) {
        match self {
            Self::Known(c, n) => ((c.directed, c.ends, c.loops, 0), n.stored()),
            Self::Unknown => ((0, 0, 0, 1), (0, 0)),
        }
    }

    /// The tally and mark of the counts a memory's header keeps, `fields` and
    /// `nodes` as [`Self::stored`] gives them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>, Ghost(were): Ghost<(nat, nat)>
        requires
            fields.3 == 0 ==> fields.0 == was.0 && fields.1 == was.1 && fields.2 == was.2,
            fields.3 == 0 ==> nodes.0 == were.0 && nodes.1 == were.1,
        ensures
            r.0.holds(was.0, was.1, was.2),
            r.0.counts(were),
    ))]
    pub(crate) fn read(fields: (u64, u64, u64, u64), nodes: (u64, u64)) -> (Self, Mark) {
        if fields.3 != 0 {
            return (Self::Unknown, Mark::Stale);
        }
        let tally = Self::Known(
            Counts::new(fields.0, fields.1, fields.2),
            Census::new(nodes.0, nodes.1),
        );
        (tally, Mark::Clean)
    }

    /// The tally and mark of the counts a memory's header keeps, `fields` and `nodes` as
    /// [`Self::stored`] gives them, when they are the counts the graph's nodes and buckets were
    /// found to hold, `found`: unless the header marks them stale.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(t) ==> t.0.holds(found.0.0 as nat, found.0.1 as nat, found.0.2 as nat)
                && t.0.counts((found.1.0 as nat, found.1.1 as nat)),
            (fields.3 == 0 ==> fields.0 == found.0.0 && fields.1 == found.0.1 && fields.2 == found.0.2
                && nodes.0 == found.1.0 && nodes.1 == found.1.1) ==> r is Some,
    ))]
    pub(crate) fn checked(
        fields: (u64, u64, u64, u64),
        nodes: (u64, u64),
        found: ((u128, u128, u128), (u64, u64)),
    ) -> Option<(Self, Mark)> {
        let (edges, census) = found;
        let counted = u128::from(fields.0) == edges.0
            && u128::from(fields.1) == edges.1
            && u128::from(fields.2) == edges.2;
        let censused = nodes.0 == census.0 && nodes.1 == census.1;
        if fields.3 == 0 && !(counted && censused) {
            None
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(
                Ghost((edges.0 as nat, edges.1 as nat, edges.2 as nat)),
                Ghost((census.0 as nat, census.1 as nat))
            );
            let read = Self::read(fields, nodes);
            Some(read)
        }
    }

    /// The tally once a node leaves state `from` for state `to`; unknown should a count pass a
    /// `u64`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(were): Ghost<(nat, nat)>
        requires
            self.counts(were),
            from == NodeState::Deleting ==> were.0 >= 1,
            from == NodeState::Deleted ==> were.1 >= 1,
        ensures
            self.edges_as(r),
            forall|n: (nat, nat)| (n.0 as int, n.1 as int) == Census::shifted(were, from, to) ==> #[trigger] r.counts(n),
    ))]
    #[inline]
    pub(crate) fn moved(self, from: NodeState, to: NodeState) -> Self {
        let Self::Known(c, nodes) = self else {
            return Self::Unknown;
        };
        match nodes.moved(from, to) {
            Some(nodes) => Self::Known(c, nodes),
            None => Self::Unknown,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// How many edges there are, directed and undirected, each once: from the tally the graph
    /// keeps, or else by walking every bucket. At most `u64::MAX`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == if self.edge_total() <= u64::MAX { self.edge_total() } else { u64::MAX as nat },
    ))]
    #[must_use]
    pub(crate) fn edge_count_inner(&self) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.counts()));
        let known = self.tally.total();
        if let Some(total) = known {
            return saturate(total);
        }
        let (directed, ends, looped) = self.walk_counts();
        saturate(joined(directed, ends, looped))
    }

    /// Counts the edges again by walking every bucket, and the nodes being deleted and deleted
    /// by reading every record, so that [`Self::edge_count`] takes no walk: for a graph opened from a memory whose count was not written back.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).same_as(old(self)),
    ))]
    pub(crate) fn recount(&mut self) {
        let (directed, ends, looped) = self.walk_counts();
        let nodes = self.walk_states();
        let tally = match (narrow(directed), narrow(ends), narrow(looped)) {
            (Some(d), Some(e), Some(l)) => Tally::known(Counts::new(d, e, l), nodes),
            _ => Tally::Unknown,
        };
        self.retally(tally);
    }

    /// How many edges a walk of every bucket finds, beside the tally [`Self::edge_count`] keeps.
    #[cfg(test)]
    pub(crate) fn walked_count(&self) -> u64 {
        let (directed, ends, looped) = self.walk_counts();
        saturate(joined(directed, ends, looped))
    }

    /// Whether the graph knows how many edges it has without a walk.
    #[cfg(test)]
    pub(crate) const fn counts_known(&self) -> bool {
        matches!(self.tally, Tally::Known(..))
    }

    /// The counts of the edges, walking every bucket: the directed edges, and the undirected
    /// edges' ends and self-loops.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r.0 == self.edges().len(),
            r.1 == self.undirected().len(),
            r.2 == loops(self.undirected()),
            r.0 <= 0xFFFF_FFFF * 0x1_0000_0000_0000_0000,
            r.1 <= 0xFFFF_FFFF * 0x1_0000_0000_0000_0000,
            r.2 <= 0xFFFF_FFFF * 0x1_0000_0000_0000_0000,
    ))]
    fn walk_counts(&self) -> (u128, u128, u128) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost heads = self.heads@;
            let ghost fo = terms(&self.store, &self.labels, heads, Direction::Outgoing);
            let ghost fu = terms(&self.store, &self.labels, heads, Direction::Undirected);
            let ghost lens = widths(heads);
            self.store.lemma_most_nodes();
            lemma_rows_none(fo, lens, 0);
            lemma_rows_none(fu, lens, 0);
            lemma_half_rows(&self.store, &self.labels, heads, Direction::Outgoing);
            lemma_half_rows(&self.store, &self.labels, heads, Direction::Undirected);
        }
        let nodes = self.store.node_count();
        let (mut directed, mut ends, mut looped) = (0_u128, 0_u128, 0_u128);
        let mut seen = Neighbors::new();
        let mut v: u64 = 0;
        // Bound: nodes: once a node.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            heads == self.heads@,
            fo == terms(&self.store, &self.labels, heads, Direction::Outgoing),
            fu == terms(&self.store, &self.labels, heads, Direction::Undirected),
            lens == widths(heads),
            nodes == self.nodes(),
            nodes == heads.len(),
            nodes <= 0xFFFF_FFFF,
            v <= nodes,
            directed == rows(fo, lens, v as int).len(),
            ends == rows(fu, lens, v as int).len(),
            looped == loops(rows(fu, lens, v as int)),
            directed <= v * 0x1_0000_0000_0000_0000,
            ends <= v * 0x1_0000_0000_0000_0000,
            looped <= v * 0x1_0000_0000_0000_0000,
        decreases nodes - v,
        ))]
        while v < nodes {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = v as int;
                lemma_rows_none(fo, lens, n);
                lemma_rows_none(fu, lens, n);
            }
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "a node number, below 2^32"
            )]
            let Some(record) = Record::read(&self.store, v as u32) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return (directed, ends, looped);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(node_ok(&self.store, &self.labels, heads, n));
                record.lemma_heads(&self.store, &self.labels, heads[n]);
                record.lemma_count(&self.store);
            }
            let (d, e, l) = self.node_counts(&record, v, &mut seen);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(record.count() * 0x1_0000_0000 <= 0x1_0000_0000_0000_0000) by (nonlinear_arith)
                    requires
                        record.count() <= u32::MAX;
                lemma_rows_step(fo, lens, n);
                lemma_rows_step(fu, lens, n);
            }
            directed += d;
            ends += e;
            looped += l;
            v += 1;
        }
        (directed, ends, looped)
    }

    /// The counts of the edges in node `v`'s buckets, `record`'s, as [`Self::walk_counts`] sums
    /// them; `seen` is a scratch list.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            record.read_from(&self.store),
            record.lists_owned(&self.store),
            record.node_of() == v as int,
            v < self.heads@.len(),
            record.count() == self.heads@[v as int].len(),
        ensures
            r.0 == row(terms(&self.store, &self.labels, self.heads@, Direction::Outgoing), v as int, record.count() as int).len(),
            r.1 == row(terms(&self.store, &self.labels, self.heads@, Direction::Undirected), v as int, record.count() as int).len(),
            r.2 == loops(row(terms(&self.store, &self.labels, self.heads@, Direction::Undirected), v as int, record.count() as int)),
            r.0 <= record.count() * 0x1_0000_0000,
            r.1 <= record.count() * 0x1_0000_0000,
            r.2 <= record.count() * 0x1_0000_0000,
            record.count() <= u32::MAX,
    ))]
    fn node_counts(&self, record: &Record, v: u64, seen: &mut Neighbors) -> (u128, u128, u128) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost heads = self.heads@;
            let ghost fo = terms(&self.store, &self.labels, heads, Direction::Outgoing);
            let ghost fu = terms(&self.store, &self.labels, heads, Direction::Undirected);
            let ghost n = v as int;
            self.store.lemma_most_nodes();
            lemma_rows_none(fo, widths(heads), n);
            lemma_rows_none(fu, widths(heads), n);
        }
        let (mut directed, mut ends, mut looped) = (0_u128, 0_u128, 0_u128);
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
            n == v,
            v < heads.len(),
            heads == self.heads@,
            fo == terms(&self.store, &self.labels, heads, Direction::Outgoing),
            fu == terms(&self.store, &self.labels, heads, Direction::Undirected),
            heads.len() <= 0xFFFF_FFFF,
            len == heads[n].len(),
            len == record.count(),
            i <= len,
            directed == row(fo, n, i as int).len(),
            ends == row(fu, n, i as int).len(),
            looped == loops(row(fu, n, i as int)),
            directed <= i * 0x1_0000_0000,
            ends <= i * 0x1_0000_0000,
            looped <= i * 0x1_0000_0000,
        decreases len - i,
        ))]
        while i < len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(node_ok(&self.store, &self.labels, heads, n));
                record.lemma_heads(&self.store, &self.labels, heads[n]);
                Bucket::lemma_of(places(&self.store, n)[i as int], heads[n][i as int]);
                assert(held(&self.store, n, bucket_at(&self.store, heads, n, i as int)));
            }
            let Some(b) = record.nth_on(&self.store, i, &mut walk) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return (directed, ends, looped);
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost j = i as int;
                let ghost key = heads[n][j].spec_key();
                let ghost width = width_at(&self.labels, heads, n, j);
                let ghost es = b.edges_in(&self.store, width);
                lemma_held_at(&self.store, &self.labels, heads, n, j, b);
                lemma_key_at(&self.store, &self.labels, heads, n, j);
                self.lemma_bucket_of(n, key);
                b.lemma_count(&self.store, n, width);
                lemma_edges_from_counts(n, key, es);
                lemma_row_step(fo, n, j);
                lemma_row_step(fu, n, j);
                lemma_no_loops(Multiset::<Edge>::empty());
                assert(b.head_of() == heads[n][j]);
                assert(fo(n, j) == half_at(&self.store, &self.labels, heads, Direction::Outgoing, n, j));
                assert(bucket_at(&self.store, heads, n, j).edges_in(&self.store, width_at(&self.labels, heads, n, j)) == es);
                assert(half_at(&self.store, &self.labels, heads, Direction::Outgoing, n, j) == if key.direction_of() == Direction::Outgoing { edges_from(n, key, es) } else { Multiset::empty() });
                assert(fo(n, j) == if key.direction_of() == Direction::Outgoing { edges_from(n, key, es) } else { Multiset::empty() });
                assert(fu(n, j) == if key.direction_of() == Direction::Undirected { edges_from(n, key, es) } else { Multiset::empty() });
                assert(Multiset::<Edge>::empty().len() == 0) by {
                    broadcast use vstd::multiset::group_multiset_axioms;
                }
            }
            let count = u128::from(b.count());
            match b.key().direction() {
                Direction::Outgoing => directed += count,
                Direction::Undirected => {
                    ends += count;
                    seen.clear();
                    let mut buffer = self.buffer.take();
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(n), Ghost(width));
                    read::neighbors(&b, &self.store, &mut buffer, seen);
                    self.buffer.put(buffer);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(seen@ =~= targets(es));
                    }
                    looped += u128::from(seen.count_of(v));
                }
                Direction::Incoming => {}
            }
            i += 1;
        }
        (directed, ends, looped)
    }

    /// Counts edges of `added`'s counts, added since the tally was right.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).fit(),
            added.directed_of() <= old(self).counts().0,
            added.ends_of() <= old(self).counts().1,
            added.loops_of() <= old(self).counts().2,
            old(self).tally.holds(
                (old(self).counts().0 - added.directed_of()) as nat,
                (old(self).counts().1 - added.ends_of()) as nat,
                (old(self).counts().2 - added.loops_of()) as nat,
            ),
            old(self).tally.counts(old(self).census_of()),
        ensures
            final(self).inv(),
            final(self).store == old(self).store,
            final(self).labels == old(self).labels,
            final(self).heads == old(self).heads,
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).scratch == old(self).scratch,
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| #[trigger] final(self).state(n) == old(self).state(n),
            forall|n: NodeId| #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
    ))]
    #[inline]
    pub(super) fn count_on(&mut self, added: Counts) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((
            (self.counts().0 - added.directed_of()) as nat,
            (self.counts().1 - added.ends_of()) as nat,
            (self.counts().2 - added.loops_of()) as nat,
        )));
        let grown = self.tally.grown(added);
        self.retally(grown);
    }

    /// Counts out edges of `gone`'s counts, removed since the tally was right.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).fit(),
            old(self).tally.holds(
                old(self).counts().0 + gone.directed_of(),
                old(self).counts().1 + gone.ends_of(),
                old(self).counts().2 + gone.loops_of(),
            ),
            old(self).tally.counts(old(self).census_of()),
        ensures
            final(self).inv(),
            final(self).store == old(self).store,
            final(self).labels == old(self).labels,
            final(self).heads == old(self).heads,
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).scratch == old(self).scratch,
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| #[trigger] final(self).state(n) == old(self).state(n),
            forall|n: NodeId| #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
    ))]
    #[inline]
    pub(super) fn count_off(&mut self, gone: Counts) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((
            self.counts().0 + gone.directed_of(),
            self.counts().1 + gone.ends_of(),
            self.counts().2 + gone.loops_of(),
        )));
        let shrunk = self.tally.shrunk(gone);
        self.retally(shrunk);
    }

    /// Puts `tally`, right for the graph's edges, in place.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).fit(),
            old(self).tallied(tally),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).store == old(self).store,
            final(self).labels == old(self).labels,
            final(self).heads == old(self).heads,
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).scratch == old(self).scratch,
            final(self).tally == tally,
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| #[trigger] final(self).state(n) == old(self).state(n),
            forall|n: NodeId| #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
    ))]
    #[inline]
    pub(super) fn retally(&mut self, tally: Tally) {
        self.tally = tally;
    }

    /// Marks the counts the memory holds as stale, before the first change to the edges since
    /// they were written ([`Self::sync`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            forall|i: int| #[trigger] final(self).store.spec_record_at(i) == old(self).store.spec_record_at(i),
            forall|i: int| #[trigger] final(self).store.record_bytes(i) == old(self).store.record_bytes(i),
            final(self).labels == old(self).labels,
            final(self).heads == old(self).heads,
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).tally == old(self).tally,
            final(self).census_of() == old(self).census_of(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|n: NodeId| #[trigger] final(self).state(n) == old(self).state(n),
            forall|n: NodeId| #[trigger] final(self).labels_of(n) == old(self).labels_of(n),
    ))]
    #[inline]
    pub(super) fn stain(&mut self) {
        if matches!(self.mark, Mark::Clean) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
            }
            self.store.mark_stale();
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_rewritten(&before);
                lemma_states_kept(&self.store, &before.store);
            }
            self.mark = Mark::Stale;
        }
    }

    /// Writes the counts of the edges and of the nodes being deleted and deleted back to the
    /// memory, so that a graph opened from it knows them without walking its buckets. [`Self::into_memory`] does so too; a graph kept
    /// in a memory it does not give back, such as a canister's stable memory, calls this before
    /// it stops (`pre_upgrade`). Without it the graph still opens right, and counts its edges
    /// once, at the first [`Self::edge_count`] or [`Self::recount`].
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_as(old(self)),
    ))]
    pub(crate) fn sync(&mut self) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.counts()), Ghost(self.census_of()));
        let (fields, nodes) = self.tally.stored();
        self.store.write_tally(fields, nodes);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_rewritten(&before);
        }
        self.mark = if fields.3 == 0 {
            Mark::Clean
        } else {
            Mark::Stale
        };
    }
}

/// `n`, if it fits a `u64`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(m) ==> m == n,
        r is None <==> n > u64::MAX,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "checked to fit first"
)]
const fn narrow(n: u128) -> Option<u64> {
    if n <= u64::MAX as u128 {
        Some(n as u64)
    } else {
        None
    }
}

/// `n`, or `u64::MAX` should it not fit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == if n <= u64::MAX { n } else { u64::MAX as u128 },
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "checked to fit first"
)]
const fn saturate(n: u128) -> u64 {
    if n <= u64::MAX as u128 {
        n as u64
    } else {
        u64::MAX
    }
}

/// How many edges the counts of a walk make: the directed edges, and half the undirected
/// edges' ends and self-loops (a self-loop has one end).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        directed <= 0xFFFF_FFFF * 0x1_0000_0000_0000_0000,
        ends <= 0xFFFF_FFFF * 0x1_0000_0000_0000_0000,
        looped <= 0xFFFF_FFFF * 0x1_0000_0000_0000_0000,
    ensures
        r == directed + (ends + looped) / 2,
))]
#[expect(
    clippy::manual_midpoint,
    reason = "Verus has no specification of `u128::midpoint`"
)]
const fn joined(directed: u128, ends: u128, looped: u128) -> u128 {
    directed + (ends + looped) / 2
}

/// The counts one edge from `source` to `target` adds: a directed edge, or an undirected edge's
/// two ends, or a self-loop's one end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.directed_of() == if direction == Direction::Undirected { 0nat } else { 1nat },
        r.ends_of() == if direction != Direction::Undirected { 0nat }
            else if source.number() == target.number() { 1nat } else { 2nat },
        r.loops_of() == if direction == Direction::Undirected && source.number() == target.number() { 1nat } else { 0nat },
))]
pub(super) fn link_counts(direction: Direction, source: NodeId, target: NodeId) -> Counts {
    match (direction, source.id() == target.id()) {
        (Direction::Undirected, true) => Counts::new(0, 1, 1),
        (Direction::Undirected, false) => Counts::new(0, 2, 0),
        _ => Counts::new(1, 0, 0),
    }
}

/// The nodes being deleted and the nodes deleted, as a [`Tally`] keeps them when it knows
/// them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Census {
    deleting: u64,
    deleted: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Whether a node of mark `mark` is in `state`, as a count.
pub(super) open spec fn one_in(mark: u8, state: NodeState) -> nat {
    if NodeState::of_mark(mark) == state { 1 } else { 0 }
}

/// How many of the first `k` nodes of `store` are in `state`.
pub(super) open spec fn in_state<M: Memory>(store: &Store<M>, k: nat, state: NodeState) -> nat
    decreases k,
{
    if k == 0 {
        0
    } else {
        in_state(store, (k - 1) as nat, state) + one_in(mark_of(store, k - 1), state)
    }
}

/// At most `k` of the first `k` nodes are in a state.
pub(super) proof fn lemma_in_state_most<M: Memory>(store: &Store<M>, k: nat, state: NodeState)
    ensures
        in_state(store, k, state) <= k,
    decreases k,
{
    if k > 0 {
        lemma_in_state_most(store, (k - 1) as nat, state);
    }
}

/// A store that keeps its nodes' states, and whose new nodes are live, keeps its counts.
pub(super) proof fn lemma_states_kept<M: Memory>(after: &Store<M>, before: &Store<M>)
    requires
        before.nodes() <= after.nodes(),
        forall|m: int| 0 <= m < before.nodes() ==> NodeState::of_mark(#[trigger] mark_of(after, m)) == NodeState::of_mark(mark_of(before, m)),
        forall|m: int| before.nodes() <= m < after.nodes() ==> #[trigger] mark_of(after, m) == 0,
    ensures
        in_state(after, after.nodes(), NodeState::Deleting) == in_state(before, before.nodes(), NodeState::Deleting),
        in_state(after, after.nodes(), NodeState::Deleted) == in_state(before, before.nodes(), NodeState::Deleted),
{
    lemma_in_state_same(after, before, before.nodes(), NodeState::Deleting);
    lemma_in_state_same(after, before, before.nodes(), NodeState::Deleted);
    lemma_in_state_grown(after, before.nodes(), after.nodes(), NodeState::Deleting);
    lemma_in_state_grown(after, before.nodes(), after.nodes(), NodeState::Deleted);
}

/// Stores whose first `k` nodes are in the same states have as many of them in `state`.
pub(super) proof fn lemma_in_state_same<M: Memory>(after: &Store<M>, before: &Store<M>, k: nat, state: NodeState)
    requires
        forall|m: int| 0 <= m < k ==> NodeState::of_mark(#[trigger] mark_of(after, m)) == NodeState::of_mark(mark_of(before, m)),
    ensures
        in_state(after, k, state) == in_state(before, k, state),
    decreases k,
{
    if k > 0 {
        lemma_in_state_same(after, before, (k - 1) as nat, state);
        assert(NodeState::of_mark(mark_of(after, k - 1)) == NodeState::of_mark(mark_of(before, k - 1)));
    }
}

/// A store whose node `v` alone changed its state has one node fewer in the state it left and
/// one more in the state it took.
pub(super) proof fn lemma_in_state_moved<M: Memory>(after: &Store<M>, before: &Store<M>, k: nat, v: int, state: NodeState)
    requires
        forall|m: int| 0 <= m < k && m != v ==> NodeState::of_mark(#[trigger] mark_of(after, m)) == NodeState::of_mark(mark_of(before, m)),
    ensures
        0 <= v < k ==> in_state(after, k, state) + one_in(mark_of(before, v), state)
            == in_state(before, k, state) + one_in(mark_of(after, v), state),
        !(0 <= v < k) ==> in_state(after, k, state) == in_state(before, k, state),
    decreases k,
{
    if k > 0 {
        lemma_in_state_moved(after, before, (k - 1) as nat, v, state);
        if v != k - 1 {
            assert(NodeState::of_mark(mark_of(after, k - 1)) == NodeState::of_mark(mark_of(before, k - 1)));
        }
    }
}

/// A node among the first `k` in `state` is one of those counted.
pub(super) proof fn lemma_in_state_has<M: Memory>(store: &Store<M>, k: nat, v: int, state: NodeState)
    requires
        0 <= v < k,
        NodeState::of_mark(mark_of(store, v)) == state,
    ensures
        in_state(store, k, state) >= 1,
    decreases k,
{
    if v < k - 1 {
        lemma_in_state_has(store, (k - 1) as nat, v, state);
    }
}

/// Nodes past the first `k`, all live, add none in another state.
pub(super) proof fn lemma_in_state_grown<M: Memory>(store: &Store<M>, k: nat, to: nat, state: NodeState)
    requires
        k <= to,
        state != NodeState::Live,
        forall|m: int| k <= m < to ==> #[trigger] mark_of(store, m) == 0,
    ensures
        in_state(store, to, state) == in_state(store, k, state),
    decreases to - k,
{
    if k < to {
        lemma_in_state_grown(store, k, (to - 1) as nat, state);
        assert(mark_of(store, to - 1) == 0);
    }
}

impl Census {
    /// The nodes being deleted.
    pub(crate) closed spec fn deleting_of(self) -> nat {
        self.deleting as nat
    }

    /// The nodes deleted.
    pub(crate) closed spec fn deleted_of(self) -> nat {
        self.deleted as nat
    }

    /// The counts `c` once a node leaves state `from` for state `to`.
    pub(crate) open spec fn shifted(c: (nat, nat), from: NodeState, to: NodeState) -> (int, int) {
        (
            c.0 - one_in_state(from, NodeState::Deleting) + one_in_state(to, NodeState::Deleting),
            c.1 - one_in_state(from, NodeState::Deleted) + one_in_state(to, NodeState::Deleted),
        )
    }
}

/// Whether `a` is `b`, as a count.
pub(crate) open spec fn one_in_state(a: NodeState, b: NodeState) -> nat {
    if a == b { 1 } else { 0 }
}

/// Of the first `k` nodes, those being deleted and those deleted are at most `k` together.
pub(super) proof fn lemma_in_states_most<M: Memory>(store: &Store<M>, k: nat)
    ensures
        in_state(store, k, NodeState::Deleting) + in_state(store, k, NodeState::Deleted) <= k,
    decreases k,
{
    if k > 0 {
        lemma_in_states_most(store, (k - 1) as nat);
    }
}

impl<M: Memory> Graph<M> {
    /// `tally` is right for the graph's edges and nodes.
    pub(super) open spec fn tallied(&self, tally: Tally) -> bool {
        &&& tally.holds(self.edges().len(), self.undirected().len(), loops(self.undirected()))
        &&& tally.counts(self.census_of())
    }

    /// How many nodes are being deleted, and how many are deleted.
    pub(super) open spec fn census_of(&self) -> (nat, nat) {
        (in_state(&self.store, self.store.nodes(), NodeState::Deleting), in_state(&self.store, self.store.nodes(), NodeState::Deleted))
    }

    /// How many nodes are live: neither deleted nor being deleted.
    pub closed spec fn live_nodes(&self) -> nat {
        (self.store.nodes() - self.census_of().0 - self.census_of().1) as nat
    }

    /// A graph that is `before` but for the state of node `v` counts it out of the state it
    /// left and into the state it took.
    pub(super) proof fn lemma_census_moved(&self, before: &Self, v: int)
        requires
            self.store.nodes() == before.store.nodes(),
            0 <= v < before.store.nodes(),
            forall|m: int| 0 <= m < before.store.nodes() && m != v ==> #[trigger] mark_of(&self.store, m) == mark_of(&before.store, m),
        ensures
            (self.census_of().0 as int, self.census_of().1 as int) == Census::shifted(
                before.census_of(),
                NodeState::of_mark(mark_of(&before.store, v)),
                NodeState::of_mark(mark_of(&self.store, v)),
            ),
    {
        lemma_in_state_moved(&self.store, &before.store, before.store.nodes(), v, NodeState::Deleting);
        lemma_in_state_moved(&self.store, &before.store, before.store.nodes(), v, NodeState::Deleted);
    }

    /// Graphs of as many nodes, in the same states, are deleting and have deleted as many.
    pub(super) proof fn lemma_census_same(&self, before: &Self)
        requires
            self.nodes() == before.nodes(),
            before.inv(),
            forall|n: NodeId| n.number() < before.nodes() ==> #[trigger] self.state(n) == before.state(n),
        ensures
            self.census_of() == before.census_of(),
    {
        assert forall|m: int| 0 <= m < self.store.nodes() implies NodeState::of_mark(#[trigger] mark_of(&self.store, m))
            == NodeState::of_mark(mark_of(&before.store, m)) by {
            before.store.lemma_most_nodes();
            let n = NodeId::numbered(m as u32);
            NodeId::lemma_number(m as u32);
            assert(self.state(n) == before.state(n));
        }
        lemma_in_state_same(&self.store, &before.store, self.store.nodes(), NodeState::Deleting);
        lemma_in_state_same(&self.store, &before.store, self.store.nodes(), NodeState::Deleted);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Census {
    /// A count of `deleting` nodes being deleted and `deleted` nodes deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.deleting_of() == deleting,
            r.deleted_of() == deleted,
    ))]
    const fn new(deleting: u64, deleted: u64) -> Self {
        Self { deleting, deleted }
    }

    /// The counts as the memory's header keeps them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.0 == self.deleting_of(),
            r.1 == self.deleted_of(),
    ))]
    const fn stored(self) -> (u64, u64) {
        (self.deleting, self.deleted)
    }

    /// The counts once a node leaves state `from` for state `to`; none should one pass a `u64`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            from == NodeState::Deleting ==> self.deleting_of() >= 1,
            from == NodeState::Deleted ==> self.deleted_of() >= 1,
        ensures
            r matches Some(c) ==> (c.deleting_of() as int, c.deleted_of() as int)
                == Self::shifted((self.deleting_of(), self.deleted_of()), from, to),
    ))]
    #[inline]
    fn moved(self, from: NodeState, to: NodeState) -> Option<Self> {
        let (mut deleting, mut deleted) = (self.deleting, self.deleted);
        match from {
            NodeState::Live => {}
            NodeState::Deleting => deleting -= 1,
            NodeState::Deleted => deleted -= 1,
        }
        match to {
            NodeState::Live => {}
            NodeState::Deleting => deleting = deleting.checked_add(1)?,
            NodeState::Deleted => deleted = deleted.checked_add(1)?,
        }
        Some(Self { deleting, deleted })
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// How many nodes there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.nodes(),
    ))]
    #[must_use]
    pub(crate) const fn node_count_inner(&self) -> u64 {
        self.store.node_count()
    }

    /// How many nodes are live, neither deleted nor being deleted: from the counts the graph
    /// keeps, or else by reading every node's record.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.live_nodes(),
    ))]
    #[must_use]
    pub(crate) fn live_node_count_inner(&self) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.counts()), Ghost(self.census_of()));
        let (fields, known) = self.tally.stored();
        let (deleting, deleted) = if fields.3 == 0 {
            known
        } else {
            self.walk_states().stored()
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_in_states_most(&self.store, self.store.nodes());
        }
        self.store.node_count() - deleting - deleted
    }

    /// The nodes being deleted and deleted, counted by reading every node's record.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r.deleting_of() == self.census_of().0,
            r.deleted_of() == self.census_of().1,
    ))]
    pub(super) fn walk_states(&self) -> Census {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.store.lemma_most_nodes();
        }
        let nodes = self.store.node_count();
        let (mut deleting, mut deleted) = (0_u64, 0_u64);
        let mut v: u64 = 0;
        // Bound: nodes: once a node.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            nodes == self.store.nodes(),
            nodes <= 0xFFFF_FFFF,
            v <= nodes,
            deleting == in_state(&self.store, v as nat, NodeState::Deleting),
            deleted == in_state(&self.store, v as nat, NodeState::Deleted),
        decreases nodes - v,
        ))]
        while v < nodes {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_in_state_most(&self.store, v as nat, NodeState::Deleting);
                lemma_in_state_most(&self.store, v as nat, NodeState::Deleted);
            }
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "the store's ids fit a u32 (proved); Verus has no `u32::try_from`"
            )]
            let Some(record) = Record::read(&self.store, v as u32) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return Census::new(deleting, deleted);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                record.lemma_mark(&self.store);
            }
            match NodeState::of(record.mark()) {
                NodeState::Live => {}
                NodeState::Deleting => deleting += 1,
                NodeState::Deleted => deleted += 1,
            }
            v += 1;
        }
        Census::new(deleting, deleted)
    }
}
