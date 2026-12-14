//! How many edges a graph holds, kept up to date as it changes so that counting them walks
//! nothing.
//!
//! A [`Tally`] knows the count, or knows that it does not: a graph reopened from a memory whose
//! count was not written back after its last change has to walk its buckets once to learn it.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::bucket::read;
use crate::edge::{Direction, NodeId};
use crate::neighbors::Neighbors;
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
    /// It holds as many as these say.
    Known(Counts),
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
            Tally::Known(c) => c.directed_of() == directed && c.ends_of() == ends && c.loops_of() == loops,
            Tally::Unknown => true,
        }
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
    ))]
    pub(crate) const fn empty() -> Self {
        Self::Known(Counts::new(0, 0, 0))
    }

    /// The tally once edges of `by`'s counts are added; unknown should a count pass a `u64`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>
        requires
            self.holds(was.0, was.1, was.2),
        ensures
            r.holds(was.0 + by.directed_of(), was.1 + by.ends_of(), was.2 + by.loops_of()),
    ))]
    pub(crate) fn grown(self, by: Counts) -> Self {
        let Self::Known(c) = self else {
            return Self::Unknown;
        };
        let (Some(directed), Some(ends), Some(loops)) = (
            c.directed.checked_add(by.directed),
            c.ends.checked_add(by.ends),
            c.loops.checked_add(by.loops),
        ) else {
            return Self::Unknown;
        };
        Self::Known(Counts::new(directed, ends, loops))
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
    ))]
    pub(crate) fn shrunk(self, by: Counts) -> Self {
        match self {
            Self::Known(c) => Self::Known(Counts::new(
                c.directed - by.directed,
                c.ends - by.ends,
                c.loops - by.loops,
            )),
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
            Self::Known(c) => Some(joined(
                u128::from(c.directed),
                u128::from(c.ends),
                u128::from(c.loops),
            )),
            Self::Unknown => None,
        }
    }

    /// The tally as the memory's header keeps it: the counts and 0, or 1 when they are unknown.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>
        requires
            self.holds(was.0, was.1, was.2),
        ensures
            r.3 == 0 ==> r.0 == was.0 && r.1 == was.1 && r.2 == was.2,
            r.3 == 0 <==> self is Known,
    ))]
    pub(crate) const fn stored(self) -> (u64, u64, u64, u64) {
        match self {
            Self::Known(c) => (c.directed, c.ends, c.loops, 0),
            Self::Unknown => (0, 0, 0, 1),
        }
    }

    /// The tally and mark of the counts a memory's header keeps, `fields` as
    /// [`Self::stored`] gives them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<(nat, nat, nat)>
        requires
            fields.3 == 0 ==> fields.0 == was.0 && fields.1 == was.1 && fields.2 == was.2,
        ensures
            r.0.holds(was.0, was.1, was.2),
    ))]
    pub(crate) fn read(fields: (u64, u64, u64, u64)) -> (Self, Mark) {
        if fields.3 != 0 {
            return (Self::Unknown, Mark::Stale);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((0nat, 0nat, 0nat)));
        let tally = Self::empty().grown(Counts::new(fields.0, fields.1, fields.2));
        (tally, Mark::Clean)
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

    /// Counts the edges again by walking every bucket, so that [`Self::edge_count`] takes no
    /// walk: for a graph opened from a memory whose count was not written back.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_as(old(self)),
    ))]
    #[expect(
        clippy::let_and_return,
        reason = "`proof_with!` gives the counts only to a `let`"
    )]
    pub(crate) fn recount(&mut self) {
        let (directed, ends, looped) = self.walk_counts();
        let tally = match (narrow(directed), narrow(ends), narrow(looped)) {
            (Some(d), Some(e), Some(l)) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost((0nat, 0nat, 0nat)));
                let tally = Tally::empty().grown(Counts::new(d, e, l));
                tally
            }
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
        matches!(self.tally, Tally::Known(_))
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

    /// Puts in place `tally`, the graph's before edges of `added`'s counts were added.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).fit(),
            added.directed_of() <= old(self).counts().0,
            added.ends_of() <= old(self).counts().1,
            added.loops_of() <= old(self).counts().2,
            tally.holds(
                (old(self).counts().0 - added.directed_of()) as nat,
                (old(self).counts().1 - added.ends_of()) as nat,
                (old(self).counts().2 - added.loops_of()) as nat,
            ),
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
    pub(super) fn count_on(&mut self, tally: Tally, added: Counts) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((
            (self.counts().0 - added.directed_of()) as nat,
            (self.counts().1 - added.ends_of()) as nat,
            (self.counts().2 - added.loops_of()) as nat,
        )));
        let grown = tally.grown(added);
        self.retally(grown);
    }

    /// Puts in place `tally`, the graph's before edges of `gone`'s counts were removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).fit(),
            tally.holds(
                old(self).counts().0 + gone.directed_of(),
                old(self).counts().1 + gone.ends_of(),
                old(self).counts().2 + gone.loops_of(),
            ),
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
    pub(super) fn count_off(&mut self, tally: Tally, gone: Counts) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((
            self.counts().0 + gone.directed_of(),
            self.counts().1 + gone.ends_of(),
            self.counts().2 + gone.loops_of(),
        )));
        let shrunk = tally.shrunk(gone);
        self.retally(shrunk);
    }

    /// Puts `tally`, right for the graph's edges, in place.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).fit(),
            old(self).tallied(tally),
        ensures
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
            final(self).labels == old(self).labels,
            final(self).heads == old(self).heads,
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).tally == old(self).tally,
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
            }
            self.mark = Mark::Stale;
        }
    }

    /// Writes the count of the edges back to the memory, so that a graph opened from it knows
    /// the count without walking its buckets. [`Self::into_memory`] does so too; a graph kept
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
        proof_with!(Ghost(self.counts()));
        let fields = self.tally.stored();
        self.store.write_tally(fields);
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
