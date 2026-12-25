//! Removing every edge of a label between two nodes at once: each end's bucket drained of the
//! other end, without looking the bucket up again for each edge.

use crate::bucket::{Bucket, Removed, Want};
#[cfg(verus_keep_ghost)]
use crate::bucket::{Head, Spot};
use crate::edge::{Direction, Key, Label, NodeId, Width};
use crate::graph::count::Counts;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_remove, loops};
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::graph::remove::shrink::Left;
use crate::graph::{Change, Graph};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Half `after` is half `before` less `r` edges between `ends`: as many fewer, and as many fewer
/// self-loops should the ends be one node.
pub(in crate::graph) open spec fn fewer(after: Multiset<Edge>, before: Multiset<Edge>, r: nat, ends: (NodeId, Label, NodeId)) -> bool {
    &&& after.len() + r == before.len()
    &&& loops(after) + (if ends.0.number() == ends.2.number() { r } else { 0nat }) == loops(before)
}

/// Removing edge `x` between `ends` from `before`, which holds it, leaves one fewer.
pub(in crate::graph) proof fn lemma_one_fewer(after: Multiset<Edge>, before: Multiset<Edge>, first: Multiset<Edge>, r: nat, x: Edge, ends: (NodeId, Label, NodeId))
    requires
        fewer(before, first, r, ends),
        before.count(x) > 0,
        after == before.remove(x),
        between(x, ends.0, ends.1, ends.2),
    ensures
        fewer(after, first, r + 1, ends),
{
    lemma_loops_remove(before, x);
}

/// Edge `x` is of `label` from `source` to `target`.
pub open spec fn between(x: (u32, Label, u32, Seq<u8>), source: NodeId, label: Label, target: NodeId) -> bool {
    x.0 == source.number() && x.1 == label && x.2 == target.number()
}

/// `now` is `was` without the edges of `label` from `source` to `target`.
pub open spec fn without(
    now: Multiset<(u32, Label, u32, Seq<u8>)>,
    was: Multiset<(u32, Label, u32, Seq<u8>)>,
    ends: (NodeId, Label, NodeId),
) -> bool {
    forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] now.count(x)
        == if between(x, ends.0, ends.1, ends.2) { 0 } else { was.count(x) }
}

/// `now` is `was` without the undirected edges of `ends.1` between `ends.0` and `ends.2`,
/// seen from either end.
pub open spec fn unjoined(
    now: Multiset<(u32, Label, u32, Seq<u8>)>,
    was: Multiset<(u32, Label, u32, Seq<u8>)>,
    ends: (NodeId, Label, NodeId),
) -> bool {
    forall|x: (u32, Label, u32, Seq<u8>)| #[trigger] now.count(x)
        == if between(x, ends.0, ends.1, ends.2) || between(x, ends.2, ends.1, ends.0) { 0 } else { was.count(x) }
}

/// Undirected edges stay right when some of them go, each from both ends at once.
pub(super) proof fn lemma_unjoined<M: Memory>(after: &Store<M>, before: &Store<M>, now: Multiset<Edge>, was: Multiset<Edge>)
    requires
        undirected_ok(before, was),
        forall|x: Edge| #[trigger] now.count(x) == now.count(mirror(x)),
        forall|x: Edge| #[trigger] now.count(x) <= was.count(x),
        marks_kept(after, before),
        after.nodes() == before.nodes(),
    ensures
        undirected_ok(after, now),
{
    assert forall|x: Edge| #[trigger] now.count(x) > 0 implies x.0 < after.nodes() && x.2 < after.nodes()
        && !gone(after, x.0 as int) && !gone(after, x.2 as int) by {
        assert(was.count(x) > 0);
        assert(mark_of(after, x.0 as int) == mark_of(before, x.0 as int));
        assert(mark_of(after, x.2 as int) == mark_of(before, x.2 as int));
    }
}

/// `at` is the end of the edges of `ends.1` from `ends.0` to `ends.2` that holds them with
/// key `at.1`, and `other` the other end: the source for an out or undirected key, the target
/// for an in key.
pub(super) open spec fn sides(at: (NodeId, Key), other: NodeId, ends: (NodeId, Label, NodeId)) -> bool {
    &&& at.1.label_of() == ends.1
    &&& at.1.direction_of() != Direction::Incoming ==> at.0 == ends.0 && other == ends.2
    &&& at.1.direction_of() == Direction::Incoming ==> at.0 == ends.2 && other == ends.0
}

/// The edges between the ends are those the bucket at `at` holds with `other` at the end.
pub(super) proof fn lemma_sides(at: (NodeId, Key), other: NodeId, ends: (NodeId, Label, NodeId))
    requires
        sides(at, other, ends),
    ensures
        forall|x: Edge| between(x, ends.0, ends.1, ends.2)
            ==> #[trigger] edge_of(at.0.number() as int, at.1, back(at.1, x)) == x && back(at.1, x).0 == other.number(),
        forall|e: (u32, Seq<u8>)| e.0 == other.number()
            ==> between(#[trigger] edge_of(at.0.number() as int, at.1, e), ends.0, ends.1, ends.2),
{
}

/// A half has no edge between the ends that `want` admits when the bucket that would hold them,
/// node `n`'s of `key`, has none with `other` at the other end, or there is no such bucket.
pub(super) proof fn lemma_lacks<M: Memory>(
    store: &Store<M>,
    labels: &Labels,
    heads: Seq<Seq<Head>>,
    at: (int, Key),
    other: u32,
    ends: (NodeId, Label, NodeId),
    want: Want<'_>,
)
    requires
        sound(store, labels, heads),
        0 <= at.0 <= u32::MAX,
        forall|x: Edge| between(x, ends.0, ends.1, ends.2)
            ==> #[trigger] edge_of(at.0, at.1, back(at.1, x)) == x && back(at.1, x).0 == other,
        has_key(heads, at.0, at.1) ==> {
            let j = key_at(heads, at.0, at.1);
            let es = bucket_at(store, heads, at.0, j).edges_in(store, width_at(labels, heads, at.0, j));
            forall|k: int| 0 <= k < es.len() ==> !want.admits(#[trigger] es[k], other)
        },
    ensures
        forall|x: Edge| between(x, ends.0, ends.1, ends.2) && want.accepts(x.3)
            ==> #[trigger] half(store, labels, heads, at.1.direction_of()).count(x) == 0,
{
    assert forall|x: Edge| between(x, ends.0, ends.1, ends.2) && want.accepts(x.3)
        implies #[trigger] half(store, labels, heads, at.1.direction_of()).count(x) == 0 by {
        lemma_half_has(store, labels, heads, at.0, at.1, back(at.1, x));
        if has_key(heads, at.0, at.1) {
            let j = key_at(heads, at.0, at.1);
            let es = bucket_at(store, heads, at.0, j).edges_in(store, width_at(labels, heads, at.0, j));
            if es.contains(back(at.1, x)) {
                let k = choose|k: int| 0 <= k < es.len() && es[k] == back(at.1, x);
                assert(!want.admits(es[k], other));
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Removes every edge of `label` from `source` to `target`, returning how many there were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            without(final(self).edges(), old(self).edges(), (source, label, target)),
            r == 0 <==> !old(self).linked(source, label, target),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_edges_between_inner(
        &mut self,
        source: NodeId,
        label: Label,
        target: NodeId,
    ) -> u32 {
        self.stain();
        let tally = self.tally;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost ends = (source, label, target);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ends));
        let (removed, out_left) =
            self.drain((source, Key::new(label, Direction::Outgoing)), target);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ends));
        let (_, into_left) = self.drain((target, Key::new(label, Direction::Incoming)), source);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0.counts()));
        let shrunk = tally.shrunk(Counts::new(u64::from(removed), 0, 0));
        self.tally = shrunk;
        #[cfg(verus_keep_ghost)]
        proof! {
            let was = half(&s0, &self.labels, h0, Direction::Outgoing);
            assert(g0.store == s0 && g0.heads@ == h0 && g0.labels == self.labels);
            assert(was == half(&s0, &self.labels, h0, Direction::Incoming));
            assert(half(&self.store, &self.labels, self.heads@, Direction::Outgoing)
                =~= half(&self.store, &self.labels, self.heads@, Direction::Incoming));
            assert(without(self.edges(), g0.edges(), ends));
            assert forall|x: Edge| #[trigger] self.edges().count(x) > 0
                implies was.count((x.0, x.1, x.2, x.3)) > 0 by {}
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            lemma_undirected_through((&self.store, self.heads@), (&s1, h1), (&s0, h0), &self.labels);
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            if removed == 0 {
                assert forall|v: Seq<u8>| #[trigger] g0.edges().count((source.number(), label, target.number(), v)) == 0 by {
                    assert(between((source.number(), label, target.number(), v), source, label, target));
                }
            } else {
                let x = choose|x: Edge| between(x, source, label, target) && #[trigger] was.count(x) > 0;
                assert(g0.edges().count((source.number(), label, target.number(), x.3)) > 0);
            }
            assert forall|n: NodeId| n.number() < g0.nodes() implies #[trigger] self.state(n) == g0.state(n) by {
                assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
            }
            self.lemma_census_same(&g0);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(*old(self)));
        self.drop_drained(
            (source, label, target),
            Direction::Outgoing,
            (out_left, into_left),
        );
        removed
    }

    /// [`Self::drop_ends`] once the edges between the ends are gone, whose nodes are still as
    /// `before` them.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(before): Ghost<Self>
        requires
            old(self).inv(),
            old(self).keeps_nodes(&before),
            old(self).nodes() == before.nodes(),
        ensures
            final(self).tidied(old(self)),
            final(self).keeps_nodes(&before),
    ))]
    #[inline]
    pub(super) fn drop_drained(
        &mut self,
        ends: (NodeId, Label, NodeId),
        d: Direction,
        left: (Left, Left),
    ) {
        self.drop_ends(ends, d, left);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_nodes_kept(old(self), &before);
        }
    }

    /// Removes every undirected edge of `label` between `a` and `b`, at both of their ends,
    /// returning how many there were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            unjoined(final(self).undirected(), old(self).undirected(), (a, label, b)),
            r == 0 <==> !old(self).joins(a, label, b),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(crate) fn remove_undirected_edges_between_inner(
        &mut self,
        a: NodeId,
        label: Label,
        b: NodeId,
    ) -> u32 {
        self.stain();
        let (removed, left) = self.drain_joined(a, label, b);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(*old(self)));
        self.drop_drained((a, label, b), Direction::Undirected, left);
        removed
    }

    /// [`Self::remove_undirected_edges_between_inner`], but that emptied buckets stay in the
    /// nodes' records: also gives what it left of the two buckets.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            unjoined(final(self).undirected(), old(self).undirected(), (a, label, b)),
            r.0 == 0 <==> !old(self).joins(a, label, b),
            final(self).edges() == old(self).edges(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    fn drain_joined(&mut self, a: NodeId, label: Label, b: NodeId) -> (u32, (Left, Left)) {
        let tally = self.tally;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
        }
        let key = Key::new(label, Direction::Undirected);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost ends = (a, label, b);
            let ghost u = Direction::Undirected;
            NodeId::lemma_numbered(a, b);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ends));
        let (removed, left) = self.drain((a, key), b);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
        }
        let (ends_gone, loops_gone, far_left) = if a.id() == b.id() {
            (u64::from(removed), u64::from(removed), Left::Gone)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost((b, label, a)));
            let (mirrored, far_left) = self.drain((b, key), a);
            (u64::from(removed) + u64::from(mirrored), 0, far_left)
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0.counts()));
        let shrunk = tally.shrunk(Counts::new(0, ends_gone, loops_gone));
        self.tally = shrunk;
        #[cfg(verus_keep_ghost)]
        proof! {
            let was = half(&s0, &self.labels, h0, u);
            assert(g0.store == s0 && g0.heads@ == h0 && g0.labels == self.labels);
            assert(unjoined(self.undirected(), g0.undirected(), ends));
            assert(half(&self.store, &self.labels, self.heads@, Direction::Outgoing) == half(&s0, &self.labels, h0, Direction::Outgoing));
            assert(half(&self.store, &self.labels, self.heads@, Direction::Incoming) == half(&s0, &self.labels, h0, Direction::Incoming));
            assert forall|x: Edge| #[trigger] self.edges().count(x) > 0
                implies g0.edges().count((x.0, x.1, x.2, x.3)) > 0 by {}
            lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
            assert forall|x: Edge| #[trigger] self.undirected().count(x) == self.undirected().count(mirror(x)) by {
                assert(was.count(x) == was.count(mirror(x)));
            }
            lemma_unjoined(&self.store, &s0, self.undirected(), was);
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            if removed == 0 {
                assert forall|v: Seq<u8>| #[trigger] g0.undirected().count((a.number(), label, b.number(), v)) == 0 by {
                    assert(between((a.number(), label, b.number(), v), a, label, b));
                }
            } else {
                let x = choose|x: Edge| between(x, a, label, b) && #[trigger] was.count(x) > 0;
                assert(g0.undirected().count((a.number(), label, b.number(), x.3)) > 0);
            }
            assert forall|n: NodeId| n.number() < g0.nodes() implies #[trigger] self.state(n) == g0.state(n) by {
                assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
            }
            self.lemma_census_same(&g0);
        }
        (removed, (left, far_left))
    }

    /// Removes from `at.0`'s bucket of key `at.1` every edge with `other` at the other end,
    /// returning how many there were
    /// and what that left of the bucket: the half of the key's direction loses the edges of
    /// `ends.1` from `ends.0` to `ends.2`, which those are. The bucket moves to a smaller
    /// place if that leaves it far from full, a hub as each of its leaves goes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(ends): Ghost<(NodeId, Label, NodeId)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            sides(at, other, ends),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            sound(&final(self).store, &final(self).labels, final(self).heads@),
            final(self).scratch.ready(),
            final(self).labels == old(self).labels,
            final(self).store.id() == old(self).store.id(),
            labeled(&final(self).labels, final(self).heads@),
            without(half(&final(self).store, &final(self).labels, final(self).heads@, at.1.direction_of()),
                half(&old(self).store, &old(self).labels, old(self).heads@, at.1.direction_of()), ends),
            rest_kept(&final(self).store, &old(self).store, &old(self).labels, final(self).heads@, old(self).heads@, at.1.direction_of()),
            r.0 == 0 <==> forall|x: Edge| between(x, ends.0, ends.1, ends.2)
                ==> #[trigger] half(&old(self).store, &old(self).labels, old(self).heads@, at.1.direction_of()).count(x) == 0,
            fewer(half(&final(self).store, &final(self).labels, final(self).heads@, at.1.direction_of()),
                half(&old(self).store, &old(self).labels, old(self).heads@, at.1.direction_of()), r.0 as nat, ends),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
    ))]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the fuel lasts and the edges go"
    )]
    fn drain(&mut self, at: (NodeId, Key), other: NodeId) -> (u32, Left) {
        let (node, key) = at;
        let width = self.labels.width(key.label());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
            let ghost d = key.direction_of();
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost labels = self.labels;
            let ghost w = self.labels.width_of(key.label_of());
            lemma_sides(at, other, ends);
        }
        let Some(mut bucket) = self.bucket(node, key) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_lacks(&s0, &labels, h0, (n, key), other.number(), ends, Want::Target);
                assert(without(half(&s0, &labels, h0, d), half(&s0, &labels, h0, d), ends));
            }
            return (0, Left::Gone);
        };
        let mut removed = 0_u32;
        let mut hint = None;
        let mut gone = None;
        // Each edge taken away burns a unit of fuel, and a right bucket holds fewer edges than
        // there is fuel: on bytes it did not write (opened on trust) a removal that takes nothing
        // away would otherwise find the same edge again without end.
        let fuel0 = self.store.backed_len() / 2 + 11;
        let mut fuel = fuel0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost len0 = bucket.edges_in(&s0, w).len();
            self.lemma_bucket_of(n, key);
            bucket.lemma_count(&s0, n, w);
            bucket.lemma_few(&s0, n, w);
            bucket.lemma_ok(&s0, n, w);
            self.store.lemma_owned_backed();
            assert(bucket.set_in(&s0).subset_of(Set::<nat>::range(0, s0.backed())));
            broadcast use vstd::set_lib::range_set_properties;
            vstd::set_lib::lemma_len_subset(bucket.set_in(&s0), Set::<nat>::range(0, s0.backed()));
            assert(2 * len0 <= s0.backed() + 20);
        }
        // Bound: fuel: half the memory's bytes, and eleven besides.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.spills == old(self).spills,
            self.postings == old(self).postings,
            self.columns == old(self).columns,
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            self.labels == labels,
            old(self).labels == labels && old(self).store == s0 && old(self).heads@ == h0,
            labeled(&self.labels, self.heads@),
            has_key(self.heads@, n, key),
            n == node.number() && at == (node, key) && d == key.direction_of(),
            sides(at, other, ends),
            w == labels.width_of(key.label_of()),
            width == w,
            bucket == bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key)),
            hint matches Some(s) ==> bucket.spot_in(&self.store, s, w),
            forall|x: Edge| #[trigger] half(&self.store, &self.labels, self.heads@, d).count(x)
                <= half(&s0, &labels, h0, d).count(x),
            forall|x: Edge| !between(x, ends.0, ends.1, ends.2) ==> #[trigger] half(&self.store, &self.labels, self.heads@, d).count(x)
                == half(&s0, &labels, h0, d).count(x),
            rest_kept(&self.store, &s0, &labels, self.heads@, h0, d),
            removed + bucket.edges_in(&self.store, w).len() == len0,
            fewer(half(&self.store, &self.labels, self.heads@, d), half(&s0, &labels, h0, d), removed as nat, ends),
            len0 <= u32::MAX,
            2 * len0 <= s0.backed() + 20,
            fuel0 as nat == s0.backed() / 2 + 11,
            removed as int + fuel as int == fuel0 as int,
            removed == 0 ==> self.store == s0 && self.heads@ == h0,
            removed > 0 ==> exists|x: Edge| between(x, ends.0, ends.1, ends.2) && #[trigger] half(&s0, &labels, h0, d).count(x) > 0,
            marks_kept(&self.store, &s0) && self.store.nodes() == s0.nodes() && self.store.id() == s0.id(),
        ensures
            forall|x: Edge| between(x, ends.0, ends.1, ends.2)
                ==> #[trigger] half(&self.store, &self.labels, self.heads@, d).count(x) == 0,
        decreases len0 - removed,
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_bucket_of(n, key);
                lemma_sides(at, other, ends);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(w));
            let done = bucket.none_beside(&self.store, gone, other.id());
            if done {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_lacks(&self.store, &self.labels, self.heads@, (n, key), other.number(), ends, Want::Target);
                }
                break;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(w));
            let found = bucket.find_from(&self.store, hint, (other.id(), Want::Target));
            let Some(spot) = found else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_lacks(&self.store, &self.labels, self.heads@, (n, key), other.number(), ends, Want::Target);
                }
                break;
            };
            if fuel == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(bucket.edges_in(&self.store, w).len() > 0);
                    assert(false);
                }
                break;
            }
            fuel -= 1;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost e = bucket.edge_in(&self.store, spot, w);
                let ghost x = edge_of(n, key, e);
                assert(bucket.edges_in(&self.store, w).len() > 0);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(key), Ghost((n, key, spot)));
            let edited = self.apply(bucket, spot, Change::Remove(width));
            bucket = edited;
            hint = spot.earlier();
            gone = spot.index();
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(half(&before.store, &labels, before.heads@, d).count(x) > 0 && half(&s0, &labels, h0, d).count(x) > 0);
                assert(between(x, ends.0, ends.1, ends.2));
                lemma_one_fewer(half(&self.store, &self.labels, self.heads@, d), half(&before.store, &labels, before.heads@, d), half(&s0, &labels, h0, d), removed as nat, x, ends);
            }
            removed += 1;
            // The leaf holds none but edges of its tail: joined to the next one now, or it would
            // stay, as only the leaf that the last edge leaves is looked at below.
            if matches!((&hint, &gone), (None, None)) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost unsettled = self.store;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(key), Ghost((n, key, Spot::Index(0))));
                let settled = self.settle_at(bucket, (width, Removed::To(other.id())));
                #[cfg(verus_keep_ghost)]
                proof! {
                    bucket.edges_in(&unsettled, w).to_multiset_ensures();
                    settled.edges_in(&self.store, w).to_multiset_ensures();
                }
                bucket = settled;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key));
        let left = self.settle_drained(bucket, (width, other.id()), removed);
        (removed, left)
    }

    /// Moves `bucket`, node `node`'s of `key`, to a smaller place if taking away its `removed`
    /// edges to `at.1` left it far from full, and says what is left of it.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            at.0 == old(self).labels.width_of(key.label_of()),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            sound(&final(self).store, &final(self).labels, final(self).heads@),
            final(self).scratch.ready(),
            final(self).labels == old(self).labels,
            final(self).store.id() == old(self).store.id(),
            labeled(&final(self).labels, final(self).heads@),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
            removed == 0 ==> *final(self) == *old(self),
    ))]
    #[inline]
    pub(super) fn settle_drained(
        &mut self,
        mut bucket: Bucket,
        at: (Width, u32),
        removed: u32,
    ) -> Left {
        let hint = (at.0, Removed::To(at.1));
        if removed > 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(key), Ghost((node, key, Spot::Index(0))));
            let settled = self.settle_at(bucket, hint);
            bucket = settled;
        }
        // A hub that this left on one leaf becomes an array.
        if removed > 1 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(key), Ghost((node, key, Spot::Index(0))));
            let settled = self.settle_at(bucket, hint);
            bucket = settled;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.labels.lemma_narrow(key.label_of());
        }
        Left::after(&bucket, at.0, removed)
    }
}
