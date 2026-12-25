//! Removing the last edges of a node's bucket at once: each is removed at its other end first,
//! read where it is in the node's bucket, which is cut once they all are. The bucket at the other
//! end is kept with the spot before the one removed: another edge to the node, where two nodes
//! have several, is likely there, and tried before looking it up.

#[cfg(verus_keep_ghost)]
use super::delete::shrunk_at;
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::targets;
use crate::bucket::{Bucket, Removed, Spot, Want};
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::edge::{Direction, Key, MAX_LEN, NodeId};
use crate::graph::count::Counts;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{
    lemma_loops_add, lemma_loops_insert, lemma_loops_most, lemma_no_loops, lemma_states_kept,
    looped, loops,
};
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::graph::{Change, Graph};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::neighbors::Neighbors;
#[cfg(verus_keep_ghost)]
use crate::record::places;
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Node `v`'s bucket of the key being removed and the spot of the next edge to remove in it.
pub(in crate::graph) type Near = Option<(Bucket, Spot)>;

/// The bucket at the other end of the last edge removed, of that node, and a spot to try first.
type Far = Option<(NodeId, Bucket, Spot)>;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

/// `at`, if any, is node `n`'s bucket of `key` and a spot in it.
pub(in crate::graph) open spec fn near_in<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, key: Key, at: Near) -> bool {
    at matches Some(p) ==> {
        &&& has_key(heads, n, key)
        &&& p.0 == bucket_at(store, heads, n, key_at(heads, n, key))
        &&& p.0.spot_in(store, p.1, labels.width_of(key.label_of()))
    }
}

/// `at`, if any, is its node's bucket of `key` and a spot in it.
spec fn far_in<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, key: Key, at: Far) -> bool {
    at matches Some(p) ==> near_in(store, labels, heads, p.0.number() as int, key, Some((p.1, p.2)))
}

/// The key of the same label as `key`, the other way.
spec fn flipped(key: Key) -> Key {
    Key::of(key.label_of(), flip(key.direction_of()))
}

impl<M: Memory> Graph<M> {
    /// The graph's half of direction `d`.
    spec fn part(&self, d: Direction) -> Multiset<Edge> {
        half(&self.store, &self.labels, self.heads@, d)
    }

    /// The graph is `before` but for its buckets' edges, and maybe the space they are in: each
    /// bucket is right, though the halves of an edge may not both be there.
    spec fn torn(&self, before: &Self) -> bool {
        &&& self.labels == before.labels
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& self.tally == before.tally
        &&& self.store.id() == before.store.id()
        &&& self.store.nodes() == before.store.nodes()
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& self.scratch.ready()
        &&& labeled(&self.labels, self.heads@)
        &&& marks_kept(&self.store, &before.store)
    }

    /// The spot of `at` in node `n`'s bucket of `key` and the edges of its run are what they
    /// were `before`.
    spec fn holds_run(&self, before: &Self, n: int, key: Key, at: (Bucket, Spot)) -> bool {
        &&& near_in(&self.store, &self.labels, self.heads@, n, key, Some(at))
        &&& at.0.run_at(&self.store, at.1, self.labels.width_of(key.label_of()))
            == at.0.run_at(&before.store, at.1, before.labels.width_of(key.label_of()))
    }

    /// [`Self::torn`] and [`Self::holds_run`] go through a graph between.
    proof fn lemma_torn_then(&self, mid: &Self, before: &Self)
        requires
            self.torn(mid),
            mid.torn(before),
        ensures
            self.torn(before),
    {
        assert forall|m: int| 0 <= m < before.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&before.store, m)
            && tail_of(&self.store, m) == tail_of(&before.store, m) by {
            assert(mark_of(&mid.store, m) == mark_of(&before.store, m) && tail_of(&mid.store, m) == tail_of(&before.store, m));
        }
    }

    /// The spot `k` of a run kept since `before` is in the bucket, at the edge listed there, and
    /// `before`, a right graph, has both halves of each directed edge, and each undirected one's
    /// mirror.
    proof fn lemma_near_spot(&self, before: &Self, n: int, key: Key, at: (Bucket, Spot), k: int)
        requires
            before.inv(),
            self.torn(before),
            self.holds_run(before, n, key, at),
            0 <= k < at.0.run_at(&self.store, at.1, self.labels.width_of(key.label_of())).len(),
        ensures
            near_in(&self.store, &self.labels, self.heads@, n, key, Some((at.0, at.1.nth(k)))),
            at.0.edge_in(&self.store, at.1.nth(k), self.labels.width_of(key.label_of()))
                == at.0.run_at(&before.store, at.1, before.labels.width_of(key.label_of()))[k],
            before.part(Direction::Outgoing) == before.part(Direction::Incoming),
            forall|z: Edge| #[trigger] before.part(Direction::Undirected).count(z) == before.part(Direction::Undirected).count(mirror(z)),
            flipped(key).label_of() == key.label_of(),
            flipped(key).direction_of() == flip(key.direction_of()),
    {
        Key::lemma_of(key.label_of(), flip(key.direction_of()));
        self.lemma_bucket_of(n, key);
        at.0.lemma_run(&self.store, n, at.1, self.labels.width_of(key.label_of()));
    }

    /// The graph is right again once it lost edges `near` in direction `d` at node `v`, and
    /// `far`, their halves at the other ends.
    proof fn lemma_unlinked(&self, before: &Self, v: NodeId, d: Direction, near: Multiset<Edge>, far: Multiset<Edge>)
        requires
            before.inv(),
            self.torn(before),
            far_halves(d, near, far),
            forall|z: Edge| #[trigger] near.count(z) > 0 ==> z.0 == v.number() || z.2 == v.number(),
            forall|o: Direction| o != d && o != flip(d) ==> #[trigger] self.part(o) == before.part(o),
            d != Direction::Undirected ==> self.part(d).add(near) == before.part(d) && self.part(flip(d)).add(far) == before.part(flip(d)),
            d == Direction::Undirected ==> self.part(d).add(near).add(far) == before.part(d),
        ensures
            self.fit(),
            self.drained(before, v),
            self.census_of() == before.census_of(),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
            ({
                let (c, b) = (self.counts(), before.counts());
                &&& d != Direction::Undirected ==> c.0 + near.len() == b.0 && c.1 == b.1 && c.2 == b.2
                &&& d == Direction::Undirected ==> c.0 == b.0 && c.1 + 2 * near.len() == b.1 + loops(near) && c.2 + loops(near) == b.2
            }),
            loops(near) <= near.len(),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        let (out, into, both) = (Direction::Outgoing, Direction::Incoming, Direction::Undirected);
        let (s0, h0) = (before.store, before.heads@);
        lemma_states_kept(&self.store, &s0);
        lemma_loops_most(near);
        assert(before.part(out) == before.part(into));
        assert(self.edges() == self.part(out) && before.edges() == before.part(out));
        assert(self.undirected() == self.part(both) && before.undirected() == before.part(both));
        let (was, now) = (before.part(both), self.part(both));
        if d == both {
            assert(self.part(out) == before.part(out) && self.part(into) == before.part(into));
            lemma_loops_add(now, near);
            lemma_loops_add(now.add(near), far);
            assert forall|z: Edge| #[trigger] now.count(z) == now.count(mirror(z)) && now.count(z) <= was.count(z)
                && (now.count(z) < was.count(z) ==> z.0 == v.number() || z.2 == v.number()) by {
                assert(mirror(mirror(z)) == z);
                assert(was.count(z) == was.count(mirror(z)));
                assert(was.count(z) == now.add(near).add(far).count(z));
                assert(was.count(mirror(z)) == now.add(near).add(far).count(mirror(z)));
                assert(far.count(z) == if looped(z) { 0 } else { near.count(mirror(z)) });
                assert(far.count(mirror(z)) == if looped(mirror(z)) { 0 } else { near.count(z) });
            }
        } else {
            assert(now == was) by {
                assert(both != d && both != flip(d));
            }
            lemma_loops_add(self.part(d), near);
            assert(self.part(flip(d)) =~= self.part(d)) by {
                assert forall|z: Edge| self.part(flip(d)).count(z) == self.part(d).count(z) by {
                    assert(self.part(flip(d)).add(far).count(z) == self.part(d).add(near).count(z));
                }
            }
            assert forall|z: Edge| #[trigger] self.part(out).count(z) + near.count(z) == before.part(out).count(z) by {
                assert(self.part(d).add(near).count(z) == before.part(d).count(z));
            }
        }
        assert(shrunk_at(self.edges(), before.edges(), v.number()));
        assert(ends_from(self.edges(), before.part(out))) by {
            assert forall|x: Edge| #[trigger] self.edges().count(x) > 0
                implies exists|u: Seq<u8>| #[trigger] before.part(out).count((x.0, x.1, x.2, u)) > 0 by {
                assert(before.part(out).count((x.0, x.1, x.2, x.3)) > 0);
            }
        }
        lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
        lemma_undirected_kept(&self.store, &s0, was);
        assert forall|z: Edge| #[trigger] now.count(z) > 0 implies z.0 < self.store.nodes() && z.2 < self.store.nodes()
            && !gone(&self.store, z.0 as int) && !gone(&self.store, z.2 as int) by {
            assert(was.count(z) > 0);
        }
        lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
        }
    }

    /// The edges listed from `from` on in the run at `at` of node `n`'s bucket of `key` are some
    /// of its half's, each at `n`.
    proof fn lemma_run_within(&self, n: int, key: Key, at: (Bucket, Spot), from: int)
        requires
            sound(&self.store, &self.labels, self.heads@),
            near_in(&self.store, &self.labels, self.heads@, n, key, Some(at)),
            0 <= from <= at.0.run_at(&self.store, at.1, self.labels.width_of(key.label_of())).len(),
        ensures
            ({
                let near = edges_from(n, key, at.0.run_at(&self.store, at.1, self.labels.width_of(key.label_of())).skip(from));
                forall|z: Edge| #[trigger] near.count(z) <= self.part(key.direction_of()).count(z)
                    && (near.count(z) > 0 ==> z.0 == n || z.2 == n)
            }),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let (b, w, d) = (at.0, self.labels.width_of(key.label_of()), key.direction_of());
        let run = b.run_at(&self.store, at.1, w);
        let (heads, i) = (self.heads@, key_at(self.heads@, n, key));
        self.lemma_bucket_of(n, key);
        b.lemma_run(&self.store, n, at.1, w);
        let es = b.edges_in(&self.store, w);
        assert(half_at(&self.store, &self.labels, heads, d, n, i) == edges_from(n, key, es));
        assert(run =~= run.take(from) + run.skip(from));
        vstd::seq_lib::lemma_multiset_commutative(run.take(from), run.skip(from));
        let near = edges_from(n, key, run.skip(from));
        assert forall|z: Edge| #[trigger] near.count(z) <= self.part(d).count(z) && (near.count(z) > 0 ==> z.0 == n || z.2 == n) by {
            let e = back(key, z);
            lemma_edges_from(n, key, run.skip(from), z);
            lemma_edges_from(n, key, es, z);
            assert(run.to_multiset().count(e) == run.take(from).to_multiset().count(e) + run.skip(from).to_multiset().count(e));
            assert(run.to_multiset().count(e) <= es.to_multiset().count(e));
            lemma_rows_has(|m: int, j: int| half_at(&self.store, &self.labels, heads, d, m, j), |m: int| heads[m].len() as int,
                heads.len() as int, n, i, z);
        }
    }

    /// The edge at spot `s` of node `t`'s bucket `b` of `key`, which `want` admits to `e.0`, is
    /// `e`: the value sought, or none at all when the label has no values.
    proof fn lemma_far_found(&self, t: int, key: Key, b: Bucket, s: Spot, e: (u32, Seq<u8>), want: Want<'_>)
        requires
            sound(&self.store, &self.labels, self.heads@),
            has_key(self.heads@, t, key),
            b == bucket_at(&self.store, self.heads@, t, key_at(self.heads@, t, key)),
            b.spot_in(&self.store, s, self.labels.width_of(key.label_of())),
            want.admits(b.edge_in(&self.store, s, self.labels.width_of(key.label_of())), e.0),
            e.1.len() == self.labels.width_of(key.label_of()).size(),
            want.admits(e, e.0),
            want is Target ==> e.1.len() == 0,
            !(want is Among),
        ensures
            edge_of(t, key, b.edge_in(&self.store, s, self.labels.width_of(key.label_of()))) == edge_of(t, key, e),
    {
        let w = self.labels.width_of(key.label_of());
        self.lemma_bucket_of(t, key);
        b.lemma_spot(&self.store, t, s, w);
        if e.1.len() == 0 {
            assert(b.edge_in(&self.store, s, w).1 =~= e.1);
        }
    }

    /// Node `t`'s bucket of `key` holds an edge, of values `w` wide, that `want` admits to `to`.
    #[verifier::opaque]
    spec fn holds_edge(&self, t: int, key: Key, want: Want<'_>, to: u32, w: Width) -> bool {
        let b = bucket_at(&self.store, self.heads@, t, key_at(self.heads@, t, key));
        &&& has_key(self.heads@, t, key)
        &&& exists|k: int| 0 <= k < b.edges_in(&self.store, w).len() && want.admits(#[trigger] b.edges_in(&self.store, w)[k], to)
    }

    /// An edge `e` of the far half at node `t` lies in its bucket of `key`, where `want` finds it.
    proof fn lemma_far_held(&self, t: int, key: Key, e: (u32, Seq<u8>), want: Want<'_>, v: u32)
        requires
            sound(&self.store, &self.labels, self.heads@),
            0 <= t <= u32::MAX,
            half(&self.store, &self.labels, self.heads@, key.direction_of()).count(edge_of(t, key, e)) > 0,
            want.admits(e, v),
        ensures
            self.holds_edge(t, key, want, v, self.labels.width_of(key.label_of())),
    {
        lemma_half_has(&self.store, &self.labels, self.heads@, t, key, e);
        self.lemma_bucket_of(t, key);
        let w = self.labels.width_of(key.label_of());
        let b = bucket_at(&self.store, self.heads@, t, key_at(self.heads@, t, key));
        let es = b.edges_in(&self.store, w);
        let k = choose|k: int| 0 <= k < es.len() && es[k] == e;
        assert(want.admits(es[k], v));
        reveal(Graph::holds_edge);
    }
}

/// `far` are the halves at their other ends of the edges whose halves in direction `d` at a node
/// are `near`: the same for directed ones, their mirrors for undirected ones but self-loops,
/// which have one half alone.
spec fn far_halves(d: Direction, near: Multiset<Edge>, far: Multiset<Edge>) -> bool {
    if d == Direction::Undirected {
        &&& forall|z: Edge| #[trigger] far.count(z) == if looped(z) { 0 } else { near.count(mirror(z)) }
        &&& loops(far) == 0
        &&& far.len() + loops(near) == near.len()
    } else {
        far == near
    }
}

/// The half `y` at its other end of edge `x`, one more than `near` of the edges `was` holds, is
/// still in `now`, that lost but the halves `far` of `near`; and without it `now` lost the halves
/// of `near` and `x`.
proof fn lemma_far_half(d: Direction, near: Multiset<Edge>, far: Multiset<Edge>, x: Edge, y: Edge, was: (Multiset<Edge>, Multiset<Edge>), now: Multiset<Edge>)
    requires
        far_halves(d, near, far),
        now.add(far) == was.1,
        forall|z: Edge| #[trigger] near.insert(x).count(z) <= was.0.count(z),
        d == Direction::Undirected ==> was.0 == was.1 && y == mirror(x) && !looped(x)
            && forall|z: Edge| #[trigger] was.0.count(z) == was.0.count(mirror(z)),
        d != Direction::Undirected ==> was.0 == was.1 && y == x,
    ensures
        now.count(y) > 0,
        now.remove(y).add(far.insert(y)) == was.1,
        far_halves(d, near.insert(x), far.insert(y)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(near.insert(x).count(x) <= was.0.count(x));
    assert(now.add(far).count(y) == was.1.count(y));
    if d == Direction::Undirected {
        assert(mirror(mirror(x)) == x);
        assert(far.count(y) == near.count(mirror(y)));
        assert(was.0.count(x) == was.0.count(mirror(x)));
        lemma_loops_insert(near, x);
        lemma_loops_insert(far, y);
        assert forall|z: Edge| #[trigger] far.insert(y).count(z) == if looped(z) { 0 } else { near.insert(x).count(mirror(z)) } by {
            assert(far.count(z) == if looped(z) { 0 } else { near.count(mirror(z)) });
            assert(z == y <==> mirror(z) == x) by {
                assert(mirror(mirror(z)) == z);
            }
        }
    }
    assert(now.remove(y).add(far.insert(y)) =~= now.add(far));
}

/// A self-loop more in `near` has no other half.
proof fn lemma_far_loop(near: Multiset<Edge>, far: Multiset<Edge>, x: Edge)
    requires
        far_halves(Direction::Undirected, near, far),
        looped(x),
    ensures
        far_halves(Direction::Undirected, near.insert(x), far),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_loops_insert(near, x);
    assert forall|z: Edge| #[trigger] far.count(z) == if looped(z) { 0 } else { near.insert(x).count(mirror(z)) } by {
        assert(!looped(z) ==> mirror(z) != x);
    }
}

/// The edges listed from `i` on are the one at `i` and those from `i + 1` on.
proof fn lemma_run_step(n: int, key: Key, run: Seq<(u32, Seq<u8>)>, i: int)
    requires
        0 <= i < run.len(),
    ensures
        edges_from(n, key, run.skip(i)) == edges_from(n, key, run.skip(i + 1)).insert(edge_of(n, key, run[i])),
        edges_from(n, key, run.skip(run.len() as int)) == Multiset::<Edge>::empty(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let (one, rest) = (seq![run[i]], run.skip(i + 1));
    assert(run.skip(i) =~= one + rest);
    vstd::seq_lib::lemma_multiset_commutative(one, rest);
    lemma_edges_add(n, key, run.skip(i), one, rest);
    assert(one.drop_last() =~= Seq::<(u32, Seq<u8>)>::empty());
    assert(edges_from(n, key, one) == edges_from(n, key, one.drop_last()).insert(edge_of(n, key, run[i])));
    assert(edges_from(n, key, one.drop_last()) =~= Multiset::<Edge>::empty());
    assert(edges_from(n, key, run.skip(i)) =~= edges_from(n, key, rest).insert(edge_of(n, key, run[i])));
}

} // verus!

/// The key of the same label as `key`, the other way.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == flipped(key),
))]
#[inline]
fn flip_key(key: Key) -> Key {
    Key::new(key.label(), key.direction().opposite())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Removes the last edges listed in the run of `run.1`, up to `left` of them, returning how
    /// many: from node `v`'s bucket of `key`, where `run.1` is, and from their other ends, the
    /// nodes of `run.0`. They are read where they are, from the last on, and removed at the
    /// other ends one by one; the bucket at `v` is cut once in the end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, v.number() as int, key, Some(run.1)),
            run.1.1.rank() + 1 == run.1.0.run_at(&old(self).store, run.1.1, old(self).labels.width_of(key.label_of())).len(),
            targets(run.1.0.run_at(&old(self).store, run.1.1, old(self).labels.width_of(key.label_of()))) == run.0@,
            left > 0,
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).drained(old(self), v),
            0 < r <= left,
            final(self).held_halves() + r <= old(self).held_halves(),
    ))]
    pub(in crate::graph) fn unlink_run(
        &mut self,
        v: NodeId,
        key: Key,
        run: (&Neighbors, (Bucket, Spot)),
        left: u32,
    ) -> u32 {
        let (others, near) = run;
        let (mut at, mut i) = (Some(near.1), others.len());
        let (mut tried, mut gone, mut own): (Far, u32, u32) = (None, 0, 0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (n, d) = (v.number() as int, key.direction_of());
            let ghost es = near.0.run_at(&self.store, near.1, self.labels.width_of(key.label_of()));
            let ghost mut far = Multiset::<Edge>::empty();
            Key::lemma_of(key.label_of(), flip(d));
            self.lemma_bucket_of(n, key);
            near.0.lemma_run(&self.store, n, near.1, self.labels.width_of(key.label_of()));
            assert(near.1.nth(near.1.rank()) == near.1);
            lemma_run_step(n, key, es, es.len() - 1);
            lemma_no_loops(far);
            assert(self.part(flip(d)).add(far) =~= self.part(flip(d)));
        }
        // Bound: argument: the caller's `left`, and the targets of one chunk.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            old(self).inv(),
            self.torn(old(self)),
            self.holds_run(old(self), n, key, near),
            far_in(&self.store, &self.labels, self.heads@, flipped(key), tried),
            n == v.number(),
            d == key.direction_of(),
            es == near.0.run_at(&old(self).store, near.1, old(self).labels.width_of(key.label_of())),
            near.1.rank() + 1 == es.len(),
            others@ == targets(es),
            i == es.len() - gone,
            at == if i > 0 { Some(near.1.nth(i - 1)) } else { None },
            gone <= left,
            near_in(&old(self).store, &old(self).labels, old(self).heads@, n, key, Some(near)),
            far_halves(d, edges_from(n, key, es.skip(i as int)), far),
            own == if d == Direction::Undirected { loops(edges_from(n, key, es.skip(i as int))) } else { 0 },
            own <= gone,
            edges_from(n, key, es.skip(i as int)).len() == gone,
            left > 0,
            self.part(flip(d)).add(far) == old(self).part(flip(d)),
            forall|o: Direction| o != flip(d) ==> #[trigger] self.part(o) == old(self).part(o),
        ensures
            gone > 0,
        decreases left - gone,
        ))]
        while gone < left {
            let Some(spot) = at else {
                break;
            };
            i -= 1;
            let Some(other) = others.get(i) else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost x = edge_of(n, key, es[i as int]);
                let ghost gone_near = edges_from(n, key, es.skip(i + 1));
                lemma_run_step(n, key, es, i as int);
                lemma_loops_insert(gone_near, x);
                old(self).lemma_run_within(n, key, near, i as int);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(near));
            let held = self.leave(tried, key, (other, v));
            tried = held;
            if matches!(key.direction(), Direction::Undirected) && other.id() == v.id() {
                own += 1;
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_far_loop(gone_near, far, x);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost y = edge_of(other.number() as int, flipped(key), (v.number(), es[i as int].1));
                    assert(targets(es)[i as int] == other.number());
                    self.lemma_near_spot(old(self), n, key, near, i as int);
                    assert(d == Direction::Undirected || y == x);
                    lemma_far_half(d, gone_near, far, x, y, (old(self).part(d), old(self).part(flip(d))), self.part(flip(d)));
                    far = far.insert(y);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(near.1));
                let next = self.unlink((v, key, other), (near.0, spot), tried);
                tried = next;
            }
            at = spot.earlier();
            gone += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(near));
        self.leave(tried, key, (v, v));
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key));
        self.cut(near, gone);
        #[cfg(verus_keep_ghost)]
        proof! {
            old(self).lemma_run_within(n, key, near, i as int);
            self.lemma_unlinked(old(self), v, d, edges_from(n, key, es.skip(i as int)), far);
        }
        self.count_off(counted(key.direction(), gone, own));
        gone
    }

    /// Removes, at its other end `ends.2`, the edge of key `ends.1` at `ends.0` at the spot `at`,
    /// trying the spot of `tried` first there, and returns the one to try for the next. The
    /// bucket at the other end may move to a smaller place unless a spot in it is kept to try.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(last): Ghost<Spot>
        requires
            old(self).torn(old(self)),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, ends.0.number() as int, ends.1, Some(at)),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, ends.0.number() as int, ends.1, Some((at.0, last))),
            at.0.edge_in(&old(self).store, at.1, old(self).labels.width_of(ends.1.label_of())).0 == ends.2.number(),
            ends.1.direction_of() == Direction::Undirected ==> ends.2.number() != ends.0.number(),
            far_in(&old(self).store, &old(self).labels, old(self).heads@, flipped(ends.1), tried),
            old(self).part(flip(ends.1.direction_of())).count(edge_of(ends.2.number() as int, flipped(ends.1),
                (ends.0.number(), at.0.edge_in(&old(self).store, at.1, old(self).labels.width_of(ends.1.label_of())).1))) > 0,
        ensures
            final(self).torn(old(self)),
            final(self).holds_run(old(self), ends.0.number() as int, ends.1, (at.0, last)),
            final(self).part(flip(ends.1.direction_of())) == old(self).part(flip(ends.1.direction_of()))
                .remove(edge_of(ends.2.number() as int, flipped(ends.1),
                    (ends.0.number(), at.0.edge_in(&old(self).store, at.1, old(self).labels.width_of(ends.1.label_of())).1))),
            forall|o: Direction| o != flip(ends.1.direction_of()) ==> #[trigger] final(self).part(o) == old(self).part(o),
            far_in(&final(self).store, &final(self).labels, final(self).heads@, flipped(ends.1), r),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn unlink(&mut self, ends: (NodeId, Key, NodeId), at: (Bucket, Spot), tried: Far) -> Far {
        let (v, key, u) = ends;
        let far_key = flip_key(key);
        let width = self.labels.width(key.label());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (n, t) = (v.number() as int, u.number() as int);
            let ghost w = self.labels.width_of(key.label_of());
            let ghost e = (v.number(), at.0.edge_in(&self.store, at.1, w).1);
            Key::lemma_of(key.label_of(), flip(key.direction_of()));
            Key::lemma_of(key.label_of(), key.direction_of());
            NodeId::lemma_numbered(u, v);
            self.lemma_bucket_of(n, key);
        }
        let mut room = [0; MAX_LEN];
        let was = room.get_mut(..width.len())?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(w));
        at.0.read(&self.store, at.1, was);
        let was: &[u8] = was;
        let want = Want::carrying(&was);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(was@ == e.1);
            self.lemma_far_held(t, far_key, e, want, v.number());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(w));
        let (far, spot) = self.locate((u, far_key), kept_for(tried, u), (v.id(), want))?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_far_found(t, far_key, far, spot, e, want);
            assert(t != n || far_key != key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(far_key), Ghost((n, key, last)));
        let far = self.apply(far, spot, Change::Remove(width));
        let next = far_ahead(u, far, spot);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
            assert(self.torn(old(self)));
            assert(self.holds_run(old(self), n, key, (at.0, last)));
        }
        if next.is_none() && !far.in_head() {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost((v, (at.0, last))));
            self.settle_far((u, key), (far, spot));
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_torn_then(&mid, old(self));
            }
        }
        next
    }

    /// Settles the bucket of `tried`, at the other end from a bucket of `key`, unless its node is
    /// one of `nodes`, returning `tried` while it is kept; the spot `near.1` is kept in node
    /// `nodes.1`'s bucket `near.0` of `key`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(near): Ghost<(Bucket, Spot)>
        requires
            old(self).torn(old(self)),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, nodes.1.number() as int, key, Some(near)),
            far_in(&old(self).store, &old(self).labels, old(self).heads@, flipped(key), tried),
        ensures
            final(self).torn(old(self)),
            forall|o: Direction| #[trigger] final(self).part(o) == old(self).part(o),
            final(self).holds_run(old(self), nodes.1.number() as int, key, near),
            far_in(&final(self).store, &final(self).labels, final(self).heads@, flipped(key), r),
    ))]
    fn leave(&mut self, tried: Far, key: Key, nodes: (NodeId, NodeId)) -> Far {
        let Some((node, bucket, spot)) = apart(tried, nodes) else {
            return tried;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            Key::lemma_of(key.label_of(), flip(key.direction_of()));
            bucket.lemma_spot_lists(&self.store, spot, self.labels.width_of(flipped(key).label_of()));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost((nodes.1, near)));
        self.settle_far((node, key), (bucket, spot));
        None
    }

    /// Moves `bucket.0`, node `far.0`'s of the key the other way from `far.1`, to a smaller
    /// place if removals left it far from full, a hub checking the leaf of the spot `bucket.1`
    /// where an edge was removed, keeping the spot `near.1` in node `near.0`'s bucket of `far.1`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(near): Ghost<(NodeId, (Bucket, Spot))>
        requires
            old(self).torn(old(self)),
            far.0.number() != near.0.number() || flipped(far.1) != far.1,
            has_key(old(self).heads@, far.0.number() as int, flipped(far.1)),
            bucket.0 == bucket_at(&old(self).store, old(self).heads@, far.0.number() as int,
                key_at(old(self).heads@, far.0.number() as int, flipped(far.1))),
            bucket.0.lists(&old(self).store, bucket.1),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, near.0.number() as int, far.1, Some(near.1)),
        ensures
            final(self).torn(old(self)),
            forall|o: Direction| #[trigger] final(self).part(o) == old(self).part(o),
            final(self).holds_run(old(self), near.0.number() as int, far.1, near.1),
    ))]
    fn settle_far(&mut self, far: (NodeId, Key), bucket: (Bucket, Spot)) {
        let key = far.1;
        let width = self.labels.width(key.label());
        #[cfg(verus_keep_ghost)]
        proof! {
            Key::lemma_of(key.label_of(), flip(key.direction_of()));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(far.0.number() as int),
            Ghost(flipped(key)),
            Ghost((near.0.number() as int, key, near.1.1))
        );
        self.settle_at(bucket.0, (width, Removed::At(bucket.1)));
    }

    /// Cuts the last `gone` edges listed in the run of `at.1`, whose last is there, off `at.0`,
    /// node `node`'s bucket of `key`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            old(self).torn(old(self)),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, node, key, Some(at)),
            gone <= at.0.run_at(&old(self).store, at.1, old(self).labels.width_of(key.label_of())).len(),
        ensures
            final(self).torn(old(self)),
            ({
                let run = at.0.run_at(&old(self).store, at.1, old(self).labels.width_of(key.label_of()));
                final(self).part(key.direction_of()).add(edges_from(node, key, run.skip(run.len() - gone)))
                    == old(self).part(key.direction_of())
            }),
            forall|o: Direction| o != key.direction_of() ==> #[trigger] final(self).part(o) == old(self).part(o),
    ))]
    fn cut(&mut self, at: (Bucket, Spot), gone: u32) {
        let (mut bucket, last) = at;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (s0, h0) = (self.store, self.heads@);
            let ghost i = key_at(h0, node, key);
            let ghost w = self.labels.width_of(key.label_of());
            let ghost run = bucket.run_at(&s0, last, w);
            self.lemma_bucket_of(node, key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(w));
        bucket.cut(&mut self.store, last, gone);
        #[cfg(verus_keep_ghost)]
        proof! {
            let old_bucket = at.0;
            bucket.lemma_edited_parts(&self.store, &s0, node, old_bucket, w);
            lemma_cut_edges(&self.store, &s0, &self.labels, h0, (node, i), bucket, run.skip(run.len() - gone));
            self.heads@ = edit(h0, node, i, bucket.head_of());
            Bucket::lemma_of(places(&s0, node)[i], h0[node][i]);
            lemma_edit_keys(&self.labels, h0, node, i, bucket.head_of());
        }
    }

    /// Node `at.0`'s bucket of key `at.1`, `resumed` if given, and where in it an edge `sought.1`
    /// admits to `sought.0` is, trying the spot of `resumed` first.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>
        requires
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            width == self.labels.width_of(at.1.label_of()),
            near_in(&self.store, &self.labels, self.heads@, at.0.number() as int, at.1, resumed),
            sought.1.wide(width.size() as int),
        ensures
            match r {
                Some((b, s)) => {
                    &&& has_key(self.heads@, at.0.number() as int, at.1)
                    &&& b == bucket_at(&self.store, self.heads@, at.0.number() as int, key_at(self.heads@, at.0.number() as int, at.1))
                    &&& b.spot_in(&self.store, s, width)
                    &&& sought.1.admits(b.edge_in(&self.store, s, width), sought.0)
                },
                None => has_key(self.heads@, at.0.number() as int, at.1) ==> {
                    let b = bucket_at(&self.store, self.heads@, at.0.number() as int, key_at(self.heads@, at.0.number() as int, at.1));
                    forall|k: int| 0 <= k < b.edges_in(&self.store, width).len()
                        ==> !sought.1.admits(#[trigger] b.edges_in(&self.store, width)[k], sought.0)
                },
            },
            r is None ==> !self.holds_edge(at.0.number() as int, at.1, sought.1, sought.0, width),
    ))]
    #[inline]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    fn locate(
        &self,
        at: (NodeId, Key),
        resumed: Near,
        sought: (u32, Want<'_>),
    ) -> Option<(Bucket, Spot)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(Graph::holds_edge);
        }
        let (bucket, hint) = match resumed {
            Some(p) => (p.0, Some(p.1)),
            None => (self.bucket(at.0, at.1)?, None),
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = at.0.number() as int;
            self.lemma_bucket_of(n, at.1);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(width));
        let found = bucket.find_from(&self.store, hint, sought);
        match found {
            Some(s) => Some((bucket, s)),
            None => None,
        }
    }
}

/// What removing `gone` edges of direction `d` at a node takes off the counts, `own` of them
/// undirected self-loops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        own <= gone,
    ensures
        r.directed_of() == if d == Direction::Undirected { 0 } else { gone as int },
        r.ends_of() == if d == Direction::Undirected { 2 * gone - own } else { 0 },
        r.loops_of() == if d == Direction::Undirected { own as int } else { 0 },
))]
fn counted(d: Direction, gone: u32, own: u32) -> Counts {
    let (gone, own) = (u64::from(gone), u64::from(own));
    match d {
        Direction::Undirected => Counts::new(0, 2 * gone - own, own),
        Direction::Outgoing | Direction::Incoming => Counts::new(gone, 0, 0),
    }
}

/// Node `node`'s `bucket` with the spot before `spot` in it, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match spot.earlier_of() {
            Some(s) => r == Some((node, bucket, s)),
            None => r is None,
        },
))]
#[expect(
    clippy::manual_map,
    reason = "Verus has no specification of `Option::map` with a closure"
)]
#[inline]
fn far_ahead(node: NodeId, bucket: Bucket, spot: Spot) -> Far {
    match spot.earlier() {
        Some(s) => Some((node, bucket, s)),
        None => None,
    }
}

/// The bucket and spot of `far`, if it is node `node`'s.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match far {
            Some(p) => r == if p.0 == node { Some((p.1, p.2)) } else { None::<(Bucket, Spot)> },
            None => r is None,
        },
))]
#[inline]
fn kept_for(far: Far, node: NodeId) -> Near {
    match far {
        Some(p) if p.0.id() == node.id() => {
            #[cfg(verus_keep_ghost)]
            proof! {
                NodeId::lemma_numbered(p.0, node);
            }
            Some((p.1, p.2))
        }
        Some(_) | None => None,
    }
}

/// The node, bucket and spot of `far`, if it is neither of `nodes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some((n, b, s)) ==> {
            &&& far matches Some(p) && p.0 == n && p.1 == b && p.2 == s
            &&& n.number() != nodes.0.number()
            &&& n.number() != nodes.1.number()
        },
))]
#[inline]
fn apart(far: Far, nodes: (NodeId, NodeId)) -> Option<(NodeId, Bucket, Spot)> {
    match far {
        Some((n, b, s)) if n.id() != nodes.0.id() && n.id() != nodes.1.id() => {
            #[cfg(verus_keep_ghost)]
            proof! {
                NodeId::lemma_numbered(n, nodes.0);
                NodeId::lemma_numbered(n, nodes.1);
            }
            Some((n, b, s))
        }
        Some(_) | None => None,
    }
}
