//! Removing edges one after another from the end of a node's bucket: each end's bucket kept with
//! the spot before the one removed, the next edge's likely place, so neither is looked up again.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::has_target;
use crate::bucket::{Bucket, Removed, Spot, Want};
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::edge::{Direction, Key, MAX_LEN, NodeId};
#[cfg(verus_keep_ghost)]
use crate::graph::count::lemma_states_kept;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_remove, lemma_pair_removed, looped};
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::graph::{Change, Graph};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Node `v`'s bucket of the key being removed and a spot to try first in it.
pub(in crate::graph) type Near = Option<(Bucket, Spot)>;

/// The bucket at the other end of the last edge removed, of that node, and a spot to try first.
pub(in crate::graph) type Far = Option<(NodeId, Bucket, Spot)>;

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
pub(in crate::graph) open spec fn far_in<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, key: Key, at: Far) -> bool {
    at matches Some(p) ==> near_in(store, labels, heads, p.0.number() as int, key, Some((p.1, p.2)))
}

/// The key of the same label as `key`, the other way.
pub(in crate::graph) open spec fn flipped(key: Key) -> Key {
    Key::of(key.label_of(), flip(key.direction_of()))
}

impl<M: Memory> Graph<M> {
    /// The halves of the graph are `before`'s but for edge `x`, removed as an edge of direction
    /// `d` at node `v`: from both directed halves, or from the undirected half at each end.
    spec fn lost(&self, before: &Self, x: Edge, v: NodeId, d: Direction) -> bool {
        let half_of = |g: &Self, o: Direction| half(&g.store, &g.labels, g.heads@, o);
        if d == Direction::Undirected {
            &&& half_of(before, d).count(x) > 0
            &&& half_of(self, d) == if x.0 == x.2 {
                half_of(before, d).remove(x)
            } else {
                half_of(before, d).remove(x).remove(mirror(x))
            }
            &&& half_of(self, Direction::Outgoing) == half_of(before, Direction::Outgoing)
            &&& half_of(self, Direction::Incoming) == half_of(before, Direction::Incoming)
            &&& x.0 == v.number()
        } else {
            &&& half_of(before, Direction::Outgoing).count(x) > 0
            &&& half_of(self, Direction::Outgoing) == half_of(before, Direction::Outgoing).remove(x)
            &&& half_of(self, Direction::Incoming) == half_of(before, Direction::Incoming).remove(x)
            &&& half_of(self, Direction::Undirected) == half_of(before, Direction::Undirected)
            &&& (x.0 == v.number() || x.2 == v.number())
        }
    }

    /// The graph is right again once it lost edge `x` of direction `d` at node `v`, `mid` the
    /// store between the two edits.
    proof fn lemma_cut(&self, before: &Self, mid: &Store<M>, x: Edge, v: NodeId, d: Direction)
        requires
            before.inv(),
            self.labels == before.labels,
            self.spills == before.spills,
            self.postings == before.postings,
            self.columns == before.columns,
            self.store.id() == before.store.id(),
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            labeled(&self.labels, self.heads@),
            self.lost(before, x, v, d),
            marks_kept(&self.store, mid),
            marks_kept(mid, &before.store),
            mid.nodes() == before.store.nodes(),
            self.store.nodes() == before.store.nodes(),
        ensures
            self.fit(),
            self.drained(before, v),
            self.census_of() == before.census_of(),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
            ({
                let (c, b) = (self.counts(), before.counts());
                &&& d != Direction::Undirected ==> c.0 + 1 == b.0 && c.1 == b.1 && c.2 == b.2
                &&& d == Direction::Undirected && looped(x) ==> c.0 == b.0 && c.1 + 1 == b.1 && c.2 + 1 == b.2
                &&& d == Direction::Undirected && !looped(x) ==> c.0 == b.0 && c.1 + 2 == b.1 && c.2 == b.2
            }),
    {
        lemma_states_kept(mid, &before.store);
        lemma_states_kept(&self.store, mid);
        if d == Direction::Undirected {
            self.lemma_unpaired(before, mid, x, v);
            assert(before.undirected().count(x) == before.undirected().count(mirror(x)));
            lemma_pair_removed(before.undirected(), x, self.undirected());
        } else {
            self.lemma_unlinked(before, mid, x, v);
            lemma_loops_remove(before.edges(), x);
        }
    }

    /// The graph is right again once both halves lost edge `x`, `mid` the store between the two
    /// edits.
    proof fn lemma_unlinked(&self, before: &Self, mid: &Store<M>, x: Edge, v: NodeId)
        requires
            before.inv(),
            self.labels == before.labels,
            self.spills == before.spills,
            self.postings == before.postings,
            self.columns == before.columns,
            self.store.id() == before.store.id(),
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            labeled(&self.labels, self.heads@),
            half(&before.store, &before.labels, before.heads@, Direction::Outgoing).count(x) > 0,
            half(&self.store, &self.labels, self.heads@, Direction::Outgoing) == half(&before.store, &before.labels, before.heads@, Direction::Outgoing).remove(x),
            half(&self.store, &self.labels, self.heads@, Direction::Incoming) == half(&before.store, &before.labels, before.heads@, Direction::Incoming).remove(x),
            half(&self.store, &self.labels, self.heads@, Direction::Undirected) == half(&before.store, &before.labels, before.heads@, Direction::Undirected),
            marks_kept(&self.store, mid),
            marks_kept(mid, &before.store),
            mid.nodes() == before.store.nodes(),
            self.store.nodes() == before.store.nodes(),
            x.0 == v.number() || x.2 == v.number(),
        ensures
            self.fit(),
            self.edges() == before.edges().remove(x),
            self.undirected() == before.undirected(),
            self.drained(before, v),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
    {
        let (s0, h0) = (before.store, before.heads@);
        assert(half(&s0, &self.labels, h0, Direction::Outgoing) == half(&s0, &self.labels, h0, Direction::Incoming));
        assert(self.edges() == before.edges().remove(x));
        assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {
            assert(mark_of(mid, m) == mark_of(&s0, m) && tail_of(mid, m) == tail_of(&s0, m));
        }
        assert(before.edges().count(x) > 0);
        lemma_ends_swapped(before.edges(), x, None);
        lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
        lemma_undirected_kept(&self.store, &s0, half(&s0, &self.labels, h0, Direction::Undirected));
        lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
        }
        lemma_removed(before.edges(), x);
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

    /// Node `ends.0`'s bucket of key `ends.1` holds an edge to `ends.2`.
    #[verifier::opaque]
    pub(in crate::graph) open spec fn finds(&self, ends: (NodeId, Key, u32)) -> bool {
        let (n, key) = (ends.0.number() as int, ends.1);
        &&& has_key(self.heads@, n, key)
        &&& has_target(bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key))
            .edges_in(&self.store, self.labels.width_of(key.label_of())), ends.2)
    }

    /// Node `t`'s bucket of `key` holds an edge, of values `w` wide, that `want` admits to `to`.
    #[verifier::opaque]
    pub(in crate::graph) open spec fn holds_edge(&self, t: int, key: Key, want: Want<'_>, to: u32, w: Width) -> bool {
        let b = bucket_at(&self.store, self.heads@, t, key_at(self.heads@, t, key));
        &&& has_key(self.heads@, t, key)
        &&& exists|k: int| 0 <= k < b.edges_in(&self.store, w).len() && want.admits(#[trigger] b.edges_in(&self.store, w)[k], to)
    }

    /// A bucket that `locate` found no edge to `ends.2` in holds none.
    proof fn lemma_none_listed(&self, ends: (NodeId, Key, u32))
        requires
            has_key(self.heads@, ends.0.number() as int, ends.1) ==> {
                let b = bucket_at(&self.store, self.heads@, ends.0.number() as int, key_at(self.heads@, ends.0.number() as int, ends.1));
                let w = self.labels.width_of(ends.1.label_of());
                forall|k: int| 0 <= k < b.edges_in(&self.store, w).len()
                    ==> !Want::Target.admits(#[trigger] b.edges_in(&self.store, w)[k], ends.2)
            },
        ensures
            !self.finds(ends),
    {
        reveal(Graph::finds);
        let (n, key, t) = (ends.0.number() as int, ends.1, ends.2);
        if has_key(self.heads@, n, key) {
            let es = bucket_at(&self.store, self.heads@, n, key_at(self.heads@, n, key))
                .edges_in(&self.store, self.labels.width_of(key.label_of()));
            if has_target(es, t) {
                let k = choose|k: int| 0 <= k < es.len() && #[trigger] es[k].0 == t;
                assert(Want::Target.admits(es[k], t));
            }
        }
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

    /// The graph is right again once the undirected half lost edge `x` at node `v` and, unless
    /// it is a self-loop, its mirror at the other end; `mid` the store between the two edits.
    proof fn lemma_unpaired(&self, before: &Self, mid: &Store<M>, x: Edge, v: NodeId)
        requires
            before.inv(),
            self.labels == before.labels,
            self.spills == before.spills,
            self.postings == before.postings,
            self.columns == before.columns,
            self.store.id() == before.store.id(),
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            labeled(&self.labels, self.heads@),
            half(&before.store, &before.labels, before.heads@, Direction::Undirected).count(x) > 0,
            half(&self.store, &self.labels, self.heads@, Direction::Undirected) == if x.0 == x.2 {
                half(&before.store, &before.labels, before.heads@, Direction::Undirected).remove(x)
            } else {
                half(&before.store, &before.labels, before.heads@, Direction::Undirected).remove(x).remove(mirror(x))
            },
            half(&self.store, &self.labels, self.heads@, Direction::Outgoing) == half(&before.store, &before.labels, before.heads@, Direction::Outgoing),
            half(&self.store, &self.labels, self.heads@, Direction::Incoming) == half(&before.store, &before.labels, before.heads@, Direction::Incoming),
            marks_kept(&self.store, mid),
            marks_kept(mid, &before.store),
            mid.nodes() == before.store.nodes(),
            self.store.nodes() == before.store.nodes(),
            x.0 == v.number(),
        ensures
            self.fit(),
            self.edges() == before.edges(),
            self.drained(before, v),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
    {
        let (s0, h0) = (before.store, before.heads@);
        let was = half(&s0, &self.labels, h0, Direction::Undirected);
        let now = half(&self.store, &self.labels, self.heads@, Direction::Undirected);
        assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {
            assert(mark_of(mid, m) == mark_of(&s0, m) && tail_of(mid, m) == tail_of(&s0, m));
        }
        assert forall|z: Edge| #[trigger] now.count(z) == now.count(mirror(z)) && now.count(z) <= was.count(z)
            && (now.count(z) < was.count(z) ==> z.0 == v.number() || z.2 == v.number()) by {
            assert(mirror(mirror(z)) == z);
            assert(was.count(z) == was.count(mirror(z)));
            assert(z == x <==> mirror(z) == mirror(x));
            assert(z == mirror(x) <==> mirror(z) == x);
        }
        assert forall|z: Edge| #[trigger] now.count(z) > 0 implies z.0 < self.store.nodes() && z.2 < self.store.nodes()
            && !gone(&self.store, z.0 as int) && !gone(&self.store, z.2 as int) by {
            assert(was.count(z) > 0);
            assert(mark_of(&self.store, z.0 as int) == mark_of(&s0, z.0 as int));
            assert(mark_of(&self.store, z.2 as int) == mark_of(&s0, z.2 as int));
        }
        lemma_ends_same(half(&s0, &self.labels, h0, Direction::Outgoing));
        lemma_alive(&self.store, &s0, &self.labels, h0, self.edges());
        lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
        }
    }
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
    /// Removes an edge of key `ends.1` at `ends.0` with `ends.2` at the other end, if there is
    /// one, trying the spots of `spots` first, returning whether there was one and the spots to
    /// try for the next. The bucket at the other end may move to a smaller place unless a spot
    /// in it is kept to try first.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, ends.0.number() as int, ends.1, spots.0),
            far_in(&old(self).store, &old(self).labels, old(self).heads@, flipped(ends.1), spots.1),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).inv(),
            final(self).drained(old(self), ends.0),
            !r.0 ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            r.0 ==> final(self).held_halves() < old(self).held_halves(),
            old(self).finds((ends.0, ends.1, ends.2.number())) ==> r.0,
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
            near_in(&final(self).store, &final(self).labels, final(self).heads@, ends.0.number() as int, ends.1, r.1.0),
            far_in(&final(self).store, &final(self).labels, final(self).heads@, flipped(ends.1), r.1.1),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
    pub(in crate::graph) fn unlink(
        &mut self,
        ends: (NodeId, Key, NodeId),
        spots: (Near, Far),
    ) -> (bool, (Near, Far)) {
        let (v, key, u) = ends;
        let far_key = flip_key(key);
        let width = self.labels.width(key.label());
        let remove = Change::Remove(width);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            let ghost t = u.number() as int;
            let ghost w = self.labels.width_of(key.label_of());
            Key::lemma_of(key.label_of(), flip(key.direction_of()));
            Key::lemma_of(key.label_of(), key.direction_of());
            NodeId::lemma_numbered(u, v);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(w));
        let Some((near, spot)) = self.locate((v, key), spots.0, (u.id(), Want::Target)) else {
            #[cfg(verus_keep_ghost)]
            proof! { self.lemma_none_listed((v, key, u.number())); }
            return (false, (None, spots.1));
        };
        let mut room = [0; MAX_LEN];
        let Some(was) = room.get_mut(..width.len()) else {
            return (false, (None, spots.1));
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_bucket_of(n, key);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(w));
        near.read(&self.store, spot, was);
        let was: &[u8] = was;
        let kept = kept_for(spots.1, u);
        let want = Want::carrying(was);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost x = edge_of(n, key, (u.number(), was@));
            let ghost e = near.edge_in(&self.store, spot, w);
            assert(edge_of(n, key, e) == x);
            let ghost keep = match kept {
                Some(p) => (t, far_key, p.1),
                None => (t, far_key, spot),
            };
            let ghost y = edge_of(t, far_key, (v.number(), was@));
            let ghost b0 = half(&self.store, &self.labels, self.heads@, Direction::Undirected);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(key), Ghost(keep));
        let near = self.apply(near, spot, remove);
        if matches!(key.direction(), Direction::Undirected) && u.id() == v.id() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(x.0 == x.2);
                self.lemma_cut(old(self), &self.store, x, v, Direction::Undirected);
            }
            self.count_off(remove.gone(Direction::Undirected, (v, u)));
            return (true, (ahead(near, spot), None));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            if key.direction_of() == Direction::Undirected {
                assert(y == mirror(x));
                assert(x != y);
                assert(b0.count(y) == b0.count(x));
            } else {
                assert(y == x);
            }
            assert(half(&self.store, &self.labels, self.heads@, far_key.direction_of()).count(y) > 0);
            let ghost s1 = self.store;
            self.lemma_far_held(t, far_key, (v.number(), was@), want, v.number());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(w));
        let Some((far, far_spot)) = self.locate((u, far_key), kept, (v.id(), want)) else {
            return (true, (None, None));
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_far_found(t, far_key, far, far_spot, (v.number(), was@), want);
            assert(t != n || far_key != key);
            let ghost keep2 = match spot.earlier_of() {
                Some(s) => (n, key, s),
                None => (n, key, spot),
            };
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(far_key), Ghost(keep2));
        let far = self.apply(far, far_spot, remove);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_cut(old(self), &s1, x, v, key.direction_of());
        }
        self.count_off(remove.gone(key.direction(), (v, u)));
        let (near_next, far_next) = (ahead(near, spot), far_ahead(u, far, far_spot));
        if far_next.is_none() && !far.in_head() {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost((v, near_next)));
            self.settle_far((u, key), (far, far_spot));
        }
        (true, (near_next, far_next))
    }

    /// Moves `bucket.0`, node `far.0`'s of the key the other way from `far.1`, to a smaller
    /// place if removals left it far from full, a hub checking the leaf of the spot `bucket.1`
    /// where an edge was removed, keeping the spot `near.1` in node `near.0`'s bucket of `far.1`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(near): Ghost<(NodeId, Near)>
        requires
            old(self).inv(),
            far.0.number() != near.0.number() || flipped(far.1) != far.1,
            has_key(old(self).heads@, far.0.number() as int, flipped(far.1)),
            bucket.0 == bucket_at(&old(self).store, old(self).heads@, far.0.number() as int,
                key_at(old(self).heads@, far.0.number() as int, flipped(far.1))),
            bucket.0.lists(&old(self).store, bucket.1),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, near.0.number() as int, far.1, near.1),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).columns == old(self).columns,
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
            near_in(&final(self).store, &final(self).labels, final(self).heads@, near.0.number() as int, far.1, near.1),
    ))]
    pub(in crate::graph) fn settle_far(&mut self, far: (NodeId, Key), bucket: (Bucket, Spot)) {
        let key = far.1;
        let width = self.labels.width(key.label());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost keep = match near.1 {
                Some(p) => (near.0.number() as int, key, p.1),
                None => (near.0.number() as int, key, Spot::Index(0)),
            };
            let ghost before = *self;
            Key::lemma_of(key.label_of(), flip(key.direction_of()));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(far.0.number() as int),
            Ghost(flipped(key)),
            Ghost(keep)
        );
        self.settle_at(bucket.0, (width, Removed::At(bucket.1)));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_settled(&before);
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

/// `bucket` with the spot before `spot` in it, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match spot.earlier_of() {
            Some(s) => r == Some((bucket, s)),
            None => r is None,
        },
))]
#[expect(
    clippy::manual_map,
    reason = "Verus has no specification of `Option::map` with a closure"
)]
#[inline]
fn ahead(bucket: Bucket, spot: Spot) -> Near {
    match spot.earlier() {
        Some(s) => Some((bucket, s)),
        None => None,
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
