//! Removing edges one after another from the end of a node's bucket: each end's bucket kept with
//! the spot before the one removed, the next edge's likely place, so neither is looked up again.

#[cfg(verus_keep_ghost)]
use super::model::*;
use super::{Change, Graph};
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
use crate::bucket::{Bucket, Spot, Want};
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::edge::{Direction, Key, NodeId};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Node `v`'s bucket of the key being removed and a spot to try first in it.
pub(super) type Near = Option<(Bucket, Spot)>;

/// The bucket at the other end of the last edge removed, of that node, and a spot to try first.
pub(super) type Far = Option<(NodeId, Bucket, Spot)>;

#[cfg(verus_keep_ghost)]
verus! {

/// `at`, if any, is node `n`'s bucket of `key` and a spot in it.
pub(super) open spec fn near_in<M>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, n: int, key: Key, at: Near) -> bool {
    at matches Some(p) ==> {
        &&& has_key(heads, n, key)
        &&& p.0 == bucket_at(store, heads, n, key_at(heads, n, key))
        &&& p.0.spot_in(store, p.1, labels.width_of(key.label_of()))
    }
}

/// `at`, if any, is its node's bucket of `key` and a spot in it.
pub(super) open spec fn far_in<M>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, key: Key, at: Far) -> bool {
    at matches Some(p) ==> near_in(store, labels, heads, p.0.number() as int, key, Some((p.1, p.2)))
}

/// The key of the same label as `key`, the other way.
pub(super) open spec fn flipped(key: Key) -> Key {
    Key::of(key.label_of(), flip(key.direction_of()))
}

impl<M: Memory> Graph<M> {
    /// The graph is right again once both halves lost edge `x`, `mid` the store between the two
    /// edits.
    proof fn lemma_unlinked(&self, before: &Self, mid: &Store<M>, x: Edge, v: NodeId)
        requires
            before.inv(),
            self.labels == before.labels,
            self.spills == before.spills,
            self.postings == before.postings,
            self.store.id() == before.store.id(),
            sound(&self.store, &self.labels, self.heads@),
            self.scratch.ready(),
            labeled(&self.labels, self.heads@),
            half(&before.store, &before.labels, before.heads@, Direction::Out).count(x) > 0,
            half(&self.store, &self.labels, self.heads@, Direction::Out) == half(&before.store, &before.labels, before.heads@, Direction::Out).remove(x),
            half(&self.store, &self.labels, self.heads@, Direction::In) == half(&before.store, &before.labels, before.heads@, Direction::In).remove(x),
            half(&self.store, &self.labels, self.heads@, Direction::Undirected) == half(&before.store, &before.labels, before.heads@, Direction::Undirected),
            marks_kept(&self.store, mid),
            marks_kept(mid, &before.store),
            mid.nodes() == before.store.nodes(),
            self.store.nodes() == before.store.nodes(),
            x.0 == v.number() || x.2 == v.number(),
        ensures
            self.inv(),
            self.edges() == before.edges().remove(x),
            self.undirected() == before.undirected(),
            self.drained(before, v),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
    {
        let (s0, h0) = (before.store, before.heads@);
        assert(half(&s0, &self.labels, h0, Direction::Out) == half(&s0, &self.labels, h0, Direction::In));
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

    /// An edge `e` of the far half at node `t` lies in its bucket of `key`, where `want` finds it.
    proof fn lemma_far_held(&self, t: int, key: Key, e: (u32, Seq<u8>), want: Want<'_>, v: u32)
        requires
            sound(&self.store, &self.labels, self.heads@),
            0 <= t <= u32::MAX,
            half(&self.store, &self.labels, self.heads@, key.direction_of()).count(edge_of(t, key, e)) > 0,
            want.admits(e, v),
        ensures
            has_key(self.heads@, t, key),
            ({
                let b = bucket_at(&self.store, self.heads@, t, key_at(self.heads@, t, key));
                let w = self.labels.width_of(key.label_of());
                !forall|k: int| 0 <= k < b.edges_in(&self.store, w).len()
                    ==> !want.admits(#[trigger] b.edges_in(&self.store, w)[k], v)
            }),
    {
        lemma_half_has(&self.store, &self.labels, self.heads@, t, key, e);
        self.lemma_bucket_of(t, key);
        let w = self.labels.width_of(key.label_of());
        let b = bucket_at(&self.store, self.heads@, t, key_at(self.heads@, t, key));
        let es = b.edges_in(&self.store, w);
        let k = choose|k: int| 0 <= k < es.len() && es[k] == e;
        assert(want.admits(es[k], v));
    }

    /// The graph is right again once the undirected half lost edge `x` at node `v` and, unless
    /// it is a self-loop, its mirror at the other end; `mid` the store between the two edits.
    proof fn lemma_unpaired(&self, before: &Self, mid: &Store<M>, x: Edge, v: NodeId)
        requires
            before.inv(),
            self.labels == before.labels,
            self.spills == before.spills,
            self.postings == before.postings,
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
            half(&self.store, &self.labels, self.heads@, Direction::Out) == half(&before.store, &before.labels, before.heads@, Direction::Out),
            half(&self.store, &self.labels, self.heads@, Direction::In) == half(&before.store, &before.labels, before.heads@, Direction::In),
            marks_kept(&self.store, mid),
            marks_kept(mid, &before.store),
            mid.nodes() == before.store.nodes(),
            self.store.nodes() == before.store.nodes(),
            x.0 == v.number(),
        ensures
            self.inv(),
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
        lemma_ends_same(half(&s0, &self.labels, h0, Direction::Out));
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
    /// try for the next.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            near_in(&old(self).store, &old(self).labels, old(self).heads@, ends.0.number() as int, ends.1, spots.0),
            far_in(&old(self).store, &old(self).labels, old(self).heads@, flipped(ends.1), spots.1),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).inv(),
            final(self).drained(old(self), ends.0),
            !r.0 ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
            near_in(&final(self).store, &final(self).labels, final(self).heads@, ends.0.number() as int, ends.1, r.1.0),
            far_in(&final(self).store, &final(self).labels, final(self).heads@, flipped(ends.1), r.1.1),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn unlink(
        &mut self,
        ends: (NodeId, Key, NodeId),
        spots: (Near, Far),
    ) -> (bool, (Near, Far)) {
        let v = ends.0;
        let key = ends.1;
        let u = ends.2;
        let far_key = flip_key(key);
        let width = self.labels.width(key.label());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            let ghost t = u.number() as int;
            let ghost w = self.labels.width_of(key.label_of());
            Key::lemma_of(key.label_of(), flip(key.direction_of()));
            Key::lemma_of(key.label_of(), key.direction_of());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(w));
        let Some((near, spot)) = self.locate((v, key), spots.0, (u.index(), Want::Target)) else {
            return (false, (None, spots.1));
        };
        let mut room = [0; 16];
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
        let near = self.apply(near, spot, Change::Remove(width));
        let lone = match key.direction() {
            Direction::Undirected => u.index() == v.index(),
            Direction::Out | Direction::In => false,
        };
        if lone {
            #[cfg(verus_keep_ghost)]
            proof! {
                NodeId::lemma_numbered(u, v);
                assert(x.0 == x.2);
                self.lemma_unpaired(old(self), &self.store, x, v);
            }
            return (true, (ahead(near, spot), None));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            if key.direction_of() == Direction::Undirected {
                NodeId::lemma_numbered(u, v);
                assert(y == mirror(x));
                assert(x != y);
                assert(b0.count(y) == b0.count(x));
            } else {
                assert(y == x);
            }
            assert(half(&self.store, &self.labels, self.heads@, far_key.direction_of()).count(y) > 0);
            let ghost s1 = self.store;
            let ghost h1 = self.heads@;
        }
        // Without values any edge to `v` is the one; a search for the target alone finds the last,
        // which moves the fewest when removed.
        let want = if was.is_empty() {
            Want::Target
        } else {
            Want::Edge(was)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if was@.len() == 0 {
                assert(want.admits((v.number(), was@), v.number()));
            }
            self.lemma_far_held(t, far_key, (v.number(), was@), want, v.number());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(w));
        let Some((far, far_spot)) = self.locate((u, far_key), kept, (v.index(), want)) else {
            return (true, (None, None));
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_bucket_of(t, far_key);
            let ghost e2 = far.edge_in(&self.store, far_spot, w);
            far.lemma_spot(&self.store, t, far_spot, w);
            if was@.len() == 0 {
                assert(e2.1 =~= was@);
            }
            assert(edge_of(t, far_key, e2) == y);
            assert(t != n || far_key != key);
            let ghost keep2 = match spot.earlier_of() {
                Some(s) => (n, key, s),
                None => (n, key, spot),
            };
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(t), Ghost(far_key), Ghost(keep2));
        let far = self.apply(far, far_spot, Change::Remove(width));
        #[cfg(verus_keep_ghost)]
        proof! {
            if key.direction_of() == Direction::Undirected {
                self.lemma_unpaired(old(self), &s1, x, v);
            } else {
                assert(half(&self.store, &self.labels, self.heads@, Direction::Undirected)
                    == half(&s1, &self.labels, h1, Direction::Undirected));
                self.lemma_unlinked(old(self), &s1, x, v);
            }
        }
        (true, (ahead(near, spot), far_ahead(u, far, far_spot)))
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
        Some(p) if p.0.index() == node.index() => {
            #[cfg(verus_keep_ghost)]
            proof! {
                NodeId::lemma_numbered(p.0, node);
            }
            Some((p.1, p.2))
        }
        Some(_) | None => None,
    }
}
