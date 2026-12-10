//! Giving memory back after removals: a bucket that removals left far from full moves to a
//! smaller place ([`Bucket::shrink`](crate::bucket::Bucket)), the graph's edges as they were.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::unmade::lemma_unmade;
#[cfg(verus_keep_ghost)]
use super::model::*;
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::Spot;
use crate::bucket::{Bucket, Removed};
use crate::edge::{Direction, Label};
use crate::edge::{Key, NodeId, Width};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::unmade_as;
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Moves `node`'s bucket of `key` to a smaller place if removals left it far from full; a
    /// hub checks the leaf where an edge to `hint` goes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    pub(super) fn settle(&mut self, node: NodeId, key: Key, hint: u32) {
        let Some(bucket) = self.bucket(node, key) else {
            return;
        };
        let width = self.labels.width(key.label());
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(node.number() as int),
            Ghost(key),
            Ghost((0, key, Spot::Index(0)))
        );
        self.settle_at(bucket, (width, Removed::To(hint)));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_settled(old(self));
        }
    }

    /// Drops the buckets of an edge of `ends.1` in `d` from `ends.0` to `ends.2`, at both ends,
    /// when a removal left them `left` edges, none ([`Self::drop_if_none`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    #[inline]
    pub(super) fn drop_ends(
        &mut self,
        ends: (NodeId, Label, NodeId),
        d: Direction,
        left: (u32, u32),
    ) {
        let (source, label, target) = ends;
        self.drop_if_none(source, Key::new(label, d), left.0);
        self.drop_if_none(target, Key::new(label, d.opposite()), left.1);
    }

    /// Drops `node`'s bucket of `key` when a removal left it `left` edges, none
    /// ([`Self::drop_empty`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    #[inline]
    pub(super) fn drop_if_none(&mut self, node: NodeId, key: Key, left: u32) {
        if left == 0 {
            self.drop_empty(node, key);
        }
    }

    /// Drops `node`'s bucket of `key` from its record if removals left it empty and in its head,
    /// the graph's edges as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).nodes() == old(self).nodes(),
    ))]
    fn drop_empty(&mut self, node: NodeId, key: Key) {
        let Some(record) = Record::read(&self.store, node.index()) else {
            return;
        };
        let Some(bucket) = self.find_key(&record, key) else {
            return;
        };
        if !bucket.in_head() || bucket.count() != 0 {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
            let ghost h0 = self.heads@;
            let ghost s0 = self.store;
            let ghost p = key_at(h0, n, key);
            self.lemma_bucket_of(n, key);
            bucket.lemma_count(&self.store, n, width_at(&self.labels, h0, n, p));
            assert(node_ok(&self.store, &self.labels, h0, n));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]), Ghost(p));
        let dropped = record.unmake(&mut self.store, &self.labels, key);
        if dropped {
            #[cfg(verus_keep_ghost)]
            proof! {
                let later = choose|later: Seq<Head>| #[trigger] unmade_as(&self.store, &s0, &self.labels, n, h0[n], (p, later));
                assert(bucket_at(&s0, h0, n, p).edges_in(&s0, width_at(&self.labels, h0, n, p)) =~= Seq::<(u32, Seq<u8>)>::empty());
                lemma_unmade(&self.store, &s0, &self.labels, h0, n, p, later);
                self.heads@ = h0.update(n, later);
                self.lemma_settled(old(self));
            }
        }
    }

    /// Moves `bucket`, node `node`'s of `key`, to a smaller place if removals left it far from
    /// full, the graph's edges as they were; a hub checks the leaf where the edge `hint.1` was
    /// removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>, Ghost(keep): Ghost<(int, Key, Spot)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            hint.0 == old(self).labels.width_of(key.label_of()),
            hint.1 matches Removed::At(s) ==> bucket.lists(&old(self).store, s),
        ensures
            final(self).spills == old(self).spills,
            final(self).postings == old(self).postings,
            sound(&final(self).store, &final(self).labels, final(self).heads@),
            final(self).scratch.ready(),
            final(self).labels == old(self).labels,
            final(self).store.id() == old(self).store.id(),
            labeled(&final(self).labels, final(self).heads@),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
            has_key(final(self).heads@, node, key),
            kept_spot(&final(self).store, &old(self).store, &old(self).labels, (final(self).heads@, old(self).heads@), (node, key), keep),
    ))]
    pub(super) fn settle_at(&mut self, bucket: Bucket, hint: (Width, Removed)) {
        if !bucket.loose(hint.0) {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept_all(&self.store, &self.labels, self.heads@, (node, key), keep);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost i = key_at(h0, node, key);
            self.lemma_bucket_of(node, key);
        }
        let mut bucket = bucket;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        bucket.shrink(&mut self.store, &mut self.scratch, hint);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_took_all(&self.store, &s0, &self.labels, h0, (node, i), bucket, Seq::empty());
            self.heads@ = edit(h0, node, i, bucket.head_of());
            lemma_edit_keys(&self.labels, h0, node, i, bucket.head_of());
            lemma_key_at(&self.store, &self.labels, self.heads@, node, i);
            assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&s0, &self.labels, h0, d) by {
                broadcast use vstd::multiset::group_multiset_axioms;
                let none = edges_from(node, key, Seq::empty());
                assert(none =~= vstd::multiset::Multiset::empty());
                assert(half(&s0, &self.labels, h0, d).add(none) =~= half(&s0, &self.labels, h0, d));
            }
            lemma_kept_spot(&self.store, &s0, &self.labels, h0, (node, i), bucket, keep);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// A bucket left as it was keeps every spot.
pub(super) proof fn lemma_kept_all<M>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, edited: (int, Key), keep: (int, Key, Spot))
    ensures
        kept_spot(store, store, labels, (heads, heads), edited, keep),
{
}

impl<M: Memory> Graph<M> {
    /// The graph is right again once its store changed but for the edges.
    pub(super) proof fn lemma_settled(&self, before: &Self)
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
            forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&before.store, &before.labels, before.heads@, d),
        ensures
            self.inv(),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
            self.edges() == before.edges(),
            self.undirected() == before.undirected(),
    {
        let s0 = before.store;
        let h0 = before.heads@;
        assert(half(&self.store, &self.labels, self.heads@, Direction::Out)
            == half(&s0, &self.labels, h0, Direction::Out));
        assert(half(&self.store, &self.labels, self.heads@, Direction::In)
            == half(&s0, &self.labels, h0, Direction::In));
        assert(half(&self.store, &self.labels, self.heads@, Direction::Undirected)
            == half(&s0, &self.labels, h0, Direction::Undirected));
        lemma_alive_same((&self.store, &self.labels, self.heads@), (&s0, &before.labels, h0));
        lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
        }
    }
}

} // verus!
