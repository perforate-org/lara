//! Giving memory back after removals: a bucket that removals left far from full moves to a
//! smaller place ([`Bucket::shrink`](crate::bucket::Bucket)), the graph's edges as they were.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::Spot;
use crate::bucket::{Bucket, Removed};
use crate::edge::{Direction, Label};
use crate::edge::{Key, NodeId, Width};
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::relisted::lemma_widened;
#[cfg(verus_keep_ghost)]
use crate::graph::model::unmade::lemma_unmade;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{places, unmade_as};
#[cfg(verus_keep_ghost)]
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What a removal left of a bucket, for tidying its node's record after.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(in crate::graph) enum Left {
    /// No edges: the bucket leaves the record ([`Graph::drop_empty`]).
    Empty,
    /// No edges, and the bucket left the record with the last of them.
    Gone,
    /// Edges, and an inline head with room for two more or more: the head takes the room a list
    /// laid anew gives it ([`Graph::refit`]).
    Roomy,
    /// Edges, in place as they are.
    Held,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Left {
    /// What a removal of an edge of `width` left of `bucket`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            width.size() <= crate::edge::MAX_WIDTH,
    ))]
    #[inline]
    pub(in crate::graph) fn of(bucket: &Bucket, width: Width) -> Self {
        if bucket.count() == 0 {
            Self::Empty
        } else if bucket.refitting(width).is_some() {
            Self::Roomy
        } else {
            Self::Held
        }
    }

    /// What a change that removed nothing left of `bucket`.
    #[inline]
    pub(in crate::graph) fn kept(bucket: &Bucket) -> Self {
        if bucket.count() == 0 {
            Self::Empty
        } else {
            Self::Held
        }
    }

    /// What taking away `removed` edges of `width`, or none, left of `bucket`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            width.size() <= crate::edge::MAX_WIDTH,
    ))]
    #[inline]
    pub(in crate::graph) fn after(bucket: &Bucket, width: Width, removed: u32) -> Self {
        if removed > 0 {
            Self::of(bucket, width)
        } else {
            Self::kept(bucket)
        }
    }

    /// Whether the removal left a bucket of no edges in the record.
    #[inline]
    pub(in crate::graph) const fn is_empty(self) -> bool {
        matches!(self, Self::Empty)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Moves `node`'s bucket of `key` to a smaller place if removals left it far from full; a
    /// hub checks the leaf where an edge to `hint` goes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).tidied(old(self)),
    ))]
    pub(in crate::graph) fn settle(&mut self, node: NodeId, key: Key, hint: u32) {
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

    /// Tidies the buckets of an edge of `ends.1` in `d` from `ends.0` to `ends.2`, at both ends,
    /// as a removal left them ([`Self::tidy_end`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).tidied(old(self)),
    ))]
    #[inline]
    pub(in crate::graph) fn drop_ends(
        &mut self,
        ends: (NodeId, Label, NodeId),
        d: Direction,
        left: (Left, Left),
    ) {
        let (source, label, target) = ends;
        self.tidy_end(source, Key::new(label, d), left.0);
        self.tidy_end(target, Key::new(label, d.opposite()), left.1);
    }

    /// Tidies `node`'s bucket of `key` as a removal left it: drops it when it holds no edges
    /// ([`Self::drop_empty`]), takes room from its head when it has too much ([`Self::refit`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).tidied(old(self)),
    ))]
    #[inline]
    pub(in crate::graph) fn tidy_end(&mut self, node: NodeId, key: Key, left: Left) {
        match left {
            Left::Empty => {
                self.drop_empty(node, key);
            }
            Left::Roomy => self.refit(node, key),
            Left::Gone | Left::Held => {}
        }
    }

    /// Gives `node`'s bucket of `key`, an inline one in a packed list that removals left with
    /// room for two edges more or more, room for one more, as a list laid anew gives it: the list
    /// is laid anew, and moves to a smaller extent if it fits one with room to spare.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).tidied(old(self)),
    ))]
    fn refit(&mut self, node: NodeId, key: Key) {
        let ensured = self.store.ensure(2);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room(&self.store, &old(self).store, &self.labels, self.heads@, self.spills@);
            lemma_store_kept(&self.store, &old(self).store, &self.labels, self.heads@);
            self.lemma_settled(old(self));
        }
        if ensured.is_err() {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g1 = *self;
        }
        let Some(record) = Record::read(&self.store, node.id()) else {
            return;
        };
        let Some(bucket) = self.find_key(&record, key) else {
            return;
        };
        let width = self.labels.width(key.label());
        #[cfg(verus_keep_ghost)]
        proof! {
            self.labels.lemma_narrow(key.label_of());
        }
        let Some(size) = bucket.refitting(width) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
            let ghost h0 = self.heads@;
            let ghost s0 = self.store;
            let ghost j = key_at(h0, n, key);
            self.lemma_bucket_of(n, key);
            record.lemma_node(&s0);
            assert(node_ok(&s0, &self.labels, h0, n));
            assert(crate::record::entry_ok(&s0, &self.labels, n, h0[n], j));
            Bucket::lemma_of(places(&s0, n)[j], h0[n][j]);
            crate::bucket::lemma_fitted(bucket.head_of(), bucket.place_of().slot_of());
            bucket.head_of().lemma_laid_full(bucket.place_of().slot_of(), width);
        }
        let mut record = record;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]), Ghost(j), Ghost(bucket.head_of().ids_spec()));
        let _refit = record.widen(
            &mut self.store,
            &mut self.scratch,
            &self.labels,
            &bucket,
            size,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(is_at(h0, n, j));
            let later = lemma_widened(&self.store, &s0, &self.labels, h0, (n, j), key, _refit);
            self.heads@ = h0.update(n, later);
            self.lemma_settled(&g1);
            self.lemma_settled(old(self));
        }
    }

    /// Drops `node`'s bucket of `key` from its record if removals left it empty and in its head,
    /// the graph's edges as they were, and returns whether it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).tidied(old(self)),
            r ==> node.number() < old(self).nodes()
                && final(self).heads@[node.number() as int].len() + 1 == old(self).heads@[node.number() as int].len(),
            !r ==> final(self).store == old(self).store && final(self).heads@ == old(self).heads@,
    ))]
    pub(super) fn drop_empty(&mut self, node: NodeId, key: Key) -> bool {
        let Some(record) = Record::read(&self.store, node.id()) else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
            let ghost h0 = self.heads@;
            let ghost s0 = self.store;
            record.lemma_node(&s0);
            assert(node_ok(&self.store, &self.labels, h0, n));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(h0[n]));
        let dropped = record.drop_bare(&mut self.store, &mut self.scratch, &self.labels, key);
        if dropped {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = choose|p: int| #[trigger] crate::record::dropped(&self.store, &s0, &self.labels, n, h0[n], p, key);
                assert(is_at(h0, n, p));
                lemma_key_at(&s0, &self.labels, h0, n, p);
                old(self).lemma_bucket_of(n, key);
                Bucket::lemma_of(places(&s0, n)[p], h0[n][p]);
                bucket_at(&s0, h0, n, p).lemma_count(&s0, n, width_at(&self.labels, h0, n, p));
                let later = choose|later: Seq<Head>| #[trigger] unmade_as(&self.store, &s0, &self.labels, n, h0[n], (p, later));
                assert(bucket_at(&s0, h0, n, p).edges_in(&s0, width_at(&self.labels, h0, n, p)) =~= Seq::<(u32, Seq<u8>)>::empty());
                lemma_unmade(&self.store, &s0, &self.labels, h0, n, p, later);
                self.heads@ = h0.update(n, later);
                self.lemma_settled(old(self));
            }
        }
        dropped
    }

    /// Moves `bucket`, node `node`'s of `key`, to a smaller place if removals left it far from
    /// full, the graph's edges as they were, and gives it back; a hub checks the leaf where the
    /// edge `hint.1` was removed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>, Ghost(keep): Ghost<(int, Key, Spot)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            hint.0 == old(self).labels.width_of(key.label_of()),
            hint.1 matches Removed::At(s) ==> bucket.lists(&old(self).store, s),
        ensures
            final(self).tally == old(self).tally,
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
            has_key(final(self).heads@, node, key),
            r == bucket_at(&final(self).store, final(self).heads@, node, key_at(final(self).heads@, node, key)),
            r.edges_in(&final(self).store, hint.0).to_multiset() == bucket.edges_in(&old(self).store, hint.0).to_multiset(),
            kept_spot(&final(self).store, &old(self).store, &old(self).labels, (final(self).heads@, old(self).heads@), (node, key), keep),
    ))]
    pub(in crate::graph) fn settle_at(&mut self, bucket: Bucket, hint: (Width, Removed)) -> Bucket {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_bucket_of(node, key);
            bucket.lemma_ok_slot(&self.store, node, hint.0);
        }
        if !bucket.loose(hint.0) {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept_all(&self.store, &self.labels, self.heads@, (node, key), keep);
            }
            return bucket;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost h0 = self.heads@;
            let ghost i = key_at(h0, node, key);
            let ghost was = bucket;
            self.lemma_bucket_of(node, key);
        }
        let mut bucket = bucket;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        bucket.shrink(&mut self.store, &mut self.scratch, hint);
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.lemma_took_all_parts(&self.store, &s0, node, was, hint.0, Seq::empty());
            assert(bucket.edges_in(&self.store, hint.0).to_multiset() =~= was.edges_in(&s0, hint.0).to_multiset()) by {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(Seq::<(u32, Seq<u8>)>::empty().to_multiset().len() == 0);
                assert(Seq::<(u32, Seq<u8>)>::empty().to_multiset() =~= vstd::multiset::Multiset::empty());
            }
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
        bucket
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// A bucket left as it was keeps every spot.
pub(in crate::graph) proof fn lemma_kept_all<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, edited: (int, Key), keep: (int, Key, Spot))
    ensures
        kept_spot(store, store, labels, (heads, heads), edited, keep),
{
}

impl<M: Memory> Graph<M> {
    /// The graph is right, with the edges, nodes, label widths and postings it had `before`:
    /// only how its store holds them changed.
    pub(in crate::graph) open spec fn tidied(&self, before: &Self) -> bool {
        &&& self.labels == before.labels
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& self.inv()
        &&& self.edges() == before.edges()
        &&& self.undirected() == before.undirected()
        &&& forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l)
        &&& self.keeps_nodes(before)
        &&& self.nodes() == before.nodes()
    }

    /// Nodes kept twice are kept.
    pub(in crate::graph) proof fn lemma_nodes_kept(&self, mid: &Self, before: &Self)
        requires
            self.keeps_nodes(mid),
            mid.keeps_nodes(before),
            mid.nodes() == before.nodes(),
        ensures
            self.keeps_nodes(before),
    {
        assert forall|n: NodeId| n.number() < before.nodes()
            implies #[trigger] self.state(n) == before.state(n) && self.labels_of(n) == before.labels_of(n) by {
            assert(mid.state(n) == before.state(n) && mid.labels_of(n) == before.labels_of(n));
        }
    }

    /// The graph is right again once its store changed but for the edges.
    pub(in crate::graph) proof fn lemma_settled(&self, before: &Self)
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
            marks_kept(&self.store, &before.store),
            self.store.nodes() == before.store.nodes(),
            forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&before.store, &before.labels, before.heads@, d),
            self.tally == before.tally,
        ensures
            self.inv(),
            self.keeps_nodes(before),
            self.nodes() == before.nodes(),
            self.edges() == before.edges(),
            self.undirected() == before.undirected(),
    {
        let s0 = before.store;
        let h0 = before.heads@;
        assert(half(&self.store, &self.labels, self.heads@, Direction::Outgoing)
            == half(&s0, &self.labels, h0, Direction::Outgoing));
        assert(half(&self.store, &self.labels, self.heads@, Direction::Incoming)
            == half(&s0, &self.labels, h0, Direction::Incoming));
        assert(half(&self.store, &self.labels, self.heads@, Direction::Undirected)
            == half(&s0, &self.labels, h0, Direction::Undirected));
        lemma_alive_same((&self.store, &self.labels, self.heads@), (&s0, &before.labels, h0));
        lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&s0, n.number() as int));
        }
        self.lemma_census_same(before);
    }
}

} // verus!
