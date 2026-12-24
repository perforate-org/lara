//! One end of a changed edge: the edit in its bucket and what a removal leaves of that. A bucket
//! that was only the edge leaves the node's record with it, in one write.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
use crate::bucket::{Bucket, Removed, Spot};
#[cfg(verus_keep_ghost)]
use crate::edge::{Direction, Key};
#[cfg(verus_keep_ghost)]
use crate::graph::model::unmade::{lemma_unmade, lemma_unmade_spot};
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::graph::remove::Left;
#[cfg(verus_keep_ghost)]
use crate::graph::remove::lemma_kept_all;
use crate::graph::{Change, Graph};
#[cfg(verus_keep_ghost)]
use crate::record::_VERUS_VERIFIED_clear;
use crate::record::clear;
#[cfg(verus_keep_ghost)]
use crate::record::{places, unmade_as};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Applies `change` to the edge at `spot` of `bucket`, node `node`'s bucket of `key`
    /// ([`Self::apply`]), and settles what a removal leaves ([`Self::settle_removed`]): a bucket
    /// that was only that edge, alone in the node's record, leaves it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>, Ghost(keep): Ghost<(int, Key, Spot)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            bucket.spot_in(&old(self).store, spot, old(self).labels.width_of(key.label_of())),
            change.fits(old(self).labels.width_of(key.label_of())),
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
            half(&old(self).store, &old(self).labels, old(self).heads@, key.direction_of())
                .count(edge_of(node, key, bucket.edge_in(&old(self).store, spot, old(self).labels.width_of(key.label_of())))) > 0,
            half(&final(self).store, &final(self).labels, final(self).heads@, key.direction_of())
                == swapped(half(&old(self).store, &old(self).labels, old(self).heads@, key.direction_of()),
                    edge_of(node, key, bucket.edge_in(&old(self).store, spot, old(self).labels.width_of(key.label_of()))),
                    edge_opt(node, key, change.after_of(bucket.edge_in(&old(self).store, spot, old(self).labels.width_of(key.label_of()))))),
            rest_kept(&final(self).store, &old(self).store, &old(self).labels, final(self).heads@, old(self).heads@, key.direction_of()),
            marks_kept(&final(self).store, &old(self).store),
            final(self).store.nodes() == old(self).store.nodes(),
            kept_spot(&final(self).store, &old(self).store, &old(self).labels, (final(self).heads@, old(self).heads@), (node, key), keep),
    ))]
    #[inline]
    pub(in crate::graph) fn change_end(
        &mut self,
        bucket: Bucket,
        spot: Spot,
        change: Change<'_>,
    ) -> Left {
        let sole = match change {
            Change::Remove(_) => bucket.sole(),
            Change::Set(_) => None,
        };
        if let Some(at) = sole {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s0 = self.store;
                let ghost h0 = self.heads@;
                let ghost p = key_at(h0, node, key);
                let ghost width = self.labels.width_of(key.label_of());
                let ghost e = bucket.edge_in(&s0, spot, width);
                self.lemma_bucket_of(node, key);
                bucket.lemma_count(&s0, node, width);
                bucket.lemma_spot(&s0, node, spot, width);
                lemma_one_edge(node, key, bucket.edges_in(&s0, width), e);
                assert(node_ok(&s0, &self.labels, h0, node));
                Bucket::lemma_of(places(&s0, node)[p], h0[node][p]);
                crate::record::lemma_sole(&s0, &self.labels, node, h0[node], p, at);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(h0[node]));
            clear(&mut self.store, &self.labels, at);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms;
                let later = choose|later: Seq<Head>| #[trigger] unmade_as(&self.store, &s0, &self.labels, node, h0[node], (0, later));
                assert(later =~= Seq::<Head>::empty());
                lemma_unmade(&self.store, &s0, &self.labels, h0, node, 0, later);
                lemma_unmade_spot(&self.store, &s0, &self.labels, h0, node, keep);
                self.heads@ = h0.update(node, later);
                let d = key.direction_of();
                let x = edge_of(node, key, e);
                let after = half(&self.store, &self.labels, self.heads@, d);
                assert(half(&s0, &self.labels, h0, d) == after.add(half_at(&s0, &self.labels, h0, d, node, 0)));
                assert(half(&s0, &self.labels, h0, d).remove(x) =~= after);
                assert forall|o: Direction| o != d
                    implies #[trigger] half(&self.store, &self.labels, self.heads@, o) == half(&s0, &self.labels, h0, o) by {
                    let kept = half(&self.store, &self.labels, self.heads@, o);
                    assert(half(&s0, &self.labels, h0, o) == kept.add(half_at(&s0, &self.labels, h0, o, node, 0)));
                    assert(kept.add(Multiset::empty()) =~= kept);
                }
            }
            return Left::Gone;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(key), Ghost(keep));
        let bucket = self.apply(bucket, spot, change);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(key), Ghost(keep));
        self.settle_removed(bucket, (change, spot))
    }

    /// Moves `bucket`, node `node`'s of `key`, to a smaller place if `edit.0` removed the edge at
    /// `edit.1` and left it far from full ([`Self::settle_at`]), returning how many edges it has.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(key): Ghost<Key>, Ghost(keep): Ghost<(int, Key, Spot)>
        requires
            sound(&old(self).store, &old(self).labels, old(self).heads@),
            old(self).scratch.ready(),
            labeled(&old(self).labels, old(self).heads@),
            has_key(old(self).heads@, node, key),
            bucket == bucket_at(&old(self).store, old(self).heads@, node, key_at(old(self).heads@, node, key)),
            edit.0.fits(old(self).labels.width_of(key.label_of())),
            edit.0 is Remove ==> bucket.lists(&old(self).store, edit.1),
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
            kept_spot(&final(self).store, &old(self).store, &old(self).labels, (final(self).heads@, old(self).heads@), (node, key), keep),
    ))]
    #[inline]
    fn settle_removed(&mut self, bucket: Bucket, edit: (Change<'_>, Spot)) -> Left {
        if let Change::Remove(width) = edit.0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                old(self).labels.lemma_narrow(key.label_of());
            }
            let left = Left::of(&bucket, width);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(key), Ghost(keep));
            self.settle_at(bucket, (width, Removed::At(edit.1)));
            left
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept_all(&self.store, &self.labels, self.heads@, (node, key), keep);
            }
            Left::kept(&bucket)
        }
    }
}
