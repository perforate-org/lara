//! Cutting a bucket: removing the edges it lists last at once, for draining a bucket.
//!
//! The edges left keep their places, so only counts change: an inline or array bucket's head, or
//! a hub's leaf's entry and head, is written once however many edges go.

#[cfg(verus_keep_ghost)]
use super::super::array::{array_edges, arrays_of, extent_set, lemma_arrays};
#[cfg(verus_keep_ghost)]
use super::super::model::{
    bucket_edges, bucket_ok, bucket_set, lemma_changed_sits, lemma_saved_in, spot_ok,
};
#[cfg(verus_keep_ghost)]
use super::super::run::lemma_same_edges;
use super::super::{Bucket, Spot, Tier};
#[cfg(verus_keep_ghost)]
use super::super::{changed, head, lemma_fitted, lemma_saved_apart, sorted};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Removes the last `gone` edges of the run of `last`, whose last edge is there: of its leaf
    /// for a hub, of the bucket otherwise.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(self).ok(old(store), node, width),
            old(self).spot_in(old(store), last, width),
            gone <= old(self).run_at(old(store), last, width).len(),
        ensures
            final(store).spare() == old(store).spare(),
            final(store).id() == old(store).id(),
            final(self).edited_from(final(store), old(store), node, *old(self), width),
            final(self).edges_in(final(store), width).to_multiset()
                .add(old(self).run_at(old(store), last, width)
                    .skip(old(self).run_at(old(store), last, width).len() - gone).to_multiset())
                == old(self).edges_in(old(store), width).to_multiset(),
    ))]
    pub(crate) fn cut<M: Memory>(&mut self, store: &mut Store<M>, last: Spot, gone: u32) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost edges = bucket_edges(old(store), was, width);
            self.lemma_model(store, node, width);
            self.lemma_run_is(store, last, width);
            self.lemma_run(store, node, last, width);
        }
        if let Tier::Hub { .. } = self.head.tier {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.cut_hub(store, last, gone);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_fitted(self.head, self.place.slot_of());
                head::lemma_least(self.head);
                self.head.lemma_hub(self.place.slot_of());
                lemma_changed_sits(store, old(store), node, *self, bucket_set(old(store), was));
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.cut_head(store, gone);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                let (kept, lost) = (edges.take(edges.len() - gone), edges.skip(edges.len() - gone));
                assert(edges =~= kept + lost);
                vstd::seq_lib::lemma_multiset_commutative(kept, lost);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_model(store, node, width);
            self.lemma_edited(store, old(store), node, was, width);
        }
    }

    /// Removes the last `gone` edges of a bucket that is no hub.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            bucket_ok(old(store), node, *old(self), width),
            !(old(self).head_of().tier is Hub),
            gone <= bucket_edges(old(store), *old(self), width).len(),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            bucket_ok(final(store), node, *final(self), width),
            changed(final(store), old(store), node, *final(self), bucket_set(old(store), *old(self))),
            bucket_set(final(store), *final(self)) == bucket_set(old(store), *old(self)),
            final(store).spare() == old(store).spare(),
            final(store).id() == old(store).id(),
            bucket_edges(final(store), *final(self), width)
                == bucket_edges(old(store), *old(self), width).take(bucket_edges(old(store), *old(self), width).len() - gone),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "at most the count, which has the type"
    )]
    fn cut_head<M: Memory>(&mut self, store: &mut Store<M>, gone: u32) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost slot = self.place.slot_of();
            let ghost edges = bucket_edges(store, was, width);
            let ghost w = width.size() as int;
            self.lemma_model(store, node, width);
            self.lemma_count(store, node, width);
            self.head.lemma_count_tier();
            lemma_fitted(self.head, slot);
            head::lemma_least(self.head);
        }
        self.head.tier = match self.head.tier {
            Tier::Inline { count, ids, data } => Tier::Inline {
                count: count - gone as u8,
                ids: ids.of_few(count - gone as u8),
                data,
            },
            Tier::Array {
                count,
                class,
                at,
                ids,
            } => Tier::Array {
                count: count - gone as u16,
                class,
                at,
                ids,
            },
            Tier::Hub { .. } => return,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if was.head.tier is Inline {
                was.head.lemma_inline(slot, width);
                self.head.lemma_inline(slot, width);
                let n = edges.len() as int;
                let (z, y) = (was.head_of().ids_spec().size(), self.head_of().ids_spec().size());
                self.head.lemma_count_tier();
                assert((n - gone) * (y + w) <= n * (z + w)) by (nonlinear_arith) requires 0 <= gone <= n, 0 <= w, 0 <= y <= z;
            } else {
                was.head.lemma_array(slot, width);
                self.head.lemma_array(slot, width);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            let region = bucket_set(old(store), was);
            let n = edges.len() as int;
            let kept = n - gone;
            lemma_saved_apart(store, old(store), node, *self, region);
            lemma_saved_in(store, old(store), node, *self, region);
            if let (Tier::Inline { ids, data, .. }, Tier::Inline { data: d, .. }) = (was.head.tier, self.head.tier) {
                assert(d == data);
                slot.lemma_room(n, w, ids);
                assert(kept * w <= n * w) by (nonlinear_arith) requires kept <= n, 0 <= w;
                let v = slot.values_at(w, ids);
                let (v0, v1) = (data@.subrange(v, v + n * w), data@.subrange(v, v + kept * w));
                ids.lemma_off(0);
                ids.lemma_off(n);
                ids.lemma_off(kept);
                ids.lemma_part(data@, 0, n);
                assert(ids.size() * kept <= ids.size() * n) by (nonlinear_arith) requires kept <= n, 0 <= ids.size();
                ids.lemma_part(data@, 0, kept);
                assert forall|k: int| 0 <= k < kept implies #[trigger] self.edges_of(width)[k] == edges[k] by {
                    assert(0 <= w * k && w * k + w <= kept * w) by (nonlinear_arith) requires 0 <= k, k + 1 <= kept, 0 <= w;
                    assert(v1.subrange(w * k, w * k + w) =~= v0.subrange(w * k, w * k + w));
                }
                assert(self.edges_of(width) =~= edges.take(kept));
            } else if let Tier::Array { ids, .. } = was.head.tier {
                let arrays = arrays_of(was.head, w);
                assert(arrays_of(self.head, w) == arrays);
                assert(region == extent_set(was.head));
                lemma_arrays(old(store), was.head, w, n);
                assert(w * kept <= w * n) by (nonlinear_arith) requires kept <= n, 0 <= w;
                ids.lemma_off(n);
                ids.lemma_off(kept);
                assert(ids.size() * kept <= ids.size() * n) by (nonlinear_arith) requires kept <= n, 0 <= ids.size();
                assert forall|x: nat| arrays.0 <= x < arrays.0 + ids.off(kept) implies #[trigger] store.owned()[x] == old(store).owned()[x] by {
                    assert(region.contains(x));
                    assert(old(store).owned().dom().contains(x));
                }
                assert forall|x: nat| arrays.1 <= x < arrays.1 + w * kept implies #[trigger] store.owned()[x] == old(store).owned()[x] by {
                    assert(region.contains(x));
                    assert(old(store).owned().dom().contains(x));
                }
                lemma_same_edges(store, old(store), arrays, kept, w, ids);
                assert(array_edges(store, self.head, w) =~= edges.take(kept));
            }
            assert(sorted(edges));
            assert(sorted(edges.take(kept)));
        }
    }
}
