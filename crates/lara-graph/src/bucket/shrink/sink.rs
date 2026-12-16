//! Sinking a hub's directory: once removals left a lone directory at level 0 listing at most half
//! of what a smaller extent lists, it moves there and gives its page or extent back, so that it
//! takes as many leaves again before it rises back.

use super::super::hub::lone::Stature;
#[cfg(verus_keep_ghost)]
use super::super::hub::{_VERUS_VERIFIED_relist, lemma_extent_apart};
use super::super::hub::{Joined, header, relist, smaller, take_extent};
#[cfg(verus_keep_ghost)]
use super::super::hub::{
    count_of, fresh_dir, hub_edges_of, hub_held, hub_ok, hub_pages, hub_set, lemma_hub_apart,
    lemma_hub_owned, lemma_hub_page_owns, lemma_lower_took, lemma_risen_place, level_of, pages_set,
    risen,
};
#[cfg(verus_keep_ghost)]
use super::super::model::{
    bucket_edges, bucket_ok, bucket_set, grew, lemma_changed_stored, stored, took_run,
};
#[cfg(verus_keep_ghost)]
use super::super::seat::in_extent;
use super::super::{BODY, Bucket, Removed, Scratch, Tier};
#[cfg(verus_keep_ghost)]
use super::super::{
    DIRECTORY_MAX, Place, changed, in_place, lemma_changed, lemma_saved_apart, records_kept, sits,
};
#[cfg(verus_keep_ghost)]
use super::{lemma_took_then, same_store};
use crate::edge::Width;
#[cfg(verus_keep_ghost)]
use crate::store::NODE_RECORD;
use crate::store::memory::Memory;
use crate::store::{PAGE, Store};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Shrinks a hub that does not stand on one leaf, as [`Self::shrink_hub`] does: lowers a tall
    /// one ([`Self::lower`]), and sinks its directory once two leaves joined ([`Self::sink`]).
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            old(scratch).ready(),
            bucket_ok(old(store), node, *old(self), hint.0),
            stored(old(store), node, *old(self)),
            old(self).head_of().tier is Hub,
            hint.1 matches Removed::At(s) ==> old(self).lists(old(store), s),
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() + 1 >= old(store).spare(),
            final(scratch).ready(),
            took_run(final(store), old(store), node, (*final(self), *old(self)), hint.0, Seq::empty()),
    ))]
    pub(super) fn settle_hub<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        scratch: &mut Scratch,
        hint: (Width, Removed),
        stature: Stature,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        let joined = self.shrink_hub(store, scratch, hint);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost width = hint.0;
            let ghost was = *self;
            let ghost joined_at = *store;
            lemma_hub_owned(&joined_at, was.head_of(), width.size() as int);
        }
        if matches!(stature, Stature::Tall) {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(width));
            self.lower(store);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_took_then(store, &joined_at, old(store), node, (*self, was, was), width);
            }
        }
        if matches!(joined, Joined::Leaves) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost lowered = *store;
                let ghost low = *self;
                lemma_changed_stored(store, old(store), node, *self, bucket_set(old(store), was) + bucket_set(store, *self));
                lemma_hub_owned(&lowered, low.head_of(), width.size() as int);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(hint.0));
            self.sink(store, scratch);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_took_then(store, &lowered, old(store), node, (*self, low, was), width);
            }
        }
    }

    /// Moves the directory of the bucket's hub, a lone one at level 0 in a page or an extent, to
    /// the smallest smaller extent that lists twice its entries ([`smaller`]), when the store
    /// can take one.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(scratch).ready(),
            bucket_ok(old(store), node, *old(self), width),
            stored(old(store), node, *old(self)),
            old(self).head_of().tier is Hub,
        ensures
            final(store).wf(),
            final(store).id() == old(store).id(),
            final(store).spare() + 1 >= old(store).spare(),
            final(scratch).ready(),
            took_run(final(store), old(store), node, (*final(self), *old(self)), width, Seq::empty()),
    ))]
    pub(super) fn sink<M: Memory>(&mut self, store: &mut Store<M>, scratch: &mut Scratch) {
        let Tier::Hub {
            count,
            directory: top,
        } = self.head.tier
        else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost w = width.size() as int;
            self.lemma_hub_kept(store, node, width);
            lemma_hub_page_owns(store, top as int);
        }
        let (n, level) = header(store, top);
        if top % PAGE == BODY || level != 0 {
            return;
        }
        let Some(tag) = smaller(top, n) else {
            return;
        };
        if store.ensure(1).is_err() {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_sink_kept(store, old(store), node, width);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ensured = *store;
            self.lemma_sink_kept(store, old(store), node, width);
            self.lemma_hub_kept(store, node, width);
        }
        let Some(to) = take_extent(store, tag) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_sink_kept(store, old(store), node, width);
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_extent_apart(to as int);
            assert(in_extent(to as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(ensured), Ghost(count as int), Ghost(w));
        relist(store, scratch, (top, to));
        self.head.tier = Tier::Hub {
            count,
            directory: to,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            was.head_of().lemma_hub(slot);
            self.head.lemma_hub(slot);
            lemma_risen_place(&mid, &ensured, (to as int, top as int), self.place);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            let region = hub_set(&mid, self.head);
            lemma_saved_apart(store, &mid, node, *self, region);
            lemma_hub_apart(store, &mid, (to as int, count as int, w));
            let r = bucket_set(&ensured, was) + bucket_set(store, *self);
            lemma_changed(store, &mid, &ensured, node, *self, r);
            lemma_lower_took(store, &mid, &ensured, node, (*self, was), width);
            self.lemma_took_all(store, &ensured, node, was, width, Seq::empty());
            self.lemma_took_kept(store, &ensured, old(store), node, was, width);
            self.lemma_took_all(store, old(store), node, was, width, Seq::empty());
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

impl Bucket {
    /// A hub bucket in a store that kept the graph's bytes and records took no edges from it.
    proof fn lemma_sink_kept<M: Memory>(self, after: &Store<M>, before: &Store<M>, node: int, width: Width)
        requires
            after.wf(),
            bucket_ok(before, node, self, width),
            stored(before, node, self),
            same_store(after, before),
            self.head_of().tier is Hub,
        ensures
            bucket_ok(after, node, self, width),
            stored(after, node, self),
            bucket_edges(after, self, width) == bucket_edges(before, self, width),
            bucket_set(after, self) == bucket_set(before, self),
            took_run(after, before, node, (self, self), width, Seq::empty()),
    {
        self.lemma_model(before, node, width);
        self.lemma_stored(before, node);
        self.lemma_stored(after, node);
        self.lemma_kept_in(after, before, node, width);
        self.lemma_model(after, node, width);
        self.lemma_hub_kept(after, node, width);
        self.lemma_took_all(after, after, node, self, width, Seq::empty());
        self.lemma_took_kept(after, after, before, node, self, width);
        self.lemma_took_all(after, before, node, self, width, Seq::empty());
    }
}

} // verus!
