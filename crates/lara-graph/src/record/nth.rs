//! A record's heads by their place.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{LIST, ONE, Record, TREE, TWO, tree};
use crate::bucket::{Bucket, FULL, Head, Place, Slot};
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// The bucket at the record's place `i`, if a head is held there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            i < self.count(),
        ensures
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i as int]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    pub(crate) fn nth<M: Memory>(&self, store: &Store<M>, i: u32) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rb = store.record_bytes(self.node@);
            assert(self.bytes@[0] == rb[0] && self.bytes@[1] == rb[1]);
            assert(window(self.bytes@, 8, 8) == window(rb, 8, 8));
            assert(places(store, self.node@) == places_of(self.bytes@, self.at, store.owned()));
        }
        match self.shape() {
            ONE => self.any_head(store, Slot::Full, 1),
            TWO => {
                if i == 0 {
                    self.any_head(store, Slot::Compact, 1)
                } else {
                    self.any_head(store, Slot::Compact, 12)
                }
            }
            LIST if self.bytes[2] == TREE => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_read(store);
                }
                let at = tree::nth(store, self.dir(), self.leaves(), i)?;
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(i as int));
                self.leafed_at(store, at)
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_read(store);
                    self.lemma_count(store);
                }
                let list = self.packed()?;
                self.packed_nth(store, list, u8::try_from(i).ok()?)
            }
        }
    }

    /// The bucket at the tree's place `i`, `at`, if a head is held there.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(i): Ghost<int>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            0 <= i < self.count(),
            shape_of(self.bytes@) == LIST && self.bytes@[2] == TREE,
            places(store, self.node_of())[i] == (Place::Listed { at }),
        ensures
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::unused_self, reason = "the record is for the proofs")
    )]
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure"
    )]
    #[inline]
    fn leafed_at<M: Memory>(&self, store: &Store<M>, at: u64) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            let d = dir_bytes(store.owned(), base_of(self.bytes@));
            let kj = tree::lemma_tree_at(d, leaves_of(self.bytes@), i as int);
            tree::lemma_leaf_base(d, kj.0);
            tree::lemma_in_page(kj.1);
            assert forall|a: nat| tree::leaf_base(d, kj.0) + STRIDE * kj.1 <= a < tree::leaf_base(d, kj.0) + STRIDE * kj.1 + FULL
                implies #[trigger] store.owned().dom().contains(a) by {}
        }
        let mut bytes = [0; FULL];
        store.read(at, &mut bytes);
        match Head::decode(Slot::Full, &bytes) {
            Some(h) => Some(Bucket::new(Place::Listed { at }, h)),
            None => None,
        }
    }

    /// The bucket at the last place of the tree the record names, if a head is held there: read
    /// through the last leaf alone.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            is_tree(self.front()),
        ensures
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[self.count() - 1]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[self.count() - 1]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    pub(crate) fn last<M: Memory>(&self, store: &Store<M>) -> Option<Bucket> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
            self.lemma_tree_held(store);
        }
        let at = tree::last(store, self.dir(), self.leaves())?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.count() - 1));
        self.leafed_at(store, at)
    }
}
