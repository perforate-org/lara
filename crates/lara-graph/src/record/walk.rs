//! Reading a record's heads in order, each piece of its list read once.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{LIST, ONE, Record, TWO, packed, tree};
use crate::bucket::{Bucket, Slot, key_in, peek_count};
use crate::edge::Key;
use crate::store::memory::Memory;
use crate::store::{Store, le};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A walk over a record's heads in order: what it read last of the record's list or tree.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Walk {
    /// The walk of a packed list.
    list: packed::Walk,
    /// The walk of a tree, once started.
    tree: Option<tree::Walk>,
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

impl Walk {
    /// The walk is yet to start.
    pub(crate) closed spec fn unstarted(self) -> bool {
        self.list.unstarted() && self.tree is None
    }

    /// What the walk keeps, `store` holds, of the list or tree a record's `bytes` name.
    pub(crate) closed spec fn on<M: Memory>(self, store: &Store<M>, bytes: Seq<u8>) -> bool {
        &&& is_packed(bytes) ==> self.list.unstarted() || self.list.on(store, bytes)
        &&& is_tree(bytes) ==> (self.tree matches Some(w) ==> w.on(store, base_of(bytes), leaves_of(bytes)))
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Walk {
    /// A walk yet to start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.unstarted(),
    ))]
    pub(crate) const fn new() -> Self {
        Self {
            list: packed::Walk::new(),
            tree: None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// [`Record::nth`], walking the record's places in order with `walk`, which keeps what the
    /// last call read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            i < self.count(),
            old(walk).unstarted() || old(walk).on(store, self.front()),
        ensures
            final(walk).unstarted() || final(walk).on(store, self.front()),
            r matches Some(b) ==> b.place_of() == places(store, self.node_of())[i as int]
                && held(store, self.node_of(), b),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    pub(crate) fn nth_on<M: Memory>(
        &self,
        store: &Store<M>,
        i: u32,
        walk: &mut Walk,
    ) -> Option<Bucket> {
        if self.shape() != LIST {
            self.nth(store, i)
        } else if self.is_tree() {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_read(store);
            }
            tree::Walk::step(&mut walk.tree, store, (self.dir(), self.leaves()), i)
        } else {
            self.packed_walk(store, i, &mut walk.list)
        }
    }

    /// The key and edge count of the head at the record's place `i`, if one is held there: of
    /// [`Self::nth_on`]'s bucket, read from the head's bytes with no head decoded.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            i < self.count(),
            old(walk).unstarted() || old(walk).on(store, self.front()),
        ensures
            final(walk).unstarted() || final(walk).on(store, self.front()),
            r matches Some(found) ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                && #[trigger] held(store, self.node_of(), b)
                ==> found == (b.head_of().spec_key(), b.head_of().count_spec()),
            r is None ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                ==> !#[trigger] held(store, self.node_of(), b),
    ))]
    pub(crate) fn peek_on<M: Memory>(
        &self,
        store: &Store<M>,
        i: u32,
        walk: &mut Walk,
    ) -> Option<(Key, u32)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
        }
        let (from, slot) = match self.shape() {
            ONE => (1, Slot::Full),
            TWO if i == 0 => (1, Slot::Compact),
            TWO => (12, Slot::Compact),
            _ if self.is_tree() => {
                return tree::Walk::peek(&mut walk.tree, store, (self.dir(), self.leaves()), i);
            }
            _ if walk.list.is_started() => return self.packed_peek(store, i, &mut walk.list),
            _ => {
                let b = self.packed_walk(store, i, &mut walk.list)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let node = self.node_of();
                    assert forall|x: Bucket| x.place_of() == places(store, node)[i as int] && #[trigger] held(store, node, x)
                        implies x.head_of() == b.head_of() by {
                        let place = b.place_of();
                        Head::lemma_unique(x.head_of(), b.head_of(), place.slot_of(), bytes_at(store, node, place));
                    }
                }
                return Some((b.key(), b.count()));
            }
        };
        let near = le::slice(&self.bytes, from, slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(near@ =~= store.record_bytes(self.node_of()).subrange(from as int, from + slot.size()));
        }
        let key = key_in(near)?;
        Some((key, peek_count(near)))
    }

    /// The key of the head at the record's place `i`, if reading it leaves [`Self::nth_on`]
    /// nothing to read again: if `walk` keeps bytes of the record's list, or it names a tree.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.read_from(store),
            self.lists_owned(store),
            i < self.count(),
            old(walk).unstarted() || old(walk).on(store, self.front()),
        ensures
            final(walk).unstarted() || final(walk).on(store, self.front()),
            r matches Some(k) ==> forall|b: Bucket| b.place_of() == places(store, self.node_of())[i as int]
                && #[trigger] held(store, self.node_of(), b) ==> b.head_of().spec_key() == k,
    ))]
    #[inline]
    pub(crate) fn key_on<M: Memory>(
        &self,
        store: &Store<M>,
        i: u32,
        walk: &mut Walk,
    ) -> Option<Key> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_read(store);
        }
        let (key, _) = if self.shape() != LIST {
            return None;
        } else if self.is_tree() {
            tree::Walk::peek(&mut walk.tree, store, (self.dir(), self.leaves()), i)?
        } else if walk.list.is_started() {
            self.packed_peek(store, i, &mut walk.list)?
        } else {
            return None;
        };
        Some(key)
    }
}
