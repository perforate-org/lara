//! Quick reads of a record of one or two heads, which hold where an array's targets lie.

use super::{ONE, Record, TWO};
#[cfg(verus_keep_ghost)]
use super::{bytes_at, places, probe_found, ranked, shape_of};
#[cfg(verus_keep_ghost)]
use crate::bucket::_VERUS_VERIFIED_peek_inline;
use crate::bucket::{FULL, Head, Slot, peek_inline};
use crate::edge::Key;
use crate::record::Probe;
use crate::store::Store;
use crate::store::le;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// [`Self::probe`] for a record of one full or two compact heads, when only the targets are needed: the
    /// head of `key`, if an array's, says where they lie, else the bucket is read from the
    /// record as it is. Another shape of record is left to the slow way.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            self.read_from(store),
            ranked(store, self.node_of(), heads),
        ensures
            probe_found(store, self.node_of(), heads, key, r),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "out of line, the copy of its result costs a fifth of a read (IC reads)"
    )]
    #[inline(always)]
    pub(crate) fn probe_quick<M: Memory>(&self, store: &Store<M>, key: Key) -> Probe {
        let shape = self.shape();
        if shape == ONE {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads));
            let one = self.probe_one(store, key);
            return one;
        }
        if shape != TWO {
            return Probe::Slow;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost ps = places(store, node);
            self.lemma_read(store);
            assert(ps.len() == 2);
        }
        let first = le::slice(&self.bytes, 1, Slot::Compact.len());
        let second = le::slice(&self.bytes, 12, Slot::Compact.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(first@ =~= bytes_at(store, node, ps[0]));
            assert(second@ =~= bytes_at(store, node, ps[1]));
            assert(ps[0].slot_of() == Slot::Compact && ps[1].slot_of() == Slot::Compact);
            assert(heads[0].fits(ps[0].slot_of()) && heads[1].fits(ps[1].slot_of()));
            heads[0].lemma_names(Slot::Compact, first@, key);
            heads[1].lemma_names(Slot::Compact, second@, key);
        }
        let from = if Head::names(first, key) {
            1
        } else if Head::names(second, key) {
            12
        } else {
            return Probe::Done(None);
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(heads),
            Ghost(if from == 1 { 0 } else { 1 }),
            Ghost(key)
        );
        self.probe_at(store, from, Slot::Compact)
    }

    /// [`Self::probe_quick`] for a record of one full head.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            self.read_from(store),
            shape_of(self.bytes@) == ONE,
            ranked(store, self.node_of(), heads),
        ensures
            probe_found(store, self.node_of(), heads, key, r),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "part of a probe; out of line, its call and the copy of its result cost more than it does (IC reads)"
    )]
    #[inline(always)]
    fn probe_one<M: Memory>(&self, store: &Store<M>, key: Key) -> Probe {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost ps = places(store, node);
            self.lemma_read(store);
            assert(ps.len() == 1);
        }
        let bytes = le::slice(&self.bytes, 1, Slot::Full.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= bytes_at(store, node, ps[0]));
            assert(ps[0].slot_of() == Slot::Full);
            assert(heads[0].fits(ps[0].slot_of()));
            heads[0].lemma_names(Slot::Full, bytes@, key);
        }
        if !Head::names(bytes, key) {
            return Probe::Done(None);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads), Ghost(0int), Ghost(key));
        self.probe_at(store, 1, Slot::Full)
    }

    /// [`Self::probe_quick`] at the head in `slot` from byte `from`, of the key sought: where an
    /// array's targets lie, else its bucket.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(j): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            self.read_from(store),
            shape_of(self.bytes@) == TWO || shape_of(self.bytes@) == ONE,
            ranked(store, self.node_of(), heads),
            shape_of(self.bytes@) == TWO ==> slot == Slot::Compact && (j == 0 && from == 1 || j == 1 && from == 12),
            shape_of(self.bytes@) == ONE ==> slot == Slot::Full && j == 0 && from == 1,
            heads[j].spec_key() == key,
        ensures
            probe_found(store, self.node_of(), heads, key, r),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "part of a probe; out of line, its call and the copy of its result cost more than it does (IC reads)"
    )]
    #[inline(always)]
    fn probe_at<M: Memory>(&self, store: &Store<M>, from: u8, slot: Slot) -> Probe {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost ps = places(store, node);
            self.lemma_read(store);
        }
        let bytes = le::slice(&self.bytes, usize::from(from), slot.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= bytes_at(store, node, ps[j]));
            assert(ps[j].slot_of() == slot);
            assert(heads[j].fits(ps[j].slot_of()));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[j]), Ghost(slot));
        let array = crate::bucket::peek_array(bytes);
        if let Some((at, count)) = array {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = Probe::Array(at, count);
                assert(p matches Probe::Array(a, c) && a == at && c == count);
                assert(heads[j].arrays(at, count) && 0 <= j < heads.len());
                assert(probe_found(store, node, heads, key, p));
            }
            return Probe::Array(at, count);
        }
        // Of a known length for each slot, so that neither copy is a call.
        let mut head = [0; FULL];
        let size = match slot {
            Slot::Full => {
                le::put(&mut head, 0, le::slice(bytes, 0, FULL));
                23
            }
            Slot::Compact | Slot::Fit(_) => {
                le::put(&mut head, 0, le::slice(bytes, 0, 11));
                11
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(head@.subrange(0, slot.size()) =~= bytes@.subrange(0, slot.size()));
            crate::bucket::lemma_fitted(heads[j], slot);
            heads[j].lemma_prefix(slot, bytes@, head@);
            heads[j].lemma_sized(slot, Slot::Fit(size), head@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[j]), Ghost(Slot::Fit(size)));
        let few = peek_inline(&head, size);
        if let Some(few) = few {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ps[j].slot_of().size() == size);
            }
            return Probe::Inline(head, size, few);
        }
        let found = self.any_head(store, slot, from);
        match found {
            Some(b) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(b.place_of() == ps[j]);
                    Head::lemma_unique(b.head_of(), heads[j], slot, bytes_at(store, node, ps[j]));
                }
                Probe::Done(Some(b))
            }
            None => Probe::Slow,
        }
    }
}
