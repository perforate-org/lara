//! Quick reads of a record of two compact heads, which hold where an array's targets lie.

use super::{Record, TWO};
#[cfg(verus_keep_ghost)]
use super::{bytes_at, places, probe_found, ranked, shape_of};
use crate::bucket::{Head, Slot};
use crate::edge::Key;
use crate::record::Probe;
use crate::store::Store;
use crate::store::le;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Record {
    /// [`Self::probe`] for a record of two compact heads, when only the targets are needed: the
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
    pub(crate) fn probe_two<M: Memory>(&self, store: &Store<M>, key: Key) -> Probe {
        if self.shape() != TWO {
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
        self.probe_compact(store, from)
    }

    /// [`Self::probe_two`] at the compact head from byte `from`, of the key sought: where an
    /// array's targets lie, else its bucket.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(j): Ghost<int>, Ghost(key): Ghost<Key>
        requires
            self.read_from(store),
            shape_of(self.bytes@) == TWO,
            ranked(store, self.node_of(), heads),
            j == 0 && from == 1 || j == 1 && from == 12,
            heads[j].spec_key() == key,
        ensures
            probe_found(store, self.node_of(), heads, key, r),
    ))]
    #[expect(
        clippy::inline_always,
        reason = "part of a probe; out of line, its call and the copy of its result cost more than it does (IC reads)"
    )]
    #[inline(always)]
    fn probe_compact<M: Memory>(&self, store: &Store<M>, from: u8) -> Probe {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost node = self.node@;
            let ghost ps = places(store, node);
            self.lemma_read(store);
        }
        let bytes = le::slice(&self.bytes, usize::from(from), Slot::Compact.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@ =~= bytes_at(store, node, ps[j]));
            assert(ps[j].slot_of() == Slot::Compact);
            assert(heads[j].fits(ps[j].slot_of()));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[j]), Ghost(Slot::Compact));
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
        let found = self.any_head(store, Slot::Compact, from);
        match found {
            Some(b) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(b.place_of() == ps[j]);
                    Head::lemma_unique(b.head_of(), heads[j], Slot::Compact, bytes_at(store, node, ps[j]));
                }
                Probe::Done(Some(b))
            }
            None => Probe::Slow,
        }
    }
}
