//! Whether a node has a label, as the postings say: its chunk's entry, then the bit of its
//! bitmap or a search of its list.

use super::add::Fields;
use super::{BITMAP, CHUNK, Postings};
#[cfg(verus_keep_ghost)]
use super::{at_of, class_of, count_of, held, kept_as, list_key};
use crate::node::listed::{self, Seek};
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Whether node `n` has label `label`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
            n < 0x1_0000_0000,
        ensures
            r == self.has(label as int, n as int),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "below 32768; Verus has no `u16::try_from`"
    )]
    pub(crate) fn has_node<M: Memory>(&self, store: &Store<M>, label: u16, n: u64) -> bool {
        let c = n / CHUNK;
        let x = n % CHUNK;
        let e = self.read_entry(store, label, c);
        let fields = Fields::of(e);
        if fields.count == 0 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost key = list_key(l, c as int);
            assert(self.list_ok(store.id(), l, c as int));
            let ghost bytes = self.lists@[key].bytes();
            assert(kept_as(e, bytes));
        }
        if fields.class == BITMAP {
            let mut one = [0u8; 1];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.lists.borrow().tracked_borrow(key)));
            store.read_aside(fields.at + x / 8, &mut one);
            let bit = (one[0] >> ((x % 8) as u8)) & 1 == 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(one@[0] == bytes[(x / 8) as int]);
                assert(held(e, bytes, x as int) == bit);
            }
            return bit;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.lists.borrow().tracked_borrow(key)));
        let sought = listed::seek(store, fields.at, fields.count, x as u16);
        matches!(sought, Seek::Found(_))
    }
}
