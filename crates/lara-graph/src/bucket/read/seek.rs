//! Where a read from a target starts among a hub directory's leaves, found by a binary search
//! over their fences rather than one leaf at a time.

use super::Cursor;
#[cfg(verus_keep_ghost)]
use super::*;
use crate::bucket::hub::Entry;
use crate::bucket::index;
use crate::store::memory::Memory;
use crate::store::{Store, le};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cursor {
    /// The last leaf of a hub cursor's directory, from the cursor's on, whose fence is below
    /// `from`, or the cursor's own leaf when none is: every leaf before it holds only edges
    /// below `from`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            self.wf(store, node, width, buffer@),
            self.bucket.head_of().tier is Hub,
            self.leaf < self.leaves,
        ensures
            self.leaf <= r < self.leaves,
            r == self.leaf
                || hub_fences(store, self.top())[self.pos(store) + (r - self.leaf)] < from,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the store")
    )]
    pub(super) fn last_below<M: Memory>(&self, store: &Store<M>, buffer: &[u8], from: u32) -> u32 {
        let (mut lo, mut hi) = (self.leaf, self.leaves - 1);
        // Bound: halves: a binary search.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.wf(store, node, width, buffer@),
            self.bucket.head_of().tier is Hub,
            self.leaf <= lo <= hi < self.leaves,
            lo == self.leaf
                || hub_fences(store, self.top())[self.pos(store) + (lo - self.leaf)] < from,
        decreases hi - lo,
        ))]
        while lo < hi {
            let mid = hi - (hi - lo) / 2;
            #[cfg(verus_keep_ghost)]
            proof! {
                let ghost at = Cursor { leaf: mid, ..*self };
                self.lemma_hub(store, node, width, buffer@);
                at.lemma_entry(store, node, width, buffer@);
                assert(at.pos(store) == self.pos(store) + (mid - self.leaf));
            }
            if Entry::decode(le::slice(buffer, index(mid) * 12, 12)).fence < from {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        lo
    }
}
