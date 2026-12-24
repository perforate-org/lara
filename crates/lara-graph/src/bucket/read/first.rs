//! The first chunk of a bucket's targets, for draining a bucket, and where its last edge is.

use super::{Cursor, Values, copy_targets};
#[cfg(verus_keep_ghost)]
use super::{chunk_targets, lemma_leaf_arrays, target_at, targets};
use crate::bucket::hub::Entry;
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_edges, spot_of};
use crate::bucket::{Bucket, Spot, Tier, index};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::neighbors::Neighbors;
use crate::store::memory::Memory;
use crate::store::{Store, le};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Appends the targets of the bucket's first chunk holding any to `out`, in storage order: up
/// to a leaf's or an array's worth. Returns where the last one is; none for an empty bucket.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
    ensures
        r is None ==> bucket.edges_in(store, width).len() == 0,
        r matches Some(s) ==> bucket.spot_in(store, s, width)
            && final(out)@ == old(out)@ + bucket.run_to(store, s, width),
))]
pub(crate) fn first_targets<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    out: &mut Neighbors,
) -> Option<Spot> {
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, width);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, width, buffer@),
        cursor.bucket == *bucket,
        cursor.done(store, width).len() == 0,
        out@ == old(out)@,
        bucket.edges_in(store, width) == bucket_edges(store, *bucket, width),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let chunk = cursor.next(store, buffer, Values::Skip)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let last = cursor.last_spot(store, buffer);
        if last.is_some() {
            copy_targets(out, buffer.as_slice(), chunk.len);
            #[cfg(verus_keep_ghost)]
            proof! {
                let latest = cursor.latest(store, width);
                assert(cursor.done(store, width).skip(0) =~= latest);
                assert forall|k: int| 0 <= k < chunk.len implies #[trigger] chunk_targets(buffer@, chunk.len as int)[k] == targets(latest)[k] by {
                    assert(target_at(buffer@, k) == latest[k].0);
                }
                assert(chunk_targets(buffer@, chunk.len as int) =~= targets(latest));
            }
            return last;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cursor {
    /// Where the last edge of the chunk the cursor handed out last is, if it has any.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            self.wf(_store, node, width, buffer@),
            self.passed(_store, width, self.latest(_store, width).len() as int),
        ensures
            r is None ==> self.latest(_store, width).len() == 0,
            r matches Some(s) ==> self.bucket.spot_in(_store, s, width)
                && self.bucket.run_to(_store, s, width) == targets(self.latest(_store, width)),
    ))]
    fn last_spot<M: Memory>(&self, _store: &Store<M>, buffer: &[u8]) -> Option<Spot> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.bucket.lemma_model(_store, node, width);
            self.bucket.lemma_count(_store, node, width);
        }
        let last = if let Tier::Hub { .. } = self.bucket.head.tier {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_latest(_store, node, width, buffer@);
            }
            let at = self.leaf - 1;
            let entry = Entry::decode(le::slice(buffer, index(at) * 12, 12));
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_leaf_arrays(_store, entry, width.size() as int);
            }
            Spot::Leaf {
                directory: self.directory,
                entry: at,
                leaf: entry.leaf,
                index: entry.len().checked_sub(1)?,
            }
        } else {
            Spot::Index(self.bucket.count().checked_sub(1)?)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let latest = self.latest(_store, width);
            self.bucket.lemma_run_is(_store, last, width);
            assert(last.rank() + 1 == latest.len());
            assert forall|k: int| 0 <= k < latest.len() implies
                #[trigger] spot_of(_store, self.bucket, last.nth(k), width) == latest[k] by {}
            assert(self.bucket.run_to(_store, last, width) =~= targets(latest));
        }
        Some(last)
    }
}
