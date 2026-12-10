//! The first chunk of a bucket's targets, for draining a bucket.

use super::{Cursor, Values, copy_targets};
use crate::bucket::Bucket;
#[cfg(verus_keep_ghost)]
use crate::bucket::model::bucket_edges;
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::neighbors::Neighbors;
use crate::store::Store;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Appends the targets of the bucket's first chunk holding any to `out`, in storage order: up
/// to a leaf's or an array's worth, none for an empty bucket.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
    ensures
        bucket.edges_in(store, width).len() > 0 ==> final(out)@.len() > old(out)@.len(),
))]
pub(crate) fn first_targets<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    out: &mut Neighbors,
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, width);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(width));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, width, buffer@),
        cursor.bucket == *bucket,
    invariant_except_break
        cursor.done(store, width).len() == 0,
        out@ == old(out)@,
    ensures
        bucket_edges(store, *bucket, width).len() > 0 ==> out@.len() > old(out)@.len(),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let next = cursor.next(store, buffer, Values::Skip);
        let Some(chunk) = next else {
            break;
        };
        if chunk.len > 0 {
            copy_targets(out, buffer.as_slice(), chunk.len);
            break;
        }
    }
}
