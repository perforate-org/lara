//! The first chunk of a bucket's targets, for draining a bucket.

use super::{Cursor, Values, copy_targets};
#[cfg(verus_keep_ghost)]
use super::{chunk_targets, target_at};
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

#[cfg(verus_keep_ghost)]
verus! {

/// One of the edges of `edges` goes to `target`.
pub(crate) open spec fn has_target(edges: Seq<(u32, Seq<u8>)>, target: u32) -> bool {
    exists|k: int| 0 <= k < edges.len() && #[trigger] edges[k].0 == target
}

} // verus!

/// Appends the targets of the bucket's first chunk holding any to `out`, in storage order: up
/// to a leaf's or an array's worth, none for an empty bucket.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
    ensures
        bucket.edges_in(store, width).len() > 0 ==> final(out)@.len() > old(out)@.len(),
        final(out)@.len() > old(out)@.len() ==> has_target(bucket.edges_in(store, width), final(out)@.last()),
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
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, width, buffer@),
        cursor.bucket == *bucket,
    invariant_except_break
        cursor.done(store, width).len() == 0,
        out@ == old(out)@,
    ensures
        bucket_edges(store, *bucket, width).len() > 0 ==> out@.len() > old(out)@.len(),
        out@.len() > old(out)@.len() ==> has_target(bucket_edges(store, *bucket, width), out@.last()),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, width);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        let next = cursor.next(store, buffer, Values::Skip);
        let Some(chunk) = next else {
            break;
        };
        if chunk.len > 0 {
            copy_targets(out, buffer.as_slice(), chunk.len);
            #[cfg(verus_keep_ghost)]
            proof! {
                cursor.lemma_done_bounded(store, node, width, buffer@);
                let after = cursor.done(store, width);
                let k = chunk.len - 1;
                let at = done.len() + k;
                assert(out@.last() == chunk_targets(buffer@, chunk.len as int)[k as int]);
                assert(target_at(buffer@, k as int) == after.skip(done.len() as int)[k as int].0);
                assert(bucket_edges(store, *bucket, width).take(after.len() as int)[at] == after[at]);
                assert(bucket_edges(store, *bucket, width)[at].0 == out@.last());
            }
            break;
        }
    }
}
