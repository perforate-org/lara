//! The values of a bucket's edges to one node.

#[cfg(verus_keep_ghost)]
use super::picked::{
    lemma_flat_empty, lemma_picked_len, lemma_picked_none, lemma_picked_wide, picked,
};
use super::{Cursor, Values, count, picked as steps};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_edges, lemma_values_wide};
use crate::bucket::{Bucket, Tier};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::store::Store;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Appends the value, of `sought.1` bytes, of each of the bucket's edges to `sought.0` to `out`,
/// in storage order, and returns how many edges there are.
///
/// Through a hub it reads only the leaves that may hold edges to `sought.0`: it passes those
/// whose edges all go below and stops at the first whose fence is above. Edges without values
/// in leaves that hold edges to `sought.0` alone are counted from the hub's directory, and those
/// in an array from where their run starts and ends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        sought.1 == model.size(),
    ensures
        r == picked(bucket.edges_in(store, model), sought.0).len(),
        final(out)@ == old(out)@ + picked(bucket.edges_in(store, model), sought.0).flatten(),
        forall|k: int| 0 <= k < picked(bucket.edges_in(store, model), sought.0).len()
            ==> (#[trigger] picked(bucket.edges_in(store, model), sought.0)[k]).len() == sought.1,
))]
pub(crate) fn values_to<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    sought: (u32, usize),
    out: &mut Vec<u8>,
) -> usize {
    let (target, width) = sought;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = out@;
        bucket.lemma_count(store, node, model);
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
        lemma_picked_wide(bucket_edges(store, *bucket, model), target, width as int);
    }
    let hub = matches!(bucket.head.tier, Tier::Hub { .. });
    if width == 0 && !matches!(bucket.head.tier, Tier::Inline { .. }) {
        let count = if hub {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(model));
            count::count_to(bucket, store, buffer, target)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(model));
            count::count_array(bucket, store, target)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_flat_empty(picked(bucket_edges(store, *bucket, model), target));
            assert(out@ =~= out0 + picked(bucket_edges(store, *bucket, model), target).flatten());
        }
        return count;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::starting(*bucket, store, buffer, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_picked_none(cursor.done(store, model), target);
        assert(out@ =~= out0 + picked(cursor.done(store, model), target).flatten());
    }
    let mut count: usize = 0;
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        width == model.size(),
        bucket_edges(store, *bucket, model).len() <= u32::MAX,
    invariant_except_break
        count == picked(cursor.done(store, model), target).len(),
        out@ == out0 + picked(cursor.done(store, model), target).flatten(),
    ensures
        count == picked(bucket_edges(store, *bucket, model), target).len(),
        out@ == out0 + picked(bucket_edges(store, *bucket, model), target).flatten(),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = cursor.done(store, model);
        }
        if hub {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node), Ghost(model));
            let sought = steps::seek(&mut cursor, store, buffer.as_slice(), (target, width));
            let Some(alone) = sought else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_picked_len(cursor.done(store, model), target);
                cursor.lemma_done_bounded(store, node, model, buffer@);
            }
            count += alone;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, model);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let next = cursor.next(store, buffer, Values::Read(width));
        let Some(chunk) = next else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost after = cursor.done(store, model);
            let ghost part = after.skip(done.len() as int);
            assert(after =~= done + part);
            cursor.lemma_done_bounded(store, node, model, buffer@);
            lemma_picked_len(after, target);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(out0), Ghost(done), Ghost(part));
        let found = steps::pick_chunk(buffer.as_slice(), (chunk, width), target, out);
        count += found;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
        lemma_picked_wide(bucket_edges(store, *bucket, model), target, width as int);
    }
    count
}
