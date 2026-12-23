//! Reading a bucket's every edge out, each target with its value spelled as a number: what a
//! check of the whole graph compares the two ends of its edges by.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Cursor, TARGETS, VALUES, Values};
use crate::bucket::Bucket;
#[cfg(verus_keep_ghost)]
use crate::edge::{MAX_WIDTH, Width};
use crate::store::memory::Memory;
use crate::store::spell::Number;
#[cfg(verus_keep_ghost)]
use crate::store::spell::be;
use crate::store::{Store, le};
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
verus! {

/// `pairs` holds each edge of `edges`, whose values are of `width` bytes, from `at` on: its
/// target and its value read as a big-endian number.
pub(crate) open spec fn spelled(pairs: Seq<(u32, Number)>, at: int, edges: Seq<(u32, Seq<u8>)>, width: int) -> bool {
    &&& pairs.len() == at + edges.len()
    &&& forall|k: int| 0 <= k < edges.len() ==> {
        &&& (#[trigger] pairs[at + k]).0 == edges[k].0
        &&& pairs[at + k].1.value() == be(edges[k].1)
        &&& edges[k].1.len() == width
    }
}

} // verus!

/// Appends each of `bucket`'s edges to `pairs`, in storage order: its target and its value, of
/// `width` bytes, as a big-endian number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        width == model.size(),
        width <= MAX_WIDTH,
    ensures
        final(pairs)@.take(old(pairs)@.len() as int) == old(pairs)@,
        spelled(final(pairs)@, old(pairs)@.len() as int, bucket.edges_in(store, model), width as int),
))]
pub(crate) fn collect<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    width: usize,
    pairs: &mut Vec<(u32, Number)>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = pairs@.len() as int;
        let ghost p0 = pairs@;
        bucket.lemma_model(store, node, model);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        width == model.size(),
        width <= MAX_WIDTH,
        0 <= start,
        pairs@.take(start) == p0,
        spelled(pairs@, start, cursor.done(store, model), width as int),
    ensures
        pairs@.take(start) == p0,
        spelled(pairs@, start, bucket_edges(store, *bucket, model), width as int),
    decreases cursor.left(store),
    ))]
    loop {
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
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(start), Ghost(done), Ghost(part));
        collect_chunk(buffer.as_slice(), chunk.len, width, pairs);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(after =~= done + part);
            assert forall|k: int| 0 <= k < after.len() implies {
                &&& (#[trigger] pairs@[start + k]).0 == after[k].0
                &&& pairs@[start + k].1.value() == be(after[k].1)
                &&& after[k].1.len() == width
            } by {
                if k >= done.len() {
                    assert(after[k] == part[k - done.len()]);
                    assert(start + k == start + done.len() + (k - done.len()));
                }
            }
        }
    }
}

/// Appends each of the chunk's `chunk_len` targets in the read buffer `bytes`, with its value
/// of `width` bytes as a number, to `pairs`, which spells `done` from `start` on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(start): Ghost<int>, Ghost(done): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        bytes@.len() == BUFFER,
        chunk_len <= 1024,
        VALUES + width * chunk_len <= BUFFER,
        width <= MAX_WIDTH,
        part.len() == chunk_len,
        holds_part(bytes@, part, Values::Read(width)),
        0 <= start,
        spelled(old(pairs)@, start, done, width as int),
    ensures
        final(pairs)@.take(start) == old(pairs)@.take(start),
        spelled(final(pairs)@, start, done + part, width as int),
))]
fn collect_chunk(bytes: &[u8], chunk_len: usize, width: usize, pairs: &mut Vec<(u32, Number)>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost p0 = pairs@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(width * chunk_len >= 0 && width * 0 == 0) by (nonlinear_arith)
            requires width >= 0, chunk_len >= 0;
    }
    let mut targets = le::slice(bytes, TARGETS, chunk_len * 4);
    let mut values = le::slice(bytes, VALUES, width * chunk_len);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut i: int = 0;
    }
    // Bound: slice: the chunk's entries lie in `bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        0 <= i <= chunk_len <= 1024,
        VALUES + width * chunk_len <= BUFFER,
        width <= MAX_WIDTH,
        bytes@.len() == BUFFER,
        part.len() == chunk_len,
        holds_part(bytes@, part, Values::Read(width)),
        targets@ == bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * chunk_len),
        values@ == bytes@.subrange(VALUES + width * i, VALUES + width * chunk_len),
        0 <= start,
        pairs@.take(start) == p0.take(start),
        spelled(pairs@, start, done + part.take(i), width as int),
    ensures
        i == chunk_len,
        pairs@.take(start) == p0.take(start),
        spelled(pairs@, start, done + part.take(i), width as int),
    decreases chunk_len - i,
    ))]
    loop {
        if targets.len() < 4 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if i < chunk_len {
                    assert(targets@.len() == 4 * (chunk_len - i));
                    assert(false);
                }
            }
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * chunk_len) by (nonlinear_arith)
                requires i < chunk_len, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (word, rest) = targets.split_at(4);
        let (value, others) = le::split(values, width);
        let t = le::u32_at(word, 0);
        let v = Number::of(value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = pairs@;
            let ghost was = done + part.take(i);
        }
        pairs.push((t, v));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(word@ =~= bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * i + 4));
            assert(window(word@, 0, 4) =~= word@);
            assert(target_at(bytes@, i) == t);
            assert(value_read(bytes@, i, Values::Read(width), part[i].1));
            assert(value@ =~= value_at(bytes@, i, width as int));
            assert(part[i] == (t, value@));
            let now = done + part.take(i + 1);
            assert(now =~= was.push(part[i]));
            assert forall|k: int| 0 <= k < now.len() implies {
                &&& (#[trigger] pairs@[start + k]).0 == now[k].0
                &&& pairs@[start + k].1.value() == be(now[k].1)
                &&& now[k].1.len() == width
            } by {
                if k < was.len() {
                    assert(pairs@[start + k] == before[start + k]);
                }
            }
            assert(before.len() == start + was.len());
            assert(pairs@ == before.push((t, v)));
            assert forall|j: int| 0 <= j < start implies #[trigger] pairs@[j] == before[j] by {}
            assert(pairs@.take(start) =~= before.take(start));
            assert(rest@ =~= bytes@.subrange(TARGETS + 4 * (i + 1), TARGETS + 4 * chunk_len));
            assert(others@ =~= bytes@.subrange(VALUES + width * (i + 1), VALUES + width * chunk_len));
            i = i + 1;
        }
        targets = rest;
        values = others;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.take(chunk_len as int) =~= part);
    }
}
