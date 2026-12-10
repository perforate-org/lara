//! The values of a bucket's edges to one node.

#[cfg(verus_keep_ghost)]
use super::{BUFFER, holds_part, target_at, value_at, value_read};
use super::{Cursor, TARGETS, VALUES, Values};
use crate::bucket::Bucket;
#[cfg(verus_keep_ghost)]
use crate::bucket::model::{bucket_edges, lemma_values_wide};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The values of the edges of `es` to `t`, in order.
pub(crate) open spec fn picked(es: Seq<(u32, Seq<u8>)>, t: u32) -> Seq<Seq<u8>>
    decreases es.len(),
{
    if es.len() == 0 {
        Seq::empty()
    } else if es.last().0 == t {
        picked(es.drop_last(), t).push(es.last().1)
    } else {
        picked(es.drop_last(), t)
    }
}

/// The edges to `t` carry each value as often as the values picked hold it.
pub(crate) proof fn lemma_picked_count(es: Seq<(u32, Seq<u8>)>, t: u32)
    ensures
        forall|v: Seq<u8>| #[trigger] picked(es, t).to_multiset().count(v) == es.to_multiset().count((t, v)),
    decreases es.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if es.len() > 0 {
        let rest = es.drop_last();
        lemma_picked_count(rest, t);
        assert(es =~= rest.push(es.last()));
        assert forall|v: Seq<u8>| #[trigger] picked(es, t).to_multiset().count(v) == es.to_multiset().count((t, v)) by {
            assert(rest.push(es.last()).to_multiset() == rest.to_multiset().insert(es.last()));
            if es.last().0 == t {
                assert(picked(es, t) == picked(rest, t).push(es.last().1));
                assert(picked(rest, t).push(es.last().1).to_multiset() == picked(rest, t).to_multiset().insert(es.last().1));
                assert(es.last() == (t, es.last().1));
            } else {
                assert(es.last() != (t, v));
            }
        }
    } else {
        assert(picked(es, t).to_multiset() =~= Multiset::empty());
        assert(es.to_multiset() =~= Multiset::empty());
    }
}

/// The values picked are as wide as the edges' values.
pub(crate) proof fn lemma_picked_wide(es: Seq<(u32, Seq<u8>)>, t: u32, w: int)
    requires
        forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k]).1.len() == w,
    ensures
        forall|k: int| 0 <= k < picked(es, t).len() ==> (#[trigger] picked(es, t)[k]).len() == w,
        picked(es, t).len() <= es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        let rest = es.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).1.len() == w by {
            assert(rest[k] == es[k]);
        }
        lemma_picked_wide(rest, t, w);
        assert(es.last() == es[es.len() - 1]);
    }
}

/// No more values are picked than there are edges.
proof fn lemma_picked_len(es: Seq<(u32, Seq<u8>)>, t: u32)
    ensures
        picked(es, t).len() <= es.len(),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_picked_len(es.drop_last(), t);
    }
}

} // verus!

/// Appends the value, of `sought.1` bytes, of each of the bucket's edges to `sought.0` to `out`,
/// in storage order, and returns how many edges there are.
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
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::new(*bucket, store, buffer);
    let mut count: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        width == model.size(),
        bucket_edges(store, *bucket, model).len() <= u32::MAX,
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
        let found = pick_chunk(buffer.as_slice(), (chunk.len, width), target, out);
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

/// Appends the value of each of the chunk's `sizes.0` edges in the read buffer to `target`,
/// of `sizes.1` bytes, to `out`, after those `done` picked, and returns how many there are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(o): Ghost<Seq<u8>>, Ghost(done): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        bytes@.len() == BUFFER,
        sizes.0 <= 1024,
        VALUES + sizes.1 * sizes.0 <= BUFFER,
        sizes.1 <= 16,
        part.len() == sizes.0,
        holds_part(bytes@, part, Values::Read(sizes.1)),
        old(out)@ == o + picked(done, target).flatten(),
    ensures
        final(out)@ == o + picked(done + part, target).flatten(),
        r + picked(done, target).len() == picked(done + part, target).len(),
))]
fn pick_chunk(bytes: &[u8], sizes: (usize, usize), target: u32, out: &mut Vec<u8>) -> usize {
    let (n, width) = sizes;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        assert(width * n >= 0 && width * 0 == 0) by (nonlinear_arith)
            requires width >= 0, n >= 0;
        assert(done + part.take(0) =~= done);
    }
    let mut targets = le::slice(bytes, TARGETS, n * 4);
    let mut values = le::slice(bytes, VALUES, width * n);
    let mut found: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut i: int = 0;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        0 <= i <= n <= 1024 && VALUES + width * n <= BUFFER && width <= 16 && bytes@.len() == BUFFER,
        part.len() == n,
        holds_part(bytes@, part, Values::Read(width)),
        targets@ == bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * n),
        values@ == bytes@.subrange(VALUES + width * i, VALUES + width * n),
        out@ == o + picked(done + part.take(i), target).flatten(),
        found + picked(done, target).len() == picked(done + part.take(i), target).len() && found <= i,
    ensures
        i == n,
        out@ == o + picked(done + part.take(i), target).flatten(),
        found + picked(done, target).len() == picked(done + part.take(i), target).len(),
    decreases n - i,
    ))]
    loop {
        if targets.len() < 4 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if i < n {
                    assert(targets@.len() == 4 * (n - i));
                    assert(false);
                }
            }
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(width * i + width <= width * n) by (nonlinear_arith)
                requires i < n, width >= 0;
            assert(width * (i + 1) == width * i + width) by (nonlinear_arith);
        }
        let (word, rest) = targets.split_at(4);
        let (value, others) = values.split_at(width);
        let t = le::u32_at(word, 0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost seen = done + part.take(i);
            let ghost now = done + part.take(i + 1);
            assert(word@ =~= bytes@.subrange(TARGETS + 4 * i, TARGETS + 4 * i + 4));
            assert(window(word@, 0, 4) =~= word@);
            assert(target_at(bytes@, i) == t);
            assert(value_read(bytes@, i, Values::Read(width), part[i].1));
            assert(value@ =~= value_at(bytes@, i, width as int));
            assert(part[i] == (t, value@));
            assert(now =~= seen.push(part[i]));
            assert(now.drop_last() =~= seen);
            assert(now.last() == part[i]);
        }
        if t == target {
            if width != 0 {
                out.extend_from_slice(value);
            }
            found += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use Seq::lemma_flatten_push;
                assert(picked(now, target) == picked(seen, target).push(value@));
                if width == 0 {
                    assert(value@ =~= Seq::<u8>::empty());
                }
                assert(picked(now, target).flatten() == picked(seen, target).flatten() + value@);
                assert(out@ =~= o + picked(now, target).flatten());
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(picked(now, target) == picked(seen, target));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rest@ =~= bytes@.subrange(TARGETS + 4 * (i + 1), TARGETS + 4 * n));
            assert(others@ =~= bytes@.subrange(VALUES + width * (i + 1), VALUES + width * n));
            i = i + 1;
        }
        targets = rest;
        values = others;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.take(n as int) =~= part);
    }
    found
}
