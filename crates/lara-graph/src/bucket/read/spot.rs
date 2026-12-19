//! Reading a run of targets where it lies, or through the buffer when the memory does not lend
//! it: an array's whole, or a chunk a cursor spotted.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{BUFFER, Spot, TARGETS, Values, append_whole, read_run};
use crate::bucket::{Bucket, Tier};
use crate::edge::NodeId;
use crate::neighbors::Neighbors;
use crate::store::memory::Memory;
use crate::store::{Store, le};
use alloc::vec::Vec;

/// Calls `f` with each of the `spot.len` targets at `spot.at`, from where they lie if the
/// memory lends them, else read into the buffer, noting each in `log`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        store.wf(),
        store.owns(spot.at as int, 4 * spot.len),
        4 * spot.len <= PAGE,
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        old(buffer)@.len() == BUFFER ==> {
            &&& final(buffer)@.len() == BUFFER
            &&& final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int)
        },
        final(log)@ == old(log)@ + run_of(store, spot.at as int, spot.len as int),
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::inline_always,
    reason = "called from two readers; left to itself LLVM stops inlining it and the caller's closure, which costs about a fifth on 2- and 3-hop reads"
)]
#[inline(always)]
pub(super) fn visit_spot<M: Memory>(
    store: &Store<M>,
    spot: Spot,
    buffer: &mut Vec<u8>,
    f: &mut impl FnMut(NodeId),
) {
    let lent = store.slice(spot.at, spot.len * 4);
    if let Some(words) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent(store, spot.at as int, spot.len as int, words@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(log));
        visit_words(words, f);
        return;
    }
    if buffer.len() != BUFFER {
        ready(buffer);
    }
    read_run(store, (spot.at, 0), spot.len, Values::Skip, buffer);
    let words = le::slice(buffer.as_slice(), TARGETS, spot.len * 4);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_read_words(store, buffer@, spot.at as int, spot.len as int, words@);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(log));
    visit_words(words, f);
}

/// Sizes the read buffer to read into, out of the way of the readers that the memory lends
/// their bytes, which never need it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(buffer)@.len() == BUFFER,
))]
#[cold]
#[inline(never)]
fn ready(buffer: &mut Vec<u8>) {
    buffer.resize(BUFFER, 0);
}

/// Calls `f` with each node that `words` spell, four bytes each, noting each in `log`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        final(log)@ == old(log)@ + neighbors::words(words@),
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::inline_always,
    reason = "the per-target loop must take the caller's closure inline, as in visit_spot"
)]
#[inline(always)]
fn visit_words(words: &[u8], f: &mut impl FnMut(NodeId)) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = log@;
        let ghost mut i: int = 0;
    }
    let len = words.len();
    let mut at = 0;
    // Bound: slice: `len` is the words' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        at <= len,
        at == 4 * i,
        len == words@.len(),
        log@ == log0 + Seq::new(i as nat, |k: int| u32_of(words@.subrange(4 * k, 4 * k + 4))),
        forall|t: NodeId| call_requires(*f, (t,)),
    decreases len - at,
    ))]
    while len - at >= 4 {
        let t = le::u32_at(words, at);
        f(NodeId::new(t));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(words@, at as int, 4) =~= words@.subrange(4 * i, 4 * i + 4));
            *log = Ghost(log@.push(t));
            assert(Seq::new((i + 1) as nat, |k: int| u32_of(words@.subrange(4 * k, 4 * k + 4)))
                =~= Seq::new(i as nat, |k: int| u32_of(words@.subrange(4 * k, 4 * k + 4))).push(t));
            i = i + 1;
        }
        at += 4;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(i == len / 4) by (nonlinear_arith)
            requires 4 * i <= len, len - 4 * i < 4, 0 <= i;
        assert(Seq::new(i as nat, |k: int| u32_of(words@.subrange(4 * k, 4 * k + 4))) =~= neighbors::words(words@));
    }
}

/// Appends the `spot.len` targets at `spot.at` to `out`, from where they lie if the memory lends
/// them, else read into the buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        store.owns(spot.at as int, 4 * spot.len),
        4 * spot.len <= PAGE,
    ensures
        old(buffer)@.len() == BUFFER ==> {
            &&& final(buffer)@.len() == BUFFER
            &&& final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int)
        },
        final(out)@ == old(out)@ + run_of(store, spot.at as int, spot.len as int),
))]
#[inline]
pub(super) fn append_spot<M: Memory>(
    store: &Store<M>,
    spot: Spot,
    buffer: &mut Vec<u8>,
    out: &mut Neighbors,
) {
    let lent = store.slice(spot.at, spot.len * 4);
    if let Some(words) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent(store, spot.at as int, spot.len as int, words@);
        }
        out.append(words);
        return;
    }
    if buffer.len() != BUFFER {
        ready(buffer);
    }
    read_run(store, (spot.at, 0), spot.len, Values::Skip, buffer);
    let words = le::slice(buffer.as_slice(), TARGETS, spot.len * 4);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_read_words(store, buffer@, spot.at as int, spot.len as int, words@);
    }
    out.append(words);
}

/// [`super::visit`] for an array whose head said where its `count` targets begin, at `at`: no
/// bucket needed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>, Ghost(bucket): Ghost<Bucket>, Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        store.wf(),
        bucket.ok(store, node, width),
        bucket.head_of().arrays(at, count),
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        final(log)@ == old(log)@ + targets(bucket.edges_in(store, width)),
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::inline_always,
    reason = "as visit_spot: the per-target loop must take the caller's closure inline"
)]
#[inline(always)]
pub(crate) fn visit_array<M: Memory>(
    store: &Store<M>,
    at: u64,
    count: u16,
    buffer: &mut Vec<u8>,
    f: &mut impl FnMut(NodeId),
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.head_of().lemma_arrays(at, count);
        lemma_array_spot(store, node, bucket, width);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(log));
    visit_spot(
        store,
        Spot {
            at,
            len: usize::from(count),
        },
        buffer,
        f,
    );
}

/// [`super::neighbors`] for an array whose head said where its `count` targets begin, at `at`:
/// appends them to `out`, no bucket needed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>, Ghost(bucket): Ghost<Bucket>
    requires
        store.wf(),
        bucket.ok(store, node, width),
        bucket.head_of().arrays(at, count),
    ensures
        final(out)@ == old(out)@ + targets(bucket.edges_in(store, width)),
))]
#[inline]
pub(crate) fn append_array<M: Memory>(
    store: &Store<M>,
    at: u64,
    count: u16,
    buffer: &mut Vec<u8>,
    out: &mut Neighbors,
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.head_of().lemma_arrays(at, count);
        lemma_array_spot(store, node, bucket, width);
    }
    append_spot(
        store,
        Spot {
            at,
            len: usize::from(count),
        },
        buffer,
        out,
    );
}

/// Where an array's targets lie; none for a bucket of another tier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
    ensures
        r is None ==> !(bucket.head_of().tier is Array),
        r matches Some(s) ==> {
            &&& store.owns(s.at as int, 4 * s.len)
            &&& 4 * s.len <= PAGE
            &&& targets(bucket.edges_in(store, width)) == run_of(store, s.at as int, s.len as int)
        },
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the store is the proof's")
)]
pub(super) fn array_spot<M: Memory>(bucket: &Bucket, store: &Store<M>) -> Option<Spot> {
    let Tier::Array { count, at, .. } = bucket.head.tier else {
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_array_spot(store, node, *bucket, width);
    }
    Some(Spot {
        at,
        len: usize::from(count),
    })
}

/// [`super::sorted_neighbors`] for an array, read whole into the read buffer with no cursor:
/// its targets already ascend. Leaves a bucket of another tier, and `out`, alone, returning
/// whether it read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, width),
        old(out)@.len() + bucket.edges_in(store, width).len() <= usize::MAX,
    ensures
        r == (bucket.head_of().tier is Array),
        !r ==> final(out)@ == old(out)@,
        r ==> final(out)@.len() == old(out)@.len() + bucket.edges_in(store, width).len(),
        r ==> numbers(final(out)@).take(old(out)@.len() as int) == numbers(old(out)@),
        r ==> ordered(numbers(final(out)@).skip(old(out)@.len() as int)),
        r ==> numbers(final(out)@).skip(old(out)@.len() as int).to_multiset()
            == targets(bucket.edges_in(store, width)).to_multiset(),
))]
pub(super) fn sorted_array<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    out: &mut Vec<NodeId>,
) -> bool {
    let Tier::Array { count, at, .. } = bucket.head.tier else {
        return false;
    };
    let n = usize::from(count);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        bucket.lemma_model(store, node, width);
        let ghost w = width.size() as int;
        lemma_arrays(store, bucket.head_of(), w, n as int);
        let ghost edges = bucket_edges(store, *bucket, width);
    }
    if buffer.len() != BUFFER {
        buffer.resize(BUFFER, 0);
    }
    read_run(store, (at, 0), n, Values::Skip, buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_read(store, buffer@, arrays_of(bucket.head_of(), w), 0, n as int, w, Values::Skip);
        lemma_whole_chunk(buffer@, edges, Values::Skip);
        assert(chunk_targets(buffer@, n as int) =~= targets(edges));
    }
    append_whole(out, buffer.as_slice(), n);
    true
}

/// The `count` targets at `run.0` and their values of `width` bytes at `run.1`, where they lie, if
/// the memory lends them: a read that stops early then copies nothing past where it stops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        count <= 1024,
        width <= 16,
        store.owns(run.0 as int, 4 * count),
        width > 0 && count > 0 ==> store.owns(run.1 as int, width * count),
    ensures
        r matches Some(lent) ==> {
            &&& lent.0@ == bytes_of(store.owned(), run.0 as nat, (4 * count) as nat)
            &&& lent.1@.len() == width * count
            &&& width > 0 && count > 0 ==> lent.1@ == bytes_of(store.owned(), run.1 as nat, (width * count) as nat)
        },
))]
#[inline]
pub(super) fn lent<M: Memory>(
    store: &Store<M>,
    run: (u64, u64),
    count: usize,
    width: usize,
) -> Option<(&[u8], &[u8])> {
    let words = store.slice(run.0, count * 4)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(width * count <= 16 * 1024) by (nonlinear_arith)
            requires width <= 16, count <= 1024;
        if width == 0 || count == 0 {
            assert(width * count == 0) by (nonlinear_arith)
                requires width == 0 || count == 0;
        }
    }
    let values: &[u8] = if width == 0 || count == 0 {
        &[]
    } else {
        store.slice(run.1, width * count)?
    };
    Some((words, values))
}

#[cfg(verus_keep_ghost)]
verus! {

/// An array whose head says it holds `count` edges holds that many.
pub(crate) proof fn lemma_array_count<M: Memory>(store: &Store<M>, node: int, width: Width, bucket: Bucket, at: u64, count: u16)
    requires
        store.wf(),
        bucket.ok(store, node, width),
        bucket.head_of().arrays(at, count),
    ensures
        bucket.edges_in(store, width).len() == count,
{
    bucket.head_of().lemma_arrays(at, count);
    lemma_array_spot(store, node, bucket, width);
}

/// An array's targets are the run its head names, which fits in a page the graph owns.
pub(super) proof fn lemma_array_spot<M: Memory>(store: &Store<M>, node: int, bucket: Bucket, width: Width)
    requires
        store.wf(),
        bucket.ok(store, node, width),
        bucket.head_of().tier is Array,
    ensures
        bucket.head_of().tier matches Tier::Array { count, at, .. } && {
            &&& store.owns(at as int, 4 * count)
            &&& 4 * count <= PAGE
            &&& targets(bucket.edges_in(store, width)) == run_of(store, at as int, count as int)
            &&& bucket.edges_in(store, width).len() == count
        },
{
    bucket.lemma_model(store, node, width);
    if let Tier::Array { count, at, .. } = bucket.head_of().tier {
        let w = width.size() as int;
        let n = count as int;
        lemma_arrays(store, bucket.head_of(), w, n);
        let edges = bucket.edges_in(store, width);
        assert(edges == run_edges(store, arrays_of(bucket.head_of(), w), n, w));
        assert(arrays_of(bucket.head_of(), w).0 == at);
        assert(edges.len() == n);
        assert forall|k: int| 0 <= k < n implies #[trigger] targets(edges)[k] == run_of(store, at as int, n)[k] by {
            assert(edges[k].0 == run_of(store, at as int, n)[k]);
        }
        assert(targets(edges) =~= run_of(store, at as int, n));
    }
}

} // verus!
