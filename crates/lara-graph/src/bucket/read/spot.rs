//! Reading a run of targets where it lies, or through the buffer when the memory does not lend
//! it: an array's whole, or a chunk a cursor spotted.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{BUFFER, Spot, TARGETS, Values, append_whole, read_run};
use crate::bucket::{Bucket, Tier};
use crate::edge::NodeId;
use crate::neighbors::Neighbors;
use crate::store::Store;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
use crate::store::memory::Memory;
use alloc::vec::Vec;

/// Calls `f` with each of the `spot.len` targets at `spot.at`, from where they lie if the
/// memory lends them, else read into the buffer, noting each in `log`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        store.wf(),
        store.owns(spot.at as int, spot.ids.off(spot.len as int)),
        spot.ids.off(spot.len as int) <= PAGE,
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        old(buffer)@.len() == BUFFER ==> {
            &&& final(buffer)@.len() == BUFFER
            &&& final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int)
        },
        final(log)@ == old(log)@ + run_of(store, spot.at as int, spot.len as int, spot.ids),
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
    let lent = store.slice(spot.at, spot.ids.span(spot.len));
    if let Some(words) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent(store, spot.at as int, spot.len as int, words@, spot.ids);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(log));
        visit_words(Targets::new(words, spot.ids), f);
        return;
    }
    if buffer.len() != BUFFER {
        ready(buffer);
    }
    let run = ((spot.at, 0), spot.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run.0.0 == spot.at && run.0.1 == 0 && run.1 == spot.ids);
    }
    read_run(store, run, spot.len, Values::Skip, buffer);
    let words = Targets::within(buffer.as_slice(), TARGETS, spot.len, spot.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_read_words(store, buffer@, spot.at as int, spot.len as int, words.spelled(), spot.ids);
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

/// Calls `f` with each of the nodes `words`, noting each in `log`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
    requires
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        final(log)@ == old(log)@ + words@,
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::inline_always,
    reason = "the per-target loop must take the caller's closure inline, as in visit_spot"
)]
#[inline(always)]
fn visit_words(words: Targets<'_>, f: &mut impl FnMut(NodeId)) {
    let (bytes, ids) = words.parts();
    match ids {
        Ids::Short => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(log), Ghost(words@));
            visit_each(le::words::<2>(bytes), le::short_from, f);
        }
        Ids::Long => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(log), Ghost(words@));
            visit_each(le::words::<4>(bytes), le::u32_from, f);
        }
    }
}

/// [`visit_words`] for the targets `want`, each of which `read` gives of its `N` bytes. The bytes
/// come in arrays of that length, not as a slice to cut anew for each target, so that LLVM drops
/// every bounds check and lays the loop out in vectors: reads of several hops take up to four
/// times as long otherwise.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>, Ghost(want): Ghost<Seq<u32>>
    requires
        want.len() == words@.len(),
        forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
        forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
        forall|t: NodeId| call_requires(*old(f), (t,)),
    ensures
        final(log)@ == old(log)@ + want,
        forall|t: NodeId| call_requires(*final(f), (t,)),
))]
#[expect(
    clippy::inline_always,
    reason = "the per-target loop must take the caller's closure inline, as in visit_spot"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline(always)]
fn visit_each<const N: usize>(
    words: &[[u8; N]],
    read: impl Fn([u8; N]) -> u32,
    f: &mut impl FnMut(NodeId),
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost log0 = log@;
        assert(log0 + want.take(0) =~= log0);
    }
    let len = words.len();
    let mut at = 0;
    // Bound: slice: `len` is the words' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        at <= len,
        len == words@.len(),
        len == want.len(),
        log@ == log0 + want.take(at as int),
        forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
        forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
        forall|t: NodeId| call_requires(*f, (t,)),
    decreases len - at,
    ))]
    while at < len {
        let t = read(words[at]);
        f(NodeId::new(t));
        #[cfg(verus_keep_ghost)]
        proof! {
            *log = Ghost(log@.push(t));
            assert(want.take(at + 1) =~= want.take(at as int).push(t));
        }
        at += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(want.take(len as int) =~= want);
    }
}

/// Appends the `spot.len` targets at `spot.at` to `out`, from where they lie if the memory lends
/// them, else read into the buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        store.owns(spot.at as int, spot.ids.off(spot.len as int)),
        spot.ids.off(spot.len as int) <= PAGE,
    ensures
        old(buffer)@.len() == BUFFER ==> {
            &&& final(buffer)@.len() == BUFFER
            &&& final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int)
        },
        final(out)@ == old(out)@ + run_of(store, spot.at as int, spot.len as int, spot.ids),
))]
#[inline]
pub(super) fn append_spot<M: Memory>(
    store: &Store<M>,
    spot: Spot,
    buffer: &mut Vec<u8>,
    out: &mut Neighbors,
) {
    let lent = store.slice(spot.at, spot.ids.span(spot.len));
    if let Some(words) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent(store, spot.at as int, spot.len as int, words@, spot.ids);
        }
        out.append(Targets::new(words, spot.ids));
        return;
    }
    if buffer.len() != BUFFER {
        ready(buffer);
    }
    let run = ((spot.at, 0), spot.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run.0.0 == spot.at && run.0.1 == 0 && run.1 == spot.ids);
    }
    read_run(store, run, spot.len, Values::Skip, buffer);
    let words = Targets::within(buffer.as_slice(), TARGETS, spot.len, spot.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_read_words(store, buffer@, spot.at as int, spot.len as int, words.spelled(), spot.ids);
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
    at: (u64, Ids),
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
            at: at.0,
            len: usize::from(count),
            ids: at.1,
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
    at: (u64, Ids),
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
            at: at.0,
            len: usize::from(count),
            ids: at.1,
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
            &&& store.owns(s.at as int, s.ids.off(s.len as int))
            &&& s.ids.off(s.len as int) <= PAGE
            &&& targets(bucket.edges_in(store, width)) == run_of(store, s.at as int, s.len as int, s.ids)
        },
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the store is the proof's")
)]
pub(super) fn array_spot<M: Memory>(bucket: &Bucket, store: &Store<M>) -> Option<Spot> {
    let Tier::Array { count, at, ids, .. } = bucket.head.tier else {
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_array_spot(store, node, *bucket, width);
    }
    Some(Spot {
        at,
        len: usize::from(count),
        ids,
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
    let Tier::Array { count, at, ids, .. } = bucket.head.tier else {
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
    read_run(store, ((at, 0), ids), n, Values::Skip, buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_read(store, buffer@, arrays_of(bucket.head_of(), w), 0, n as int, w, Values::Skip, ids);
        lemma_whole_chunk(buffer@, edges, Values::Skip, ids);
        assert(chunk_targets(buffer@, n as int, ids) =~= targets(edges));
        lemma_chunk(buffer@, n as int, ids);
    }
    append_whole(out, Targets::within(buffer.as_slice(), TARGETS, n, ids));
    true
}

/// The `count` targets at `run.0` and their values of `width` bytes at `run.1`, where they lie, if
/// the memory lends them: a read that stops early then copies nothing past where it stops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        count <= 2048,
        width <= 32,
        store.owns(run.0 as int, ids.off(count as int)),
        width > 0 && count > 0 ==> store.owns(run.1 as int, width * count),
    ensures
        r matches Some(lent) ==> {
            &&& lent.0.width_spec() == ids
            &&& lent.0.whole()
            &&& lent.0.spelled() == bytes_of(store.owned(), run.0 as nat, (ids.off(count as int)) as nat)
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
    ids: Ids,
) -> Option<(Targets<'_>, &[u8])> {
    let words = store.slice(run.0, ids.span(count))?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(width * count <= 32 * 2048) by (nonlinear_arith)
            requires width <= 32, count <= 2048;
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
    Some((Targets::new(words, ids), values))
}

#[cfg(verus_keep_ghost)]
verus! {

/// An array whose head says it holds `count` edges holds that many.
pub(crate) proof fn lemma_array_count<M: Memory>(store: &Store<M>, node: int, width: Width, bucket: Bucket, at: (u64, Ids), count: u16)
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
        bucket.head_of().tier matches Tier::Array { count, at, ids, .. } && {
            &&& store.owns(at as int, ids.off(count as int))
            &&& ids.off(count as int) <= PAGE
            &&& targets(bucket.edges_in(store, width)) == run_of(store, at as int, count as int, ids)
            &&& bucket.edges_in(store, width).len() == count
        },
{
    bucket.lemma_model(store, node, width);
    if let Tier::Array { count, at, ids, .. } = bucket.head_of().tier {
        let w = width.size() as int;
        let n = count as int;
        lemma_arrays(store, bucket.head_of(), w, n);
        let edges = bucket.edges_in(store, width);
        assert(edges == run_edges(store, arrays_of(bucket.head_of(), w), n, w, ids));
        assert(arrays_of(bucket.head_of(), w).0 == at);
        assert(edges.len() == n);
        assert forall|k: int| 0 <= k < n implies #[trigger] targets(edges)[k] == run_of(store, at as int, n, ids)[k] by {
            assert(edges[k].0 == run_of(store, at as int, n, ids)[k]);
        }
        assert(targets(edges) =~= run_of(store, at as int, n, ids));
    }
}

} // verus!
