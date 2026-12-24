//! Counting a bucket's edges to one node when they carry no values: an array, and the sorted part
//! of each of a hub's leaves, is searched for the node's run instead of read, and only a leaf's
//! tail is read.

use super::picked as pick;
#[cfg(verus_keep_ghost)]
use super::picked::{lemma_picked_add, lemma_picked_len, lemma_picked_none, picked};
#[cfg(verus_keep_ghost)]
use super::spot::lemma_array_spot;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{Chunk, Cursor, Values, read_run};
use crate::bucket::hub::Entry;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::lemma_sorted_run;
#[cfg(verus_keep_ghost)]
use crate::bucket::search::run_ascending;
use crate::bucket::search::{nth, search};
use crate::bucket::{Bucket, Tier, index};
use crate::store::Store;
use crate::store::ids::Ids;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Of the first `n` of `es`, as many go to `t` as lie in `lo..hi`, where exactly those of
/// `es` that go to `t` lie.
proof fn lemma_picked_range(es: Seq<(u32, Seq<u8>)>, t: u32, lo: int, hi: int, n: int)
    requires
        0 <= lo <= hi <= es.len(),
        0 <= n <= es.len(),
        forall|k: int| 0 <= k < es.len() ==> ((#[trigger] es[k]).0 == t <==> lo <= k < hi),
    ensures
        picked(es.take(n), t).len() == if n <= lo { 0 } else if n <= hi { n - lo } else { hi - lo },
    decreases n,
{
    if n == 0 {
        assert(es.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
    } else {
        lemma_picked_range(es, t, lo, hi, n - 1);
        let s = es.take(n);
        assert(s.drop_last() =~= es.take(n - 1));
        assert(s.last() == es[n - 1]);
    }
}

} // verus!

/// Where the edges to `target` lie in the ascending run of `run.1` targets at `run.0`: from
/// the first not below it to the first above it. A run whose first target is not below
/// `target`, or whose last is not above, is not searched from that end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0.0 as int, run.0.1.off(run.1 as int)),
        run.0.0 + run.0.1.off(run.1 as int) <= u64::MAX,
        run_ascending(store, run.0.0 as int, run.1 as int, run.0.1),
    ensures
        r.0 <= r.1 <= run.1,
        forall|k: int| 0 <= k < r.0 ==> #[trigger] nth_of(store, run.0.0 as int, k, run.0.1) < target,
        forall|k: int| r.0 <= k < r.1 ==> #[trigger] nth_of(store, run.0.0 as int, k, run.0.1) == target,
        forall|k: int| r.1 <= k < run.1 ==> #[trigger] nth_of(store, run.0.0 as int, k, run.0.1) > target,
))]
fn run_bounds<M: Memory>(store: &Store<M>, run: ((u64, Ids), u32), target: u32) -> (u32, u32) {
    let ((at, ids), count) = run;
    if count == 0 {
        return (0, 0);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        ids.lemma_off(0);
        ids.lemma_off(count - 1);
        assert(store.owns(at as int, ids.size())) by {
            assert forall|a: nat| at <= a < at + ids.size() implies #[trigger] store.owned().dom().contains(a) by {}
        }
        assert(store.owns(at + ids.off(count - 1), ids.size())) by {
            assert forall|a: nat| at + ids.off(count - 1) <= a < at + ids.off(count - 1) + ids.size()
                implies #[trigger] store.owned().dom().contains(a) by {}
        }
    }
    let first = nth(store, at, 0, ids);
    let last = nth(store, at, count - 1, ids);
    let high = if last <= target {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < count implies #[trigger] nth_of(store, at as int, k, ids) <= target by {
                assert(nth_of(store, at as int, k, ids) <= nth_of(store, at as int, count - 1, ids));
            }
        }
        count
    } else {
        search(store, (at, ids), count, target)
    };
    let low = if first >= target {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(nth_of(store, at as int, 0, ids) == first);
        }
        0
    } else {
        search(store, (at, ids), count, target - 1)
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if low < count {
            assert(nth_of(store, at as int, low as int, ids) >= target);
        }
        if high < low {
            assert(nth_of(store, at as int, high as int, ids) > target);
            assert(nth_of(store, at as int, high as int, ids) < target);
        }
        assert forall|k: int| low <= k < high implies #[trigger] nth_of(store, at as int, k, ids) == target by {
            assert(nth_of(store, at as int, low as int, ids) <= nth_of(store, at as int, k, ids));
        }
        assert forall|k: int| high <= k < count implies #[trigger] nth_of(store, at as int, k, ids) > target by {
            assert(nth_of(store, at as int, high as int, ids) <= nth_of(store, at as int, k, ids));
        }
    }
    (low, high)
}

/// How many of the edges, without values, of the ascending run `run` go to `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(es): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        store.wf(),
        store.owns(run.0.0 as int, run.0.1.off(run.1 as int)),
        run.0.0 + run.0.1.off(run.1 as int) <= u64::MAX,
        run_ascending(store, run.0.0 as int, run.1 as int, run.0.1),
        es.len() == run.1,
        forall|k: int| 0 <= k < run.1 ==> (#[trigger] es[k]).0 == nth_of(store, run.0.0 as int, k, run.0.1),
    ensures
        r == picked(es, target).len(),
        r <= run.1,
))]
fn count_run<M: Memory>(store: &Store<M>, run: ((u64, Ids), u32), target: u32) -> usize {
    let (low, high) = run_bounds(store, run, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        let ((at, z), n) = run;
        assert forall|k: int| 0 <= k < es.len()
            implies ((#[trigger] es[k]).0 == target <==> low <= k < high) by {
            assert(es[k].0 == nth_of(store, at as int, k, z));
            if k < low {
                assert(nth_of(store, at as int, k, z) < target);
            } else if k < high {
                assert(nth_of(store, at as int, k, z) == target);
            } else {
                assert(nth_of(store, at as int, k, z) > target);
            }
        }
        lemma_picked_range(es, target, low as int, high as int, n as int);
        assert(es.take(n as int) =~= es);
    }
    index(high - low)
}

/// How many of the edges, without values, of an array go to `target`; none of a bucket of
/// another tier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        model.size() == 0,
        bucket.head_of().tier is Array,
    ensures
        r == picked(bucket.edges_in(store, model), target).len(),
))]
pub(super) fn count_array<M: Memory>(bucket: &Bucket, store: &Store<M>, target: u32) -> usize {
    let Tier::Array { count, at, ids, .. } = bucket.head.tier else {
        return 0;
    };
    let run = ((at, ids), u32::from(count));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost es = bucket_edges(store, *bucket, model);
        bucket.lemma_model(store, node, model);
        let ghost head = bucket.head_of();
        lemma_arrays(store, head, 0, count as int);
        lemma_sorted_run(store, arrays_of(head, 0), count as int, 0, ids);
        assert(es == run_edges(store, arrays_of(head, 0), count as int, 0, ids));
        lemma_array_spot(store, node, *bucket, model);
        assert(run.0.0 == at && run.0.1 == ids && run.1 == count);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(es));
    count_run(store, run, target)
}

/// How many of the edges, without values, of the leaf of `entry` go to `target`: its sorted
/// part searched, its tail read into the buffer after the directory's entries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        old(buffer)@.len() == BUFFER,
        leaf_ok(store, entry, 0),
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
        r == picked(leaf_edges(store, entry, 0), target).len(),
))]
fn count_leaf<M: Memory>(
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    entry: Entry,
    target: u32,
) -> usize {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost es = leaf_edges(store, entry, 0);
        let ghost s = entry.sorted as int;
        let ghost z = entry.ids;
        lemma_leaf(0, entry.sorted + entry.tail, z);
        z.lemma_off(s);
        assert(store.owns(entry.leaf as int, z.off(s))) by {
            assert forall|a: nat| entry.leaf <= a < entry.leaf + z.off(s)
                implies #[trigger] store.owned().dom().contains(a) by {}
        }
    }
    let sorted = (entry.run(), entry.sorted);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(sorted.0.0 == entry.leaf && sorted.0.1 == z && sorted.1 == entry.sorted);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(es.take(s)));
    let below = count_run(store, sorted, target);
    let tail = index(entry.tail);
    let at = entry.at(entry.sorted);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(store.owns(at as int, z.off(tail as int))) by {
            assert forall|a: nat| at <= a < at + z.off(tail as int)
                implies #[trigger] store.owned().dom().contains(a) by {}
        }
    }
    let run = ((at, 0), entry.ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run.0.0 == at && run.0.1 == 0 && run.1 == entry.ids);
    }
    read_run(store, run, tail, Values::Read(0), buffer);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost head = es.take(s);
        let ghost part = es.skip(s);
        assert(es =~= head + part);
        assert forall|k: int| 0 <= k < part.len() implies {
            &&& #[trigger] target_at(buffer@, k, z) == part[k].0
            &&& value_read(buffer@, k, Values::Read(0), part[k].1)
        } by {
            assert(part[k] == es[s + k]);
            assert(at + z.off(k) == entry.leaf + z.off(s + k));
            assert(value_at(buffer@, k, 0) =~= part[k].1);
        }
    }
    let mut none = Vec::new();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost nothing = Seq::<(u32, Seq<u8>)>::empty();
        assert(none@ =~= Seq::<u8>::empty() + picked(nothing, target).flatten());
    }
    let chunk = Chunk {
        len: tail,
        sorted: 0,
        ids: entry.ids,
    };
    let whole = (chunk, 0);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(whole.0.ids == z && whole.1 == 0);
        assert(holds_part(buffer@, part, Values::Read(0), z));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(Seq::<u8>::empty()), Ghost(nothing), Ghost(part));
    let found = pick::pick_chunk(buffer.as_slice(), whole, target, &mut none);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(nothing + part =~= part);
        lemma_picked_len(part, target);
        lemma_picked_add(head, part, target);
    }
    below + found
}

/// How many of the edges, without values, of a hub go to `target`: the leaves whose edges
/// all go below are passed, those that hold edges to `target` alone counted from the
/// directory, and the rest searched, until a leaf's fence is above `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        model.size() == 0,
        bucket.head_of().tier is Hub,
    ensures
        r == picked(bucket.edges_in(store, model), target).len(),
))]
pub(super) fn count_to<M: Memory>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    target: u32,
) -> usize {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        bucket.lemma_count(store, node, model);
        bucket.lemma_model(store, node, model);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut cursor = Cursor::starting(*bucket, store, buffer, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_picked_none(cursor.done(store, model), target);
    }
    let mut count: usize = 0;
    // Bound: fuel: the cursor's steps, as in `visit_cursor`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        cursor.wf(store, node, model, buffer@),
        cursor.bucket == *bucket,
        model.size() == 0,
        bucket.head_of().tier is Hub,
        bucket_edges(store, *bucket, model).len() <= u32::MAX,
    invariant_except_break
        count == picked(cursor.done(store, model), target).len(),
    ensures
        count == picked(bucket_edges(store, *bucket, model), target).len(),
    decreases cursor.left(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let sought = pick::seek(&mut cursor, store, buffer.as_slice(), (target, 0));
        let Some(alone) = sought else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_picked_len(cursor.done(store, model), target);
            cursor.lemma_done_bounded(store, node, model, buffer@);
        }
        count += alone;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = cursor.done(store, model);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let next = cursor.next_entry(store, buffer);
        let Some(entry) = next else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost table = buffer@.subrange(0, ENTRY * cursor.leaves);
            cursor.lemma_hub(store, node, model, buffer@);
        }
        let found = count_leaf(store, buffer, entry, target);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(buffer@.subrange(0, ENTRY * cursor.leaves) =~= table) by {
                assert(buffer@.subrange(0, ENTRY * cursor.leaves)
                    =~= buffer@.subrange(0, TARGETS as int).subrange(0, ENTRY * cursor.leaves));
            }
            lemma_picked_add(done, leaf_edges(store, entry, 0), target);
            lemma_picked_len(cursor.done(store, model), target);
            cursor.lemma_done_bounded(store, node, model, buffer@);
        }
        count += found;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
    }
    count
}
