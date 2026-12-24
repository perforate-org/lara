//! Reading a bucket's edges in descending order of target, from a target down.

use super::ascend::{self, Halt, Quick};
#[cfg(verus_keep_ghost)]
use super::ascend::{handed_within, kept_in, lemma_lent_pairs, lemma_runs_above};
use super::cursor::Back;
use super::room::Buffer;
#[cfg(verus_keep_ghost)]
use super::sink::Seen;
use super::sink::Until;
use super::spot::lent;
#[cfg(verus_keep_ghost)]
use super::*;
use super::{BUFFER, TARGETS, VALUES, Values, read_run};
#[cfg(verus_keep_ghost)]
use crate::bucket::hub::lemma_tail_named;
use crate::bucket::hub::{self, Entry};
#[cfg(verus_keep_ghost)]
use crate::bucket::merge::{ascending, by_target, indices, key_of, lemma_map_multiset, named};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::lemma_values_wide;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::{arrays_wf, lemma_sorted_run};
use crate::bucket::search::search;
use crate::bucket::{Bucket, TAIL_ROOM, Tier, array, index, merge};
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::Order;
use crate::store::ids::{Ids, Targets};
use crate::store::memory::Memory;
use crate::store::{Store, le};
use alloc::vec::Vec;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// `nodes` descend.
pub(crate) open spec fn falling(nodes: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < nodes.len() ==> #[trigger] nodes[a] >= #[trigger] nodes[b]
}

/// What a walk down through `es` within `span` handed out: `log` descends within it and holds
/// them as [`handed_within`] says.
pub(crate) open spec fn falling_within(log: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, span: (int, int), stopped: bool) -> bool {
    &&& falling(targets(log))
    &&& handed_within(log, es, span, stopped, Order::Descending)
}

/// Bucket `bucket` of node `node` is one to walk down through, from `sizes.2` to `sizes.1`
/// with values of `sizes.0` bytes, into `sink`, which holds nothing yet.
pub(crate) open spec fn walkable<M: Memory, S: Seen>(store: &Store<M>, bucket: Bucket, node: int, model: Width, sizes: (usize, u32, u32), sink: S) -> bool {
    &&& store.wf()
    &&& bucket.ok(store, node, model)
    &&& sizes.0 == model.size()
    &&& sizes.1 <= sizes.2
    &&& sink.ok()
    &&& sink@.len() == 0
}

/// `sink` took what a walk down through `bucket` within `sizes` hands out.
pub(crate) open spec fn walked_down<M: Memory, S: Seen>(sink: S, store: &Store<M>, bucket: Bucket, model: Width, sizes: (usize, u32, u32), stopped: bool) -> bool {
    &&& sink.ok()
    &&& falling_within(sink@, bucket.edges_in(store, model), (sizes.1 as int, sizes.2 as int), stopped)
}

/// A walk down through `part` that handed out what [`chunk::emit_down`] says, to a sink that
/// held nothing, handed out the edges of `es` within `span` when `part` keeps the same of them.
proof fn lemma_whole(log: Seq<(u32, Seq<u8>)>, part: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, span: (int, int), stopped: bool)
    requires
        falling(targets(log)),
        forall|i: int| 0 <= i < log.len() ==> span.0 <= #[trigger] log[i].0 <= span.1,
        !stopped ==> forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
            == Seq::<(u32, Seq<u8>)>::empty().to_multiset().count(e) + kept_in(part, span, e),
        stopped ==> log.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
            <= Seq::<(u32, Seq<u8>)>::empty().to_multiset().count(e) + kept_in(part, span, e)
            && (e.0 > log.last().0 ==> log.to_multiset().count(e)
                == Seq::<(u32, Seq<u8>)>::empty().to_multiset().count(e) + kept_in(part, span, e)),
        forall|e: (u32, Seq<u8>)| #[trigger] kept_in(part, span, e) == kept_in(es, span, e),
    ensures
        falling_within(log, es, span, stopped),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|e: (u32, Seq<u8>)| #[trigger] Seq::<(u32, Seq<u8>)>::empty().to_multiset().count(e) == 0 by {}
}

/// A walk down a hub that stopped in a leaf handed out what [`falling_within`] says: with
/// `logs.0` holding, besides the edges left before the leaf (`lists.0`), those of the hub
/// (`lists.3`) within `span`, the leaf's own (`lists.2`) and those left after it (`lists.1`),
/// none above `ceiling`, make up the edges left before it.
proof fn lemma_stopped_down(
    logs: (Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>),
    lists: (Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>, Seq<(u32, Seq<u8>)>),
    span: (int, int),
    ceiling: int,
    past: bool,
)
    requires
        forall|e: (u32, Seq<u8>)| #[trigger] logs.0.to_multiset().count(e) + kept_in(lists.0, span, e)
            == kept_in(lists.3, span, e),
        forall|e: (u32, Seq<u8>)| #[trigger] kept_in(lists.0, span, e)
            == kept_in(lists.1, span, e) + kept_in(lists.2, span, e),
        forall|e: (u32, Seq<u8>)| e.0 > ceiling ==> #[trigger] lists.1.to_multiset().count(e) == 0,
        falling(targets(logs.1)),
        forall|i: int| 0 <= i < logs.1.len() ==> span.0 <= #[trigger] logs.1[i].0 <= span.1,
        past ==> ceiling < span.0 && forall|e: (u32, Seq<u8>)| #[trigger] logs.1.to_multiset().count(e)
            == logs.0.to_multiset().count(e) + kept_in(lists.2, span, e),
        !past ==> logs.1.len() > 0 && logs.1.last().0 >= ceiling && forall|e: (u32, Seq<u8>)| #[trigger] logs.1.to_multiset().count(e)
            <= logs.0.to_multiset().count(e) + kept_in(lists.2, span, e)
            && (e.0 > logs.1.last().0 ==> logs.1.to_multiset().count(e)
                == logs.0.to_multiset().count(e) + kept_in(lists.2, span, e)),
    ensures
        falling_within(logs.1, lists.3, span, !past),
{
    let (log0, log) = logs;
    let (was, left, edges, all) = lists;
    assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) <= kept_in(all, span, e) by {
        assert(kept_in(was, span, e) == kept_in(left, span, e) + kept_in(edges, span, e));
    }
    if past {
        assert forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == kept_in(all, span, e) by {
            if span.0 <= e.0 <= span.1 {
                assert(left.to_multiset().count(e) == 0);
            }
            assert(kept_in(was, span, e) == kept_in(left, span, e) + kept_in(edges, span, e));
        }
    } else {
        assert forall|e: (u32, Seq<u8>)| e.0 > log.last().0
            implies #[trigger] log.to_multiset().count(e) == kept_in(all, span, e) by {
            assert(left.to_multiset().count(e) == 0);
            assert(kept_in(was, span, e) == kept_in(left, span, e) + kept_in(edges, span, e));
        }
    }
}

/// A walk back through a hub from the leaf a read down from `span.1` ends in has yet to step
/// to every edge of the hub within `span`.
proof fn lemma_ending<M: Memory>(back: Back, store: &Store<M>, model: (int, Width), buf: Seq<u8>, span: (int, int))
    requires
        back.wf(store, model.0, model.1, buf),
        ({
            let runs = leaf_runs(store, back.top(), model.1.size() as int);
            forall|k: int, j: int| back.pos(store) <= k < runs.len() && 0 <= j < runs[k].len()
                ==> #[trigger] runs[k][j].0 > span.1
        }),
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept_in(back.left(store, model.1), span, e)
            == kept_in(bucket_edges(store, back.bucket(), model.1), span, e),
{
    let (node, width) = model;
    let w = width.size() as int;
    back.cursor.lemma_hub(store, node, width, buf);
    let top = back.top();
    let runs = leaf_runs(store, top, w);
    let len = runs.len() as int;
    assert(runs =~= hub_leaves(store, top).map_values(|e: Entry| leaf_edges(store, e, w)));
    assert(runs.take(len) =~= runs);
    lemma_runs_above(runs, back.pos(store), len, span.1 + 1);
}

} // verus!

/// Hands the sink each edge of `bucket` from `span.1` down to `span.0`, in descending order of
/// target, until it breaks; returns why it stopped, if it did. Takes a read buffer from `room`
/// unless the bucket is inline.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        walkable(store, *bucket, node, model, sizes, *old(sink)),
    ensures
        walked_down(*final(sink), store, *bucket, model, sizes, r matches Some(Halt::Broke(_))),
))]
pub(crate) fn visit_descending<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    room: &Buffer,
    sizes: (usize, u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let quick = inline_down(bucket, store, sizes.0, (sizes.1, sizes.2), sink);
    if let Quick::Read(r) = quick {
        return r;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.head_of().lemma_tier_inline();
    }
    let mut buffer = room.take();
    let r = if let Tier::Array { .. } = bucket.head.tier {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        array_down(bucket, store, &mut buffer, sizes, sink)
    } else {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        hub_down(bucket, store, &mut buffer, sizes, sink)
    };
    room.put(buffer);
    r
}

/// [`visit_descending`] for an inline bucket, straight from its head with no read buffer;
/// leaves any other bucket, and the sink, alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        width == model.size(),
        span.0 <= span.1,
        old(sink).ok(),
        old(sink)@.len() == 0,
    ensures
        final(sink).ok(),
        r matches Quick::Read(x) ==> falling_within(final(sink)@, bucket.edges_in(store, model),
            (span.0 as int, span.1 as int), x matches Some(Halt::Broke(_))),
        r is Elsewhere ==> final(sink)@ == old(sink)@ && !bucket.head_of().is_inline(),
))]
fn inline_down<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Quick<B> {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let Some((words, values, n)) = ascend::inline::inline_edges(bucket, store, width) else {
        return Quick::Elsewhere;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost edges = bucket.edges_of(model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(targets(sink@) =~= Seq::<u32>::empty());
        assert(sink@ =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)));
    let r = emit_down(words, values, (n, n), (width, span.0, span.1), sink);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_whole(sink@, edges, edges, (span.0 as int, span.1 as int), r matches Some(Halt::Broke(_)));
    }
    Quick::Read(r)
}

/// [`inline_down`] for an inline bucket whose head `bytes` hold, in a slot of `shape.0`,
/// holding `shape.1` edges: straight from the head's bytes, with no decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>, Ghost(bucket): Ghost<Bucket>
    requires
        bucket.ok(store, node, model),
        bucket.place_of().slot_of().size() == shape.0,
        bucket.head_of().written(crate::bucket::Slot::Fit(shape.0), bytes@),
        bucket.head_of().is_inline(),
        shape.1.0 == bucket.head_of().count_spec(),
        shape.1.1 == bucket.head_of().ids_spec(),
        sizes.0 == model.size(),
        sizes.1 <= sizes.2,
        old(sink).ok(),
        old(sink)@.len() == 0,
    ensures
        final(sink).ok(),
        falling_within(final(sink)@, bucket.edges_in(store, model), (sizes.1 as int, sizes.2 as int),
            r matches Some(Halt::Broke(_))),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn head_down<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    bytes: &[u8; crate::bucket::FULL],
    shape: (u8, (usize, Ids)),
    sizes: (usize, u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    let (width, span) = (sizes.0, (sizes.1, sizes.2));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_head_bytes(store, node, bucket, model, bytes@, shape.0);
    }
    let (count, ids) = shape.1;
    let at = 3 + crate::bucket::Slot::Fit(shape.0).cap_bytes(ids, width);
    let words = Targets::within(bytes, 3, count, ids);
    let values = le::slice(bytes, at, count * width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (n, w, z) = (count as int, width as int, ids.size());
        let ghost edges = bucket.edges_in(store, model);
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (z + w) <= 20, 0 <= w, 2 <= z, 0 <= n;
        assert(words@.len() == n);
        assert(values@.len() == n * w);
        assert(n * w == w * n) by (nonlinear_arith);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            ids.lemma_off(k);
            assert(words.spelled().subrange(ids.off(k), ids.off(k) + z) =~= window(bytes@, 3 + ids.off(k), z));
            assert(words@[k] == ids.word(window(bytes@, 3 + ids.off(k), z)));
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(values@.subrange(w * k, w * k + w) =~= bytes@.subrange(at + w * k, at + w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(edges[a].0 <= edges[b].0);
        }
        assert(targets(sink@) =~= Seq::<u32>::empty());
        assert(sink@ =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)));
    let r = emit_down(words, values, (count, count), (width, span.0, span.1), sink);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_whole(sink@, edges, edges, (span.0 as int, span.1 as int), r matches Some(Halt::Broke(_)));
    }
    r
}

/// [`visit_descending`] for an array: its edges to `span.1` or below, where the memory lends
/// them or read into the read buffer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        walkable(store, *bucket, node, model, sizes, *old(sink)),
        bucket.head_of().tier is Array,
    ensures
        walked_down(*final(sink), store, *bucket, model, sizes, r matches Some(Halt::Broke(_))),
))]
fn array_down<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    sizes: (usize, u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    let (width, span) = (sizes.0, (sizes.1, sizes.2));
    let Tier::Array {
        count,
        class,
        at,
        ids,
    } = bucket.head.tier
    else {
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let ghost w = width as int;
        lemma_arrays(store, bucket.head_of(), w, count as int);
        let ghost edges = bucket_edges(store, *bucket, model);
    }
    let values_at = array::values_of(class, at, width, ids);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost arrays = arrays_of(bucket.head_of(), w);
        lemma_sorted_run(store, arrays, count as int, w, ids);
        assert(arrays == (at, values_at));
        assert(edges == run_edges(store, arrays, count as int, w, ids));
    }
    // Every edge is to `u32::MAX` or below: no search, as an ascending read from 0 needs none.
    let n = if span.1 == u32::MAX {
        usize::from(count)
    } else {
        index(search(store, (at, ids), u32::from(count), span.1))
    };
    let arrays = (at, values_at);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost part = run_edges(store, arrays, n as int, w, ids);
        assert(part =~= edges.take(n as int));
        assert forall|k: int| n <= k < count implies #[trigger] edges[k].0 > span.1 by {
            assert(nth_of(store, at as int, k, ids) >= nth_of(store, at as int, n as int, ids));
        }
        assert forall|e: (u32, Seq<u8>)| #[trigger] kept_in(part, (span.0 as int, span.1 as int), e)
            == kept_in(edges, (span.0 as int, span.1 as int), e) by {
            broadcast use vstd::seq_lib::lemma_multiset_commutative;
            broadcast use vstd::multiset::group_multiset_axioms;
            let rest = edges.skip(n as int);
            assert(edges =~= part + rest);
            if e.0 <= span.1 && rest.to_multiset().count(e) > 0 {
                assert(rest.contains(e));
                let j = choose|j: int| 0 <= j < rest.len() && rest[j] == e;
                assert(rest[j] == edges[n + j]);
            }
        }
        assert(w * n <= w * count) by (nonlinear_arith)
            requires 0 <= w, 0 <= n <= count;
        ids.lemma_off(n as int);
        assert(ids.off(n as int) <= ids.off(count as int)) by (nonlinear_arith)
            requires n <= count;
        assert(store.owns(at as int, ids.off(n as int))) by {
            assert forall|a: nat| at <= a < at + ids.off(n as int) implies #[trigger] store.owned().dom().contains(a) by {
                assert(at <= a < at + ids.off(count as int));
            }
        }
        if w > 0 && n > 0 {
            assert(store.owns(values_at as int, w * n)) by {
                assert forall|a: nat| values_at <= a < values_at + w * n implies #[trigger] store.owned().dom().contains(a) by {
                    assert(values_at <= a < values_at + w * count);
                }
            }
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] part[k].0 == nth_of(store, at as int, k, ids) by {
            assert(part[k] == edges[k]);
        }
        assert(sink@ =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(targets(sink@) =~= Seq::<u32>::empty());
    }
    if buffer.len() != BUFFER {
        buffer.resize(BUFFER, 0);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] part[a].0 <= #[trigger] part[b].0 by {
            assert(part[a] == edges[a]);
            assert(part[b] == edges[b]);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost((0, u32::MAX as int)));
    let r = run_down(
        store,
        buffer,
        (arrays, (n, n)),
        ((width, span.0, span.1), ids),
        sink,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_whole(sink@, part, edges, (span.0 as int, span.1 as int), r matches Some(Halt::Broke(_)));
    }
    r
}

/// Hands the sink each edge of `bucket`, a hub, from `span.1` down to `span.0`, in descending
/// order of target, until it breaks; returns why it stopped, if it did.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        walkable(store, *bucket, node, model, sizes, *old(sink)),
        bucket.head_of().tier is Hub,
    ensures
        walked_down(*final(sink), store, *bucket, model, sizes, r matches Some(Halt::Broke(_))),
))]
fn hub_down<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    sizes: (usize, u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut back = Back::ending(*bucket, store, buffer, sizes.2);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let ghost sp = (sizes.1 as int, sizes.2 as int);
        let ghost all = bucket_edges(store, *bucket, model);
        lemma_ending(back, store, (node, model), buffer@, sp);
        assert forall|e: (u32, Seq<u8>)| #[trigger] sink@.to_multiset().count(e) + kept_in(back.left(store, model), sp, e)
            == kept_in(all, sp, e) by {}
        assert(targets(sink@) =~= Seq::<u32>::empty());
    }
    #[expect(clippy::while_let_loop, reason = "Verus has no while let")]
    // Bound: fuel: each step back spends one of the walk's steps.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        store.wf(),
        back.wf(store, node, model, buffer@),
        back.bucket() == *bucket,
        buffer@.len() == BUFFER,
        sizes.0 == model.size(),
        sizes.0 <= 32,
        sp == (sizes.1 as int, sizes.2 as int),
        all == bucket_edges(store, *bucket, model),
        sink.ok(),
        falling(targets(sink@)),
        forall|i: int| 0 <= i < sink@.len() ==> sp.0 <= #[trigger] sink@[i].0 <= sp.1,
        sink@.len() > 0 ==> sink@.last().0 >= back.ceiling(store),
        forall|e: (u32, Seq<u8>)| #[trigger] sink@.to_multiset().count(e) + kept_in(back.left(store, model), sp, e)
            == kept_in(all, sp, e),
    ensures
        sink.ok(),
        falling(targets(sink@)),
        forall|i: int| 0 <= i < sink@.len() ==> sp.0 <= #[trigger] sink@[i].0 <= sp.1,
        forall|e: (u32, Seq<u8>)| #[trigger] sink@.to_multiset().count(e) + kept_in(back.left(store, model), sp, e)
            == kept_in(all, sp, e),
        back.pos(store) == 0,
        sp == (sizes.1 as int, sizes.2 as int),
        all == bucket_edges(store, *bucket, model),
    decreases back.pos(store),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = back;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let Some(entry) = back.prev_entry(store, buffer) else {
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost edges = leaf_edges(store, entry, sizes.0 as int);
            let ghost log0 = sink@;
            let ghost before = buffer@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(edges),
            Ghost((back.ceiling(store), was.ceiling(store)))
        );
        let flow = leaf_down(store, buffer, entry, sizes, sink);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = ENTRY * back.cursor.leaves;
            assert(buffer@.subrange(0, n as int) =~= buffer@.subrange(0, TARGETS as int).subrange(0, n as int));
            assert(before.subrange(0, n as int) =~= before.subrange(0, TARGETS as int).subrange(0, n as int));
            broadcast use vstd::seq_lib::lemma_multiset_commutative;
            broadcast use vstd::multiset::group_multiset_axioms;
            let left = back.left(store, model);
            assert forall|e: (u32, Seq<u8>)| #[trigger] kept_in(was.left(store, model), sp, e)
                == kept_in(left, sp, e) + kept_in(edges, sp, e) by {
                assert((left + edges).to_multiset() == left.to_multiset().add(edges.to_multiset()));
            }
        }
        if let Some(stop) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                back.lemma_left_below(store, node, model, buffer@);
                lemma_stopped_down(
                    (log0, sink@),
                    (was.left(store, model), back.left(store, model), edges, all),
                    sp, back.ceiling(store), stop is Past,
                );
                bucket.lemma_model(store, node, model);
            }
            return Some(stop);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(leaf_runs(store, back.top(), model.size() as int).take(0) =~= Seq::<Seq<(u32, Seq<u8>)>>::empty());
        assert(back.left(store, model) =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {

/// Value `k` of `n`, `width` bytes each, lies within the `width * n` bytes of them all.
proof fn lemma_value_in(width: int, k: int, n: int)
    requires
        0 <= k < n <= 2048,
        0 <= width <= 32,
    ensures
        width * k + width <= width * n <= 32 * 2048,
{
    assert(width * k + width <= width * n) by (nonlinear_arith)
        requires k < n, width >= 0;
    assert(width * n <= 32 * 2048) by (nonlinear_arith)
        requires n <= 2048, width <= 32, width >= 0;
}

/// How a chunk lies: `part`'s targets and values in `bytes` (of `bytes.2` bytes each), between
/// `bounds`, its first `sorted` ascending, and `tail` naming the rest by index, sorted.
spec fn laid(part: Seq<(u32, Seq<u8>)>, bytes: (Seq<u32>, Seq<u8>, int), tail: Seq<(u32, usize)>, sorted: int, bounds: (int, int)) -> bool {
    let (words, values, width) = bytes;
    &&& forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
        == (key_of(words, k), values.subrange(width * k, width * k + width))
    &&& forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1
    &&& forall|a: int, b: int| 0 <= a <= b < sorted ==> #[trigger] part[a].0 <= #[trigger] part[b].0
    &&& forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0
    &&& forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0
    &&& forall|k: int| 0 <= k < tail.len() ==> sorted <= #[trigger] tail[k].1 < part.len() && tail[k].0 == key_of(words, tail[k].1 as int)
}

/// The edges of `part` the indices `order` name, in that order.
spec fn picked(part: Seq<(u32, Seq<u8>)>, order: Seq<usize>) -> Seq<(u32, Seq<u8>)> {
    order.map_values(|k: usize| part[k as int])
}

/// What the walk back through a chunk keeps: the edges it has passed (`gone`) and those left,
/// the first `i` of the sorted run and the first `j` of the sorted tail, are the chunk's; the
/// edges passed descend, and none left is above the last of them.
spec fn backing(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, gone: Seq<(u32, Seq<u8>)>, i: int, j: int) -> bool {
    &&& 0 <= i && 0 <= j <= tail.len()
    &&& i + tail.len() <= part.len()
    &&& (gone + part.subrange(0, i) + picked(part, named(tail, j))).to_multiset() == part.to_multiset()
    &&& falling(targets(gone))
    &&& gone.len() > 0 ==> {
        &&& (i > 0 ==> part[i - 1].0 <= gone.last().0)
        &&& (j > 0 ==> tail[j - 1].0 <= gone.last().0)
    }
}

/// How the sink stands as the walk back through a chunk goes: it holds, past `log0`, the edges
/// passed that lie within `span`, it descends within `span`, and its last edge is no lower than
/// the last passed, or than `high`, the chunk's highest target, before any is.
spec fn handing(log0: Seq<(u32, Seq<u8>)>, log: Seq<(u32, Seq<u8>)>, gone: Seq<(u32, Seq<u8>)>, span: (int, int), high: int) -> bool {
    &&& forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e)
        == log0.to_multiset().count(e) + kept_in(gone, span, e)
    &&& falling(targets(log))
    &&& forall|i: int| 0 <= i < log.len() ==> span.0 <= #[trigger] log[i].0 <= span.1
    &&& log.len() > 0 ==> log.last().0 >= if gone.len() > 0 { gone.last().0 as int } else { high }
}

/// An edge passed after `gone` keeps the sink's counts as they were, or adds it when handed.
proof fn lemma_kept_push(gone: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>), span: (int, int))
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone.push(x), span, e)
            == kept_in(gone, span, e) + if e == x && span.0 <= x.0 <= span.1 { 1nat } else { 0nat },
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
}

/// A falling sequence stays falling with an edge no higher than its last.
proof fn lemma_falling_push(log: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>))
    requires
        falling(targets(log)),
        log.len() > 0 ==> x.0 <= log.last().0,
    ensures
        falling(targets(log.push(x))),
{
    assert forall|a: int, b: int| 0 <= a <= b < log.push(x).len()
        implies #[trigger] targets(log.push(x))[a] >= #[trigger] targets(log.push(x))[b] by {
        if b == log.len() && a < b {
            assert(targets(log)[a] >= targets(log)[log.len() - 1]);
        } else if b < log.len() {
            assert(targets(log)[a] >= targets(log)[b]);
        }
    }
}

/// The edges left after the walk back stopped at `x`, none above it, keep nothing to the sink
/// above `x`, and nothing at all when `x` is below the span.
proof fn lemma_left_low(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, i: int, j: int, x: int)
    requires
        0 <= i <= part.len(),
        0 <= j <= tail.len(),
        forall|a: int, b: int| 0 <= a <= b < i ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0,
        forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0,
        i > 0 ==> part[i - 1].0 <= x,
        j > 0 ==> tail[j - 1].0 <= x,
    ensures
        forall|e: (u32, Seq<u8>)| e.0 > x ==>
            #[trigger] (part.subrange(0, i) + picked(part, named(tail, j))).to_multiset().count(e) == 0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let left = part.subrange(0, i) + picked(part, named(tail, j));
    assert forall|e: (u32, Seq<u8>)| e.0 > x implies #[trigger] left.to_multiset().count(e) == 0 by {
        if left.contains(e) {
            let p = choose|p: int| 0 <= p < left.len() && left[p] == e;
            if p < i {
                assert(part[p].0 <= part[i - 1].0);
            } else {
                let k = p - i;
                assert(named(tail, j)[k] == tail[k].1);
                assert(tail[k].0 <= tail[j - 1].0);
            }
        }
    }
}

/// A step of the walk back through a chunk, to the higher of the sorted run's last edge left
/// and the tail's, keeps what the walk keeps.
proof fn lemma_back_step(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, before: Seq<(u32, Seq<u8>)>, was: (int, int), now: (int, int), from_tail: bool)
    requires
        backing(part, tail, before, was.0, was.1),
        if from_tail {
            &&& was.1 > 0 && now == (was.0, was.1 - 1)
            &&& was.0 == 0 || tail[was.1 - 1].0 >= part[was.0 - 1].0
        } else {
            &&& was.0 > 0 && now == (was.0 - 1, was.1)
            &&& was.1 == 0 || tail[was.1 - 1].0 < part[was.0 - 1].0
        },
        forall|a: int, b: int| 0 <= a <= b < was.0 ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0,
        forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0,
    ensures
        ({
            let x = if from_tail { part[tail[now.1].1 as int] } else { part[now.0] };
            &&& backing(part, tail, before.push(x), now.0, now.1)
            &&& before.len() > 0 ==> x.0 <= before.last().0
        }),
{
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (i0, j0) = was;
    let (i, j) = now;
    let x = if from_tail { part[tail[j].1 as int] } else { part[i] };
    let gone = before.push(x);
    let left = part.subrange(0, i) + picked(part, named(tail, j));
    let left0 = part.subrange(0, i0) + picked(part, named(tail, j0));
    if from_tail {
        assert(named(tail, j0) =~= named(tail, j).push(tail[j].1));
        assert(picked(part, named(tail, j0)) =~= picked(part, named(tail, j)).push(x));
        assert(left0 =~= left.push(x));
    } else {
        assert(part.subrange(0, i0) =~= part.subrange(0, i).push(x));
        assert(left0.to_multiset() == part.subrange(0, i0).to_multiset().add(picked(part, named(tail, j)).to_multiset()));
        assert(left.to_multiset() == part.subrange(0, i).to_multiset().add(picked(part, named(tail, j)).to_multiset()));
        assert(part.subrange(0, i0).to_multiset() == part.subrange(0, i).to_multiset().insert(x));
        assert(left0.to_multiset() =~= left.to_multiset().insert(x));
    }
    assert(left0.to_multiset() == left.to_multiset().insert(x));
    assert(before + left0 =~= (before + part.subrange(0, i0)) + picked(part, named(tail, j0)));
    assert(gone + left =~= (gone + part.subrange(0, i)) + picked(part, named(tail, j)));
    assert((gone + left).to_multiset() == gone.to_multiset().add(left.to_multiset()));
    assert((before + left0).to_multiset() == before.to_multiset().add(left0.to_multiset()));
    assert(gone.to_multiset() == before.to_multiset().insert(x));
    assert((gone + left).to_multiset() == (before + left0).to_multiset());
    if before.len() > 0 {
        if from_tail {
            assert(tail[j].0 <= before.last().0);
        } else {
            assert(part[i].0 <= before.last().0);
        }
    }
    lemma_falling_push(before, x);
    if i > 0 {
        if !from_tail {
            assert(part[i - 1].0 <= part[i].0);
        }
        assert(part[i - 1].0 <= x.0);
    }
    if j > 0 {
        if from_tail {
            assert(tail[j - 1].0 <= tail[j].0);
        }
        assert(tail[j - 1].0 <= x.0);
    }
}

/// The sink stands as the walk back keeps it after the walk passes `x`, handing it out or not.
proof fn lemma_handing_step(log0: Seq<(u32, Seq<u8>)>, log: Seq<(u32, Seq<u8>)>, gone: Seq<(u32, Seq<u8>)>, x: (u32, Seq<u8>), span: (int, int), high: int, handed: bool)
    requires
        handing(log0, log, gone, span, high),
        gone.len() > 0 ==> x.0 <= gone.last().0,
        gone.len() == 0 ==> x.0 <= high,
        handed <==> span.0 <= x.0 <= span.1,
    ensures
        handing(log0, if handed { log.push(x) } else { log }, gone.push(x), span, high),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_kept_push(gone, x, span);
    if handed {
        lemma_falling_push(log, x);
        assert forall|i: int| 0 <= i < log.push(x).len() implies span.0 <= #[trigger] log.push(x)[i].0 <= span.1 by {
            if i < log.len() {
                assert(log.push(x)[i] == log[i]);
            }
        }
    }
}

/// What the walk back has passed of a chunk once it passed `t` keeps to the sink no more than
/// the whole chunk does, and as much above `t`.
proof fn lemma_left_out(part: Seq<(u32, Seq<u8>)>, tail: Seq<(u32, usize)>, gone: Seq<(u32, Seq<u8>)>, i: int, j: int, t: int, span: (int, int))
    requires
        backing(part, tail, gone, i, j),
        gone.len() > 0 && gone.last().0 == t,
        forall|a: int, b: int| 0 <= a <= b < i ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0,
        forall|k: int| 0 <= k < tail.len() ==> 0 <= #[trigger] tail[k].1 < part.len() && tail[k].0 == part[tail[k].1 as int].0,
    ensures
        forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone, span, e) <= kept_in(part, span, e)
            && (e.0 > t ==> kept_in(gone, span, e) == kept_in(part, span, e)),
{
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_left_low(part, tail, i, j, t);
    let left = part.subrange(0, i) + picked(part, named(tail, j));
    assert(gone + left =~= gone + part.subrange(0, i) + picked(part, named(tail, j)));
    assert((gone + left).to_multiset() == gone.to_multiset().add(left.to_multiset()));
    assert forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone, span, e) <= kept_in(part, span, e)
        && (e.0 > t ==> kept_in(gone, span, e) == kept_in(part, span, e)) by {
        assert(part.to_multiset().count(e) == gone.to_multiset().count(e) + left.to_multiset().count(e));
    }
}

/// The walk back through a chunk starts as it keeps: with nothing passed, the whole sorted run
/// left and the whole tail, named by the chunk's indices past the run, and sorted aside.
proof fn lemma_walk_start(part: Seq<(u32, Seq<u8>)>, words: Seq<u32>, run: (int, int), tail0: Seq<(u32, usize)>, tail: Seq<(u32, usize)>)
    requires
        0 <= run.0 <= run.1 == part.len() <= usize::MAX,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k].0 == key_of(words, k),
        ascending(words, 0, run.0),
        tail0 == Seq::new((run.1 - run.0) as nat, |j: int| (key_of(words, run.0 + j), (run.0 + j) as usize)),
        tail.to_multiset() == tail0.to_multiset(),
    ensures
        tail.len() == run.1 - run.0,
        forall|k: int| 0 <= k < tail.len() ==> run.0 <= #[trigger] tail[k].1 < run.1 && tail[k].0 == key_of(words, tail[k].1 as int),
        (part.subrange(0, run.0) + picked(part, named(tail, tail.len() as int))).to_multiset() == part.to_multiset(),
        forall|a: int, b: int| 0 <= a <= b < run.0 ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    let (sorted, n) = run;
    lemma_tail_named(words, run, tail0, tail);
    let all = named(tail, tail.len() as int);
    assert(picked(part, indices(sorted, n)) =~= part.subrange(sorted, n));
    lemma_map_multiset(all, indices(sorted, n), |k: usize| part[k as int]);
    assert(picked(part, all) =~= all.map_values(|k: usize| part[k as int]));
    assert(picked(part, indices(sorted, n)) =~= indices(sorted, n).map_values(|k: usize| part[k as int]));
    assert(part.subrange(0, sorted) + part.subrange(sorted, n) =~= part);
    assert((part.subrange(0, sorted) + picked(part, all)).to_multiset()
        == part.subrange(0, sorted).to_multiset().add(part.subrange(sorted, n).to_multiset()));
    assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] part[a].0 <= #[trigger] part[b].0 by {
        assert(key_of(words, a) <= key_of(words, b));
    }
}

} // verus!

/// The targets `run.0..run.1` of `words`, each with its index, sorted by target in `room`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        run.0 <= run.1 <= words@.len(),
        run.1 - run.0 <= TAIL_ROOM,
    ensures
        r@.len() == run.1 - run.0,
        r@.to_multiset() == Seq::new((run.1 - run.0) as nat, |j: int| (key_of(words@, run.0 + j), (run.0 + j) as usize)).to_multiset(),
        by_target(r@, 0, r@.len() as int),
))]
fn gathered<'r>(
    words: Targets<'_>,
    run: (usize, usize),
    room: &'r mut [(u32, usize); TAIL_ROOM],
) -> &'r [(u32, usize)] {
    let mut spare = [(0_u32, 0_usize); TAIL_ROOM];
    let (tail, _) = room.split_at_mut(run.1 - run.0);
    merge::gather_tail(words, run, tail);
    merge::sort_tail(tail, &mut spare);
    tail
}

/// The next edge back from `at`: the higher of the sorted run's last one before `at.0` and the
/// tail's before `at.1`, the tail's on a tie. Returns its index in `words`, where the walk
/// stands after it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at.0 > 0 || at.1 > 0,
        at.1 <= tail@.len(),
        at.0 <= words@.len(),
    ensures
        (at.1 > 0 && (at.0 == 0 || tail@[at.1 - 1].0 >= key_of(words@, at.0 - 1)))
            ==> r.1 == (at.0, (at.1 - 1) as usize) && r.0 == tail@[at.1 - 1].1,
        !(at.1 > 0 && (at.0 == 0 || tail@[at.1 - 1].0 >= key_of(words@, at.0 - 1)))
            ==> r.1 == ((at.0 - 1) as usize, at.1) && r.0 == at.0 - 1,
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
// Inlined, the walk keeps its two indices in registers: 4.1 to 3.2 ns per edge on 64 edges.
#[inline]
fn back_from(
    words: Targets<'_>,
    tail: &[(u32, usize)],
    at: (usize, usize),
) -> (usize, (usize, usize)) {
    let (i, j) = at;
    if j > 0 && (i == 0 || tail[j - 1].0 >= words.key(i - 1)) {
        (tail[j - 1].1, (i, j - 1))
    } else {
        (i - 1, (i - 1, j))
    }
}

/// Calls the sink with each of a chunk's edges from `span.1` down to `span.0`, in descending
/// order of target, until it breaks or comes to one below `span.0`: those of `part`, whose
/// targets `words` and values `values` (of `width` bytes each) hold, the first `n_sorted.1` of
/// them ascending, and which lie between `bounds`, after those the sink holds, none below
/// `bounds.1`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        words@.len() == part.len(),
        values@.len() == sizes.0 * part.len(),
        part.len() <= 2048,
        sizes.0 <= 32,
        n_sorted.0 == part.len(),
        n_sorted.1 <= n_sorted.0,
        n_sorted.0 - n_sorted.1 <= TAIL_ROOM,
        forall|k: int| 0 <= k < part.len() ==> #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(sizes.0 * k, sizes.0 * k + sizes.0)),
        ascending(words@, 0, n_sorted.1 as int),
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        old(sink).ok(),
        falling(targets(old(sink)@)),
        forall|i: int| 0 <= i < old(sink)@.len() ==> sizes.1 <= #[trigger] old(sink)@[i].0 <= sizes.2,
        old(sink)@.len() > 0 ==> old(sink)@.last().0 >= bounds.1,
    ensures
        final(sink).ok(),
        falling(targets(final(sink)@)),
        forall|i: int| 0 <= i < final(sink)@.len() ==> sizes.1 <= #[trigger] final(sink)@[i].0 <= sizes.2,
        final(sink)@.len() > 0 ==> final(sink)@.last().0 >= bounds.0,
        !(r matches Some(Halt::Broke(_))) ==> forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            == old(sink)@.to_multiset().count(e) + kept_in(part, (sizes.1 as int, sizes.2 as int), e),
        r matches Some(Halt::Past) ==> bounds.0 < sizes.1,
        r matches Some(Halt::Broke(_)) ==> final(sink)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            <= old(sink)@.to_multiset().count(e) + kept_in(part, (sizes.1 as int, sizes.2 as int), e)
            && (e.0 > final(sink)@.last().0 ==> final(sink)@.to_multiset().count(e)
                == old(sink)@.to_multiset().count(e) + kept_in(part, (sizes.1 as int, sizes.2 as int), e)),
))]
pub(super) fn emit_down<B, S: Until<B>>(
    words: Targets<'_>,
    values: &[u8],
    n_sorted: (usize, usize),
    sizes: (usize, u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    let (n, sorted) = n_sorted;
    // A run with no tail, as an array's always is, skips zeroing the room for one.
    let mut room;
    let tail: &[(u32, usize)] = if sorted == n {
        &[]
    } else {
        room = [(0_u32, 0_usize); TAIL_ROOM];
        gathered(words, (sorted, n), &mut room)
    };
    let mut i = sorted;
    let mut j = tail.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost sp = (sizes.1 as int, sizes.2 as int);
        let ghost log0 = sink@;
        let ghost mut gone: Seq<(u32, Seq<u8>)> = Seq::empty();
        let ghost tail0 = Seq::new((n - sorted) as nat, |j: int| (key_of(words@, sorted + j), (sorted + j) as usize));
        assert(sorted == n ==> tail@ =~= tail0);
        lemma_walk_start(part, words@, (sorted as int, n as int), tail0, tail@);
        assert forall|e: (u32, Seq<u8>)| #[trigger] kept_in(gone, sp, e) == 0 by {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            broadcast use vstd::multiset::group_multiset_axioms;
        }
        assert(gone + part.subrange(0, sorted as int) + picked(part, named(tail@, j as int))
            =~= part.subrange(0, sorted as int) + picked(part, named(tail@, j as int)));
    }
    // Bound: slice: the sorted run and the tail lie in `words` and `tail`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        backing(part, tail@, gone, i as int, j as int),
        handing(log0, sink@, gone, sp, bounds.1),
        sink@.len() > 0 ==> sink@.last().0 >= bounds.0,
        forall|p: int| 0 <= p < gone.len() ==> bounds.0 <= #[trigger] gone[p].0 <= bounds.1,
        bounds.0 <= bounds.1,
        sink.ok(),
        log0 == old(sink)@,
        sp == (sizes.1 as int, sizes.2 as int),
        i <= sorted <= n && j <= tail@.len() && tail@.len() == n - sorted,
        words@.len() == part.len() && values@.len() == sizes.0 * part.len() && sizes.0 <= 32 && n == part.len() <= 2048,
        laid(part, (words@, values@, sizes.0 as int), tail@, sorted as int, bounds),
    decreases i + j,
    ))]
    while i > 0 || j > 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (i0, j0) = (i as int, j as int);
        }
        let (k, at) = back_from(words, tail, (i, j));
        i = at.0;
        j = at.1;
        let target = words.key(k);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost from_tail = (j as int) < j0;
            let ghost x = part[k as int];
            let ghost before = gone;
            assert(x.0 == target);
            assert(i0 > 0 ==> part[i0 - 1].0 == key_of(words@, i0 - 1));
            lemma_back_step(part, tail@, before, (i0, j0), (i as int, j as int), from_tail);
            if before.len() == 0 {
                assert(x.0 <= bounds.1);
            }
            lemma_handing_step(log0, sink@, before, x, sp, bounds.1, sp.0 <= x.0 <= sp.1);
            gone = gone.push(x);
            assert(k < n);
        }
        if target > sizes.2 {
            continue;
        }
        if target < sizes.1 {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_left_out(part, tail@, gone, i as int, j as int, target as int, sp);
            }
            return Some(Halt::Past);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_value_in(sizes.0 as int, k as int, n as int);
            assert(window(values@, (sizes.0 * k) as int, sizes.0 as int) == part[k as int].1);
        }
        let value = le::slice(values, sizes.0 * k, sizes.0);
        let flow = sink.meet(NodeId::new(target), value);
        if let ControlFlow::Break(stop) = flow {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_left_out(part, tail@, gone, i as int, j as int, target as int, sp);
            }
            return Some(Halt::Broke(stop));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(part.subrange(0, 0) + picked(part, named(tail@, 0)) =~= Seq::<(u32, Seq<u8>)>::empty());
        assert(gone + Seq::<(u32, Seq<u8>)>::empty() =~= gone);
    }
    None
}

/// Calls the sink with each of the hub leaf `entry`'s edges from `span.1` down to `span.0`, in
/// descending order of target, until it breaks or comes to one below `span.0`: those of `part`,
/// whose sorted ones ascend and whose targets lie between `bounds`, after those the sink holds,
/// none below `bounds.1`. The edges are walked where they lie when the memory lends them, and
/// read into the buffer's chunk area otherwise.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        store.wf(),
        leaf_ok(store, entry, sizes.0 as int),
        part == leaf_edges(store, entry, sizes.0 as int),
        entry.sorted + entry.tail == part.len(),
        forall|a: int, b: int| 0 <= a <= b < entry.sorted ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        old(buffer)@.len() == BUFFER,
        sizes.0 <= 32,
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        old(sink).ok(),
        falling(targets(old(sink)@)),
        forall|i: int| 0 <= i < old(sink)@.len() ==> sizes.1 <= #[trigger] old(sink)@[i].0 <= sizes.2,
        old(sink)@.len() > 0 ==> old(sink)@.last().0 >= bounds.1,
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
        final(sink).ok(),
        falling(targets(final(sink)@)),
        forall|i: int| 0 <= i < final(sink)@.len() ==> sizes.1 <= #[trigger] final(sink)@[i].0 <= sizes.2,
        final(sink)@.len() > 0 ==> final(sink)@.last().0 >= bounds.0,
        !(r matches Some(Halt::Broke(_))) ==> forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            == old(sink)@.to_multiset().count(e) + kept_in(part, (sizes.1 as int, sizes.2 as int), e),
        r matches Some(Halt::Past) ==> bounds.0 < sizes.1,
        r matches Some(Halt::Broke(_)) ==> final(sink)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            <= old(sink)@.to_multiset().count(e) + kept_in(part, (sizes.1 as int, sizes.2 as int), e)
            && (e.0 > final(sink)@.last().0 ==> final(sink)@.to_multiset().count(e)
                == old(sink)@.to_multiset().count(e) + kept_in(part, (sizes.1 as int, sizes.2 as int), e)),
))]
pub(super) fn leaf_down<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    entry: Entry,
    sizes: (usize, u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    let width = sizes.0;
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        lemma_leaf_arrays(store, entry, w);
        lemma_leaf(w, entry.sorted + entry.tail, entry.ids);
    }
    let n = index(entry.len());
    let arrays = (entry.leaf, hub::value_at(entry.run(), 0, width));
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost(bounds));
    run_down(
        store,
        buffer,
        (arrays, (n, index(entry.sorted))),
        (sizes, entry.ids),
        sink,
    )
}

/// [`leaf_down`] for the run of `n_sorted.0` edges at `arrays`, the first `n_sorted.1` of them
/// ascending: a hub leaf's, or the start of an array's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(part): Ghost<Seq<(u32, Seq<u8>)>>, Ghost(bounds): Ghost<(int, int)>
    requires
        store.wf(),
        arrays_wf(store, run.0, run.1.0 as int, read.0.0 as int, read.1),
        read.1.off(run.1.0 as int) <= PAGE,
        part == run_edges(store, run.0, run.1.0 as int, read.0.0 as int, read.1),
        run.1.0 <= 2048,
        run.1.1 <= run.1.0,
        run.1.0 - run.1.1 <= TAIL_ROOM,
        read.0.0 * run.1.0 <= PAGE,
        forall|a: int, b: int| 0 <= a <= b < run.1.1 ==> #[trigger] part[a].0 <= #[trigger] part[b].0,
        old(buffer)@.len() == BUFFER,
        read.0.0 <= 32,
        forall|k: int| 0 <= k < part.len() ==> bounds.0 <= #[trigger] part[k].0 <= bounds.1,
        bounds.0 <= bounds.1,
        old(sink).ok(),
        falling(targets(old(sink)@)),
        forall|i: int| 0 <= i < old(sink)@.len() ==> read.0.1 <= #[trigger] old(sink)@[i].0 <= read.0.2,
        old(sink)@.len() > 0 ==> old(sink)@.last().0 >= bounds.1,
    ensures
        final(buffer)@.len() == BUFFER,
        final(buffer)@.subrange(0, TARGETS as int) == old(buffer)@.subrange(0, TARGETS as int),
        final(sink).ok(),
        falling(targets(final(sink)@)),
        forall|i: int| 0 <= i < final(sink)@.len() ==> read.0.1 <= #[trigger] final(sink)@[i].0 <= read.0.2,
        final(sink)@.len() > 0 ==> final(sink)@.last().0 >= bounds.0,
        !(r matches Some(Halt::Broke(_))) ==> forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            == old(sink)@.to_multiset().count(e) + kept_in(part, (read.0.1 as int, read.0.2 as int), e),
        r matches Some(Halt::Past) ==> bounds.0 < read.0.1,
        r matches Some(Halt::Broke(_)) ==> final(sink)@.len() > 0 && forall|e: (u32, Seq<u8>)| #[trigger] final(sink)@.to_multiset().count(e)
            <= old(sink)@.to_multiset().count(e) + kept_in(part, (read.0.1 as int, read.0.2 as int), e)
            && (e.0 > final(sink)@.last().0 ==> final(sink)@.to_multiset().count(e)
                == old(sink)@.to_multiset().count(e) + kept_in(part, (read.0.1 as int, read.0.2 as int), e)),
))]
pub(super) fn run_down<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    run: ((u64, u64), (usize, usize)),
    read: ((usize, u32, u32), Ids),
    sink: &mut S,
) -> Option<Halt<B>> {
    let (sizes, ids) = read;
    let (width, span) = (sizes.0, (sizes.1, sizes.2));
    let (arrays, n_sorted) = run;
    let (n, sorted) = n_sorted;
    if let Some((words, values)) = lent(store, arrays, n, width, ids) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_lent_pairs(store, arrays, n as int, width as int, words.spelled(), values@, ids);
            assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
                assert(part[a].0 == key_of(words@, a));
                assert(part[b].0 == key_of(words@, b));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(part), Ghost(bounds));
        let r = emit_down(words, values, (n, sorted), (width, span.0, span.1), sink);
        return r;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(n * width == width * n) by (nonlinear_arith);
        if width == 0 {
            assert(width * n == 0) by (nonlinear_arith)
                requires width == 0;
        }
    }
    read_run(store, (arrays, ids), n, Values::Read(width), buffer);
    #[cfg(verus_keep_ghost)]
    proof! {
        let whole = Values::Read(width);
        assert(whole.wide(width as int));
        lemma_run_read(store, buffer@, arrays, arrays.1, n as int, width as int, whole, ids);
        lemma_chunk(buffer@, n as int, ids);
    }
    let words = Targets::within(buffer.as_slice(), TARGETS, n, ids);
    let values = le::slice(buffer.as_slice(), VALUES, n * width);
    #[cfg(verus_keep_ghost)]
    proof! {
        let (w, buf) = (width as int, buffer@);
        assert forall|k: int| 0 <= k < n implies #[trigger] part[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            assert(target_at(buf, k, ids) == part[k].0);
            assert(words@[k] == chunk_targets(buf, n as int, ids)[k]);
            assert(w * k + w <= w * n && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(value_at(buf, k, w) == part[k].1);
            assert(values@.subrange(w * k, w * k + w) =~= buf.subrange(VALUES + w * k, VALUES + w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < sorted implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(part[a].0 == key_of(words@, a));
            assert(part[b].0 == key_of(words@, b));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(part), Ghost(bounds));
    emit_down(words, values, (n, sorted), (width, span.0, span.1), sink)
}
