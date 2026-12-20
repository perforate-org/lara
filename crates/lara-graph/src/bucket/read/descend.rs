//! Reading a bucket's edges in descending order of target, from a target down.

mod back;
mod chunk;
mod leaf;

use super::BUFFER;
use super::ascend::{Halt, Quick};
#[cfg(verus_keep_ghost)]
use super::ascend::{kept_in, lemma_runs_above};
use super::sink::Until;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::bucket::merge::{key_of, lemma_key_of};
#[cfg(verus_keep_ghost)]
use crate::bucket::model::lemma_values_wide;
#[cfg(verus_keep_ghost)]
use crate::bucket::run::lemma_sorted_run;
use crate::bucket::search::search;
use crate::bucket::{Bucket, Tier, array, index};
use crate::store::memory::Memory;
use crate::store::{Store, le};
use alloc::vec::Vec;
use back::Back;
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
/// them, each as often as `es` does, or, when the walk was stopped, none more often, and those
/// above the last one's target as often.
pub(crate) open spec fn falling_within(log: Seq<(u32, Seq<u8>)>, es: Seq<(u32, Seq<u8>)>, span: (int, int), stopped: bool) -> bool {
    &&& falling(targets(log))
    &&& forall|i: int| 0 <= i < log.len() ==> span.0 <= #[trigger] log[i].0 <= span.1
    &&& if stopped {
        &&& log.len() > 0
        &&& forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) <= kept_in(es, span, e)
            && (e.0 > log.last().0 ==> log.to_multiset().count(e) == kept_in(es, span, e))
    } else {
        forall|e: (u32, Seq<u8>)| #[trigger] log.to_multiset().count(e) == kept_in(es, span, e)
    }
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

/// Hands the sink each edge of `bucket`, unless it is inline, from `span.1` down to `span.0`,
/// in descending order of target, until it breaks; returns why it stopped, if it did.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<int>, Ghost(model): Ghost<Width>
    requires
        store.wf(),
        bucket.ok(store, node, model),
        !bucket.head_of().is_inline(),
        width == model.size(),
        span.0 <= span.1,
        old(sink).ok(),
        old(sink)@.len() == 0,
    ensures
        final(sink).ok(),
        falling_within(final(sink)@, bucket.edges_in(store, model), (span.0 as int, span.1 as int),
            r matches Some(Halt::Broke(_))),
))]
pub(crate) fn visit_descending<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.head_of().lemma_tier_inline();
    }
    if let Tier::Array { .. } = bucket.head.tier {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(model));
        let r = array_down(bucket, store, buffer, width, span, sink);
        return r;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    hub_down(bucket, store, buffer, width, span, sink)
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
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn inline_down<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Quick<B> {
    let Tier::Inline { count, data } = bucket.head.tier else {
        #[cfg(verus_keep_ghost)]
        proof! {
            bucket.head_of().lemma_tier_inline();
        }
        return Quick::Elsewhere;
    };
    let n = usize::from(count);
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
        lemma_values_wide(store, node, *bucket, model);
    }
    let at = bucket.slot().cap_bytes(width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost slot = bucket.place_of().slot_of();
        let ghost w = width as int;
        bucket.head_of().lemma_inline(slot, model);
        slot.lemma_room(n as int, w);
        let ghost edges = bucket.edges_of(model);
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
        assert(n * w == w * n) by (nonlinear_arith);
    }
    let words = le::slice(&data, 0, n * 4);
    let values = le::slice(&data, at, n * width);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(edges.len() == n);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            lemma_key_of(words@, k);
            assert(words@.subrange(4 * k, 4 * k + 4) =~= data@.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4));
            assert(w * k + w <= n * w && 0 <= w * k) by (nonlinear_arith)
                requires 0 <= k < n, 0 <= w;
            assert(values@.subrange(w * k, w * k + w)
                =~= data@.subrange(at as int, at + n * w).subrange(w * k, w * k + w));
        }
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] key_of(words@, a) <= #[trigger] key_of(words@, b) by {
            assert(edges[a].0 <= edges[b].0);
        }
        assert(targets(sink@) =~= Seq::<u32>::empty());
        assert(sink@ =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(edges), Ghost((0, u32::MAX as int)));
    let r = chunk::emit_down(words, values, (n, n), width, span, sink);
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
        bucket.place_of().slot_of() == crate::bucket::Slot::Fit(shape.0),
        bucket.head_of().written(crate::bucket::Slot::Fit(shape.0), bytes@),
        bucket.head_of().is_inline(),
        shape.1 == bucket.head_of().count_spec(),
        width == model.size(),
        span.0 <= span.1,
        old(sink).ok(),
        old(sink)@.len() == 0,
    ensures
        final(sink).ok(),
        falling_within(final(sink)@, bucket.edges_in(store, model), (span.0 as int, span.1 as int),
            r matches Some(Halt::Broke(_))),
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the proofs read the store")
)]
pub(crate) fn head_down<M: Memory, B, S: Until<B>>(
    store: &Store<M>,
    bytes: &[u8; crate::bucket::FULL],
    shape: (u8, usize),
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_head_bytes(store, node, bucket, model, bytes@, shape.0);
    }
    let count = shape.1;
    let at = 3 + crate::bucket::Slot::Fit(shape.0).cap_bytes(width);
    let words = le::slice(bytes, 3, count * 4);
    let values = le::slice(bytes, at, count * width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (n, w) = (count as int, width as int);
        let ghost edges = bucket.edges_in(store, model);
        assert(n * w <= 20) by (nonlinear_arith)
            requires n * (4 + w) <= 20, 0 <= w;
        assert(words@.len() == 4 * n);
        assert(values@.len() == n * w);
        assert(n * w == w * n) by (nonlinear_arith);
        assert forall|k: int| 0 <= k < n implies #[trigger] edges[k]
            == (key_of(words@, k), values@.subrange(w * k, w * k + w)) by {
            lemma_key_of(words@, k);
            assert(words@.subrange(4 * k, 4 * k + 4) =~= window(bytes@, 3 + 4 * k, 4));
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
    let r = chunk::emit_down(words, values, (count, count), width, span, sink);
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
        store.wf(),
        bucket.ok(store, node, model),
        bucket.head_of().tier is Array,
        width == model.size(),
        span.0 <= span.1,
        old(sink).ok(),
        old(sink)@.len() == 0,
    ensures
        final(sink).ok(),
        falling_within(final(sink)@, bucket.edges_in(store, model), (span.0 as int, span.1 as int),
            r matches Some(Halt::Broke(_))),
))]
fn array_down<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    let Tier::Array { count, class, at } = bucket.head.tier else {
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
    let values_at = array::values_of(class, at, width);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost arrays = arrays_of(bucket.head_of(), w);
        lemma_sorted_run(store, arrays, count as int, w);
        assert(arrays == (at, values_at));
        assert(edges == run_edges(store, arrays, count as int, w));
    }
    let s = search(store, at, u32::from(count), span.1);
    let n = index(s);
    let arrays = (at, values_at);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost part = run_edges(store, arrays, n as int, w);
        assert(part =~= edges.take(n as int));
        assert forall|k: int| n <= k < count implies #[trigger] edges[k].0 > span.1 by {
            assert(word_of(store, at + 4 * k) >= word_of(store, at + 4 * n));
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
        assert(store.owns(at as int, 4 * n)) by {
            assert forall|a: nat| at <= a < at + 4 * n implies #[trigger] store.owned().dom().contains(a) by {
                assert(at <= a < at + 4 * count);
            }
        }
        if w > 0 && n > 0 {
            assert(store.owns(values_at as int, w * n)) by {
                assert forall|a: nat| values_at <= a < values_at + w * n implies #[trigger] store.owned().dom().contains(a) by {
                    assert(values_at <= a < values_at + w * count);
                }
            }
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] part[k].0 == word_of(store, at + 4 * k) by {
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
    let r = leaf::run_down(store, buffer, arrays, (n, n), width, span, sink);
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
        store.wf(),
        bucket.ok(store, node, model),
        bucket.head_of().tier is Hub,
        width == model.size(),
        span.0 <= span.1,
        old(sink).ok(),
        old(sink)@.len() == 0,
    ensures
        final(sink).ok(),
        falling_within(final(sink)@, bucket.edges_in(store, model), (span.0 as int, span.1 as int),
            r matches Some(Halt::Broke(_))),
))]
fn hub_down<M: Memory, B, S: Until<B>>(
    bucket: &Bucket,
    store: &Store<M>,
    buffer: &mut Vec<u8>,
    width: usize,
    span: (u32, u32),
    sink: &mut S,
) -> Option<Halt<B>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        bucket.lemma_model(store, node, model);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(node), Ghost(model));
    let mut back = Back::ending(*bucket, store, buffer, span.1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        let ghost sp = (span.0 as int, span.1 as int);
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
        width == model.size(),
        width <= 16,
        sp == (span.0 as int, span.1 as int),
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
        sp == (span.0 as int, span.1 as int),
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
            let ghost edges = leaf_edges(store, entry, width as int);
            let ghost log0 = sink@;
            let ghost before = buffer@;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost(edges),
            Ghost((back.ceiling(store), was.ceiling(store)))
        );
        let flow = leaf::leaf_down(store, buffer, entry, width, span, sink);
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
