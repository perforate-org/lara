//! Inline buckets: the edges in the head itself.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): inserting into an inline bucket with room keeps its
//! edges ascending and adds the edge to their multiset; removing, reading and writing a value
//! act on the edge at that index; every one writes the head back to its place and nothing else.

#[cfg(verus_keep_ghost)]
use super::array::{array_edges, array_ok, extent_set, lemma_laid_out, lemma_moved_in, room_of};
#[cfg(verus_keep_ghost)]
use super::head::FULL;
#[cfg(verus_keep_ghost)]
use super::head::moved_data;
#[cfg(verus_keep_ghost)]
use super::model::{
    bucket_ok, bucket_set, lemma_changed_in, lemma_changed_sits, lemma_saved_in, took_edge,
};
use super::run::Stop;
use super::{Bucket, Head, Slot, Tier, Want, array, index};
#[cfg(verus_keep_ghost)]
use super::{
    Held, Place, changed, in_place, lemma_changed, lemma_saved_apart, lemma_sorted_insert, pairs,
    saved, sits, sorted,
};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
use crate::store::ids::{Ids, Targets};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::placed;
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{NODE_RECORD, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of an inline bucket's data.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DATA: usize = 20;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {crate::bucket::lemma_fitted, crate::bucket::head::lemma_least};

/// `width * k + width` is `width * (k + 1)`, and below `width * n` when `k < n`.
proof fn lemma_stride(width: int, k: int, n: int)
    requires
        0 <= width,
        0 <= k,
    ensures
        width * k + width == width * (k + 1),
        k < n ==> width * k + width <= width * n,
        k <= n ==> width * k <= width * n,
        0 <= width * k,
{
    assert(width * k + width == width * (k + 1)) by (nonlinear_arith);
    assert(k < n ==> width * (k + 1) <= width * n) by (nonlinear_arith)
        requires 0 <= width;
    assert(k <= n ==> width * k <= width * n) by (nonlinear_arith)
        requires 0 <= width;
    assert(0 <= width * k) by (nonlinear_arith)
        requires 0 <= width, 0 <= k;
}

/// Edges with `edge` inserted at `at`: their targets and values with its own inserted there.
proof fn lemma_pairs_insert(targets: Seq<u32>, values: Seq<u8>, width: int, at: int, edge: (u32, Seq<u8>))
    requires
        0 <= width,
        values.len() == width * targets.len(),
        0 <= at <= targets.len(),
        edge.1.len() == width,
    ensures
        pairs(
            targets.insert(at, edge.0),
            values.subrange(0, width * at) + edge.1 + values.subrange(width * at, values.len() as int),
            width,
        ) == pairs(targets, values, width).insert(at, edge),
{
    let n = targets.len() as int;
    let t = targets.insert(at, edge.0);
    let v = values.subrange(0, width * at) + edge.1 + values.subrange(width * at, values.len() as int);
    let (after, before) = (pairs(t, v, width), pairs(targets, values, width));
    lemma_stride(width, at, n);
    assert(t.len() == n + 1);
    assert forall|k: int| 0 <= k <= n implies #[trigger] after[k] == before.insert(at, edge)[k] by {
        lemma_stride(width, k, n + 1);
        if k < at {
            lemma_stride(width, k, at);
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * k, width * k + width));
        } else if k == at {
            assert(v.subrange(width * k, width * k + width) =~= edge.1);
        } else {
            lemma_stride(width, k - 1, n);
            lemma_stride(width, at, k - 1);
            assert(width * k == width * (k - 1) + width);
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * (k - 1), width * (k - 1) + width));
        }
    }
    assert(after =~= before.insert(at, edge));
}

/// Edges with the one at `at` removed: their targets and values with its own removed.
proof fn lemma_pairs_remove(targets: Seq<u32>, values: Seq<u8>, width: int, at: int)
    requires
        0 <= width,
        values.len() == width * targets.len(),
        0 <= at < targets.len(),
    ensures
        pairs(
            targets.remove(at),
            values.subrange(0, width * at) + values.subrange(width * at + width, values.len() as int),
            width,
        ) == pairs(targets, values, width).remove(at),
{
    let n = targets.len() as int;
    let t = targets.remove(at);
    let v = values.subrange(0, width * at) + values.subrange(width * at + width, values.len() as int);
    let (after, before) = (pairs(t, v, width), pairs(targets, values, width));
    lemma_stride(width, at, n);
    assert(t.len() == n - 1);
    assert forall|k: int| 0 <= k < n - 1 implies #[trigger] after[k] == before.remove(at)[k] by {
        lemma_stride(width, k, n - 1);
        if k < at {
            lemma_stride(width, k, at);
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * k, width * k + width));
        } else {
            lemma_stride(width, k + 1, n);
            lemma_stride(width, at, k);
            assert(width * (k + 1) == width * k + width);
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * (k + 1), width * (k + 1) + width));
        }
    }
    assert(after =~= before.remove(at));
}

/// Edges with the value at `at` replaced: their values with that one replaced.
proof fn lemma_pairs_update(targets: Seq<u32>, values: Seq<u8>, width: int, at: int, value: Seq<u8>)
    requires
        0 <= width,
        values.len() == width * targets.len(),
        0 <= at < targets.len(),
        value.len() == width,
    ensures
        pairs(
            targets,
            values.subrange(0, width * at) + value + values.subrange(width * at + width, values.len() as int),
            width,
        ) == pairs(targets, values, width).update(at, (pairs(targets, values, width)[at].0, value)),
{
    let n = targets.len() as int;
    let v = values.subrange(0, width * at) + value + values.subrange(width * at + width, values.len() as int);
    let before = pairs(targets, values, width);
    let after = pairs(targets, v, width);
    lemma_stride(width, at, n);
    assert forall|k: int| 0 <= k < n implies #[trigger] after[k] == before.update(at, (before[at].0, value))[k] by {
        lemma_stride(width, k, n);
        if k < at {
            lemma_stride(width, k, at);
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * k, width * k + width));
        } else if k == at {
            assert(v.subrange(width * k, width * k + width) =~= value);
        } else {
            lemma_stride(width, at + 1, k);
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * k, width * k + width));
        }
    }
    assert(after =~= before.update(at, (before[at].0, value)));
}

/// The bytes of an inline bucket's data with a target, then a value, written into their places.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_inserted(d: Seq<u8>, targets: Seq<u8>, out: Seq<u8>, spot: (int, int, int), ids: Ids, target: u32, value: Seq<u8>)
    requires
        ids.holds(target),
        ({
            let (n, at, v) = spot;
            let w = value.len() as int;
            &&& d.len() == DATA
            &&& 0 <= at <= n
            &&& ids.off(n + 1) <= v
            &&& v + (n + 1) * w <= DATA
            &&& (n + 1) * w == n * w + w
            &&& at * w <= n * w
            &&& targets == put2(d, ids.off(at), ids.spelled(target), d.subrange(ids.off(at), ids.off(n)))
            &&& out == if w > 0 {
                put2(targets, v + at * w, value, d.subrange(v + at * w, v + n * w))
            } else {
                targets
            }
        }),
    ensures
        ({
            let (n, at, v) = spot;
            let w = value.len() as int;
            &&& ids.all(out.subrange(0, ids.off(n + 1))) == ids.all(d.subrange(0, ids.off(n))).insert(at, target)
            &&& out.subrange(v, v + (n + 1) * w) == d.subrange(v, v + at * w) + value + d.subrange(v + at * w, v + n * w)
            &&& forall|i: int| v + (n + 1) * w <= i < DATA ==> out[i] == d[i]
        }),
{
    let (n, at, v) = spot;
    let w = value.len() as int;
    ids.lemma_spelled();
    let word = ids.spelled(target);
    let tc = d.subrange(ids.off(at), ids.off(n));
    let vc = d.subrange(v + at * w, v + n * w);
    lemma_put2(d, ids.off(at), word, tc);
    if w > 0 {
        lemma_put2(targets, v + at * w, value, vc);
    }
    let head = d.subrange(0, ids.off(at));
    assert(out.subrange(0, ids.off(n + 1)) =~= head + word + tc) by {
        assert forall|i: int| 0 <= i < ids.off(n + 1) implies out[i] == targets[i] by {}
    }
    ids.lemma_joined(head, at, word);
    ids.lemma_joined(head + word, at + 1, tc);
    ids.lemma_joined(head, at, tc);
    ids.lemma_one(target);
    assert(d.subrange(0, ids.off(n)) =~= head + tc);
    assert(ids.all(head) + seq![target] + ids.all(tc) =~= (ids.all(head) + ids.all(tc)).insert(at, target));
    assert(out.subrange(v, v + (n + 1) * w) =~= d.subrange(v, v + at * w) + value + vc);
    assert forall|i: int| v + (n + 1) * w <= i < DATA implies out[i] == d[i] by {
        assert(targets[i] == d[i]);
    }
}

/// An inline head `now` whose data is `was`'s with `edge` inserted at `at`, after every target
/// not above it and before the first one above it, holds `was`'s edges and `edge`.
proof fn lemma_added(was: Head, now: Head, slot: Slot, width: Width, at: int, edge: (u32, Seq<u8>))
    requires
        width.size() <= MAX_WIDTH,
        edge.1.len() == width.size(),
        was.fits(slot),
        now.key == was.key,
        was.tier matches Tier::Inline { count, ids, data } && now.tier matches Tier::Inline { count: c, ids: wide, data: o } && {
            let (n, w) = (count as int, width.size() as int);
            let (v, x) = (slot.values_at(w, ids), slot.values_at(w, wide));
            let t = ids.all(data@.subrange(0, ids.off(n)));
            &&& c == count + 1
            &&& (n + 1) * (ids.size() + w) <= slot.room()
            &&& (n + 1) * (wide.size() + w) <= slot.room()
            &&& 0 <= at <= n
            &&& forall|k: int| 0 <= k < at ==> #[trigger] t[k] <= edge.0
            &&& at < n ==> t[at] > edge.0
            &&& wide.all(o@.subrange(0, wide.off(n + 1))) == t.insert(at, edge.0)
            &&& o@.subrange(x, x + (n + 1) * w)
                == data@.subrange(v, v + at * w) + edge.1 + data@.subrange(v + at * w, v + n * w)
            &&& forall|i: int| slot.room() <= i < 20 ==> o@[i] == 0
        },
    ensures
        now.spec_key() == was.spec_key(),
        now.fits(slot),
        now.laid(slot, width),
        now.held(slot, width).edges(width.size() as int).to_multiset()
            == was.held(slot, width).edges(width.size() as int).to_multiset().insert(edge),
        sorted(was.held(slot, width).edges(width.size() as int)) ==> sorted(now.held(slot, width).edges(width.size() as int)),
{
    was.lemma_inline(slot, width);
    now.lemma_inline(slot, width);
    if let (Tier::Inline { count, ids, data }, Tier::Inline { ids: wide, data: o, .. }) = (was.tier, now.tier) {
        let (n, w) = (count as int, width.size() as int);
        let (v, x) = (slot.values_at(w, ids), slot.values_at(w, wide));
        let d = data@;
        slot.lemma_room(n + 1, w, ids);
        slot.lemma_room(n + 1, w, wide);
        ids.lemma_off(n + 1);
        wide.lemma_off(n + 1);
        assert(at * w == w * at && n * w == w * n && (n + 1) * w == w * (n + 1)) by (nonlinear_arith);
        lemma_stride(w, at, n);
        lemma_stride(w, n, n + 1);
        let t0 = ids.all(d.subrange(0, ids.off(n)));
        let v0 = d.subrange(v, v + n * w);
        assert(v0.len() == w * n && t0.len() == n);
        assert(o@.subrange(x, x + (n + 1) * w) =~= v0.subrange(0, w * at) + edge.1 + v0.subrange(w * at, w * n));
        lemma_pairs_insert(t0, v0, w, at, edge);
        let before = pairs(t0, v0, w);
        assert forall|k: int| 0 <= k < at implies #[trigger] before[k].0 <= edge.0 by {
            assert(t0[k] <= edge.0);
        }
        if at < n {
            assert(edge.0 <= before[at].0);
        }
        if sorted(before) {
            lemma_sorted_insert(before, at, edge);
        }
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
    }
}

/// An inline head's edges are those of its targets and values; inserting `edge` at `at`, after
/// every target not above it and before the first one above it, keeps them sorted.
proof fn lemma_spilled(was: Head, slot: Slot, width: Width, at: int, edge: (u32, Seq<u8>))
    requires
        width.size() <= MAX_WIDTH,
        edge.1.len() == width.size(),
        was.fits(slot),
        was.laid(slot, width),
        was.tier matches Tier::Inline { count, ids, data } && {
            let n = count as int;
            let t = ids.all(data@.subrange(0, ids.off(n)));
            &&& 0 <= at <= n
            &&& forall|k: int| 0 <= k < at ==> #[trigger] t[k] <= edge.0
            &&& at < n ==> t[at] > edge.0
        },
    ensures
        was.tier matches Tier::Inline { count, ids, data } && {
            let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int, ids));
            &&& ids.off(n) <= v
            &&& v + n * w <= slot.room()
            &&& slot.room() <= DATA
            &&& n <= 10
            &&& was.held(slot, width).edges(w) == pairs(ids.all(data@.subrange(0, ids.off(n))), data@.subrange(v, v + n * w), w)
        },
        sorted(was.held(slot, width).edges(width.size() as int))
            ==> sorted(was.held(slot, width).edges(width.size() as int).insert(at, edge)),
{
    was.lemma_inline(slot, width);
    if let Tier::Inline { count, ids, data } = was.tier {
        let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int, ids));
        let d = data@;
        slot.lemma_room(n, w, ids);
        ids.lemma_off(n);
        let t0 = ids.all(d.subrange(0, ids.off(n)));
        assert(n * w == w * n) by (nonlinear_arith);
        let before = pairs(t0, d.subrange(v, v + n * w), w);
        assert forall|k: int| 0 <= k < at implies #[trigger] before[k].0 <= edge.0 by {
            assert(t0[k] <= edge.0);
        }
        if at < n {
            assert(edge.0 <= before[at].0);
        }
        if sorted(before) {
            lemma_sorted_insert(before, at, edge);
        }
    }
}

/// `base` with `a` and then `b` written from `at`.
spec fn put2(base: Seq<u8>, at: int, a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    placed(placed(base, at, a), at + a.len(), b)
}

/// Two writes one after the other from `at` hold the two there, and leave the rest.
proof fn lemma_put2(base: Seq<u8>, at: int, a: Seq<u8>, b: Seq<u8>)
    requires
        0 <= at,
        at + a.len() + b.len() <= base.len(),
    ensures
        put2(base, at, a, b).len() == base.len(),
        put2(base, at, a, b).subrange(at, at + a.len() + b.len()) == a + b,
        forall|i: int| 0 <= i < base.len() && !(at <= i < at + a.len() + b.len())
            ==> #[trigger] put2(base, at, a, b)[i] == base[i],
{
    assert(put2(base, at, a, b).subrange(at, at + a.len() + b.len()) =~= a + b);
}

/// The targets of `n` edges are those of all but edge `at` once those after it moved over it.
proof fn lemma_targets_taken(d: Seq<u8>, out: Seq<u8>, n: int, at: int, ids: Ids)
    requires
        0 <= at < n,
        ids.off(n) <= d.len(),
        out.len() == d.len(),
        forall|i: int| 0 <= i < ids.off(n - 1) ==> #[trigger] out[i] == (if ids.off(at) <= i { d[i + ids.size()] } else { d[i] }),
    ensures
        ids.all(out.subrange(0, ids.off(n - 1))) == ids.all(d.subrange(0, ids.off(n))).remove(at),
{
    let (head, word, rest) = (d.subrange(0, ids.off(at)), d.subrange(ids.off(at), ids.off(at + 1)), d.subrange(ids.off(at + 1), ids.off(n)));
    ids.lemma_joined(head, at, word);
    ids.lemma_joined(word, 1, rest);
    ids.lemma_joined(head, at, word + rest);
    ids.lemma_joined(head, at, rest);
    assert(d.subrange(0, ids.off(n)) =~= head + (word + rest));
    assert(out.subrange(0, ids.off(n - 1)) =~= head + rest);
    assert(ids.all(head) + ids.all(rest) =~= (ids.all(head) + (ids.all(word) + ids.all(rest))).remove(at));
}

/// Data whose targets and values after those of edge `at` moved over them holds the others.
proof fn lemma_taken(d: Seq<u8>, out: Seq<u8>, spot: (int, int, int), w: int, ids: Ids)
    requires
        d.len() == 20,
        out.len() == 20,
        0 <= w,
        0 <= spot.1 < spot.0,
        ids.off(spot.0) <= spot.2,
        spot.2 + spot.0 * w <= 20,
        0 <= spot.1 * w,
        spot.1 * w + w <= spot.0 * w,
        (spot.0 - 1) * w == spot.0 * w - w,
        forall|i: int| 0 <= i < 20 ==> #[trigger] out[i] == {
            if ids.off(spot.1) <= i < ids.off(spot.0 - 1) {
                d[i + ids.size()]
            } else if spot.2 + spot.1 * w <= i < spot.2 + (spot.0 - 1) * w {
                d[i + w]
            } else {
                d[i]
            }
        },
    ensures
        ids.all(out.subrange(0, ids.off(spot.0 - 1))) == ids.all(d.subrange(0, ids.off(spot.0))).remove(spot.1),
        out.subrange(spot.2, spot.2 + (spot.0 - 1) * w)
            == d.subrange(spot.2, spot.2 + spot.1 * w) + d.subrange(spot.2 + spot.1 * w + w, spot.2 + spot.0 * w),
        forall|i: int| spot.2 + spot.0 * w <= i < 20 ==> out[i] == d[i],
{
    let (n, at, v) = spot;
    lemma_targets_taken(d, out, n, at, ids);
    assert(out.subrange(v, v + (n - 1) * w) =~= d.subrange(v, v + at * w) + d.subrange(v + at * w + w, v + n * w));
}

/// An inline head `now` whose data is `was`'s without edge `at` holds `was`'s edges without
/// that one.
proof fn lemma_removed(was: Head, now: Head, slot: Slot, width: Width, at: int)
    requires
        width.size() <= MAX_WIDTH,
        was.fits(slot),
        was.laid(slot, width),
        now.key == was.key,
        was.tier matches Tier::Inline { count, ids, data } && now.tier matches Tier::Inline { count: c, ids: wide, data: o } && {
            let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int, ids));
            &&& c + 1 == count
            &&& wide == ids.of_few_spec(c as int)
            &&& 0 <= at < n
            &&& ids.all(o@.subrange(0, ids.off(n - 1))) == ids.all(data@.subrange(0, ids.off(n))).remove(at)
            &&& o@.subrange(v, v + (n - 1) * w)
                == data@.subrange(v, v + at * w) + data@.subrange(v + at * w + w, v + n * w)
            &&& forall|i: int| slot.room() <= i < 20 ==> o@[i] == 0
        },
    ensures
        now.spec_key() == was.spec_key(),
        now.fits(slot),
        now.laid(slot, width),
        now.held(slot, width).edges(width.size() as int) == was.held(slot, width).edges(width.size() as int).remove(at),
{
    was.lemma_inline(slot, width);
    now.lemma_inline(slot, width);
    if let (Tier::Inline { count, ids, data }, Tier::Inline { ids: wide, data: o, .. }) = (was.tier, now.tier) {
        let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int, ids));
        let z = ids.size();
        let d = data@;
        slot.lemma_room(n, w, ids);
        ids.lemma_off(n);
        ids.lemma_off(n - 1);
        assert(at * w == w * at && n * w == w * n && (n - 1) * w == w * (n - 1) && 0 <= (n - 1) * (z + w) <= n * (z + w)) by (nonlinear_arith)
            requires 1 <= n, 0 <= w, 0 <= z;
        lemma_stride(w, at, n);
        let t0 = ids.all(d.subrange(0, ids.off(n)));
        let v0 = d.subrange(v, v + n * w);
        assert(o@.subrange(v, v + (n - 1) * w) =~= v0.subrange(0, w * at) + v0.subrange(w * at + w, w * n));
        lemma_pairs_remove(t0, v0, w, at);
        if n == 1 {
            let x = slot.values_at(w, wide);
            assert(0 * (wide.size() + w) == 0) by (nonlinear_arith);
            slot.lemma_room(0, w, wide);
            assert(wide.all(o@.subrange(0, 0)) =~= ids.all(o@.subrange(0, 0)));
            assert(o@.subrange(x, x + 0 * w) =~= o@.subrange(v, v + 0 * w));
        }
    }
}

/// An inline head `now` whose data is `was`'s with edge `at`'s value replaced by `value` holds
/// `was`'s edges with that value replaced.
proof fn lemma_set(was: Head, now: Head, slot: Slot, width: Width, at: int, value: Seq<u8>)
    requires
        width.size() <= MAX_WIDTH,
        value.len() == width.size(),
        was.fits(slot),
        was.laid(slot, width),
        now.key == was.key,
        was.tier matches Tier::Inline { count, ids, data } && now.tier matches Tier::Inline { count: c, ids: i, data: o } && {
            let v = slot.values_at(width.size() as int, ids);
            &&& c == count
            &&& i == ids
            &&& 0 <= at < count
            &&& o@ == placed(data@, v + at * width.size(), value)
        },
    ensures
        now.spec_key() == was.spec_key(),
        now.fits(slot),
        now.laid(slot, width),
        ({
            let before = was.held(slot, width).edges(width.size() as int);
            now.held(slot, width).edges(width.size() as int) == before.update(at, (before[at].0, value))
        }),
{
    was.lemma_inline(slot, width);
    now.lemma_inline(slot, width);
    if let (Tier::Inline { count, ids, data }, Tier::Inline { data: o, .. }) = (was.tier, now.tier) {
        let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int, ids));
        let d = data@;
        slot.lemma_room(n, w, ids);
        ids.lemma_off(n);
        assert(at * w == w * at && n * w == w * n) by (nonlinear_arith);
        lemma_stride(w, at, n);
        let t0 = ids.all(d.subrange(0, ids.off(n)));
        let v0 = d.subrange(v, v + n * w);
        assert(o@.subrange(0, ids.off(n)) =~= d.subrange(0, ids.off(n)));
        assert(o@.subrange(v, v + n * w) =~= v0.subrange(0, w * at) + value + v0.subrange(w * at + w, w * n));
        lemma_pairs_update(t0, v0, w, at, value);
    }
}

/// Removing an edge, or changing its value, keeps sorted edges sorted.
proof fn lemma_sorted_change(edges: Seq<(u32, Seq<u8>)>, at: int, value: Seq<u8>)
    requires
        sorted(edges),
        0 <= at < edges.len(),
    ensures
        sorted(edges.remove(at)),
        sorted(edges.update(at, (edges[at].0, value))),
{
    let r = edges.remove(at);
    assert forall|a: int, b: int| 0 <= a <= b < r.len() implies #[trigger] r[a].0 <= #[trigger] r[b].0 by {
        let (x, y) = (if a < at { a } else { a + 1 }, if b < at { b } else { b + 1 });
        assert(edges[x].0 <= edges[y].0);
    }
    let u = edges.update(at, (edges[at].0, value));
    assert forall|a: int, b: int| 0 <= a <= b < u.len() implies #[trigger] u[a].0 <= #[trigger] u[b].0 by {
        assert(edges[a].0 <= edges[b].0);
    }
}

} // verus!

/// How many of the first `n` targets of `run` come before the first one `stop` stops at when
/// seeking `target`: `n` if none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        run.1.off(n as int) <= DATA,
    ensures
        ({
            let (data, ids) = run;
            &&& r <= n
            &&& forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] ids.all(data@)[j], target)
            &&& r < n ==> stop.spec_at(ids.all(data@)[r as int], target)
        }),
))]
#[inline]
fn seek(run: (&[u8; DATA], Ids), n: usize, target: u32, stop: Stop) -> usize {
    let (data, ids) = run;
    // One loop for each width, so that neither asks it of every target.
    match ids {
        Ids::Short => seek_in(data, Ids::Short, n, target, stop),
        Ids::Long => seek_in(data, Ids::Long, n, target, stop),
    }
}

/// [`seek`] in `data` for a known width.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ids.off(n as int) <= DATA,
    ensures
        r <= n,
        forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] ids.all(data@)[j], target),
        r < n ==> stop.spec_at(ids.all(data@)[r as int], target),
))]
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "inlined, the width is known and the loop does not ask it"
)]
fn seek_in(data: &[u8; DATA], ids: Ids, n: usize, target: u32, stop: Stop) -> usize {
    let mut k = 0;
    // Bound: constant: an inline bucket's entries lie in `DATA` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            ids.off(n as int) <= DATA,
            forall|j: int| 0 <= j < k ==> !stop.spec_at(#[trigger] ids.all(data@)[j], target),
        decreases n - k,
    ))]
    while k < n {
        if stop.at(ids.key(data, k), target) {
            return k;
        }
        k += 1;
    }
    n
}

/// The data of an inline bucket's `n` edges in `data`, values from `values`, with `edge`'s target
/// and value inserted at index `at`; past the values, the data as it was.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at <= n,
        run.1.off(n + 1) <= values,
        run.1.holds(edge.0),
        values + (n + 1) * edge.1@.len() <= DATA,
    ensures
        ({
            let (n, at, v, w, d, ids) = (n as int, at as int, values as int, edge.1@.len() as int, run.0@, run.1);
            &&& ids.all(r@.subrange(0, ids.off(n + 1))) == ids.all(d.subrange(0, ids.off(n))).insert(at, edge.0)
            &&& r@.subrange(v, v + (n + 1) * w) == d.subrange(v, v + at * w) + edge.1@ + d.subrange(v + at * w, v + n * w)
            &&& forall|i: int| v + (n + 1) * w <= i < DATA ==> r@[i] == d[i]
        }),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
fn inserted(
    run: (&[u8; DATA], Ids),
    n: usize,
    at: usize,
    values: usize,
    edge: (u32, &[u8]),
) -> [u8; DATA] {
    let (data, ids) = run;
    let (target, value) = edge;
    let w = value.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(at * w <= n * w) by (nonlinear_arith) requires at <= n, w >= 0;
        assert((n + 1) * w == n * w + w) by (nonlinear_arith);
        assert((at + 1) * w == at * w + w) by (nonlinear_arith);
        assert((n - at) * w == n * w - at * w) by (nonlinear_arith);
    }
    let mut out = *data;
    ids.put(&mut out, at, target);
    if at < n {
        le::put(
            &mut out,
            ids.span(at + 1),
            le::slice(data, ids.span(at), ids.span(n - at)),
        );
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost targets = out@;
    }
    if w > 0 {
        le::put(&mut out, values + at * w, value);
        if at < n {
            le::put(
                &mut out,
                values + (at + 1) * w,
                le::slice(data, values + at * w, (n - at) * w),
            );
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let d = data@;
        let v = values as int;
        let (wi, ai, ni) = (w as int, at as int, n as int);
        ids.lemma_spelled();
        ids.lemma_off(ai);
        let (a, word) = (ids.off(ai), ids.spelled(target));
        let tc = d.subrange(a, ids.off(ni));
        let vc = d.subrange(v + ai * wi, v + ni * wi);
        if at == n {
            assert(placed(placed(d, a, word), a + word.len(), tc) =~= placed(d, a, word));
        }
        assert(targets == put2(d, a, word, tc));
        if w > 0 {
            if at == n {
                assert(placed(placed(targets, v + ai * wi, value@), v + ai * wi + wi, vc) =~= placed(targets, v + ai * wi, value@));
            }
            assert(out@ == put2(targets, v + ai * wi, value@, vc));
        }
        lemma_inserted(d, targets, out@, (ni, ai, v), ids, target, value@);
    }
    out
}

/// Writes the first `n` targets of `data`, each `ids` wide, to `out.1`, each `out.0` wide, which
/// holds them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        n <= 10,
        ids.off(n as int) <= DATA,
        forall|j: int| 0 <= j < n ==> out.0.holds(#[trigger] ids.all(data@)[j]),
    ensures
        out.0.all(final(out.1)@.subrange(0, out.0.off(n as int))) == ids.all(data@.subrange(0, ids.off(n as int))),
))]
fn respell(data: &[u8; DATA], ids: Ids, n: usize, out: (Ids, &mut [u8; 2 * DATA])) {
    let (wide, room) = out;
    let mut k = 0;
    // Bound: constant: an inline bucket's entries lie in `DATA` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n <= 10,
            ids.off(n as int) <= DATA,
            forall|j: int| 0 <= j < n ==> wide.holds(#[trigger] ids.all(data@)[j]),
            forall|j: int| 0 <= j < k ==> #[trigger] wide.all(room@)[j] == ids.all(data@)[j],
        decreases n - k,
    ))]
    while k < n {
        wide.put(room, k, ids.key(data, k));
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        wide.lemma_part(room@, 0, n as int);
        ids.lemma_part(data@, 0, n as int);
        assert(wide.all(room@).subrange(0, n as int) =~= ids.all(data@).subrange(0, n as int));
    }
}

/// The data of an inline bucket's `n` edges in `data`, values from `values`, `width` bytes each,
/// without edge `at`; past the values, the data as it was.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at < n,
        run.1.off(n as int) <= values,
        values + n * width <= DATA,
    ensures
        ({
            let (n, at, v, w, d, ids) = (n as int, at as int, values as int, width as int, run.0@, run.1);
            &&& ids.all(r@.subrange(0, ids.off(n - 1))) == ids.all(d.subrange(0, ids.off(n))).remove(at)
            &&& r@.subrange(v, v + (n - 1) * w) == d.subrange(v, v + at * w) + d.subrange(v + at * w + w, v + n * w)
            &&& forall|i: int| v + n * w <= i < DATA ==> r@[i] == d[i]
        }),
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(20))]
fn removed(
    run: (&[u8; DATA], Ids),
    n: usize,
    at: usize,
    values: usize,
    width: usize,
) -> [u8; DATA] {
    let (data, ids) = run;
    let w = width;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(at * w <= n * w) by (nonlinear_arith) requires at <= n, w >= 0;
        assert((at + 1) * w == at * w + w) by (nonlinear_arith);
        assert((n - 1 - at) * w == n * w - at * w - w) by (nonlinear_arith);
        assert((n - 1) * w == n * w - w) by (nonlinear_arith);
        assert((at + 1) * w <= n * w) by (nonlinear_arith) requires at + 1 <= n, w >= 0;
    }
    let mut out = *data;
    let rest = n - 1 - at;
    le::put(
        &mut out,
        ids.span(at),
        le::slice(data, ids.span(at + 1), ids.span(rest)),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost targets = out@;
    }
    if w > 0 {
        le::put(
            &mut out,
            values + at * w,
            le::slice(data, values + (at + 1) * w, rest * w),
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let (d, v) = (data@, values as int);
        let (wi, ai, ni) = (w as int, at as int, n as int);
        assert forall|i: int| 0 <= i < 20 implies out@[i] == {
            if ids.off(ai) <= i < ids.off(ni - 1) {
                d[i + ids.size()]
            } else if v + ai * wi <= i < v + (ni - 1) * wi {
                d[i + wi]
            } else {
                d[i]
            }
        } by {
            assert(targets[i] == if ids.off(ai) <= i < ids.off(ni - 1) { d[i + ids.size()] } else { d[i] });
        }
        lemma_taken(d, out@, (ni, ai, v), wi, ids);
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Inserts in order, or moves the edges to an array when the head is full.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            value@.len() == width.size(),
            bucket_ok(old(store), node, *old(self), width),
            old(self).head_of().tier is Inline,
            old(self).spacious(width, (1, Ids::holding_spec(target))),
        ensures
            final(store).spare() + 1 >= old(store).spare(),
            took_edge(final(store), old(store), node, (*final(self), *old(self)), width, (target, value@)),
    ))]
    pub(super) fn insert_inline<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        target: u32,
        value: &[u8],
    ) {
        let Tier::Inline { count, ids, .. } = self.head.tier else {
            return;
        };
        let wide = ids.or(Ids::holding(target));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost region = bucket_set(old(store), was);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_inline(self.place.slot_of(), width);
            self.head.lemma_count_tier();
        }
        if count < self.slot().cap(wide, value.len()) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let room = self.place.slot_of().room();
                let w = width.size() as int;
                let z = wide.size();
                assert((count + 1) * (z + w) <= room) by (nonlinear_arith)
                    requires count < room / (z + w), z >= 2, w >= 0, room >= 0;
                self.head.lemma_takes_more(width, (1, Ids::holding_spec(target)), room + 3);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width));
            self.put_inline(target, value);
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node));
            self.save(store);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.head.lemma_inline(self.place.slot_of(), width);
                let r = region + bucket_set(store, *self);
                lemma_saved_apart(store, old(store), node, *self, Set::empty());
                lemma_saved_in(store, old(store), node, *self, r);
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let room = self.place.slot_of().room();
            let w = width.size() as int;
            let z = wide.size();
            assert((count + 1) * (z + w) > room) by (nonlinear_arith)
                requires count >= room / (z + w), z >= 2, w >= 0, room >= 0;
            self.head.lemma_takes_more(width, (1, Ids::holding_spec(target)), self.place.slot_of().size());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(width));
        self.spill(store, target, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_array(self.place.slot_of(), width);
            let r = region + bucket_set(store, *self);
            assert(extent_set(self.head).subset_of(r));
            lemma_changed_in(store, old(store), node, *self, extent_set(self.head), r);
            lemma_changed_sits(store, old(store), node, *self, r);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Inserts `target` and `value` in order into the head of an inline bucket with room for
    /// one more edge, leaving it unsaved.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(width): Ghost<Width>
        requires
            width.size() <= MAX_WIDTH,
            value@.len() == width.size(),
            old(self).head_of().fits(old(self).place_of().slot_of()),
            old(self).head_of().takes_more(width, (1, Ids::holding_spec(target)), old(self).place_of().slot_of().size()),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().laid(final(self).place_of().slot_of(), width),
            final(self).head_of().tier matches Tier::Inline { count, .. }
                && old(self).head_of().tier matches Tier::Inline { count: was, .. } && count == was + 1,
            final(self).head_of().ids_spec() == old(self).head_of().ids_spec().or_spec(Ids::holding_spec(target)),
            final(self).edges_of(width).to_multiset()
                == old(self).edges_of(width).to_multiset().insert((target, value@)),
            sorted(old(self).edges_of(width)) ==> sorted(final(self).edges_of(width)),
    ))]
    pub(super) fn put_inline(&mut self, target: u32, value: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_takes_more(width, (1, Ids::holding_spec(target)), self.place.slot_of().size());
        }
        let (count, ids, data) = match self.head.tier {
            Tier::Inline { count, ids, data } => (count, ids, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let n = usize::from(count);
        let wide = ids.or(Ids::holding(target));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost slot = self.place.slot_of();
            let ghost w = value.len() as int;
            let ghost before = data@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            was.lemma_takes_more(width, (1, Ids::holding_spec(target)), slot.size());
            was.lemma_inline(slot, width);
            slot.lemma_less(n as int, n + 1, w, ids, wide);
            slot.lemma_less(n + 1, n + 1, w, ids, wide);
            slot.lemma_less(n as int, n + 1, w, wide, wide);
            slot.lemma_room(n + 1, w, ids);
            slot.lemma_room(n + 1, w, wide);
            slot.lemma_room(n as int, w, ids);
            slot.lemma_room(n as int, w, wide);
            wide.lemma_off(n as int);
        }
        let data = if wide.same(ids) || n == 0 {
            data
        } else {
            relaid(
                &data,
                count,
                (self.slot(), ids),
                (self.slot(), wide),
                value.len(),
            )
        };
        let values = self.slot().cap_bytes(wide, value.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            let (v, x) = (slot.values_at(w, ids), slot.values_at(w, wide));
            if n == 0 {
                assert(n * w == 0) by (nonlinear_arith)
                    requires n == 0;
                assert(wide.all(data@.subrange(0, wide.off(0))) =~= ids.all(before.subrange(0, ids.off(0))));
                assert(data@.subrange(x, x + n * w) =~= before.subrange(v, v + n * w));
            }
            wide.lemma_part(data@, 0, n as int);
        }
        let at = seek((&data, wide), n, target, Stop::Above);
        let out = inserted((&data, wide), n, at, values, (target, value));
        self.head.tier = Tier::Inline {
            count: count + 1,
            ids: wide,
            data: out,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let (n, at) = (n as int, at as int);
            let (v, x) = (slot.values_at(w, ids), slot.values_at(w, wide));
            assert(at * w <= n * w && 0 <= at * w && (n + 1) * w == n * w + w) by (nonlinear_arith)
                requires 0 <= at <= n, w >= 0;
            let (from, to) = (before.subrange(v, v + n * w), data@.subrange(x, x + n * w));
            assert(data@.subrange(x, x + at * w) =~= to.subrange(0, at * w));
            assert(data@.subrange(x + at * w, x + n * w) =~= to.subrange(at * w, n * w));
            assert(before.subrange(v, v + at * w) =~= from.subrange(0, at * w));
            assert(before.subrange(v + at * w, v + n * w) =~= from.subrange(at * w, n * w));
            assert forall|i: int| slot.room() <= i < 20 implies out@[i] == 0 by {
                assert(data@[i] == 0);
            }
            lemma_added(was, self.head, slot, width, at, (target, value@));
            was.lemma_count_tier();
            self.head.lemma_count_tier();
        }
    }

    /// Moves the inline edges and the new one, in order, to an array in a new extent.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            old(store).spare() >= 1,
            sits(old(store), node, old(self).place_of()),
            old(self).place_of() matches Place::Record { .. } ==> old(store).record_bytes(node).len() == NODE_RECORD,
            width.size() <= MAX_WIDTH,
            value@.len() == width.size(),
            old(self).head_of().fits(old(self).place_of().slot_of()),
            old(self).head_of().laid(old(self).place_of().slot_of(), width),
            old(self).head_of().tier is Inline,
            11 <= old(self).place_of().slot_of().size(),
            sorted(old(self).edges_of(width)),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().tier is Array,
            array_ok(final(store), final(self).head_of(), width.size() as int),
            forall|x: nat| #[trigger] extent_set(final(self).head_of()).contains(x) ==> !old(store).owned().contains_key(x),
            forall|x: nat| #[trigger] extent_set(final(self).head_of()).contains(x) ==> !in_place(final(self).place_of(), x as int),
            changed(final(store), old(store), node, *final(self), extent_set(final(self).head_of())),
            final(store).spare() + 1 >= old(store).spare(),
            array_edges(final(store), final(self).head_of(), width.size() as int).to_multiset()
                == old(self).edges_of(width).to_multiset().insert((target, value@)),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus has no `u64::from(usize)` or `u32::try_from(usize)`; an inline bucket holds at most 10 edges"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the edges move as they were"
    )]
    fn spill<M: Memory>(&mut self, store: &mut Store<M>, target: u32, value: &[u8]) {
        let (count, ids, data) = match self.head.tier {
            Tier::Inline { count, ids, data } => (count, ids, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let width_len = value.len();
        let n = usize::from(count);
        let values = self.slot().cap_bytes(ids, width_len);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            self.head.lemma_inline(slot, width);
            slot.lemma_room(n as int, width_len as int, ids);
            ids.lemma_off(n as int);
            let z = ids.size();
            assert(slot.room() <= DATA);
            assert(n <= 10) by (nonlinear_arith)
                requires n * (z + width_len) <= 20, z >= 2, width_len >= 0;
            assert((n + 1) * (2 + width_len) <= 374 && (n + 1) * (4 + width_len) <= 396) by (nonlinear_arith)
                requires n <= 10, width_len <= 32;
            ids.lemma_part(data@, 0, n as int);
        }
        let run = (&data, ids);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(run.0@ == data@ && run.1 == ids);
        }
        let at = seek(run, n, target, Stop::Above);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < at implies !Stop::Above.spec_at(#[trigger] ids.all(data@)[j], target) by {
                assert(!Stop::Above.spec_at(run.1.all(run.0@)[j], target));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost slot = self.place.slot_of();
            let ghost o0 = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = ids.all(data@.subrange(0, ids.off(n as int)));
            assert(ids.off(0) == 0 && t == ids.all(data@).subrange(0, n as int));
            assert forall|k: int| 0 <= k < at implies #[trigger] t[k] <= target by {
                assert(t[k] == ids.all(data@)[k]);
                assert(!Stop::Above.spec_at(ids.all(data@)[k], target));
            }
            assert(at < n ==> t[at as int] == ids.all(data@)[at as int]);
            lemma_spilled(was, slot, width, at as int, (target, value@));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost held = ids.all(data@.subrange(0, ids.off(n as int)));
        }
        let wide = if n > 0 && ids.key(&data, n - 1) > target {
            Ids::holding(ids.key(&data, n - 1))
        } else {
            Ids::holding(target)
        };
        let Some(class) = Class::fitting((n as u64 + 1) * (wide.bytes() + width_len as u64)) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            let size = room_of(class.id());
            let z = wide.size();
            assert((n + 1) * (z + w) <= size);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(size, z + w);
            assert(n + 1 <= size / (z + w)) by (nonlinear_arith)
                requires (n + 1) * (z + w) <= size, 0 <= w, 2 <= z, size == (z + w) * (size / (z + w)) + size % (z + w),
                    size % (z + w) < z + w;
            assert forall|k: int| 0 <= k < n implies wide.holds(#[trigger] held[k]) by {
                let edges = self.edges_of(width);
                assert(edges[k].0 == held[k] && edges[n - 1].0 == held[n - 1]);
            }
            assert(n * width_len == w * n) by (nonlinear_arith)
                requires w == width_len;
        }
        let mut room = [0; 2 * DATA];
        let words = if wide.same(ids) {
            Targets::within(&data, 0, n, ids)
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| 0 <= j < n implies wide.holds(#[trigger] ids.all(data@)[j]) by {
                    assert(held[j] == ids.all(data@)[j]);
                }
            }
            respell(&data, ids, n, (wide, &mut room));
            Targets::within(&room, 0, n, wide)
        };
        let moved = array::spill_out(
            store,
            class,
            (words, le::slice(&data, values, n * width_len)),
            (u32::from(count), at as u32),
            (target, value),
        );
        self.head.tier = Tier::Array {
            count: u16::from(count) + 1,
            class,
            at: moved,
            ids: wide,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_array(slot, width);
            assert forall|x: nat| #[trigger] Set::<nat>::empty().contains(x) implies !in_place(self.place, x as int) by {}
            lemma_moved_in(store, &o0, node, *self, Set::empty(), width.size() as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            let region = Set::<nat>::empty() + extent_set(self.head);
            assert(region =~= extent_set(self.head));
            lemma_laid_out(store, &mid, &o0, node, *self, region, width.size() as int);
        }
    }

    /// The target of edge `i` of an inline bucket.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>
        requires
            self.head_of().tier is Inline,
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            i < self.edges_of(width).len(),
        ensures
            r == self.edges_of(width)[i as int].0,
    ))]
    #[inline]
    pub(super) fn target_inline(&self, i: u32) -> u32 {
        let (data, ids) = match self.head.tier {
            Tier::Inline { data, ids, .. } => (data, ids),
            Tier::Array { .. } | Tier::Hub { .. } => return 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let count = match self.head.tier {
                Tier::Inline { count, .. } => count,
                _ => 0,
            };
            self.head.lemma_inline(self.place.slot_of(), width);
            self.head.lemma_checked(self.place.slot_of(), width);
            assert(count == self.edges_of(width).len());
        }
        ids.key(&data, index(i))
    }

    /// The index of an edge `want` admits to `target` in an inline bucket, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(width): Ghost<Width>
        requires
            self.head_of().tier is Inline,
            width.size() <= MAX_WIDTH,
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            want.wide(width.size() as int),
        ensures
            match r {
                Some(k) => k < self.edges_of(width).len() && want.admits(self.edges_of(width)[k as int], target),
                None => forall|k: int| 0 <= k < self.edges_of(width).len() ==> !want.admits(#[trigger] self.edges_of(width)[k], target),
            },
    ))]
    // `n` is below 256, so its indices are too.
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus has no specification of `u32::try_from(usize)`; below 256"
    )]
    #[inline]
    pub(super) fn find_inline(&self, target: u32, want: Want<'_>) -> Option<u32> {
        let (count, ids, data) = match self.head.tier {
            Tier::Inline { count, ids, data } => (count, ids, data),
            Tier::Array { .. } | Tier::Hub { .. } => return None,
        };
        let n = usize::from(count);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_inline(self.place.slot_of(), width);
            self.head.lemma_checked(self.place.slot_of(), width);
        }
        let run = (&data, ids);
        let k = seek(run, n, target, Stop::Equal);
        #[cfg(verus_keep_ghost)]
        proof! {
            let edges = self.edges_of(width);
            assert forall|j: int| 0 <= j < k implies #[trigger] edges[j].0 != target by {
                assert(run.0@ == data@ && run.1 == ids);
                assert(!Stop::Equal.spec_at(ids.all(data@)[j], target));
                assert(edges[j].0 == ids.all(data@)[j]);
            }
        }
        if k >= n {
            return None;
        }
        if matches!(want, Want::Target) {
            return Some(k as u32);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost edges = self.edges_of(width);
        }
        let w = want.width();
        let values = self.slot().cap_bytes(ids, w);
        let mut i = k;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < k implies !want.admits(#[trigger] edges[j], target) by {
                assert(edges[j].0 != target);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.head_of().tier is Inline,
                width.size() <= MAX_WIDTH,
                self.head_of().fits(self.place_of().slot_of()),
                self.head_of().laid(self.place_of().slot_of(), width),
                self.head_of().tier matches Tier::Inline { count: c, ids: i, data: d } && c == count && i == ids && d == data,
                edges == self.edges_of(width),
                n == count,
                n == edges.len(),
                ids.off(n as int) <= DATA,
                w == width.size(),
                want.wide(w as int),
                values as int == self.place_of().slot_of().values_at(w as int, ids),
                k <= i <= n,
                forall|j: int| 0 <= j < i ==> !want.admits(#[trigger] edges[j], target),
            decreases n - i,
        ))]
        while i < n {
            #[cfg(verus_keep_ghost)]
            proof! {
                let slot = self.place.slot_of();
                self.head.lemma_inline(slot, width);
                self.head.lemma_checked(slot, width);
                assert(edges[i as int].0 == ids.all(data@)[i as int]);
                slot.lemma_room(count as int, w as int, ids);
                lemma_stride(w as int, i as int, count as int);
                assert(w * i == i * w && w * count == count * w) by (nonlinear_arith);
            }
            if ids.key(&data, i) == target && want.takes(le::slice(&data, values + i * w, w)) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(le::window(data@, (values + i * w) as int, w as int) =~= edges[i as int].1);
                }
                return Some(i as u32);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if ids.all(data@)[i as int] == target {
                    assert(le::window(data@, (values + i * w) as int, w as int) =~= edges[i as int].1);
                }
            }
            i += 1;
        }
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Bucket {
    /// Removes edge `i` of an inline bucket.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>
        requires
            old(store).wf(),
            sits(old(store), node, old(self).place_of()),
            width.size() <= MAX_WIDTH,
            old(self).head_of().fits(old(self).place_of().slot_of()),
            old(self).head_of().laid(old(self).place_of().slot_of(), width),
            old(self).head_of().tier matches Tier::Inline { count, .. } && i < count,
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().laid(final(self).place_of().slot_of(), width),
            final(self).head_of().tier is Inline,
            saved(final(store), old(store), node, *final(self)),
            final(self).edges_of(width) == old(self).edges_of(width).remove(i as int),
    ))]
    pub(super) fn remove_inline<M: Memory>(&mut self, store: &mut Store<M>, i: u32, width: Width) {
        let (count, ids, data) = match self.head.tier {
            Tier::Inline { count, ids, data } => (count, ids, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let (n, w) = (usize::from(count), width.len());
        let values = self.slot().cap_bytes(ids, w);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_inline(self.place.slot_of(), width);
            self.place.slot_of().lemma_room(n as int, w as int, ids);
            assert((n - 1) * w <= n * w) by (nonlinear_arith) requires n >= 1, w >= 0;
        }
        let out = removed((&data, ids), n, index(i), values, w);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
        }
        self.head.tier = Tier::Inline {
            count: count - 1,
            ids: ids.of_few(count - 1),
            data: out,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            assert forall|k: int| slot.room() <= k < 20 implies out@[k] == 0 by {
                assert(data@[k] == 0);
            }
            lemma_removed(was, self.head, slot, width, i as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
    }

    /// Reads the value of edge `i` of an inline bucket into `out`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(width): Ghost<Width>
        requires
            width.size() <= MAX_WIDTH,
            old(out)@.len() == width.size(),
            self.head_of().fits(self.place_of().slot_of()),
            self.head_of().laid(self.place_of().slot_of(), width),
            self.head_of().tier matches Tier::Inline { count, .. } && i < count,
        ensures
            final(out)@ == self.edges_of(width)[i as int].1,
            final(out)@.len() == width.size(),
    ))]
    pub(super) fn value_inline(&self, i: u32, out: &mut [u8]) {
        let (data, ids) = match self.head.tier {
            Tier::Inline { data, ids, .. } => (data, ids),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let w = out.len();
        let values = self.slot().cap_bytes(ids, w);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            self.head.lemma_inline(slot, width);
            if let Tier::Inline { count, .. } = self.head.tier {
                slot.lemma_room(count as int, w as int, ids);
                lemma_stride(w as int, i as int, count as int);
                assert(w * i == i * w && w * count == count * w) by (nonlinear_arith);
            }
        }
        le::put(out, 0, le::slice(&data, values + index(i) * w, w));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(out@ =~= self.edges_of(width)[i as int].1);
        }
    }

    /// Writes `value` to edge `i` of an inline bucket.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<int>, Ghost(width): Ghost<Width>
        requires
            old(store).wf(),
            sits(old(store), node, old(self).place_of()),
            width.size() <= MAX_WIDTH,
            value@.len() == width.size(),
            old(self).head_of().fits(old(self).place_of().slot_of()),
            old(self).head_of().laid(old(self).place_of().slot_of(), width),
            old(self).head_of().tier matches Tier::Inline { count, .. } && i < count,
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().laid(final(self).place_of().slot_of(), width),
            final(self).head_of().tier is Inline,
            saved(final(store), old(store), node, *final(self)),
            final(self).edges_of(width) == old(self).edges_of(width).update(
                i as int,
                (old(self).edges_of(width)[i as int].0, value@),
            ),
    ))]
    pub(super) fn set_inline<M: Memory>(&mut self, store: &mut Store<M>, i: u32, value: &[u8]) {
        let (count, ids, mut data) = match self.head.tier {
            Tier::Inline { count, ids, data } => (count, ids, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let w = value.len();
        let values = self.slot().cap_bytes(ids, w);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            self.head.lemma_inline(slot, width);
            slot.lemma_room(count as int, w as int, ids);
            lemma_stride(w as int, i as int, count as int);
            assert(w * i == i * w && w * count == count * w) by (nonlinear_arith);
        }
        le::put(&mut data, values + index(i) * w, value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
        }
        self.head.tier = Tier::Inline { count, ids, data };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_set(was, self.head, self.place.slot_of(), width, i as int, value@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Head {
    /// The head moved from a slot of `from` room to one of `to`: inline values move to the end of
    /// the targets' new room.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            width.size() <= MAX_WIDTH,
            to.wf(),
            self.least() <= to.size(),
            self.fits(from),
            self.laid(from, width),
            self.laid(to, width),
        ensures
            r.spec_key() == self.spec_key(),
            r.fits(to),
            r.laid(to, width),
            r.held(to, width) == self.held(from, width),
    ))]
    pub(crate) fn moved(self, from: Slot, to: Slot, width: Width) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_moves(from, to, width);
        }
        match self.tier {
            Tier::Inline { count, ids, data } => {
                let data = relaid(&data, count, (from, ids), (to, ids), width.len());
                let head = Self {
                    key: self.key,
                    tier: Tier::Inline { count, ids, data },
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    head.lemma_moved(self, from, to, width);
                }
                head
            }
            Tier::Array { .. } | Tier::Hub { .. } => self,
        }
    }
}

/// Inline `data` holding `count` edges laid out for slot `from`, laid out for slot `to`: the
/// targets stay, the values move to the end of the targets' new room.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        from.0.wf(),
        to.0.wf(),
        width <= 32,
        from.1 is Short || to.1 is Long,
        count * (from.1.size() + width) <= from.0.room(),
        count * (to.1.size() + width) <= to.0.room(),
    ensures
        moved_data(data@, count as int, from, r@, to, width as int),
))]
fn relaid(
    data: &[u8; 20],
    count: u8,
    from: (Slot, Ids),
    to: (Slot, Ids),
    width: usize,
) -> [u8; 20] {
    let n = usize::from(count);
    #[cfg(verus_keep_ghost)]
    proof! {
        from.0.lemma_room(n as int, width as int, from.1);
        to.0.lemma_room(n as int, width as int, to.1);
        from.1.lemma_part(data@, 0, n as int);
        from.1.lemma_held(data@);
    }
    let mut out = [0; 20];
    if let (Ids::Short, Ids::Long) = (from.1, to.1) {
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= n,
                from.1 is Short,
                to.1 is Long,
                from.1.off(n as int) <= 20,
                to.1.off(n as int) <= 20,
                from.1.holds_all(from.1.all(data@)),
                forall|j: int| 0 <= j < k ==> #[trigger] to.1.all(out@)[j] == from.1.all(data@)[j],
                forall|i: int| to.1.off(n as int) <= i < 20 ==> #[trigger] out@[i] == 0,
            decreases n - k,
        ))]
        while k < n {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = out@;
            }
            to.1.put(&mut out, k, from.1.key(data, k));
            #[cfg(verus_keep_ghost)]
            proof! {
                to.1.lemma_spelled();
                assert forall|i: int| to.1.off(n as int) <= i < 20 implies #[trigger] out@[i] == 0 by {
                    assert(out@[i] == before[i]);
                }
            }
            k += 1;
        }
    } else {
        le::put(&mut out, 0, le::slice(data, 0, from.1.span(n)));
    }
    let (old, new) = (from.0.cap_bytes(from.1, width), to.0.cap_bytes(to.1, width));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost targets = out@;
    }
    le::put(&mut out, new, le::slice(data, old, n * width));
    #[cfg(verus_keep_ghost)]
    proof! {
        let (a, b) = (from.1.off(n as int), to.1.off(n as int));
        assert(out@.subrange(0, b) =~= targets.subrange(0, b)) by {
            assert forall|i: int| 0 <= i < b implies out@[i] == targets[i] by {}
        }
        to.1.lemma_part(targets, 0, n as int);
        if from.1 == to.1 {
            assert(targets.subrange(0, b) =~= data@.subrange(0, a));
        } else {
            assert(to.1.all(targets).subrange(0, n as int) =~= from.1.all(data@).subrange(0, n as int));
        }
        assert(out@.subrange(new as int, new + n * width) =~= data@.subrange(old as int, old + n * width));
        assert forall|i: int| 0 <= i < 20 && !(i < b) && !(new <= i < new + n * width) implies out@[i] == 0 by {
            assert(out@[i] == targets[i]);
        }
    }
    out
}
