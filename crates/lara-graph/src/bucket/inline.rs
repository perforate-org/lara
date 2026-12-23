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
use super::merge::{key_of, lemma_key};
#[cfg(verus_keep_ghost)]
use super::model::{
    bucket_ok, bucket_set, lemma_changed_in, lemma_changed_sits, lemma_saved_in, took_edge,
};
use super::run::Stop;
use super::{Bucket, Tier, Want, array, index, same};
#[cfg(verus_keep_ghost)]
use super::{
    Head, Held, Place, Slot, changed, in_place, lemma_changed, lemma_saved_apart,
    lemma_sorted_insert, pairs, saved, sits, sorted,
};
#[cfg(verus_keep_ghost)]
use crate::edge::MAX_WIDTH;
use crate::edge::Width;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, placed, u32_bytes, u32_of};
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

/// Target `k` of `targets` is the `u32` its four bytes there spell.
proof fn lemma_word(targets: Seq<u8>, k: int)
    requires
        0 <= k,
        4 * k + 4 <= targets.len(),
    ensures
        key_of(targets, k) == u32_of(targets.subrange(4 * k, 4 * k + 4)),
{
    let word = seq![targets[4 * k], targets[4 * k + 1], targets[4 * k + 2], targets[4 * k + 3]];
    lemma_key(targets, k, word);
    assert(targets.subrange(4 * k, 4 * k + 4) =~= word);
}

/// The targets of `data`'s first `n` edges are its first `4 * n` bytes'.
proof fn lemma_prefix_words(data: Seq<u8>, n: int, k: int)
    requires
        0 <= k < n,
        4 * n <= data.len(),
    ensures
        u32_of(data.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4)) == key_of(data, k),
{
    lemma_word(data, k);
    assert(data.subrange(0, 4 * n).subrange(4 * k, 4 * k + 4) =~= data.subrange(4 * k, 4 * k + 4));
}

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
proof fn lemma_pairs_insert(targets: Seq<u8>, values: Seq<u8>, width: int, at: int, edge: (u32, Seq<u8>))
    requires
        targets.len() % 4 == 0,
        0 <= width,
        values.len() == width * (targets.len() / 4),
        0 <= at <= targets.len() / 4,
        edge.1.len() == width,
    ensures
        pairs(
            targets.subrange(0, 4 * at) + u32_bytes(edge.0) + targets.subrange(4 * at, targets.len() as int),
            values.subrange(0, width * at) + edge.1 + values.subrange(width * at, values.len() as int),
            width,
        ) == pairs(targets, values, width).insert(at, edge),
{
    lemma_u32();
    let n = (targets.len() / 4) as int;
    let t = targets.subrange(0, 4 * at) + u32_bytes(edge.0) + targets.subrange(4 * at, targets.len() as int);
    let v = values.subrange(0, width * at) + edge.1 + values.subrange(width * at, values.len() as int);
    let (after, before) = (pairs(t, v, width), pairs(targets, values, width));
    lemma_stride(width, at, n);
    assert(t.len() == 4 * (n + 1));
    assert forall|k: int| 0 <= k <= n implies #[trigger] after[k] == before.insert(at, edge)[k] by {
        lemma_stride(width, k, n + 1);
        if k < at {
            lemma_stride(width, k, at);
            assert(t.subrange(4 * k, 4 * k + 4) =~= targets.subrange(4 * k, 4 * k + 4));
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * k, width * k + width));
        } else if k == at {
            assert(t.subrange(4 * k, 4 * k + 4) =~= u32_bytes(edge.0));
            assert(v.subrange(width * k, width * k + width) =~= edge.1);
        } else {
            lemma_stride(width, k - 1, n);
            lemma_stride(width, at, k - 1);
            assert(width * k == width * (k - 1) + width);
            assert(t.subrange(4 * k, 4 * k + 4) =~= targets.subrange(4 * (k - 1), 4 * (k - 1) + 4));
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * (k - 1), width * (k - 1) + width));
        }
    }
    assert(after =~= before.insert(at, edge));
}

/// Edges with the one at `at` removed: their targets and values with its own removed.
proof fn lemma_pairs_remove(targets: Seq<u8>, values: Seq<u8>, width: int, at: int)
    requires
        targets.len() % 4 == 0,
        0 <= width,
        values.len() == width * (targets.len() / 4),
        0 <= at < targets.len() / 4,
    ensures
        pairs(
            targets.subrange(0, 4 * at) + targets.subrange(4 * at + 4, targets.len() as int),
            values.subrange(0, width * at) + values.subrange(width * at + width, values.len() as int),
            width,
        ) == pairs(targets, values, width).remove(at),
{
    let n = (targets.len() / 4) as int;
    let t = targets.subrange(0, 4 * at) + targets.subrange(4 * at + 4, targets.len() as int);
    let v = values.subrange(0, width * at) + values.subrange(width * at + width, values.len() as int);
    let (after, before) = (pairs(t, v, width), pairs(targets, values, width));
    lemma_stride(width, at, n);
    assert(t.len() == 4 * (n - 1));
    assert forall|k: int| 0 <= k < n - 1 implies #[trigger] after[k] == before.remove(at)[k] by {
        lemma_stride(width, k, n - 1);
        if k < at {
            lemma_stride(width, k, at);
            assert(t.subrange(4 * k, 4 * k + 4) =~= targets.subrange(4 * k, 4 * k + 4));
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * k, width * k + width));
        } else {
            lemma_stride(width, k + 1, n);
            lemma_stride(width, at, k);
            assert(width * (k + 1) == width * k + width);
            assert(t.subrange(4 * k, 4 * k + 4) =~= targets.subrange(4 * (k + 1), 4 * (k + 1) + 4));
            assert(v.subrange(width * k, width * k + width) =~= values.subrange(width * (k + 1), width * (k + 1) + width));
        }
    }
    assert(after =~= before.remove(at));
}

/// Edges with the value at `at` replaced: their values with that one replaced.
proof fn lemma_pairs_update(targets: Seq<u8>, values: Seq<u8>, width: int, at: int, value: Seq<u8>)
    requires
        targets.len() % 4 == 0,
        0 <= width,
        values.len() == width * (targets.len() / 4),
        0 <= at < targets.len() / 4,
        value.len() == width,
    ensures
        pairs(
            targets,
            values.subrange(0, width * at) + value + values.subrange(width * at + width, values.len() as int),
            width,
        ) == pairs(targets, values, width).update(at, (pairs(targets, values, width)[at].0, value)),
{
    let n = (targets.len() / 4) as int;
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
proof fn lemma_inserted(d: Seq<u8>, targets: Seq<u8>, out: Seq<u8>, spot: (int, int, int), target: u32, value: Seq<u8>)
    requires
        ({
            let (n, at, v) = spot;
            let w = value.len() as int;
            &&& d.len() == DATA
            &&& 0 <= at <= n
            &&& 4 * (n + 1) <= v
            &&& v + (n + 1) * w <= DATA
            &&& (n + 1) * w == n * w + w
            &&& at * w <= n * w
            &&& targets == put2(d, 4 * at, u32_bytes(target), d.subrange(4 * at, 4 * n))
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
            &&& out.subrange(0, 4 * n + 4) == d.subrange(0, 4 * at) + u32_bytes(target) + d.subrange(4 * at, 4 * n)
            &&& out.subrange(v, v + (n + 1) * w) == d.subrange(v, v + at * w) + value + d.subrange(v + at * w, v + n * w)
            &&& forall|i: int| v + (n + 1) * w <= i < DATA ==> out[i] == d[i]
        }),
{
    let (n, at, v) = spot;
    let w = value.len() as int;
    lemma_u32();
    assert(u32_bytes(target).len() == 4);
    let tc = d.subrange(4 * at, 4 * n);
    let vc = d.subrange(v + at * w, v + n * w);
    lemma_put2(d, 4 * at, u32_bytes(target), tc);
    if w > 0 {
        lemma_put2(targets, v + at * w, value, vc);
    }
    assert(out.subrange(0, 4 * n + 4) =~= d.subrange(0, 4 * at) + u32_bytes(target) + tc) by {
        assert forall|i: int| 0 <= i < 4 * n + 4 implies out[i] == targets[i] by {}
    }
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
        was.tier matches Tier::Inline { count, data } && now.tier matches Tier::Inline { count: c, data: o } && {
            let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int));
            &&& c == count + 1
            &&& (n + 1) * (4 + w) <= slot.room()
            &&& 0 <= at <= n
            &&& forall|k: int| 0 <= k < at ==> #[trigger] key_of(data@, k) <= edge.0
            &&& at < n ==> key_of(data@, at) > edge.0
            &&& o@.subrange(0, 4 * n + 4) == data@.subrange(0, 4 * at) + u32_bytes(edge.0) + data@.subrange(4 * at, 4 * n)
            &&& o@.subrange(v, v + (n + 1) * w)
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
    if let (Tier::Inline { count, data }, Tier::Inline { data: o, .. }) = (was.tier, now.tier) {
        let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int));
        let d = data@;
        slot.lemma_room(n + 1, w);
        lemma_u32();
        assert(u32_bytes(edge.0).len() == 4);
        assert(at * w == w * at && n * w == w * n && (n + 1) * w == w * (n + 1)) by (nonlinear_arith);
        lemma_stride(w, at, n);
        lemma_stride(w, n, n + 1);
        let t0 = d.subrange(0, 4 * n);
        let v0 = d.subrange(v, v + n * w);
        assert(v0.len() == w * n && t0.len() == 4 * n);
        assert(o@.subrange(0, 4 * n + 4) =~= t0.subrange(0, 4 * at) + u32_bytes(edge.0) + t0.subrange(4 * at, 4 * n));
        assert(o@.subrange(v, v + (n + 1) * w) =~= v0.subrange(0, w * at) + edge.1 + v0.subrange(w * at, w * n));
        lemma_pairs_insert(t0, v0, w, at, edge);
        let before = pairs(t0, v0, w);
        assert forall|k: int| 0 <= k < at implies #[trigger] before[k].0 <= edge.0 by {
            lemma_prefix_words(d, n, k);
        }
        if at < n {
            lemma_prefix_words(d, n, at);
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
        was.tier matches Tier::Inline { count, data } && {
            let n = count as int;
            &&& 0 <= at <= n
            &&& forall|k: int| 0 <= k < at ==> #[trigger] key_of(data@, k) <= edge.0
            &&& at < n ==> key_of(data@, at) > edge.0
        },
    ensures
        was.tier matches Tier::Inline { count, data } && {
            let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int));
            &&& 4 * n <= v
            &&& v + n * w <= slot.room()
            &&& slot.room() <= DATA
            &&& n <= 5
            &&& was.held(slot, width).edges(w) == pairs(data@.subrange(0, 4 * n), data@.subrange(v, v + n * w), w)
        },
        sorted(was.held(slot, width).edges(width.size() as int))
            ==> sorted(was.held(slot, width).edges(width.size() as int).insert(at, edge)),
{
    was.lemma_inline(slot, width);
    if let Tier::Inline { count, data } = was.tier {
        let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int));
        let d = data@;
        slot.lemma_room(n, w);
        assert(n * w == w * n) by (nonlinear_arith);
        let before = pairs(d.subrange(0, 4 * n), d.subrange(v, v + n * w), w);
        assert forall|k: int| 0 <= k < at implies #[trigger] before[k].0 <= edge.0 by {
            lemma_prefix_words(d, n, k);
        }
        if at < n {
            lemma_prefix_words(d, n, at);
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

/// An inline head `now` whose data is `was`'s without edge `at` holds `was`'s edges without
/// that one.
proof fn lemma_removed(was: Head, now: Head, slot: Slot, width: Width, at: int)
    requires
        width.size() <= MAX_WIDTH,
        was.fits(slot),
        was.laid(slot, width),
        now.key == was.key,
        was.tier matches Tier::Inline { count, data } && now.tier matches Tier::Inline { count: c, data: o } && {
            let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int));
            &&& c + 1 == count
            &&& 0 <= at < n
            &&& o@.subrange(0, 4 * n - 4) == data@.subrange(0, 4 * at) + data@.subrange(4 * at + 4, 4 * n)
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
    if let (Tier::Inline { count, data }, Tier::Inline { data: o, .. }) = (was.tier, now.tier) {
        let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int));
        let d = data@;
        slot.lemma_room(n, w);
        assert(at * w == w * at && n * w == w * n && (n - 1) * w == w * (n - 1) && (n - 1) * (4 + w) <= n * (4 + w)) by (nonlinear_arith)
            requires 1 <= n, 0 <= w;
        lemma_stride(w, at, n);
        let t0 = d.subrange(0, 4 * n);
        let v0 = d.subrange(v, v + n * w);
        assert(o@.subrange(0, 4 * n - 4) =~= t0.subrange(0, 4 * at) + t0.subrange(4 * at + 4, 4 * n));
        assert(o@.subrange(v, v + (n - 1) * w) =~= v0.subrange(0, w * at) + v0.subrange(w * at + w, w * n));
        lemma_pairs_remove(t0, v0, w, at);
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
        was.tier matches Tier::Inline { count, data } && now.tier matches Tier::Inline { count: c, data: o } && {
            let v = slot.values_at(width.size() as int);
            &&& c == count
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
    if let (Tier::Inline { count, data }, Tier::Inline { data: o, .. }) = (was.tier, now.tier) {
        let (n, w, v) = (count as int, width.size() as int, slot.values_at(width.size() as int));
        let d = data@;
        slot.lemma_room(n, w);
        assert(at * w == w * at && n * w == w * n) by (nonlinear_arith);
        lemma_stride(w, at, n);
        let t0 = d.subrange(0, 4 * n);
        let v0 = d.subrange(v, v + n * w);
        assert(o@.subrange(0, 4 * n) =~= t0);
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

/// Target `k` of an inline bucket's data.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * k + 4 <= DATA,
    ensures
        r == key_of(data@, k as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline]
fn word_at(data: &[u8; DATA], k: usize) -> u32 {
    let at = k * 4;
    let word = [data[at], data[at + 1], data[at + 2], data[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_key(data@, k as int, word@);
    }
    le::u32_from(word)
}

/// How many of the first `n` targets of `data` come before the first one `stop` stops at when
/// seeking `target`: `n` if none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        4 * n <= DATA,
    ensures
        r <= n,
        forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] key_of(data@, j), target),
        r < n ==> stop.spec_at(key_of(data@, r as int), target),
))]
#[inline]
fn seek(data: &[u8; DATA], n: usize, target: u32, stop: Stop) -> usize {
    let mut k = 0;
    // Bound: constant: an inline bucket's entries lie in `DATA` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            4 * n <= DATA,
            forall|j: int| 0 <= j < k ==> !stop.spec_at(#[trigger] key_of(data@, j), target),
        decreases n - k,
    ))]
    while k < n {
        if stop.at(word_at(data, k), target) {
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
        4 * (n + 1) <= values,
        values + (n + 1) * edge.1@.len() <= DATA,
    ensures
        ({
            let (n, at, v, w, d) = (n as int, at as int, values as int, edge.1@.len() as int, data@);
            &&& r@.subrange(0, 4 * n + 4) == d.subrange(0, 4 * at) + u32_bytes(edge.0) + d.subrange(4 * at, 4 * n)
            &&& r@.subrange(v, v + (n + 1) * w) == d.subrange(v, v + at * w) + edge.1@ + d.subrange(v + at * w, v + n * w)
            &&& forall|i: int| v + (n + 1) * w <= i < DATA ==> r@[i] == d[i]
        }),
))]
fn inserted(
    data: &[u8; DATA],
    n: usize,
    at: usize,
    values: usize,
    edge: (u32, &[u8]),
) -> [u8; DATA] {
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
    le::put_u32(&mut out, at * 4, target);
    if at < n {
        le::put(&mut out, at * 4 + 4, le::slice(data, at * 4, (n - at) * 4));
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
        lemma_u32();
        assert(u32_bytes(target).len() == 4);
        let tc = d.subrange(4 * ai, 4 * ni);
        let vc = d.subrange(v + ai * wi, v + ni * wi);
        if at == n {
            assert(placed(placed(d, 4 * ai, u32_bytes(target)), 4 * ai + 4, tc) =~= placed(d, 4 * ai, u32_bytes(target)));
        }
        assert(targets == put2(d, 4 * ai, u32_bytes(target), tc));
        if w > 0 {
            if at == n {
                assert(placed(placed(targets, v + ai * wi, value@), v + ai * wi + wi, vc) =~= placed(targets, v + ai * wi, value@));
            }
            assert(out@ == put2(targets, v + ai * wi, value@, vc));
        }
        lemma_inserted(d, targets, out@, (ni, ai, v), target, value@);
    }
    out
}

/// The data of an inline bucket's `n` edges in `data`, values from `values`, `width` bytes each,
/// without edge `at`; past the values, the data as it was.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at < n,
        4 * n <= values,
        values + n * width <= DATA,
    ensures
        ({
            let (n, at, v, w, d) = (n as int, at as int, values as int, width as int, data@);
            &&& r@.subrange(0, 4 * n - 4) == d.subrange(0, 4 * at) + d.subrange(4 * at + 4, 4 * n)
            &&& r@.subrange(v, v + (n - 1) * w) == d.subrange(v, v + at * w) + d.subrange(v + at * w + w, v + n * w)
            &&& forall|i: int| v + n * w <= i < DATA ==> r@[i] == d[i]
        }),
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(20))]
fn removed(data: &[u8; DATA], n: usize, at: usize, values: usize, width: usize) -> [u8; DATA] {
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
    le::put(&mut out, at * 4, le::slice(data, at * 4 + 4, rest * 4));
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
        let d = data@;
        let v = values as int;
        let (wi, ai, ni) = (w as int, at as int, n as int);
        let tc = d.subrange(4 * ai + 4, 4 * ni);
        let vc = d.subrange(v + ai * wi + wi, v + ni * wi);
        assert(out@.subrange(0, 4 * ni - 4) =~= d.subrange(0, 4 * ai) + tc) by {
            assert forall|i: int| 0 <= i < 4 * ni - 4 implies out@[i] == targets[i] by {}
        }
        assert(out@.subrange(v, v + (ni - 1) * wi) =~= d.subrange(v, v + ai * wi) + vc);
        assert forall|i: int| v + ni * wi <= i < DATA implies out@[i] == d[i] by {
            assert(targets[i] == d[i]);
        }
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
            old(self).spacious(width, 1),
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
        let Tier::Inline { count, .. } = self.head.tier else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
            let ghost region = bucket_set(old(store), was);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_inline(self.place.slot_of(), width);
        }
        if count < self.slot().cap(value.len()) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let room = self.place.slot_of().room();
                let w = width.size() as int;
                assert((count + 1) * (4 + w) <= room) by (nonlinear_arith)
                    requires count < room / (4 + w), w >= 0, room >= 0;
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
            assert((count + 1) * (4 + w) > room) by (nonlinear_arith)
                requires count >= room / (4 + w), w >= 0, room >= 0;
            self.head.lemma_takes_more(width, 1, self.place.slot_of().size());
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
            old(self).head_of().tier matches Tier::Inline { count, .. }
                && (count + 1) * (4 + width.size()) <= old(self).place_of().slot_of().room(),
        ensures
            final(self).place_of() == old(self).place_of(),
            final(self).head_of().spec_key() == old(self).head_of().spec_key(),
            final(self).head_of().fits(final(self).place_of().slot_of()),
            final(self).head_of().laid(final(self).place_of().slot_of(), width),
            final(self).head_of().tier matches Tier::Inline { count, .. }
                && old(self).head_of().tier matches Tier::Inline { count: was, .. } && count == was + 1,
            final(self).edges_of(width).to_multiset()
                == old(self).edges_of(width).to_multiset().insert((target, value@)),
            sorted(old(self).edges_of(width)) ==> sorted(final(self).edges_of(width)),
    ))]
    pub(super) fn put_inline(&mut self, target: u32, value: &[u8]) {
        let (count, data) = match self.head.tier {
            Tier::Inline { count, data } => (count, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let n = usize::from(count);
        let values = self.slot().cap_bytes(value.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            self.place.slot_of().lemma_room(n + 1, value.len() as int);
        }
        let at = seek(&data, n, target, Stop::Above);
        let out = inserted(&data, n, at, values, (target, value));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
        }
        self.head.tier = Tier::Inline {
            count: count + 1,
            data: out,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            was.lemma_inline(slot, width);
            assert forall|i: int| slot.room() <= i < 20 implies out@[i] == 0 by {
                assert(data@[i] == 0);
            }
            lemma_added(was, self.head, slot, width, at as int, (target, value@));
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
        reason = "Verus has no `u64::from(usize)` or `u32::try_from(usize)`; an inline bucket holds at most 5 edges"
    )]
    fn spill<M: Memory>(&mut self, store: &mut Store<M>, target: u32, value: &[u8]) {
        let (count, data) = match self.head.tier {
            Tier::Inline { count, data } => (count, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let width_len = value.len();
        let n = usize::from(count);
        let values = self.slot().cap_bytes(width_len);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            self.head.lemma_inline(slot, width);
            slot.lemma_room(n as int, width_len as int);
            assert(slot.room() <= DATA);
            assert(n <= 5);
            assert((n + 1) * (4 + width_len) <= 216) by (nonlinear_arith)
                requires n <= 5, width_len <= 32;
        }
        let at = seek(&data, n, target, Stop::Above);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
            let ghost slot = self.place.slot_of();
            let ghost o0 = *store;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_spilled(was, slot, width, at as int, (target, value@));
        }
        let Some(class) = Class::fitting((n as u64 + 1) * (4 + width_len as u64)) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width.size() as int;
            let size = room_of(class.id());
            assert((n + 1) * (4 + w) <= size);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(size, 4 + w);
            assert(n + 1 <= size / (4 + w)) by (nonlinear_arith)
                requires (n + 1) * (4 + w) <= size, 0 <= w, size == (4 + w) * (size / (4 + w)) + size % (4 + w),
                    size % (4 + w) < 4 + w;
            assert(n * width_len == w * n) by (nonlinear_arith)
                requires w == width_len;
        }
        let moved = array::spill_out(
            store,
            class,
            (
                le::slice(&data, 0, n * 4),
                le::slice(&data, values, n * width_len),
            ),
            (u32::from(count), at as u32),
            (target, value),
        );
        self.head.tier = Tier::Array {
            count: u16::from(count) + 1,
            class,
            at: moved,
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
        let data = match self.head.tier {
            Tier::Inline { data, .. } => data,
            Tier::Array { .. } | Tier::Hub { .. } => return 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let count = match self.head.tier {
                Tier::Inline { count, .. } => count,
                _ => 0,
            };
            self.head.lemma_inline(self.place.slot_of(), width);
            let targets = data@.subrange(0, 4 * count);
            assert(targets.len() / 4 == count);
            lemma_prefix_words(data@, count as int, i as int);
            assert(self.edges_of(width)[i as int].0 == u32_of(targets.subrange(4 * i, 4 * i + 4)));
        }
        word_at(&data, index(i))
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
        let (count, data) = match self.head.tier {
            Tier::Inline { count, data } => (count, data),
            Tier::Array { .. } | Tier::Hub { .. } => return None,
        };
        let n = usize::from(count);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_inline(self.place.slot_of(), width);
        }
        let k = seek(&data, n, target, Stop::Equal);
        #[cfg(verus_keep_ghost)]
        proof! {
            let edges = self.edges_of(width);
            assert forall|j: int| 0 <= j < k implies #[trigger] edges[j].0 != target by {
                lemma_prefix_words(data@, n as int, j);
            }
            if k < n {
                lemma_prefix_words(data@, n as int, k as int);
            }
        }
        if k >= n {
            return None;
        }
        let value = match want {
            Want::Target => return Some(k as u32),
            Want::Edge(value) => value,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost edges = self.edges_of(width);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(want == Want::Edge(value));
        }
        let w = value.len();
        let values = self.slot().cap_bytes(w);
        let mut i = k;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < k implies #[trigger] edges[j] != (target, value@) by {
                assert(edges[j].0 != target);
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.head_of().tier is Inline,
                width.size() <= MAX_WIDTH,
                self.head_of().fits(self.place_of().slot_of()),
                self.head_of().laid(self.place_of().slot_of(), width),
                self.head_of().tier matches Tier::Inline { count: c, data: d } && c == count && d == data,
                edges == self.edges_of(width),
                n == count,
                n == edges.len(),
                4 * n <= DATA,
                w == width.size(),
                value@.len() == w,
                values as int == self.place_of().slot_of().values_at(w as int),
                want == Want::Edge(value),
                k <= i <= n,
                forall|j: int| 0 <= j < i ==> #[trigger] edges[j] != (target, value@),
            decreases n - i,
        ))]
        while i < n {
            #[cfg(verus_keep_ghost)]
            proof! {
                let slot = self.place.slot_of();
                self.head.lemma_inline(slot, width);
                lemma_prefix_words(data@, n as int, i as int);
                slot.lemma_room(count as int, w as int);
                lemma_stride(w as int, i as int, count as int);
                assert(w * i == i * w && w * count == count * w) by (nonlinear_arith);
            }
            if word_at(&data, i) == target && same(le::slice(&data, values + i * w, w), value) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(le::window(data@, (values + i * w) as int, w as int) =~= edges[i as int].1);
                    assert(edges[i as int] == (target, value@));
                }
                return Some(i as u32);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if key_of(data@, i as int) == target {
                    assert(le::window(data@, (values + i * w) as int, w as int) =~= edges[i as int].1);
                }
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < n implies !want.admits(#[trigger] edges[j], target) by {
                assert(edges[j] != (target, value@));
            }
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
        let (count, data) = match self.head.tier {
            Tier::Inline { count, data } => (count, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let (n, w) = (usize::from(count), width.len());
        let values = self.slot().cap_bytes(w);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.head.lemma_inline(self.place.slot_of(), width);
            self.place.slot_of().lemma_room(n as int, w as int);
            assert((n - 1) * w <= n * w) by (nonlinear_arith) requires n >= 1, w >= 0;
        }
        let out = removed(&data, n, index(i), values, w);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
        }
        self.head.tier = Tier::Inline {
            count: count - 1,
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
        let data = match self.head.tier {
            Tier::Inline { data, .. } => data,
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let w = out.len();
        let values = self.slot().cap_bytes(w);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            self.head.lemma_inline(slot, width);
            if let Tier::Inline { count, .. } = self.head.tier {
                slot.lemma_room(count as int, w as int);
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
        let (count, mut data) = match self.head.tier {
            Tier::Inline { count, data } => (count, data),
            Tier::Array { .. } | Tier::Hub { .. } => return,
        };
        let w = value.len();
        let values = self.slot().cap_bytes(w);
        #[cfg(verus_keep_ghost)]
        proof! {
            let slot = self.place.slot_of();
            self.head.lemma_inline(slot, width);
            slot.lemma_room(count as int, w as int);
            lemma_stride(w as int, i as int, count as int);
            assert(w * i == i * w && w * count == count * w) by (nonlinear_arith);
        }
        le::put(&mut data, values + index(i) * w, value);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.head;
        }
        self.head.tier = Tier::Inline { count, data };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_set(was, self.head, self.place.slot_of(), width, i as int, value@);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        self.save(store);
    }
}
