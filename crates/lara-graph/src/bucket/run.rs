//! Inserting into and removing from a sorted run of targets in the store: a sorted array, or a
//! hub leaf's sorted part.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`insert_sorted`] keeps the run ascending and adds the
//! target to its multiset; [`remove_index`] keeps it ascending and takes the edge out of its
//! multiset. Every read and move of the run's bytes, [`read_run`], [`scan`], [`insert_at`] and
//! [`remove_at`], is proved against the bytes the store owns for the graph.

#[cfg(verus_keep_ghost)]
use super::SCRATCH;
#[cfg(verus_keep_ghost)]
use super::search::{lemma_read_keys, lemma_run_bytes};
use super::search::{nth, read_as, search, search_before};
#[cfg(verus_keep_ghost)]
use super::search::{nth_in, nth_of, run_ascending};
use super::{Scratch, Want, index, shift};
#[cfg(verus_keep_ghost)]
use super::{pairs, records_kept, sorted};
use crate::edge::MAX_LEN;
use crate::store::Store;
use crate::store::ids::Ids;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u32_bytes, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, lemma_inside, lemma_outside, lemma_window, owned, placed_map};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Runs this long or shorter are read whole rather than searched.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SCAN: u32 = 32;

/// Whether a run this long or shorter holds a target is told by comparing every entry, where the
/// memory lends its bytes: 64 comparisons without a branch take less time than the one or two
/// that a scan or a search foretells wrong.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WHOLE: u32 = 64;

/// Bytes of a run read whole.
const SCAN_BYTES: usize = 128;

/// The arrays a run of edges lies in, targets then values, and how wide its targets are.
pub(super) type Run = ((u64, u64), Ids);

#[cfg(verus_keep_ghost)]
verus! {

/// The `count` targets at `at`.
pub(super) open spec fn run_of<M: Memory>(store: &Store<M>, at: int, count: int, ids: Ids) -> Seq<u32> {
    Seq::new(count as nat, |k: int| nth_of(store, at, k, ids))
}

/// `s` is ascending.
pub(super) open spec fn ascending_seq(s: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < s.len() ==> #[trigger] s[a] <= #[trigger] s[b]
}

/// The run at `at` is ascending exactly when its sequence is.
proof fn lemma_run_ascending<M: Memory>(store: &Store<M>, at: int, count: int, ids: Ids)
    requires
        0 <= count,
    ensures
        run_ascending(store, at, count, ids) <==> ascending_seq(run_of(store, at, count, ids)),
{
    let s = run_of(store, at, count, ids);
    if ascending_seq(s) {
        assert forall|a: int, b: int| 0 <= a <= b < count implies #[trigger] nth_of(store, at, a, ids)
            <= #[trigger] nth_of(store, at, b, ids) by {
            assert(s[a] <= s[b]);
        }
    }
    if run_ascending(store, at, count, ids) {
        assert forall|a: int, b: int| 0 <= a <= b < s.len() implies #[trigger] s[a] <= #[trigger] s[b] by {
            assert(nth_of(store, at, a, ids) <= nth_of(store, at, b, ids));
        }
    }
}

/// Inserting `t` at `i`, after every element not above it and before every one above it, keeps
/// an ascending sequence ascending.
proof fn lemma_insert_ascending(s: Seq<u32>, i: int, t: u32)
    requires
        ascending_seq(s),
        0 <= i <= s.len(),
        forall|k: int| 0 <= k < i ==> #[trigger] s[k] <= t,
        forall|k: int| i <= k < s.len() ==> t <= #[trigger] s[k],
    ensures
        ascending_seq(s.insert(i, t)),
{
    let r = s.insert(i, t);
    assert forall|a: int, b: int| 0 <= a <= b < r.len() implies #[trigger] r[a] <= #[trigger] r[b] by {
        if a < i && b > i {
            assert(s[a] <= s[b - 1]);
        } else if a > i {
            assert(s[a - 1] <= s[b - 1]);
        } else if b < i {
            assert(s[a] <= s[b]);
        }
    }
}

/// Removing an element keeps an ascending sequence ascending.
proof fn lemma_remove_ascending(s: Seq<u32>, i: int)
    requires
        ascending_seq(s),
        0 <= i < s.len(),
    ensures
        ascending_seq(s.remove(i)),
{
    let r = s.remove(i);
    assert forall|a: int, b: int| 0 <= a <= b < r.len() implies #[trigger] r[a] <= #[trigger] r[b] by {
        let (x, y) = (if a < i { a } else { a + 1 }, if b < i { b } else { b + 1 });
        assert(s[x] <= s[y]);
    }
}

/// `size` of the `len` bytes `map` holds at `at`, from byte `j`, are those it holds there.
proof fn lemma_within(map: Map<nat, u8>, at: int, len: int, j: int, size: int)
    requires
        0 <= at,
        0 <= j,
        0 <= size,
        j + size <= len,
    ensures
        bytes_of(map, at as nat, len as nat).subrange(j, j + size) == bytes_of(map, (at + j) as nat, size as nat),
{
    assert(bytes_of(map, at as nat, len as nat).subrange(j, j + size) =~= bytes_of(map, (at + j) as nat, size as nat));
}

/// The `count` items of `size` bytes each that `map` holds from `at`.
pub(super) open spec fn items(map: Map<nat, u8>, at: int, count: int, size: int) -> Seq<Seq<u8>> {
    Seq::new(count as nat, |k: int| bytes_of(map, (at + size * k) as nat, size as nat))
}

/// The values of the `count` edges whose values, `width` bytes each, start at `at`.
pub(super) open spec fn vals_of<M: Memory>(store: &Store<M>, at: int, count: int, width: int) -> Seq<Seq<u8>> {
    items(store.owned(), at, count, width)
}

/// Item `k` of a run lies within the run's `count` items.
proof fn lemma_item_in(size: int, k: int, count: int)
    requires
        0 <= size,
        0 <= k < count,
    ensures
        0 <= size * k,
        size * k + size <= size * count,
        size * (k + 1) == size * k + size,
{
    assert(size * k + size <= size * count && 0 <= size * k && size * (k + 1) == size * k + size) by (nonlinear_arith)
        requires 0 <= size, 0 <= k < count;
}

/// Moving the items from `i` on up one and writing `item` at `i` inserts it there.
proof fn lemma_items_insert(before: Map<nat, u8>, after: Map<nat, u8>, at: int, place: (int, int), size: int, item: Seq<u8>)
    requires
        0 <= at,
        0 < size,
        0 <= place.1 <= place.0,
        item.len() == size,
        owned(before, at, size * (place.0 + 1)),
        after == placed_map(
            placed_map(
                before,
                at + size * (place.1 + 1),
                bytes_of(before, (at + size * place.1) as nat, (size * (place.0 - place.1)) as nat),
            ),
            at + size * place.1,
            item,
        ),
    ensures
        items(after, at, place.0 + 1, size) == items(before, at, place.0, size).insert(place.1, item),
{
    let (count, i) = place;
    let moved = bytes_of(before, (at + size * i) as nat, (size * (count - i)) as nat);
    let mid = placed_map(before, at + size * (i + 1), moved);
    lemma_item_in(size, i, count + 1);
    assert(size * (count - i) == size * count - size * i) by (nonlinear_arith);
    assert(size * (count + 1) == size * count + size) by (nonlinear_arith);
    assert forall|k: int| 0 <= k <= count implies #[trigger] items(after, at, count + 1, size)[k]
        == items(before, at, count, size).insert(i, item)[k] by {
        lemma_item_in(size, k, count + 1);
        if k < i {
            lemma_item_in(size, k, i);
            lemma_outside(before, at + size * (i + 1), moved, at + size * k, size);
            lemma_outside(mid, at + size * i, item, at + size * k, size);
        } else if k == i {
            lemma_inside(mid, at + size * i, item, 0, size);
            assert(item.subrange(0, size) =~= item);
        } else {
            lemma_item_in(size, k - 1, count);
            lemma_item_in(size, i, k);
            assert(size * (k - i - 1) == size * (k - 1) - size * i) by (nonlinear_arith);
            lemma_outside(mid, at + size * i, item, at + size * k, size);
            lemma_inside(before, at + size * (i + 1), moved, size * (k - i - 1), size);
            lemma_window(before, (at + size * i) as nat, (size * (count - i)) as nat, (size * (k - i - 1)) as nat, size as nat);
        }
    }
    assert(items(after, at, count + 1, size) =~= items(before, at, count, size).insert(i, item));
}

/// Moving the items after `i` down one removes item `i`.
proof fn lemma_items_remove(before: Map<nat, u8>, after: Map<nat, u8>, at: int, place: (int, int), size: int)
    requires
        0 <= at,
        0 < size,
        0 <= place.1 < place.0,
        owned(before, at, size * place.0),
        after == placed_map(
            before,
            at + size * place.1,
            bytes_of(before, (at + size * (place.1 + 1)) as nat, (size * (place.0 - place.1 - 1)) as nat),
        ),
    ensures
        items(after, at, place.0 - 1, size) == items(before, at, place.0, size).remove(place.1),
{
    let (count, i) = place;
    let moved = bytes_of(before, (at + size * (i + 1)) as nat, (size * (count - i - 1)) as nat);
    lemma_item_in(size, i, count);
    assert(size * (count - i - 1) == size * count - size * (i + 1)) by (nonlinear_arith);
    assert forall|k: int| 0 <= k < count - 1 implies #[trigger] items(after, at, count - 1, size)[k]
        == items(before, at, count, size).remove(i)[k] by {
        lemma_item_in(size, k, count);
        lemma_item_in(size, k + 1, count);
        if k < i {
            lemma_item_in(size, k, i);
            lemma_outside(before, at + size * i, moved, at + size * k, size);
        } else {
            assert(size * (k - i) == size * k - size * i) by (nonlinear_arith);
            assert(size * (k + 1) - size * (i + 1) == size * (k - i)) by (nonlinear_arith);
            lemma_inside(before, at + size * i, moved, size * (k - i), size);
            lemma_window(before, (at + size * (i + 1)) as nat, (size * (count - i - 1)) as nat, (size * (k - i)) as nat, size as nat);
        }
    }
    assert(items(after, at, count - 1, size) =~= items(before, at, count, size).remove(i));
}

/// `after` holds what `before` did but in the arrays at `arrays`, for `count` edges with values of
/// `width` bytes.
pub(super) open spec fn kept_outside(after: Map<nat, u8>, before: Map<nat, u8>, arrays: (u64, u64), count: int, width: int, ids: Ids) -> bool {
    &&& after.dom() == before.dom()
    &&& forall|a: nat| #[trigger] before.contains_key(a) && !(arrays.0 <= a < arrays.0 + ids.off(count))
        && !(arrays.1 <= a < arrays.1 + width * count) ==> after[a] == before[a]
}

/// The values' moves and write of an insert at index `place.1` of `place.0` edges, after the
/// targets' (which leave the values as they were), insert `value` there.
proof fn lemma_values_inserted(o0: Map<nat, u8>, o2: Map<nat, u8>, after: Map<nat, u8>, arrays: (u64, u64), place: (int, int), value: Seq<u8>)
    requires
        0 < value.len(),
        0 <= place.1 <= place.0,
        owned(o0, arrays.1 as int, value.len() * (place.0 + 1)),
        o2.dom() == o0.dom(),
        forall|a: nat| arrays.1 <= a < arrays.1 + value.len() * (place.0 + 1) ==> #[trigger] o2[a] == o0[a],
        after == placed_map(
            placed_map(
                o2,
                arrays.1 + (place.1 + 1) * value.len(),
                bytes_of(o2, (arrays.1 + place.1 * value.len()) as nat, ((place.0 - place.1) * value.len()) as nat),
            ),
            arrays.1 + place.1 * value.len(),
            value,
        ),
    ensures
        items(after, arrays.1 as int, place.0 + 1, value.len() as int)
            == items(o0, arrays.1 as int, place.0, value.len() as int).insert(place.1, value),
{
    let (v, w, i, count) = (arrays.1 as int, value.len() as int, place.1, place.0);
    assert((i + 1) * w == w * (i + 1) && i * w == w * i && (count - i) * w == w * (count - i)) by (nonlinear_arith);
    lemma_items_insert(o2, after, v, place, w, value);
    assert forall|k: int| 0 <= k < count implies #[trigger] items(o2, v, count, w)[k] == items(o0, v, count, w)[k] by {
        lemma_item_in(w, k, count + 1);
        assert(bytes_of(o2, (v + w * k) as nat, w as nat) =~= bytes_of(o0, (v + w * k) as nat, w as nat));
    }
    assert(items(o2, v, count, w) =~= items(o0, v, count, w));
}

/// The values' move of a removal of index `place.1` of `place.0` edges, after the targets' (which
/// leave the values as they were), removes that value.
proof fn lemma_values_removed(o0: Map<nat, u8>, o1: Map<nat, u8>, after: Map<nat, u8>, arrays: (u64, u64), place: (int, int), width: int)
    requires
        0 < width,
        0 <= place.1 < place.0,
        owned(o0, arrays.1 as int, width * place.0),
        o1.dom() == o0.dom(),
        forall|a: nat| arrays.1 <= a < arrays.1 + width * place.0 ==> #[trigger] o1[a] == o0[a],
        after == placed_map(
            o1,
            arrays.1 + place.1 * width,
            bytes_of(o1, (arrays.1 + (place.1 + 1) * width) as nat, ((place.0 - place.1 - 1) * width) as nat),
        ),
    ensures
        items(after, arrays.1 as int, place.0 - 1, width) == items(o0, arrays.1 as int, place.0, width).remove(place.1),
{
    let (v, i, count) = (arrays.1 as int, place.1, place.0);
    assert((i + 1) * width == width * (i + 1) && i * width == width * i && (count - i - 1) * width == width * (count - i - 1)) by (nonlinear_arith);
    lemma_items_remove(o1, after, v, place, width);
    assert forall|k: int| 0 <= k < count implies #[trigger] items(o1, v, count, width)[k] == items(o0, v, count, width)[k] by {
        lemma_item_in(width, k, count);
        assert(bytes_of(o1, (v + width * k) as nat, width as nat) =~= bytes_of(o0, (v + width * k) as nat, width as nat));
    }
    assert(items(o1, v, count, width) =~= items(o0, v, count, width));
}

/// The `count` edges of the arrays at `arrays`, with values of `width` bytes, in order.
pub(super) open spec fn run_edges<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int, ids: Ids) -> Seq<(u32, Seq<u8>)> {
    zip(run_of(store, arrays.0 as int, count, ids), vals_of(store, arrays.1 as int, count, width))
}

/// Targets paired with values.
pub(super) open spec fn zip(targets: Seq<u32>, values: Seq<Seq<u8>>) -> Seq<(u32, Seq<u8>)> {
    Seq::new(targets.len(), |k: int| (targets[k], values[k]))
}

/// Inserting into both sides, or removing from both, does so to their pairs.
pub(super) proof fn lemma_zip(targets: Seq<u32>, values: Seq<Seq<u8>>, i: int, edge: (u32, Seq<u8>))
    requires
        targets.len() == values.len(),
        0 <= i <= targets.len(),
    ensures
        zip(targets.insert(i, edge.0), values.insert(i, edge.1)) == zip(targets, values).insert(i, edge),
        i < targets.len() ==> zip(targets.remove(i), values.remove(i)) == zip(targets, values).remove(i),
        sorted(zip(targets, values)) <==> ascending_seq(targets),
{
    assert(zip(targets.insert(i, edge.0), values.insert(i, edge.1)) =~= zip(targets, values).insert(i, edge));
    if i < targets.len() {
        assert(zip(targets.remove(i), values.remove(i)) =~= zip(targets, values).remove(i));
    }
    let z = zip(targets, values);
    if ascending_seq(targets) {
        assert forall|a: int, b: int| 0 <= a <= b < z.len() implies #[trigger] z[a].0 <= #[trigger] z[b].0 by {
            assert(targets[a] <= targets[b]);
        }
    }
    if sorted(z) {
        assert forall|a: int, b: int| 0 <= a <= b < targets.len() implies #[trigger] targets[a] <= #[trigger] targets[b] by {
            assert(z[a].0 <= z[b].0);
        }
    }
}

/// Two stores that agree on the arrays at `arrays` hold the same edges there.
pub(super) proof fn lemma_same_edges<M: Memory>(a: &Store<M>, b: &Store<M>, arrays: (u64, u64), count: int, width: int, ids: Ids)
    requires
        0 <= count,
        0 <= width,
        forall|x: nat| arrays.0 <= x < arrays.0 + ids.off(count) ==> #[trigger] a.owned()[x] == b.owned()[x],
        forall|x: nat| arrays.1 <= x < arrays.1 + width * count ==> #[trigger] a.owned()[x] == b.owned()[x],
    ensures
        run_edges(a, arrays, count, width, ids) == run_edges(b, arrays, count, width, ids),
{
    assert forall|k: int| 0 <= k < count implies #[trigger] run_edges(a, arrays, count, width, ids)[k]
        == run_edges(b, arrays, count, width, ids)[k] by {
        lemma_item_in(width, k, count);
        assert(bytes_of(a.owned(), (arrays.0 + ids.off(k)) as nat, ids.size() as nat) =~= bytes_of(b.owned(), (arrays.0 + ids.off(k)) as nat, ids.size() as nat));
        assert(bytes_of(a.owned(), (arrays.1 + width * k) as nat, width as nat)
            =~= bytes_of(b.owned(), (arrays.1 + width * k) as nat, width as nat));
    }
    assert(run_edges(a, arrays, count, width, ids) =~= run_edges(b, arrays, count, width, ids));
}

/// Sorted edges are an ascending run, and their targets are its.
pub(super) proof fn lemma_sorted_run<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int, ids: Ids)
    requires
        0 <= count,
        sorted(run_edges(store, arrays, count, width, ids)),
    ensures
        run_ascending(store, arrays.0 as int, count, ids),
        forall|k: int| 0 <= k < count ==> #[trigger] run_edges(store, arrays, count, width, ids)[k].0 == nth_of(store, arrays.0 as int, k, ids),
{
    let (t, v) = (run_of(store, arrays.0 as int, count, ids), vals_of(store, arrays.1 as int, count, width));
    lemma_zip(t, v, 0, (0, Seq::empty()));
    lemma_run_ascending(store, arrays.0 as int, count, ids);
}

/// Value `i` of `count` lies within the values' array.
pub(super) proof fn lemma_item_bounds(arrays: (u64, u64), count: int, width: int, i: int)
    requires
        0 <= width,
        0 <= i < count,
    ensures
        0 <= width * i,
        width * i + width <= width * count,
{
    lemma_item_in(width, i, count);
}

/// Writing value `i` of an array replaces that edge's value, and keeps the edges sorted.
pub(super) proof fn lemma_set_value<M: Memory>(before: &Store<M>, after: &Store<M>, arrays: (u64, u64), count: int, width: int, i: int, value: Seq<u8>, ids: Ids)
    requires
        arrays_wf(before, arrays, count, width, ids),
        0 <= i < count,
        value.len() == width,
        after.owned() == placed_map(before.owned(), arrays.1 + width * i, value),
    ensures
        ({
            let edges = run_edges(before, arrays, count, width, ids);
            run_edges(after, arrays, count, width, ids) == edges.update(i, (edges[i].0, value))
        }),
        sorted(run_edges(before, arrays, count, width, ids)) ==> sorted(run_edges(after, arrays, count, width, ids)),
        kept_outside(after.owned(), before.owned(), arrays, count, width, ids),
{
    let (e0, e1) = (run_edges(before, arrays, count, width, ids), run_edges(after, arrays, count, width, ids));
    lemma_item_in(width, i, count);
    if width > 0 {
        assert forall|k: int| 0 <= k < count implies #[trigger] e1[k] == e0.update(i, (e0[i].0, value))[k] by {
            lemma_item_in(width, k, count);
            lemma_outside(before.owned(), arrays.1 + width * i, value, arrays.0 + ids.off(k), ids.size());
            if k == i {
                lemma_inside(before.owned(), arrays.1 + width * i, value, 0, width);
                assert(value.subrange(0, width) =~= value);
            } else if k < i {
                lemma_item_in(width, k, i);
                lemma_outside(before.owned(), arrays.1 + width * i, value, arrays.1 + width * k, width);
            } else {
                lemma_item_in(width, i, k);
                lemma_outside(before.owned(), arrays.1 + width * i, value, arrays.1 + width * k, width);
            }
        }
    } else {
        assert(after.owned() =~= before.owned());
        assert forall|k: int| 0 <= k < count implies #[trigger] e1[k] == e0.update(i, (e0[i].0, value))[k] by {
            assert(e1[k].1 =~= e0.update(i, (e0[i].0, value))[k].1);
        }
    }
    assert(e1 =~= e0.update(i, (e0[i].0, value)));
    if sorted(e0) {
        assert forall|a: int, b: int| 0 <= a <= b < e1.len() implies #[trigger] e1[a].0 <= #[trigger] e1[b].0 by {
            assert(e0[a].0 <= e0[b].0);
        }
    }
}

/// The `count` items of `size` bytes each in `bytes`.
pub(super) open spec fn split(bytes: Seq<u8>, count: int, size: int) -> Seq<Seq<u8>> {
    Seq::new(count as nat, |k: int| bytes.subrange(size * k, size * k + size))
}

/// `map` with `data` written at `at`, or as it was when `data` is empty.
pub(super) open spec fn put_map(map: Map<nat, u8>, at: int, data: Seq<u8>) -> Map<nat, u8> {
    if data.len() == 0 { map } else { placed_map(map, at, data) }
}

/// Writing the first `i` of `count` items of `source`, then `item`, then the rest, one after
/// another from `at`, lays them out with `item` inserted at `i`.
pub(super) proof fn lemma_laid(before: Map<nat, u8>, after: Map<nat, u8>, at: int, place: (int, int), size: int, parts: (Seq<u8>, Seq<u8>))
    requires
        0 <= at,
        0 < size,
        0 <= place.1 <= place.0,
        parts.0.len() == size * place.0,
        parts.1.len() == size,
        owned(before, at, size * (place.0 + 1)),
        after == put_map(
            placed_map(put_map(before, at, parts.0.subrange(0, size * place.1)), at + size * place.1, parts.1),
            at + size * (place.1 + 1),
            parts.0.subrange(size * place.1, size * place.0),
        ),
    ensures
        items(after, at, place.0 + 1, size) == split(parts.0, place.0, size).insert(place.1, parts.1),
        after.dom() == before.dom(),
        forall|a: nat| before.contains_key(a) && !(at <= a < at + size * (place.0 + 1)) ==> #[trigger] after[a] == before[a],
{
    let (count, i) = place;
    let (source, item) = parts;
    let head = source.subrange(0, size * i);
    let tail = source.subrange(size * i, size * count);
    lemma_item_in(size, i, count + 1);
    assert(size * (count + 1) == size * count + size) by (nonlinear_arith);
    assert(size * i <= size * count) by (nonlinear_arith) requires 0 <= i <= count, 0 < size;
    let m1 = put_map(before, at, head);
    let m2 = placed_map(m1, at + size * i, item);
    assert(m1.dom() == before.dom() && after.dom() == before.dom());
    assert forall|k: int| 0 <= k <= count implies #[trigger] items(after, at, count + 1, size)[k]
        == split(source, count, size).insert(i, item)[k] by {
        lemma_item_in(size, k, count + 1);
        let x = at + size * k;
        if k < i {
            lemma_item_in(size, k, i);
            assert forall|j: int| 0 <= j < size implies #[trigger] after[(x + j) as nat] == source[size * k + j] by {
                assert(before.dom().contains((x + j) as nat));
            }
            assert(bytes_of(after, x as nat, size as nat) =~= source.subrange(size * k, size * k + size));
        } else if k == i {
            assert forall|j: int| 0 <= j < size implies #[trigger] after[(x + j) as nat] == item[j] by {
                assert(before.dom().contains((x + j) as nat));
            }
            assert(bytes_of(after, x as nat, size as nat) =~= item);
        } else {
            lemma_item_in(size, k - 1, count);
            lemma_item_in(size, i, k);
            assert(size * k == size * (k - 1) + size) by (nonlinear_arith);
            assert forall|j: int| 0 <= j < size implies #[trigger] after[(x + j) as nat] == source[size * (k - 1) + j] by {
                assert(before.dom().contains((x + j) as nat));
            }
            assert(bytes_of(after, x as nat, size as nat) =~= source.subrange(size * (k - 1), size * (k - 1) + size));
        }
    }
    assert(items(after, at, count + 1, size) =~= split(source, count, size).insert(i, item));
}

/// The items of a run of targets spell its targets, and the items of bytes the targets they do.
pub(super) proof fn lemma_items_spell(map: Map<nat, u8>, at: int, bytes: Seq<u8>, count: int, ids: Ids)
    ensures
        forall|k: int| 0 <= k < count ==> ids.word(#[trigger] items(map, at, count, ids.size())[k]) == nth_in(map, at, k, ids),
        forall|k: int| 0 <= k < count && ids.off(count) <= bytes.len()
            ==> ids.word(#[trigger] split(bytes, count, ids.size())[k]) == ids.all(bytes)[k],
{
    assert forall|k: int| 0 <= k < count implies ids.size() * k == ids.off(k) by {
        ids.lemma_off(k);
    }
    assert forall|k: int| 0 <= k < count implies ids.word(#[trigger] items(map, at, count, ids.size())[k]) == nth_in(map, at, k, ids) by {
        ids.lemma_off(k);
    }
    assert forall|k: int| 0 <= k < count && ids.off(count) <= bytes.len()
        implies ids.word(#[trigger] split(bytes, count, ids.size())[k]) == ids.all(bytes)[k] by {
        ids.lemma_off(k);
    }
}

/// Arrays whose targets and values are those of `count` edges in `targets` and `values` with
/// `edge` inserted at `i` hold those edges.
pub(super) proof fn lemma_laid_edges<M: Memory>(store: &Store<M>, arrays: (u64, u64), place: (int, int), width: int, source: (Seq<u8>, Seq<u8>), edge: (u32, Seq<u8>), ids: Ids)
    requires
        0 <= place.1 <= place.0,
        0 <= width,
        ids.holds(edge.0),
        source.0.len() == ids.off(place.0),
        source.1.len() == width * place.0,
        edge.1.len() == width,
        items(store.owned(), arrays.0 as int, place.0 + 1, ids.size())
            == split(source.0, place.0, ids.size()).insert(place.1, ids.spelled(edge.0)),
        width > 0 ==> items(store.owned(), arrays.1 as int, place.0 + 1, width) == split(source.1, place.0, width).insert(place.1, edge.1),
    ensures
        run_edges(store, arrays, place.0 + 1, width, ids) == pairs(ids.all(source.0), source.1, width).insert(place.1, edge),
{
    let (n, i) = place;
    ids.lemma_spelled();
    lemma_items_spell(store.owned(), arrays.0 as int, source.0, n + 1, ids);
    lemma_items_spell(store.owned(), arrays.0 as int, source.0, n, ids);
    let (after, want) = (run_edges(store, arrays, n + 1, width, ids), pairs(ids.all(source.0), source.1, width).insert(i, edge));
    assert forall|k: int| 0 <= k <= n implies #[trigger] after[k] == want[k] by {
        let t = items(store.owned(), arrays.0 as int, n + 1, ids.size())[k];
        assert(after[k].0 == ids.word(t));
        if width > 0 {
            assert(after[k].1 == items(store.owned(), arrays.1 as int, n + 1, width)[k]);
        } else {
            assert(after[k].1 =~= want[k].1);
        }
        if k > i {
            lemma_item_in(width, k - 1, n);
            assert(width * k == width * (k - 1) + width) by (nonlinear_arith);
        } else if k < i {
            lemma_item_in(width, k, n);
        }
    }
    assert(after =~= want);
}

/// The edges whose targets and values were read from the arrays at `arrays` are the arrays'.
pub(super) proof fn lemma_pairs_read<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int, ids: Ids)
    requires
        0 <= count,
        0 <= width,
    ensures
        pairs(
            ids.all(bytes_of(store.owned(), arrays.0 as nat, ids.off(count) as nat)),
            bytes_of(store.owned(), arrays.1 as nat, (width * count) as nat),
            width,
        ) == run_edges(store, arrays, count, width, ids),
{
    let (t, v) = (ids.all(bytes_of(store.owned(), arrays.0 as nat, ids.off(count) as nat)), bytes_of(store.owned(), arrays.1 as nat, (width * count) as nat));
    lemma_run_bytes(store.owned(), arrays.0 as int, count, ids);
    let (a, b) = (pairs(t, v, width), run_edges(store, arrays, count, width, ids));
    assert forall|k: int| 0 <= k < count implies #[trigger] a[k] == b[k] by {
        lemma_item_in(width, k, count);
        lemma_window(store.owned(), arrays.1 as nat, (width * count) as nat, (width * k) as nat, width as nat);
    }
    assert(a =~= b);
}

/// Whether the `count + room` edges of the arrays at `arrays`, values `width` bytes wide, are the
/// graph's, apart from each other, and fit a scratch buffer.
pub(super) open spec fn arrays_wf<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int, ids: Ids) -> bool {
    let (targets, values) = arrays;
    &&& store.owns(targets as int, ids.off(count))
    &&& targets + ids.off(count) <= u64::MAX
    &&& ids.off(count) <= SCRATCH
    &&& width * count <= SCRATCH
    &&& width > 0 ==> {
        &&& store.owns(values as int, width * count)
        &&& values + width * count <= u64::MAX
        &&& (targets + ids.off(count) <= values || values + width * count <= targets)
    }
}

/// Edge `k` of the run whose targets are at `arrays.0` and values, `width` bytes each, at
/// `arrays.1`.
pub(super) open spec fn edge_at<M: Memory>(store: &Store<M>, arrays: (u64, u64), k: int, width: int, ids: Ids) -> (u32, Seq<u8>) {
    (nth_of(store, arrays.0 as int, k, ids), bytes_of(store.owned(), (arrays.1 + width * k) as nat, width as nat))
}

/// The first `len` of a run's `count` edges are a run too.
pub(super) proof fn lemma_arrays_prefix<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, len: int, width: int, ids: Ids)
    requires
        arrays_wf(store, arrays, count, width, ids),
        0 <= len <= count,
        0 <= width,
    ensures
        arrays_wf(store, arrays, len, width, ids),
{
    assert(width * len <= width * count) by (nonlinear_arith)
        requires 0 <= width, 0 <= len <= count;
}

} // verus!

/// Reads the `count` targets at `at` (at most [`SCAN`]) into `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        count <= SCAN,
    ensures
        count <= run.1.all(final(bytes)@).len(),
        forall|k: int| 0 <= k < count ==> #[trigger] run.1.all(final(bytes)@)[k] == nth_of(store, run.0 as int, k, run.1),
))]
fn read_run<M: Memory>(
    store: &Store<M>,
    run: (u64, Ids),
    count: u32,
    bytes: &mut [u8; SCAN_BYTES],
) {
    let (at, ids) = run;
    let len = ids.span(index(count));
    if let Some(part) = bytes.get_mut(..len) {
        store.read(at, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_read_keys(bytes@, store.owned(), at as int, count as int, ids);
    }
}

/// Where a scan of a run read whole stops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Stop {
    /// At the first target equal to the one sought.
    Equal,
    /// At the first target above the one sought.
    Above,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Stop {
    /// Whether the scan stops at `key` when it seeks `target`.
    pub(super) open spec fn spec_at(self, key: u32, target: u32) -> bool {
        match self {
            Stop::Equal => key == target,
            Stop::Above => key > target,
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Stop {
    /// Whether the scan stops at `key` when it seeks `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_at(key, target),
    ))]
    #[inline]
    pub(super) const fn at(self, key: u32, target: u32) -> bool {
        match self {
            Self::Equal => key == target,
            Self::Above => key > target,
        }
    }
}

/// How many of the first `count` of `words` come before the first one `stop` stops at
/// when seeking `target`: `count` if none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= SCAN,
        count <= words.1.all(words.0@).len(),
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] words.1.all(words.0@)[j], target),
        r < count ==> stop.spec_at(words.1.all(words.0@)[r as int], target),
))]
#[inline]
fn scan(words: (&[u8], Ids), count: u32, target: u32, stop: Stop) -> u32 {
    let (bytes, ids) = words;
    // The width is chosen once, out of the loop: each arm is compiled for its own.
    match ids {
        Ids::Short => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(ids.all(bytes@)));
            scan_each(le::words::<2>(bytes), le::short_from, count, (target, stop))
        }
        Ids::Long => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(ids.all(bytes@)));
            scan_each(le::words::<4>(bytes), le::u32_from, count, (target, stop))
        }
    }
}

/// [`scan`] for the targets `want`, each of which `read` gives of its `N` bytes. The bytes come
/// in arrays of that length, not as a slice to cut anew for each target: with a bound to check
/// for each, removing an edge from a graph in main memory takes a fifth longer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(want): Ghost<Seq<u32>>,
    requires
        count <= want.len(),
        want.len() == words@.len(),
        forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
        forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> !sought.1.spec_at(#[trigger] want[j], sought.0),
        r < count ==> sought.1.spec_at(want[r as int], sought.0),
))]
#[expect(
    clippy::inline_always,
    reason = "compiled for the width and the stop each caller names"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline(always)]
fn scan_each<const N: usize>(
    words: &[[u8; N]],
    read: impl Fn([u8; N]) -> u32,
    count: u32,
    sought: (u32, Stop),
) -> u32 {
    let (target, stop) = sought;
    let len = words.len();
    // Always `count`: said so that the compiler sees each index in bounds.
    let n = if index(count) < len {
        index(count)
    } else {
        len
    };
    let mut k = 0;
    let mut at = 0;
    // Bound: constant: at most `SCAN` entries.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            at == k,
            n == count,
            n <= len,
            len == words@.len(),
            len == want.len(),
            sought == (target, stop),
            forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
            forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
            forall|j: int| 0 <= j < k ==> !stop.spec_at(#[trigger] want[j], target),
        decreases n - k,
    ))]
    while k < n {
        if stop.at(read(words[k]), target) {
            return at;
        }
        k += 1;
        at += 1;
    }
    count
}

/// Whether `target` is among the first `count` of `words`, each of which `read` gives of its `N`
/// bytes. Every one is compared, and nothing branches on the outcome.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(want): Ghost<Seq<u32>>,
    requires
        count <= want.len(),
        want.len() == words@.len(),
        forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
        forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
    ensures
        r == exists|j: int| 0 <= j < count && #[trigger] want[j] == target,
))]
#[expect(
    clippy::inline_always,
    reason = "compiled for the width each caller names"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline(always)]
fn any_each<const N: usize>(
    words: &[[u8; N]],
    read: impl Fn([u8; N]) -> u32,
    count: u32,
    target: u32,
) -> bool {
    let len = words.len();
    // Always `count`: said so that the compiler sees each index in bounds.
    let n = if index(count) < len {
        index(count)
    } else {
        len
    };
    let mut met = false;
    let mut k = 0;
    // Bound: constant: at most `WHOLE` entries.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == count,
            n <= len,
            len == words@.len(),
            len == want.len(),
            forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
            forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
            met == exists|j: int| 0 <= j < k && #[trigger] want[j] == target,
        decreases n - k,
    ))]
    while k < n {
        met |= read(words[k]) == target;
        k += 1;
    }
    met
}

/// Whether `target` is among the first `count` targets of `words`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= words.1.all(words.0@).len(),
    ensures
        r == exists|j: int| 0 <= j < count && #[trigger] words.1.all(words.0@)[j] == target,
))]
#[inline]
fn any_of(words: (&[u8], Ids), count: u32, target: u32) -> bool {
    let (bytes, ids) = words;
    // The width is chosen once, out of the loop: each arm is compiled for its own.
    match ids {
        Ids::Short => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(ids.all(bytes@)));
            any_each(le::words::<2>(bytes), le::short_from, count, target)
        }
        Ids::Long => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(ids.all(bytes@)));
            any_each(le::words::<4>(bytes), le::u32_from, count, target)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Where a scan of the bytes of a run stops is where one of the run itself does.
proof fn lemma_scanned<M: Memory>(store: &Store<M>, run: (int, Ids), read: (Seq<u8>, int), r: int, sought: (u32, Stop))
    requires
        0 <= r <= read.1 <= run.1.all(read.0).len(),
        forall|j: int| 0 <= j < read.1 ==> #[trigger] run.1.all(read.0)[j] == nth_of(store, run.0, j, run.1),
        forall|j: int| 0 <= j < r ==> !sought.1.spec_at(#[trigger] run.1.all(read.0)[j], sought.0),
        r < read.1 ==> sought.1.spec_at(run.1.all(read.0)[r], sought.0),
    ensures
        forall|j: int| 0 <= j < r ==> !sought.1.spec_at(#[trigger] nth_of(store, run.0, j, run.1), sought.0),
        r < read.1 ==> sought.1.spec_at(nth_of(store, run.0, r, run.1), sought.0),
{
    assert forall|j: int| 0 <= j < r implies !sought.1.spec_at(#[trigger] nth_of(store, run.0, j, run.1), sought.0) by {
        assert(run.1.all(read.0)[j] == nth_of(store, run.0, j, run.1));
    }
}

} // verus!

/// How many of the first `count` targets at `at` (at most [`SCAN`]) come before the first one
/// `stop` stops at when seeking `target`: `count` if none. A memory that lends its bytes has
/// them scanned where they lie, so that the scan touches no more of them than it passes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        count <= SCAN,
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] nth_of(store, run.0 as int, j, run.1), target),
        r < count ==> stop.spec_at(nth_of(store, run.0 as int, r as int, run.1), target),
))]
fn scan_run<M: Memory>(
    store: &Store<M>,
    run: (u64, Ids),
    count: u32,
    target: u32,
    stop: Stop,
) -> u32 {
    let (at, ids) = run;
    let len = ids.span(index(count));
    let lent = store.slice(at, len);
    if let Some(words) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words@.subrange(0, len as int) =~= words@);
            lemma_read_keys(words@, store.owned(), at as int, count as int, ids);
        }
        let held = (words, ids);
        let r = scan(held, count, target, stop);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(held.0@ == words@ && held.1 == ids);
            lemma_scanned(store, (at as int, ids), (words@, count as int), r as int, (target, stop));
        }
        return r;
    }
    let mut bytes = [0; SCAN_BYTES];
    read_run(store, run, count, &mut bytes);
    let held = (bytes.as_slice(), ids);
    let r = scan(held, count, target, stop);
    #[cfg(verus_keep_ghost)]
    proof! {
        let read = held.0@;
        assert(read =~= bytes@);
        assert forall|j: int| 0 <= j < r implies !stop.spec_at(#[trigger] ids.all(read)[j], target) by {
            assert(!stop.spec_at(held.1.all(held.0@)[j], target));
        }
        lemma_scanned(store, (at as int, ids), (read, count as int), r as int, (target, stop));
    }
    r
}

/// Where `target` goes in the ascending run of `count` targets at `at`: after every one below
/// it, and before every one above it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
        run_ascending(store, run.0 as int, count as int, run.1),
    ensures
        r <= count,
        forall|k: int| 0 <= k < r ==> #[trigger] nth_of(store, run.0 as int, k as int, run.1) <= target,
        forall|k: int| r <= k < count ==> target <= #[trigger] nth_of(store, run.0 as int, k as int, run.1),
))]
pub(super) fn position_for<M: Memory>(
    store: &Store<M>,
    run: (u64, Ids),
    count: u32,
    target: u32,
) -> u32 {
    if count <= SCAN {
        let k = scan_run(store, run, count, target, Stop::Above);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| k <= j < count implies target <= #[trigger] nth_of(store, run.0 as int, j as int, run.1) by {
                assert(nth_of(store, run.0 as int, k as int, run.1) <= nth_of(store, run.0 as int, j as int, run.1));
            }
        }
        return k;
    }
    // At the end when no target is above, as when edges come in ascending order or parallel.
    let last = nth(store, run.0, count - 1, run.1);
    if last <= target {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < count implies #[trigger] nth_of(store, run.0 as int, k as int, run.1) <= target by {
                assert(nth_of(store, run.0 as int, k as int, run.1) <= nth_of(store, run.0 as int, count - 1, run.1));
            }
        }
        return count;
    }
    // After any equal targets: a parallel edge is appended to its run, moving the fewest.
    let r = search(store, run, count, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| r <= j < count implies target <= #[trigger] nth_of(store, run.0 as int, j as int, run.1) by {
            assert(nth_of(store, run.0 as int, r as int, run.1) <= nth_of(store, run.0 as int, j as int, run.1));
        }
    }
    r
}

/// Inserts `target` and `value` at index `i` of the `count` edges of the arrays at `targets` and
/// `values`, moving the later ones up.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        place.1 <= place.0,
        arrays_wf(old(store), run.0, place.0 + 1, edge.1@.len() as int, run.1),
        run.1.holds(edge.0),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_of(final(store), run.0.0 as int, place.0 + 1, run.1)
            == run_of(old(store), run.0.0 as int, place.0 as int, run.1).insert(place.1 as int, edge.0),
        vals_of(final(store), run.0.1 as int, place.0 + 1, edge.1@.len() as int)
            == vals_of(old(store), run.0.1 as int, place.0 as int, edge.1@.len() as int).insert(place.1 as int, edge.1@),
        kept_outside(final(store).owned(), old(store).owned(), run.0, place.0 + 1, edge.1@.len() as int, run.1),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn insert_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: Run,
    place: (u32, u32),
    edge: (u32, &[u8]),
) {
    let (arrays, ids) = run;
    let ((targets, values), (count, i), (target, value)) = (arrays, place, edge);
    let (from, rest) = (u64::from(i), index(count - i));
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
        let ghost t = targets as int;
        let ghost moved = bytes_of(o0, (t + ids.off(i as int)) as nat, ids.off(rest as int) as nat);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        targets + ids.offset(i),
        targets + ids.offset(i) + ids.bytes(),
        ids.span(rest),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o1 = store.owned();
    }
    let word = le::u32_to(target);
    // Written at a length the compiler knows, a word needs no call to copy it.
    match ids {
        Ids::Short => store.write(targets + ids.offset(i), &[word[0], word[1]]),
        Ids::Long => store.write(targets + ids.offset(i), word.as_slice()),
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if ids is Short {
            assert([word[0], word[1]]@ =~= word@.subrange(0, 2));
        } else {
            assert(word@ =~= word@.subrange(0, 4));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o2 = store.owned();
    }
    if width > 0 {
        let w = width as u64;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((from + 1) * w + rest * width <= width * (count + 1)) by (nonlinear_arith)
                requires from + rest == count, w == width;
            assert(from * w + w == (from + 1) * w) by (nonlinear_arith);
        }
        shift(
            store,
            scratch.one.as_mut_slice(),
            values + from * w,
            values + (from + 1) * w,
            rest * width,
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost o3 = store.owned();
        }
        store.write(values + from * w, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = values as int;
            assert forall|k: int| 0 <= k <= count implies #[trigger] bytes_of(store.owned(), (t + ids.off(k)) as nat, ids.size() as nat)
                == bytes_of(o2, (t + ids.off(k)) as nat, ids.size() as nat) by {
                lemma_outside(o2, v + (i + 1) * width, bytes_of(o2, (v + i * width) as nat, (rest * width) as nat), t + ids.off(k), ids.size());
                lemma_outside(o3, v + i * width, value@, t + ids.off(k), ids.size());
            }
            lemma_values_inserted(o0, o2, store.owned(), arrays, (count as int, i as int), value@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        ids.lemma_spelled();
        ids.lemma_word(target);
        let spelled = ids.spelled(target);
        let before = run_of(old(store), t, count as int, ids);
        let after = run_of(store, t, count + 1, ids);
        assert forall|k: int| 0 <= k <= count implies #[trigger] after[k] == before.insert(i as int, target)[k] by {
            if k < i {
                lemma_outside(o1, t + ids.off(i as int), spelled, t + ids.off(k), ids.size());
                lemma_outside(o0, t + ids.off(i as int) + ids.size(), moved, t + ids.off(k), ids.size());
            } else if k == i {
                lemma_inside(o1, t + ids.off(i as int), spelled, 0, ids.size());
                assert(spelled.subrange(0, ids.size()) =~= spelled);
            } else {
                lemma_outside(o1, t + ids.off(i as int), spelled, t + ids.off(k), ids.size());
                lemma_inside(o0, t + ids.off(i as int) + ids.size(), moved, ids.off(k - i - 1), ids.size());
                lemma_within(o0, t + ids.off(i as int), ids.off(rest as int), ids.off(k - i - 1), ids.size());
            }
        }
        assert(after =~= before.insert(i as int, target));
        if width == 0 {
            let (a, b) = (vals_of(store, values as int, count + 1, 0), vals_of(old(store), values as int, count as int, 0).insert(i as int, value@));
            assert forall|k: int| 0 <= k <= count implies #[trigger] a[k] == b[k] by {
                assert(a[k] =~= b[k]);
            }
            assert(a =~= b);
        }
        assert((i + 1) * width + rest * width <= width * (count + 1) && i * width + width <= width * (count + 1)) by (nonlinear_arith)
            requires i + rest == count, width >= 0;
    }
}

/// Removes edge `i` of the `count` edges of the arrays at `targets` and `values`, moving the later
/// ones down.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        place.1 < place.0,
        arrays_wf(old(store), run.0, place.0 as int, width as int, run.1),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_of(final(store), run.0.0 as int, place.0 - 1, run.1)
            == run_of(old(store), run.0.0 as int, place.0 as int, run.1).remove(place.1 as int),
        vals_of(final(store), run.0.1 as int, place.0 - 1, width as int)
            == vals_of(old(store), run.0.1 as int, place.0 as int, width as int).remove(place.1 as int),
        kept_outside(final(store).owned(), old(store).owned(), run.0, place.0 as int, width as int, run.1),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn remove_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: Run,
    place: (u32, u32),
    width: usize,
) {
    let (arrays, ids) = run;
    let ((targets, values), (count, i)) = (arrays, place);
    let (from, rest) = (u64::from(i), index(count - i - 1));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
        let ghost t = targets as int;
        let ghost moved = bytes_of(o0, (t + ids.off(i as int) + ids.size()) as nat, ids.off(rest as int) as nat);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        targets + ids.offset(i) + ids.bytes(),
        targets + ids.offset(i),
        ids.span(rest),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o1 = store.owned();
    }
    if width > 0 {
        let w = width as u64;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((from + 1) * w + rest * width <= width * count) by (nonlinear_arith)
                requires from + rest + 1 == count, w == width;
            assert(from * w + w == (from + 1) * w) by (nonlinear_arith);
        }
        shift(
            store,
            scratch.one.as_mut_slice(),
            values + (from + 1) * w,
            values + from * w,
            rest * width,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = values as int;
            assert forall|k: int| 0 <= k < count - 1 implies #[trigger] bytes_of(store.owned(), (t + ids.off(k)) as nat, ids.size() as nat)
                == bytes_of(o1, (t + ids.off(k)) as nat, ids.size() as nat) by {
                lemma_outside(o1, v + i * width, bytes_of(o1, (v + (i + 1) * width) as nat, (rest * width) as nat), t + ids.off(k), ids.size());
            }
            lemma_values_removed(o0, o1, store.owned(), arrays, (count as int, i as int), width as int);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let before = run_of(old(store), t, count as int, ids);
        let after = run_of(store, t, count - 1, ids);
        assert forall|k: int| 0 <= k < count - 1 implies #[trigger] after[k] == before.remove(i as int)[k] by {
            if k < i {
                lemma_outside(o0, t + ids.off(i as int), moved, t + ids.off(k), ids.size());
            } else {
                lemma_inside(o0, t + ids.off(i as int), moved, ids.off(k - i), ids.size());
                lemma_within(o0, t + ids.off(i as int) + ids.size(), ids.off(rest as int), ids.off(k - i), ids.size());
            }
        }
        assert(after =~= before.remove(i as int));
        if width == 0 {
            let (a, b) = (vals_of(store, values as int, count - 1, 0), vals_of(old(store), values as int, count as int, 0).remove(i as int));
            assert forall|k: int| 0 <= k < count - 1 implies #[trigger] a[k] == b[k] by {
                assert(a[k] =~= b[k]);
            }
            assert(a =~= b);
        }
        assert((i + 1) * width + rest * width <= width * count && i * width + rest * width <= width * count) by (nonlinear_arith)
            requires i + rest + 1 == count, width >= 0;
    }
}

/// Writes the `place.0` edges whose targets and values are `source`, with `edge` inserted at index
/// `place.1`, into the arrays at `run.0`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        arrays_wf(old(store), run.0, place.0 + 1, edge.1@.len() as int, run.1),
        run.1.holds(edge.0),
        place.1 <= place.0,
        source.0@.len() == run.1.off(place.0 as int),
        source.1@.len() == edge.1@.len() * place.0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        kept_outside(final(store).owned(), old(store).owned(), run.0, place.0 + 1, edge.1@.len() as int, run.1),
        run_edges(final(store), run.0, place.0 + 1, edge.1@.len() as int, run.1)
            == pairs(run.1.all(source.0@), source.1@, edge.1@.len() as int).insert(place.1 as int, (edge.0, edge.1@)),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
#[inline]
pub(super) fn lay<M: Memory>(
    store: &mut Store<M>,
    run: Run,
    source: (&[u8], &[u8]),
    place: (u32, u32),
    edge: (u32, &[u8]),
) {
    let (arrays, ids) = run;
    let ((targets_at, values_at), (targets, values), (count, i), (target, value)) =
        (arrays, source, place, edge);
    let (n, k, width) = (index(count), index(i), value.len());
    let w = width as u64;
    #[cfg(verus_keep_ghost)]
    proof! {
        ids.lemma_off(i as int);
        ids.lemma_off(count as int);
        ids.lemma_off(count + 1);
        ids.lemma_word(target);
        ids.lemma_spelled();
        assert(0 <= ids.off(i as int) <= ids.off(count as int));
        lemma_item_in(width as int, i as int, count + 1);
        assert(width * (count + 1) == width * count + width) by (nonlinear_arith);
        assert(i * w == width * i && (i + 1) * w == width * (i + 1) && k * width == width * i
            && (n - k) * width == width * count - width * i) by (nonlinear_arith)
            requires w == width, k == i, n == count, k <= n;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
    }
    if k > 0 {
        store.write(targets_at, le::slice(targets, 0, ids.span(k)));
    }
    let word = le::u32_to(target);
    store.write(
        targets_at + ids.offset(i),
        le::slice(word.as_slice(), 0, ids.len()),
    );
    if k < n {
        store.write(
            targets_at + ids.offset(i) + ids.bytes(),
            le::slice(targets, ids.span(k), ids.span(n - k)),
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let src = targets@;
        assert(src.subrange(0, ids.off(i as int)) =~= window(src, 0, ids.off(k as int)));
        assert(src.subrange(ids.off(i as int), ids.off(count as int)) =~= window(src, ids.off(k as int), ids.off(n - k)));
        lemma_laid(o0, store.owned(), targets_at as int, (count as int, i as int), ids.size(), (src, ids.spelled(target)));
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o1 = store.owned();
    }
    if width > 0 {
        if k > 0 {
            store.write(values_at, le::slice(values, 0, k * width));
        }
        store.write(values_at + u64::from(i) * w, value);
        if k < n {
            store.write(
                values_at + (u64::from(i) + 1) * w,
                le::slice(values, k * width, (n - k) * width),
            );
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let src = values@;
            let wi = width as int;
            assert((k > 0) == (wi * i > 0) && (k < n) == (wi * count - wi * i > 0)) by (nonlinear_arith)
                requires wi > 0, k == i, n == count, k <= n;
            assert(src.subrange(0, wi * i) =~= window(src, 0, (k * width) as int));
            assert(src.subrange(wi * i, wi * count) =~= window(src, (k * width) as int, ((n - k) * width) as int));
            lemma_laid(o1, store.owned(), values_at as int, (count as int, i as int), wi, (src, value@));
            assert(items(store.owned(), targets_at as int, count + 1, ids.size()) =~= items(o1, targets_at as int, count + 1, ids.size())) by {
                assert forall|j: int| 0 <= j <= count implies #[trigger] items(store.owned(), targets_at as int, count + 1, ids.size())[j]
                    == items(o1, targets_at as int, count + 1, ids.size())[j] by {
                    lemma_item_in(ids.size(), j, count + 1);
                    assert forall|b: nat| targets_at + ids.size() * j <= b < targets_at + ids.size() * j + ids.size() implies #[trigger] o1.contains_key(b) by {}
                    assert(bytes_of(store.owned(), (targets_at + ids.size() * j) as nat, ids.size() as nat) =~= bytes_of(o1, (targets_at + ids.size() * j) as nat, ids.size() as nat));
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_laid_edges(store, arrays, (count as int, i as int), width as int, (targets@, values@), (target, value@), ids);
    }
}

/// Writes the `place.0` edges of the arrays at `runs.0.0`, with `edge` inserted at index
/// `place.1`, into the arrays at `runs.1.0`, through the scratch buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), runs.0.0, place.0 as int, edge.1@.len() as int, runs.0.1),
        arrays_wf(old(store), runs.1.0, place.0 + 1, edge.1@.len() as int, runs.1.1),
        runs.0.1 is Short || runs.1.1 is Long,
        runs.1.1.holds(edge.0),
        place.1 <= place.0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        kept_outside(final(store).owned(), old(store).owned(), runs.1.0, place.0 + 1, edge.1@.len() as int, runs.1.1),
        run_edges(final(store), runs.1.0, place.0 + 1, edge.1@.len() as int, runs.1.1)
            == run_edges(old(store), runs.0.0, place.0 as int, edge.1@.len() as int, runs.0.1).insert(place.1 as int, (edge.0, edge.1@)),
))]
pub(super) fn relay<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    runs: (Run, Run),
    place: (u32, u32),
    edge: (u32, &[u8]),
) {
    let (arrays, ids) = ((runs.0.0, runs.1.0), (runs.0.1, runs.1.1));
    let (n, width) = (index(place.0), edge.1.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(n * width == width * n && (n * width > 0) == (n > 0 && width > 0)) by (nonlinear_arith);
    }
    let one = scratch.one.as_mut_slice();
    let two = scratch.two.as_mut_slice();
    if let (Some(targets), Some(values)) = (one.get_mut(..ids.1.span(n)), two.get_mut(..n * width))
    {
        if n > 0 {
            read_as(store, arrays.0.0, ids, targets);
        }
        if n > 0 && width > 0 {
            store.read(arrays.0.1, values);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width as int;
            lemma_run_bytes(store.owned(), arrays.0.0 as int, n as int, ids.0);
            assert(ids.1.all(targets@) =~= ids.0.all(bytes_of(store.owned(), arrays.0.0 as nat, ids.0.off(n as int) as nat)));
            assert(values@ =~= bytes_of(store.owned(), arrays.0.1 as nat, (w * n) as nat));
            lemma_pairs_read(store, arrays.0, n as int, w, ids.0);
        }
        lay(store, (arrays.1, ids.1), (targets, values), place, edge);
    }
}

/// Inserts `target` (and `value`) into the ascending run of `count` edges at `targets`, which
/// has room for one more: the run stays ascending and gains `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), run.0, count + 1, edge.1@.len() as int, run.1),
        run.1.holds(edge.0),
        count < u32::MAX,
        run_ascending(old(store), run.0.0 as int, count as int, run.1),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_ascending(final(store), run.0.0 as int, count + 1, run.1),
        run_edges(final(store), run.0, count + 1, edge.1@.len() as int, run.1).to_multiset()
            == run_edges(old(store), run.0, count as int, edge.1@.len() as int, run.1).to_multiset().insert((edge.0, edge.1@)),
        sorted(run_edges(final(store), run.0, count + 1, edge.1@.len() as int, run.1)),
        kept_outside(final(store).owned(), old(store).owned(), run.0, count + 1, edge.1@.len() as int, run.1),
))]
pub(super) fn insert_sorted<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: Run,
    count: u32,
    edge: (u32, &[u8]),
) {
    let (arrays, ids) = run;
    let target = edge.0;
    let run = (arrays.0, ids);
    let i = position_for(store, run, count, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run.0 == arrays.0 && run.1 == ids);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = run_of(store, arrays.0 as int, count as int, ids);
        let ghost values = vals_of(store, arrays.1 as int, count as int, edge.1@.len() as int);
    }
    insert_at(store, scratch, (arrays, ids), (count, i), edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        lemma_run_ascending(old(store), arrays.0 as int, count as int, ids);
        lemma_insert_ascending(before, i as int, target);
        lemma_run_ascending(store, arrays.0 as int, count + 1, ids);
        lemma_zip(before, values, i as int, (target, edge.1@));
        lemma_zip(before.insert(i as int, target), values.insert(i as int, edge.1@), 0, (target, edge.1@));
    }
}

/// Removes edge `i` of the ascending run of `count` edges at `targets`: the run stays ascending
/// and loses that edge.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), run.0, place.0 as int, width as int, run.1),
        place.1 < place.0,
        run_ascending(old(store), run.0.0 as int, place.0 as int, run.1),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_ascending(final(store), run.0.0 as int, place.0 - 1, run.1),
        run_edges(final(store), run.0, place.0 - 1, width as int, run.1)
            == run_edges(old(store), run.0, place.0 as int, width as int, run.1).remove(place.1 as int),
        sorted(run_edges(final(store), run.0, place.0 - 1, width as int, run.1)),
        kept_outside(final(store).owned(), old(store).owned(), run.0, place.0 as int, width as int, run.1),
))]
pub(super) fn remove_index<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    run: Run,
    place: (u32, u32),
    width: usize,
) {
    let (arrays, ids) = run;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = run_of(store, arrays.0 as int, place.0 as int, ids);
        let ghost values = vals_of(store, arrays.1 as int, place.0 as int, width as int);
    }
    remove_at(store, scratch, (arrays, ids), place, width);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_ascending(old(store), arrays.0 as int, place.0 as int, ids);
        lemma_remove_ascending(before, place.1 as int);
        lemma_run_ascending(store, arrays.0 as int, place.0 - 1, ids);
        lemma_zip(before, values, place.1 as int, (0, Seq::empty()));
        lemma_zip(before.remove(place.1 as int), values.remove(place.1 as int), 0, (0, Seq::empty()));
    }
}

/// The last index in `span` of the run at `run.0` whose edge `want`, which asks for a value,
/// admits to `target`, if one is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        !(want is Target),
        want.wide(want.width_of()),
        want.width_of() <= MAX_LEN,
        arrays_wf(store, run.0, span.1 as int, want.width_of(), run.1),
    ensures
        match r {
            Some(k) => span.0 <= k < span.1
                && want.admits(edge_at(store, run.0, k as int, want.width_of(), run.1), target),
            None => forall|k: int| span.0 <= k < span.1
                ==> !want.admits(#[trigger] edge_at(store, run.0, k, want.width_of(), run.1), target),
        },
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::try_from(usize)`; widths are below 33"
)]
pub(super) fn seek_edge<M: Memory>(
    store: &Store<M>,
    run: Run,
    span: (u32, u32),
    target: u32,
    want: Want<'_>,
) -> Option<u32> {
    let (arrays, ids) = run;
    let w = want.width();
    let mut room = [0; MAX_LEN];
    let got = room.get_mut(..w)?;
    let mut k = span.1;
    // Bound: constant: a hub leaf's sorted part and tail are u16 fields of its entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            run.0 == arrays && run.1 == ids,
            arrays_wf(store, arrays, span.1 as int, w as int, ids),
            w == want.width_of(),
            want.wide(w as int),
            got@.len() == w,
            k <= span.1,
            forall|j: int| span.0 <= j && k <= j < span.1
                ==> !want.admits(#[trigger] edge_at(store, arrays, j, w as int, ids), target),
        decreases k,
    ))]
    while k > span.0 {
        k -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_item_in(w as int, k as int, span.1 as int);
            ids.lemma_off(k as int);
            assert(k * w == w * k) by (nonlinear_arith);
        }
        if nth(store, arrays.0, k, ids) == target {
            if w > 0 {
                store.read(arrays.1 + u64::from(k) * w as u64, got);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if w == 0 {
                    assert(got@ =~= bytes_of(store.owned(), (arrays.1 + w * k) as nat, w as nat));
                } else {
                    assert(k * w == w * k) by (nonlinear_arith);
                }
            }
            if want.takes(got) {
                return Some(k);
            }
        }
    }
    None
}

/// The last index of an edge that `want`, which asks for a value, admits to `target` among the
/// `count` edges at `run.0`, whose targets ascend, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        !(want is Target),
        want.wide(want.width_of()),
        want.width_of() <= MAX_LEN,
        arrays_wf(store, run.0, count as int, want.width_of(), run.1),
        run_ascending(store, run.0.0 as int, count as int, run.1),
    ensures
        match r {
            Some(k) => k < count && want.admits(edge_at(store, run.0, k as int, want.width_of(), run.1), target),
            None => forall|k: int| 0 <= k < count
                ==> !want.admits(#[trigger] edge_at(store, run.0, k, want.width_of(), run.1), target),
        },
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::try_from(usize)`; widths are below 33"
)]
pub(super) fn find_edge<M: Memory>(
    store: &Store<M>,
    run: Run,
    count: u32,
    target: u32,
    want: Want<'_>,
) -> Option<u32> {
    let (arrays, ids) = run;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(run.0 == arrays && run.1 == ids);
    }
    // From the last edge to the target back: removing it moves the fewest after it.
    let all = (arrays.0, ids);
    let high = search(store, all, count, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(all.0 == arrays.0 && all.1 == ids);
    }
    let w = want.width();
    let mut room = [0; MAX_LEN];
    let got = room.get_mut(..w)?;
    let mut k = high;
    // Bound: constant: `high` is below the count, a u16 of an array or of a hub leaf's entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            run.0 == arrays && run.1 == ids,
            arrays_wf(store, arrays, count as int, w as int, ids),
            run_ascending(store, arrays.0 as int, count as int, ids),
            w == want.width_of(),
            want.wide(w as int),
            got@.len() == w,
            k <= high <= count,
            forall|j: int| 0 <= j < high ==> #[trigger] nth_of(store, arrays.0 as int, j as int, ids) <= target,
            high < count ==> nth_of(store, arrays.0 as int, high as int, ids) > target,
            forall|j: int| k <= j < high ==> !want.admits(#[trigger] edge_at(store, arrays, j, w as int, ids), target),
        decreases k,
    ))]
    while k > 0 {
        let j = k - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_item_in(w as int, j as int, count as int);
            lemma_item_in(4, j as int, count as int);
            assert(j * w == w * j) by (nonlinear_arith);
        }
        if nth(store, arrays.0, j, ids) != target {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < count
                    implies !want.admits(#[trigger] edge_at(store, arrays, i, w as int, ids), target) by {
                    if i <= j {
                        assert(nth_of(store, arrays.0 as int, i as int, ids) <= nth_of(store, arrays.0 as int, j as int, ids));
                    } else if i >= high {
                        assert(nth_of(store, arrays.0 as int, high as int, ids) <= nth_of(store, arrays.0 as int, i as int, ids));
                    }
                }
            }
            return None;
        }
        if w > 0 {
            store.read(arrays.1 + u64::from(j) * w as u64, got);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if w == 0 {
                assert(got@ =~= bytes_of(store.owned(), (arrays.1 + w * j) as nat, w as nat));
            }
        }
        if want.takes(got) {
            return Some(j);
        }
        k = j;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < count
            implies !want.admits(#[trigger] edge_at(store, arrays, i, w as int, ids), target) by {
            if i >= high {
                assert(nth_of(store, arrays.0 as int, high as int, ids) <= nth_of(store, arrays.0 as int, i as int, ids));
            }
        }
    }
    None
}

/// The index of an edge to `target` among the `count` ascending targets at `at`, if there is
/// one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
        run_ascending(store, run.0 as int, count as int, run.1),
    ensures
        match r {
            Some(k) => k < count && nth_of(store, run.0 as int, k as int, run.1) == target,
            None => forall|k: int| 0 <= k < count ==> #[trigger] nth_of(store, run.0 as int, k as int, run.1) != target,
        },
))]
pub(super) fn find<M: Memory>(
    store: &Store<M>,
    run: (u64, Ids),
    count: u32,
    target: u32,
) -> Option<u32> {
    if count <= SCAN {
        let k = scan_run(store, run, count, target, Stop::Equal);
        return if k < count { Some(k) } else { None };
    }
    // The last edge to the target: removing it moves the fewest after it.
    let (i, before) = search_before(store, run, count, target);
    if i > 0 && before == target {
        Some(i - 1)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < count implies #[trigger] nth_of(store, run.0 as int, k as int, run.1) != target by {
                if k >= i {
                    assert(nth_of(store, run.0 as int, i as int, run.1) > target);
                    assert(nth_of(store, run.0 as int, i as int, run.1) <= nth_of(store, run.0 as int, k as int, run.1));
                } else {
                    assert(nth_of(store, run.0 as int, k as int, run.1) <= nth_of(store, run.0 as int, i - 1, run.1));
                }
            }
        }
        None
    }
}

/// Whether the run has an edge to `target`. Cheaper than [`find`], which tells where.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
        run_ascending(store, run.0 as int, count as int, run.1),
    ensures
        r == exists|k: int| 0 <= k < count && #[trigger] nth_of(store, run.0 as int, k, run.1) == target,
))]
pub(super) fn holds<M: Memory>(store: &Store<M>, run: (u64, Ids), count: u32, target: u32) -> bool {
    let (at, ids) = run;
    let lent = if count <= WHOLE {
        store.slice(at, ids.span(index(count)))
    } else {
        None
    };
    let Some(words) = lent else {
        return find(store, run, count, target).is_some();
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(words@.subrange(0, words@.len() as int) =~= words@);
        lemma_read_keys(words@, store.owned(), at as int, count as int, ids);
    }
    let held = (words, ids);
    let met = any_of(held, count, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        let all = held.1.all(held.0@);
        assert(all == ids.all(words@));
        if met {
            let j = choose|j: int| 0 <= j < count && #[trigger] all[j] == target;
            assert(nth_of(store, run.0 as int, j, run.1) == target);
        }
        assert forall|j: int| 0 <= j < count && #[trigger] nth_of(store, run.0 as int, j, run.1) == target implies met by {
            assert(all[j] == target);
        }
    }
    met
}
