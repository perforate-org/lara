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
use super::merge::key;
#[cfg(verus_keep_ghost)]
use super::merge::{key_of, lemma_key};
#[cfg(verus_keep_ghost)]
use super::search::{run_ascending, word_of};
use super::search::{search, word};
use super::{MAX_VALUE, Scratch, index, same, shift};
#[cfg(verus_keep_ghost)]
use super::{pairs, records_kept, sorted};
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_bytes, u32_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, lemma_inside, lemma_outside, lemma_window, owned, placed_map};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Runs this long or shorter are read whole rather than searched.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SCAN: u32 = 32;

/// Bytes of a run read whole.
const SCAN_BYTES: usize = 128;

#[cfg(verus_keep_ghost)]
verus! {

/// The `count` targets at `at`.
pub(super) open spec fn run_of<M: Memory>(store: &Store<M>, at: int, count: int) -> Seq<u32> {
    Seq::new(count as nat, |k: int| word_of(store, at + 4 * k))
}

/// `s` is ascending.
pub(super) open spec fn ascending_seq(s: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < s.len() ==> #[trigger] s[a] <= #[trigger] s[b]
}

/// The run at `at` is ascending exactly when its sequence is.
proof fn lemma_run_ascending<M: Memory>(store: &Store<M>, at: int, count: int)
    requires
        0 <= count,
    ensures
        run_ascending(store, at, count) <==> ascending_seq(run_of(store, at, count)),
{
    let s = run_of(store, at, count);
    if ascending_seq(s) {
        assert forall|a: int, b: int| 0 <= a <= b < count implies #[trigger] word_of(store, at + 4 * a)
            <= #[trigger] word_of(store, at + 4 * b) by {
            assert(s[a] <= s[b]);
        }
    }
    if run_ascending(store, at, count) {
        assert forall|a: int, b: int| 0 <= a <= b < s.len() implies #[trigger] s[a] <= #[trigger] s[b] by {
            assert(word_of(store, at + 4 * a) <= word_of(store, at + 4 * b));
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

/// Four of the `len` bytes `map` holds at `at`, from byte `j`, are the four it holds there.
proof fn lemma_within(map: Map<nat, u8>, at: int, len: int, j: int)
    requires
        0 <= at,
        0 <= j,
        j + 4 <= len,
    ensures
        bytes_of(map, at as nat, len as nat).subrange(j, j + 4) == bytes_of(map, (at + j) as nat, 4),
{
    assert(bytes_of(map, at as nat, len as nat).subrange(j, j + 4) =~= bytes_of(map, (at + j) as nat, 4));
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
pub(super) open spec fn kept_outside(after: Map<nat, u8>, before: Map<nat, u8>, arrays: (u64, u64), count: int, width: int) -> bool {
    &&& after.dom() == before.dom()
    &&& forall|a: nat| #[trigger] before.contains_key(a) && !(arrays.0 <= a < arrays.0 + 4 * count)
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
pub(super) open spec fn run_edges<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int) -> Seq<(u32, Seq<u8>)> {
    zip(run_of(store, arrays.0 as int, count), vals_of(store, arrays.1 as int, count, width))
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
pub(super) proof fn lemma_same_edges<M: Memory>(a: &Store<M>, b: &Store<M>, arrays: (u64, u64), count: int, width: int)
    requires
        0 <= count,
        0 <= width,
        forall|x: nat| arrays.0 <= x < arrays.0 + 4 * count ==> #[trigger] a.owned()[x] == b.owned()[x],
        forall|x: nat| arrays.1 <= x < arrays.1 + width * count ==> #[trigger] a.owned()[x] == b.owned()[x],
    ensures
        run_edges(a, arrays, count, width) == run_edges(b, arrays, count, width),
{
    assert forall|k: int| 0 <= k < count implies #[trigger] run_edges(a, arrays, count, width)[k]
        == run_edges(b, arrays, count, width)[k] by {
        lemma_item_in(width, k, count);
        assert(bytes_of(a.owned(), (arrays.0 + 4 * k) as nat, 4) =~= bytes_of(b.owned(), (arrays.0 + 4 * k) as nat, 4));
        assert(bytes_of(a.owned(), (arrays.1 + width * k) as nat, width as nat)
            =~= bytes_of(b.owned(), (arrays.1 + width * k) as nat, width as nat));
    }
    assert(run_edges(a, arrays, count, width) =~= run_edges(b, arrays, count, width));
}

/// Sorted edges are an ascending run, and their targets are its words.
pub(super) proof fn lemma_sorted_run<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int)
    requires
        0 <= count,
        sorted(run_edges(store, arrays, count, width)),
    ensures
        run_ascending(store, arrays.0 as int, count),
        forall|k: int| 0 <= k < count ==> #[trigger] run_edges(store, arrays, count, width)[k].0 == word_of(store, arrays.0 + 4 * k),
{
    let (t, v) = (run_of(store, arrays.0 as int, count), vals_of(store, arrays.1 as int, count, width));
    lemma_zip(t, v, 0, (0, Seq::empty()));
    lemma_run_ascending(store, arrays.0 as int, count);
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
pub(super) proof fn lemma_set_value<M: Memory>(before: &Store<M>, after: &Store<M>, arrays: (u64, u64), count: int, width: int, i: int, value: Seq<u8>)
    requires
        arrays_wf(before, arrays, count, width),
        0 <= i < count,
        value.len() == width,
        after.owned() == placed_map(before.owned(), arrays.1 + width * i, value),
    ensures
        ({
            let edges = run_edges(before, arrays, count, width);
            run_edges(after, arrays, count, width) == edges.update(i, (edges[i].0, value))
        }),
        sorted(run_edges(before, arrays, count, width)) ==> sorted(run_edges(after, arrays, count, width)),
        kept_outside(after.owned(), before.owned(), arrays, count, width),
{
    let (e0, e1) = (run_edges(before, arrays, count, width), run_edges(after, arrays, count, width));
    lemma_item_in(width, i, count);
    if width > 0 {
        assert forall|k: int| 0 <= k < count implies #[trigger] e1[k] == e0.update(i, (e0[i].0, value))[k] by {
            lemma_item_in(width, k, count);
            lemma_outside(before.owned(), arrays.1 + width * i, value, arrays.0 + 4 * k, 4);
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

/// Arrays whose targets and values are those of `count` edges in `targets` and `values` with
/// `edge` inserted at `i` hold those edges.
pub(super) proof fn lemma_laid_edges<M: Memory>(store: &Store<M>, arrays: (u64, u64), place: (int, int), width: int, source: (Seq<u8>, Seq<u8>), edge: (u32, Seq<u8>))
    requires
        0 <= place.1 <= place.0,
        0 <= width,
        source.0.len() == 4 * place.0,
        source.1.len() == width * place.0,
        edge.1.len() == width,
        items(store.owned(), arrays.0 as int, place.0 + 1, 4) == split(source.0, place.0, 4).insert(place.1, u32_bytes(edge.0)),
        width > 0 ==> items(store.owned(), arrays.1 as int, place.0 + 1, width) == split(source.1, place.0, width).insert(place.1, edge.1),
    ensures
        run_edges(store, arrays, place.0 + 1, width) == pairs(source.0, source.1, width).insert(place.1, edge),
{
    let (n, i) = place;
    lemma_u32();
    assert(u32_bytes(edge.0).len() == 4);
    let (after, want) = (run_edges(store, arrays, n + 1, width), pairs(source.0, source.1, width).insert(i, edge));
    assert forall|k: int| 0 <= k <= n implies #[trigger] after[k] == want[k] by {
        let t = items(store.owned(), arrays.0 as int, n + 1, 4)[k];
        assert(after[k].0 == u32_of(t));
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
pub(super) proof fn lemma_pairs_read<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int)
    requires
        0 <= count,
        0 <= width,
    ensures
        pairs(
            bytes_of(store.owned(), arrays.0 as nat, (4 * count) as nat),
            bytes_of(store.owned(), arrays.1 as nat, (width * count) as nat),
            width,
        ) == run_edges(store, arrays, count, width),
{
    let (t, v) = (bytes_of(store.owned(), arrays.0 as nat, (4 * count) as nat), bytes_of(store.owned(), arrays.1 as nat, (width * count) as nat));
    let (a, b) = (pairs(t, v, width), run_edges(store, arrays, count, width));
    assert forall|k: int| 0 <= k < count implies #[trigger] a[k] == b[k] by {
        lemma_item_in(width, k, count);
        lemma_item_in(4, k, count);
        lemma_window(store.owned(), arrays.0 as nat, (4 * count) as nat, (4 * k) as nat, 4);
        lemma_window(store.owned(), arrays.1 as nat, (width * count) as nat, (width * k) as nat, width as nat);
    }
    assert(a =~= b);
}

/// Whether the `count + room` edges of the arrays at `arrays`, values `width` bytes wide, are the
/// graph's, apart from each other, and fit a scratch buffer.
pub(super) open spec fn arrays_wf<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, width: int) -> bool {
    let (targets, values) = arrays;
    &&& store.owns(targets as int, 4 * count)
    &&& targets + 4 * count <= u64::MAX
    &&& 4 * count <= SCRATCH
    &&& width * count <= SCRATCH
    &&& width > 0 ==> {
        &&& store.owns(values as int, width * count)
        &&& values + width * count <= u64::MAX
        &&& (targets + 4 * count <= values || values + width * count <= targets)
    }
}

/// Target `k` of `bytes`, whose first `len` bytes were read from `map` at `at`, is the `u32`
/// `map` holds at `at + 4 * k`.
pub(super) proof fn lemma_read_key(bytes: Seq<u8>, map: Map<nat, u8>, at: int, len: int, k: int)
    requires
        0 <= at,
        0 <= k,
        4 * k + 4 <= len <= bytes.len(),
        bytes.subrange(0, len) == bytes_of(map, at as nat, len as nat),
    ensures
        key_of(bytes, k) == u32_of(bytes_of(map, (at + 4 * k) as nat, 4)),
{
    let word = seq![bytes[4 * k], bytes[4 * k + 1], bytes[4 * k + 2], bytes[4 * k + 3]];
    lemma_key(bytes, k, word);
    let read = bytes.subrange(0, len);
    assert(read[4 * k] == bytes[4 * k] && read[4 * k + 1] == bytes[4 * k + 1]);
    assert(read[4 * k + 2] == bytes[4 * k + 2] && read[4 * k + 3] == bytes[4 * k + 3]);
    assert(bytes_of(map, (at + 4 * k) as nat, 4) =~= word);
}

/// Edge `k` of the run whose targets are at `arrays.0` and values, `width` bytes each, at
/// `arrays.1`.
pub(super) open spec fn edge_at<M: Memory>(store: &Store<M>, arrays: (u64, u64), k: int, width: int) -> (u32, Seq<u8>) {
    (word_of(store, arrays.0 + 4 * k), bytes_of(store.owned(), (arrays.1 + width * k) as nat, width as nat))
}

/// The first `len` of a run's `count` edges are a run too.
pub(super) proof fn lemma_arrays_prefix<M: Memory>(store: &Store<M>, arrays: (u64, u64), count: int, len: int, width: int)
    requires
        arrays_wf(store, arrays, count, width),
        0 <= len <= count,
        0 <= width,
    ensures
        arrays_wf(store, arrays, len, width),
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
        store.owns(at as int, 4 * count),
        count <= SCAN,
    ensures
        forall|k: int| 0 <= k < count ==> #[trigger] key_of(final(bytes)@, k) == word_of(store, at + 4 * k),
))]
fn read_run<M: Memory>(store: &Store<M>, at: u64, count: u32, bytes: &mut [u8; SCAN_BYTES]) {
    let len = index(count) * 4;
    if let Some(part) = bytes.get_mut(..len) {
        store.read(at, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < count implies #[trigger] key_of(bytes@, k) == word_of(store, at + 4 * k) by {
            lemma_read_key(bytes@, store.owned(), at as int, len as int, k);
        }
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

/// How many of the first `count` targets of `bytes` come before the first one `stop` stops at
/// when seeking `target`: `count` if none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= SCAN,
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] key_of(bytes@, j), target),
        r < count ==> stop.spec_at(key_of(bytes@, r as int), target),
))]
#[inline]
fn scan(bytes: &[u8], count: u32, target: u32, stop: Stop) -> u32 {
    let n = if count < SCAN { count } else { SCAN };
    let mut k = 0;
    // Bound: constant: at most `SCAN` entries.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == count,
            n <= SCAN,
            forall|j: int| 0 <= j < k ==> !stop.spec_at(#[trigger] key_of(bytes@, j), target),
        decreases n - k,
    ))]
    while k < n {
        if stop.at(key(bytes, index(k)), target) {
            return k;
        }
        k += 1;
    }
    n
}

/// How many of the first `count` targets at `at` (at most [`SCAN`]) come before the first one
/// `stop` stops at when seeking `target`: `count` if none. A memory that lends its bytes has
/// them scanned where they lie, so that the scan touches no more of them than it passes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4 * count),
        count <= SCAN,
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] word_of(store, at + 4 * j), target),
        r < count ==> stop.spec_at(word_of(store, at + 4 * r), target),
))]
fn scan_run<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32, stop: Stop) -> u32 {
    let len = index(count) * 4;
    let lent = store.slice(at, len);
    if let Some(words) = lent {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words@.subrange(0, len as int) =~= words@);
            assert forall|k: int| 0 <= k < count implies #[trigger] key_of(words@, k) == word_of(store, at + 4 * k) by {
                lemma_read_key(words@, store.owned(), at as int, len as int, k);
            }
        }
        let r = scan(words, count, target, stop);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < r implies !stop.spec_at(#[trigger] word_of(store, at + 4 * j), target) by {
                assert(key_of(words@, j) == word_of(store, at + 4 * j));
            }
            if r < count {
                assert(key_of(words@, r as int) == word_of(store, at + 4 * r));
            }
        }
        return r;
    }
    let mut bytes = [0; SCAN_BYTES];
    read_run(store, at, count, &mut bytes);
    let r = scan(bytes.as_slice(), count, target, stop);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < r implies !stop.spec_at(#[trigger] word_of(store, at + 4 * j), target) by {
            assert(key_of(bytes@, j) == word_of(store, at + 4 * j));
        }
        if r < count {
            assert(key_of(bytes@, r as int) == word_of(store, at + 4 * r));
        }
    }
    r
}

/// Where `target` goes in the ascending run of `count` targets at `at`: after every one below
/// it, and before every one above it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4 * count),
        at + 4 * count <= u64::MAX,
        run_ascending(store, at as int, count as int),
    ensures
        r <= count,
        forall|k: int| 0 <= k < r ==> #[trigger] word_of(store, at + 4 * k) <= target,
        forall|k: int| r <= k < count ==> target <= #[trigger] word_of(store, at + 4 * k),
))]
pub(super) fn position_for<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    if count <= SCAN {
        let k = scan_run(store, at, count, target, Stop::Above);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| k <= j < count implies target <= #[trigger] word_of(store, at + 4 * j) by {
                assert(word_of(store, at + 4 * k) <= word_of(store, at + 4 * j));
            }
        }
        return k;
    }
    // At the end when no target is above, as when edges come in ascending order or parallel.
    let last = word(store, at + u64::from(count - 1) * 4);
    if last <= target {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < count implies #[trigger] word_of(store, at + 4 * k) <= target by {
                assert(word_of(store, at + 4 * k) <= word_of(store, at + 4 * (count - 1)));
            }
        }
        return count;
    }
    // After any equal targets: a parallel edge is appended to its run, moving the fewest.
    let r = search(store, at, count, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| r <= j < count implies target <= #[trigger] word_of(store, at + 4 * j) by {
            assert(word_of(store, at + 4 * r) <= word_of(store, at + 4 * j));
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
        arrays_wf(old(store), arrays, place.0 + 1, edge.1@.len() as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_of(final(store), arrays.0 as int, place.0 + 1)
            == run_of(old(store), arrays.0 as int, place.0 as int).insert(place.1 as int, edge.0),
        vals_of(final(store), arrays.1 as int, place.0 + 1, edge.1@.len() as int)
            == vals_of(old(store), arrays.1 as int, place.0 as int, edge.1@.len() as int).insert(place.1 as int, edge.1@),
        kept_outside(final(store).owned(), old(store).owned(), arrays, place.0 + 1, edge.1@.len() as int),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn insert_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    place: (u32, u32),
    edge: (u32, &[u8]),
) {
    let ((targets, values), (count, i), (target, value)) = (arrays, place, edge);
    let (from, rest) = (u64::from(i), index(count - i));
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
        let ghost t = targets as int;
        let ghost moved = bytes_of(o0, (t + 4 * i) as nat, (4 * rest) as nat);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        targets + from * 4,
        targets + from * 4 + 4,
        rest * 4,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o1 = store.owned();
    }
    let word = le::u32_to(target);
    store.write(targets + from * 4, word.as_slice());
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
            assert forall|k: int| 0 <= k <= count implies #[trigger] bytes_of(store.owned(), (t + 4 * k) as nat, 4)
                == bytes_of(o2, (t + 4 * k) as nat, 4) by {
                lemma_outside(o2, v + (i + 1) * width, bytes_of(o2, (v + i * width) as nat, (rest * width) as nat), t + 4 * k, 4);
                lemma_outside(o3, v + i * width, value@, t + 4 * k, 4);
            }
            lemma_values_inserted(o0, o2, store.owned(), arrays, (count as int, i as int), value@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32();
        let before = run_of(old(store), t, count as int);
        let after = run_of(store, t, count + 1);
        assert forall|k: int| 0 <= k <= count implies #[trigger] after[k] == before.insert(i as int, target)[k] by {
            if k < i {
                lemma_outside(o1, t + 4 * i, word@, t + 4 * k, 4);
                lemma_outside(o0, t + 4 * i + 4, moved, t + 4 * k, 4);
            } else if k == i {
                lemma_inside(o1, t + 4 * i, word@, 0, 4);
                assert(word@.subrange(0, 4) =~= u32_bytes(target));
            } else {
                lemma_outside(o1, t + 4 * i, word@, t + 4 * k, 4);
                lemma_inside(o0, t + 4 * i + 4, moved, 4 * (k - i - 1), 4);
                lemma_within(o0, t + 4 * i, 4 * rest, 4 * (k - i - 1));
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

/// Writes `target` and `value` after the `count` edges of the arrays at `targets` and `values`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        arrays_wf(old(store), arrays, count + 1, edge.1@.len() as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        run_of(final(store), arrays.0 as int, count + 1)
            == run_of(old(store), arrays.0 as int, count as int).insert(count as int, edge.0),
        vals_of(final(store), arrays.1 as int, count + 1, edge.1@.len() as int)
            == vals_of(old(store), arrays.1 as int, count as int, edge.1@.len() as int).insert(count as int, edge.1@),
        kept_outside(final(store).owned(), old(store).owned(), arrays, count + 1, edge.1@.len() as int),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn append_at<M: Memory>(
    store: &mut Store<M>,
    arrays: (u64, u64),
    count: u32,
    edge: (u32, &[u8]),
) {
    let ((targets, values), (target, value)) = (arrays, edge);
    let at = u64::from(count);
    let width = value.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
        let ghost t = targets as int;
    }
    let word = le::u32_to(target);
    store.write(targets + at * 4, word.as_slice());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o2 = store.owned();
    }
    if width > 0 {
        let w = width as u64;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(at * w + w <= width * (count + 1) && at * w == count * width) by (nonlinear_arith)
                requires at == count, w == width;
        }
        store.write(values + at * w, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = values as int;
            assert forall|k: int| 0 <= k <= count implies #[trigger] bytes_of(store.owned(), (t + 4 * k) as nat, 4)
                == bytes_of(o2, (t + 4 * k) as nat, 4) by {
                lemma_outside(o2, v + count * width, value@, t + 4 * k, 4);
            }
            let empty = bytes_of(o2, (v + count * width) as nat, 0);
            assert(placed_map(o2, v + (count + 1) * width, empty) =~= o2);
            assert((count - count) * width == 0);
            assert(store.owned() == placed_map(
                placed_map(o2, v + (count + 1) * width, bytes_of(o2, (v + count * width) as nat, ((count - count) * width) as nat)),
                v + count * width,
                value@,
            ));
            assert forall|a: nat| v <= a < v + width * (count + 1) implies #[trigger] o2[a] == o0[a] by {}
            lemma_values_inserted(o0, o2, store.owned(), arrays, (count as int, count as int), value@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32();
        let before = run_of(old(store), t, count as int);
        let after = run_of(store, t, count + 1);
        assert forall|k: int| 0 <= k <= count implies #[trigger] after[k] == before.insert(count as int, target)[k] by {
            if k < count {
                lemma_outside(o0, t + 4 * count, word@, t + 4 * k, 4);
            } else {
                lemma_inside(o0, t + 4 * count, word@, 0, 4);
                assert(word@.subrange(0, 4) =~= u32_bytes(target));
            }
        }
        assert(after =~= before.insert(count as int, target));
        if width == 0 {
            let (a, b) = (vals_of(store, values as int, count + 1, 0), vals_of(old(store), values as int, count as int, 0).insert(count as int, value@));
            assert forall|k: int| 0 <= k <= count implies #[trigger] a[k] == b[k] by {
                assert(a[k] =~= b[k]);
            }
            assert(a =~= b);
        }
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
        arrays_wf(old(store), arrays, place.0 as int, width as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_of(final(store), arrays.0 as int, place.0 - 1)
            == run_of(old(store), arrays.0 as int, place.0 as int).remove(place.1 as int),
        vals_of(final(store), arrays.1 as int, place.0 - 1, width as int)
            == vals_of(old(store), arrays.1 as int, place.0 as int, width as int).remove(place.1 as int),
        kept_outside(final(store).owned(), old(store).owned(), arrays, place.0 as int, width as int),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn remove_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    place: (u32, u32),
    width: usize,
) {
    let ((targets, values), (count, i)) = (arrays, place);
    let (from, rest) = (u64::from(i), index(count - i - 1));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
        let ghost t = targets as int;
        let ghost moved = bytes_of(o0, (t + 4 * i + 4) as nat, (4 * rest) as nat);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        targets + (from + 1) * 4,
        targets + from * 4,
        rest * 4,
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
            assert forall|k: int| 0 <= k < count - 1 implies #[trigger] bytes_of(store.owned(), (t + 4 * k) as nat, 4)
                == bytes_of(o1, (t + 4 * k) as nat, 4) by {
                lemma_outside(o1, v + i * width, bytes_of(o1, (v + (i + 1) * width) as nat, (rest * width) as nat), t + 4 * k, 4);
            }
            lemma_values_removed(o0, o1, store.owned(), arrays, (count as int, i as int), width as int);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let before = run_of(old(store), t, count as int);
        let after = run_of(store, t, count - 1);
        assert forall|k: int| 0 <= k < count - 1 implies #[trigger] after[k] == before.remove(i as int)[k] by {
            if k < i {
                lemma_outside(o0, t + 4 * i, moved, t + 4 * k, 4);
            } else {
                lemma_inside(o0, t + 4 * i, moved, 4 * (k - i), 4);
                lemma_within(o0, t + 4 * i + 4, 4 * rest, 4 * (k - i));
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
/// `place.1`, into the arrays at `arrays`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        arrays_wf(old(store), arrays, place.0 + 1, edge.1@.len() as int),
        place.1 <= place.0,
        source.0@.len() == 4 * place.0,
        source.1@.len() == edge.1@.len() * place.0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        kept_outside(final(store).owned(), old(store).owned(), arrays, place.0 + 1, edge.1@.len() as int),
        run_edges(final(store), arrays, place.0 + 1, edge.1@.len() as int)
            == pairs(source.0@, source.1@, edge.1@.len() as int).insert(place.1 as int, (edge.0, edge.1@)),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn lay<M: Memory>(
    store: &mut Store<M>,
    arrays: (u64, u64),
    source: (&[u8], &[u8]),
    place: (u32, u32),
    edge: (u32, &[u8]),
) {
    let ((targets_at, values_at), (targets, values), (count, i), (target, value)) =
        (arrays, source, place, edge);
    let (n, k, width) = (index(count), index(i), value.len());
    let w = width as u64;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_item_in(4, i as int, count + 1);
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
        store.write(targets_at, le::slice(targets, 0, k * 4));
    }
    let word = le::u32_to(target);
    store.write(targets_at + u64::from(i) * 4, word.as_slice());
    if k < n {
        store.write(
            targets_at + (u64::from(i) + 1) * 4,
            le::slice(targets, k * 4, (n - k) * 4),
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32();
        assert(u32_bytes(target).len() == 4);
        let src = targets@;
        assert(src.subrange(0, 4 * i) =~= window(src, 0, (k * 4) as int));
        assert(src.subrange(4 * i, 4 * count) =~= window(src, (k * 4) as int, ((n - k) * 4) as int));
        lemma_laid(o0, store.owned(), targets_at as int, (count as int, i as int), 4, (src, u32_bytes(target)));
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
            assert(items(store.owned(), targets_at as int, count + 1, 4) =~= items(o1, targets_at as int, count + 1, 4)) by {
                assert forall|j: int| 0 <= j <= count implies #[trigger] items(store.owned(), targets_at as int, count + 1, 4)[j]
                    == items(o1, targets_at as int, count + 1, 4)[j] by {
                    lemma_item_in(4, j, count + 1);
                    assert forall|b: nat| targets_at + 4 * j <= b < targets_at + 4 * j + 4 implies #[trigger] o1.contains_key(b) by {}
                    assert(bytes_of(store.owned(), (targets_at + 4 * j) as nat, 4) =~= bytes_of(o1, (targets_at + 4 * j) as nat, 4));
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_laid_edges(store, arrays, (count as int, i as int), width as int, (targets@, values@), (target, value@));
    }
}

/// Writes the `place.0` edges of the arrays at `arrays.0`, with `edge` inserted at index
/// `place.1`, into the arrays at `arrays.1`, through the scratch buffers.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), arrays.0, place.0 as int, edge.1@.len() as int),
        arrays_wf(old(store), arrays.1, place.0 + 1, edge.1@.len() as int),
        place.1 <= place.0,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        kept_outside(final(store).owned(), old(store).owned(), arrays.1, place.0 + 1, edge.1@.len() as int),
        run_edges(final(store), arrays.1, place.0 + 1, edge.1@.len() as int)
            == run_edges(old(store), arrays.0, place.0 as int, edge.1@.len() as int).insert(place.1 as int, (edge.0, edge.1@)),
))]
pub(super) fn relay<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: ((u64, u64), (u64, u64)),
    place: (u32, u32),
    edge: (u32, &[u8]),
) {
    let (n, width) = (index(place.0), edge.1.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(n * width == width * n && (n * width > 0) == (n > 0 && width > 0)) by (nonlinear_arith);
    }
    let one = scratch.one.as_mut_slice();
    let two = scratch.two.as_mut_slice();
    if let (Some(targets), Some(values)) = (one.get_mut(..n * 4), two.get_mut(..n * width)) {
        if n > 0 {
            store.read(arrays.0.0, targets);
        }
        if n > 0 && width > 0 {
            store.read(arrays.0.1, values);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let w = width as int;
            assert(targets@ =~= bytes_of(store.owned(), arrays.0.0 as nat, (4 * n) as nat));
            assert(values@ =~= bytes_of(store.owned(), arrays.0.1 as nat, (w * n) as nat));
            lemma_pairs_read(store, arrays.0, n as int, w);
        }
        lay(store, arrays.1, (targets, values), place, edge);
    }
}

/// Inserts `target` (and `value`) into the ascending run of `count` edges at `targets`, which
/// has room for one more: the run stays ascending and gains `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), arrays, count + 1, edge.1@.len() as int),
        count < u32::MAX,
        run_ascending(old(store), arrays.0 as int, count as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_ascending(final(store), arrays.0 as int, count + 1),
        run_edges(final(store), arrays, count + 1, edge.1@.len() as int).to_multiset()
            == run_edges(old(store), arrays, count as int, edge.1@.len() as int).to_multiset().insert((edge.0, edge.1@)),
        sorted(run_edges(final(store), arrays, count + 1, edge.1@.len() as int)),
        kept_outside(final(store).owned(), old(store).owned(), arrays, count + 1, edge.1@.len() as int),
))]
pub(super) fn insert_sorted<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    count: u32,
    edge: (u32, &[u8]),
) {
    let target = edge.0;
    let i = position_for(store, arrays.0, count, target);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = run_of(store, arrays.0 as int, count as int);
        let ghost values = vals_of(store, arrays.1 as int, count as int, edge.1@.len() as int);
    }
    insert_at(store, scratch, arrays, (count, i), edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        lemma_run_ascending(old(store), arrays.0 as int, count as int);
        lemma_insert_ascending(before, i as int, target);
        lemma_run_ascending(store, arrays.0 as int, count + 1);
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
        arrays_wf(old(store), arrays, place.0 as int, width as int),
        place.1 < place.0,
        run_ascending(old(store), arrays.0 as int, place.0 as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        records_kept(final(store), old(store)),
        final(scratch).ready(),
        run_ascending(final(store), arrays.0 as int, place.0 - 1),
        run_edges(final(store), arrays, place.0 - 1, width as int)
            == run_edges(old(store), arrays, place.0 as int, width as int).remove(place.1 as int),
        sorted(run_edges(final(store), arrays, place.0 - 1, width as int)),
        kept_outside(final(store).owned(), old(store).owned(), arrays, place.0 as int, width as int),
))]
pub(super) fn remove_index<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    place: (u32, u32),
    width: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = run_of(store, arrays.0 as int, place.0 as int);
        let ghost values = vals_of(store, arrays.1 as int, place.0 as int, width as int);
    }
    remove_at(store, scratch, arrays, place, width);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_ascending(old(store), arrays.0 as int, place.0 as int);
        lemma_remove_ascending(before, place.1 as int);
        lemma_run_ascending(store, arrays.0 as int, place.0 - 1);
        lemma_zip(before, values, place.1 as int, (0, Seq::empty()));
        lemma_zip(before.remove(place.1 as int), values.remove(place.1 as int), 0, (0, Seq::empty()));
    }
}

/// The first index in `span` of the run at `arrays` whose edge is `target` carrying `value`, if
/// one is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        value@.len() <= MAX_VALUE,
        arrays_wf(store, arrays, span.1 as int, value@.len() as int),
    ensures
        match r {
            Some(k) => span.0 <= k < span.1
                && edge_at(store, arrays, k as int, value@.len() as int) == (target, value@),
            None => forall|k: int| span.0 <= k < span.1
                ==> #[trigger] edge_at(store, arrays, k, value@.len() as int) != (target, value@),
        },
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::try_from(usize)`; widths are below 17"
)]
pub(super) fn seek_edge<M: Memory>(
    store: &Store<M>,
    arrays: (u64, u64),
    span: (u32, u32),
    target: u32,
    value: &[u8],
) -> Option<u32> {
    let w = value.len();
    let mut room = [0; MAX_VALUE];
    let got = room.get_mut(..w)?;
    let mut k = span.0;
    // Bound: constant: a hub leaf's sorted part and tail are u16 fields of its entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            arrays_wf(store, arrays, span.1 as int, w as int),
            w == value@.len(),
            got@.len() == w,
            span.0 <= k,
            span.0 <= span.1 ==> k <= span.1,
            forall|j: int| span.0 <= j < k && j < span.1
                ==> #[trigger] edge_at(store, arrays, j, w as int) != (target, value@),
        decreases span.1 - k,
    ))]
    while k < span.1 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_item_in(w as int, k as int, span.1 as int);
            lemma_item_in(4, k as int, span.1 as int);
            assert(k * w == w * k) by (nonlinear_arith);
        }
        if word(store, arrays.0 + u64::from(k) * 4) == target {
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
            if same(got, value) {
                return Some(k);
            }
        }
        k += 1;
    }
    None
}

/// The index of an edge to `target` carrying `value` among the `count` edges at `arrays`,
/// whose targets ascend, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        value@.len() <= MAX_VALUE,
        arrays_wf(store, arrays, count as int, value@.len() as int),
        run_ascending(store, arrays.0 as int, count as int),
    ensures
        match r {
            Some(k) => k < count && edge_at(store, arrays, k as int, value@.len() as int) == (target, value@),
            None => forall|k: int| 0 <= k < count
                ==> #[trigger] edge_at(store, arrays, k, value@.len() as int) != (target, value@),
        },
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::try_from(usize)`; widths are below 17"
)]
pub(super) fn find_edge<M: Memory>(
    store: &Store<M>,
    arrays: (u64, u64),
    count: u32,
    target: u32,
    value: &[u8],
) -> Option<u32> {
    // From the last edge to the target back: removing it moves the fewest after it.
    let high = search(store, arrays.0, count, target);
    let w = value.len();
    let mut room = [0; MAX_VALUE];
    let got = room.get_mut(..w)?;
    let mut k = high;
    // Bound: constant: `high` is below the count, a u16 of an array or of a hub leaf's entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            arrays_wf(store, arrays, count as int, w as int),
            run_ascending(store, arrays.0 as int, count as int),
            w == value@.len(),
            got@.len() == w,
            k <= high <= count,
            forall|j: int| 0 <= j < high ==> #[trigger] word_of(store, arrays.0 + 4 * j) <= target,
            high < count ==> word_of(store, arrays.0 + 4 * high) > target,
            forall|j: int| k <= j < high ==> #[trigger] edge_at(store, arrays, j, w as int) != (target, value@),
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
        if word(store, arrays.0 + u64::from(j) * 4) != target {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < count
                    implies #[trigger] edge_at(store, arrays, i, w as int) != (target, value@) by {
                    if i <= j {
                        assert(word_of(store, arrays.0 + 4 * i) <= word_of(store, arrays.0 + 4 * j));
                    } else if i >= high {
                        assert(word_of(store, arrays.0 + 4 * high) <= word_of(store, arrays.0 + 4 * i));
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
        if same(got, value) {
            return Some(j);
        }
        k = j;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < count
            implies #[trigger] edge_at(store, arrays, i, w as int) != (target, value@) by {
            if i >= high {
                assert(word_of(store, arrays.0 + 4 * high) <= word_of(store, arrays.0 + 4 * i));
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
        store.owns(at as int, 4 * count),
        at + 4 * count <= u64::MAX,
        run_ascending(store, at as int, count as int),
    ensures
        match r {
            Some(k) => k < count && word_of(store, at + 4 * k) == target,
            None => forall|k: int| 0 <= k < count ==> #[trigger] word_of(store, at + 4 * k) != target,
        },
))]
pub(super) fn find<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> Option<u32> {
    if count <= SCAN {
        let k = scan_run(store, at, count, target, Stop::Equal);
        return if k < count { Some(k) } else { None };
    }
    // The last edge to the target: removing it moves the fewest after it.
    let i = search(store, at, count, target);
    if i > 0 && word(store, at + u64::from(i - 1) * 4) == target {
        Some(i - 1)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < count implies #[trigger] word_of(store, at + 4 * k) != target by {
                if k >= i {
                    assert(word_of(store, at + 4 * i) > target);
                    assert(word_of(store, at + 4 * i) <= word_of(store, at + 4 * k));
                } else {
                    assert(word_of(store, at + 4 * k) <= word_of(store, at + 4 * (i - 1)));
                }
            }
        }
        None
    }
}
