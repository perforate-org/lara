//! The order of a hub leaf's edges once its unsorted tail merges into its sorted part.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`first_above`] finds where the merge starts, every
//! target before it being at most the tail's least; [`merge_order`] lists each index of the
//! sorted part from there and each index the sorted tail names, once each (as multisets), in
//! ascending order of target, the sorted part first among equals. Together: the leaf stays
//! sorted and keeps its edges; and the output buffers hold those edges, targets and values, in
//! that order. [`key`] reads the target at an index, [`put`] copies an edge. [`sort_tail`] sorts
//! the tail (a merge sort) keeping its entries, and [`gather_tail`] lists them.

use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, placed, u32_of, window};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The target at index `i` of a leaf's targets `bytes`: 0 past their end.
pub(crate) closed spec fn key_of(bytes: Seq<u8>, i: int) -> u32 {
    if fits(bytes, 4 * i, 4) { u32_of(window(bytes, 4 * i, 4)) } else { 0 }
}

/// Target `i` of `bytes` is what `word`, their four bytes there, spell.
pub(super) proof fn lemma_key(bytes: Seq<u8>, i: int, word: Seq<u8>)
    requires
        0 <= i,
        4 * i + 4 <= bytes.len(),
        word == seq![bytes[4 * i], bytes[4 * i + 1], bytes[4 * i + 2], bytes[4 * i + 3]],
    ensures
        key_of(bytes, i) == u32_of(word),
{
    assert(window(bytes, 4 * i, 4) =~= word);
}

/// Target `i` of `bytes`, when they hold it, is what its four bytes spell.
pub(super) proof fn lemma_key_of(bytes: Seq<u8>, i: int)
    requires
        0 <= i,
        4 * i + 4 <= bytes.len(),
    ensures
        key_of(bytes, i) == u32_of(bytes.subrange(4 * i, 4 * i + 4)),
{
}

/// The indices `from..to`.
pub(super) open spec fn indices(from: int, to: int) -> Seq<usize> {
    Seq::new((to - from) as nat, |k: int| (from + k) as usize)
}

/// The indices the first `j` entries of `tail` name.
pub(super) open spec fn named(tail: Seq<(u32, usize)>, j: int) -> Seq<usize> {
    tail.subrange(0, j).map_values(|e: (u32, usize)| e.1)
}

/// Targets `from..to` of `bytes` are in ascending order.
pub(super) open spec fn ascending(bytes: Seq<u8>, from: int, to: int) -> bool {
    forall|a: int, b: int|
        from <= a <= b < to ==> #[trigger] key_of(bytes, a) <= #[trigger] key_of(bytes, b)
}

/// `tail` is sorted by target, and each entry holds the target at the index it names.
pub(super) open spec fn tail_wf(bytes: Seq<u8>, tail: Seq<(u32, usize)>) -> bool {
    &&& forall|k: int| 0 <= k < tail.len() ==> #[trigger] tail[k].0 == key_of(bytes, tail[k].1 as int)
    &&& forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0
}

/// The indices in `out` are in ascending order of target.
pub(super) open spec fn in_order(bytes: Seq<u8>, out: Seq<usize>) -> bool {
    forall|p: int, q: int|
        0 <= p <= q < out.len() ==> #[trigger] key_of(bytes, out[p] as int) <= #[trigger] key_of(
            bytes,
            out[q] as int,
        )
}

} // verus!

/// The target at index `i` of `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == key_of(bytes@, i as int),
))]
#[inline]
pub(super) fn key(bytes: &[u8], i: usize) -> u32 {
    let at = i.saturating_mul(4);
    #[cfg(verus_keep_ghost)]
    let _len = bytes.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(at == 4 * i || !fits(bytes@, 4 * i, 4));
    }
    le::u32_at(bytes, at)
}

/// The first index below `sorted` whose target is above `bound`, or `sorted`: where merging a
/// tail whose least target is `bound` starts. The targets below `sorted` are ascending.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ascending(bytes@, 0, sorted as int),
    ensures
        r <= sorted,
        forall|a: int| 0 <= a < r ==> #[trigger] key_of(bytes@, a) <= bound,
        r < sorted ==> key_of(bytes@, r as int) > bound,
))]
pub(super) fn first_above(bytes: &[u8], sorted: usize, bound: u32) -> usize {
    above_from(bytes, (0, sorted), bound)
}

/// The first index of `run.0..run.1` whose target is above `bound`, or `run.1`. The targets
/// there are ascending.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        run.0 <= run.1,
        ascending(bytes@, run.0 as int, run.1 as int),
    ensures
        run.0 <= r <= run.1,
        forall|a: int| run.0 <= a < r ==> #[trigger] key_of(bytes@, a) <= bound,
        r < run.1 ==> key_of(bytes@, r as int) > bound,
))]
pub(super) fn above_from(bytes: &[u8], run: (usize, usize), bound: u32) -> usize {
    let (mut low, mut high) = run;
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            run.0 <= low <= high <= run.1,
            ascending(bytes@, run.0 as int, run.1 as int),
            forall|a: int| run.0 <= a < low ==> #[trigger] key_of(bytes@, a) <= bound,
            high < run.1 ==> key_of(bytes@, high as int) > bound,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if key(bytes, mid) <= bound {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: int| run.0 <= a <= mid implies #[trigger] key_of(bytes@, a) <= bound by {
                    assert(key_of(bytes@, a) <= key_of(bytes@, mid as int));
                }
            }
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    low
}

/// What [`above_from`] finds, sought from `run.0` outward: steps of 1, 2, 4, ... past `run.0`
/// while their targets are not above `bound`, then a binary search of the last step. A merge's
/// runs of sorted edges between two tail edges are short, so this reads a few targets near
/// `run.0` where a binary search of the whole run would read some far from it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        run.0 <= run.1,
        ascending(bytes@, run.0 as int, run.1 as int),
    ensures
        run.0 <= r <= run.1,
        forall|a: int| run.0 <= a < r ==> #[trigger] key_of(bytes@, a) <= bound,
        r < run.1 ==> key_of(bytes@, r as int) > bound,
))]
pub(super) fn gallop_from(bytes: &[u8], run: (usize, usize), bound: u32) -> usize {
    let (mut low, mut high) = run;
    let mut step: usize = 1;
    // Bound: halves: the step doubles, and stays within what is left.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            run.0 <= low <= high <= run.1,
            step >= 1,
            ascending(bytes@, run.0 as int, run.1 as int),
            forall|a: int| run.0 <= a < low ==> #[trigger] key_of(bytes@, a) <= bound,
            high < run.1 ==> key_of(bytes@, high as int) > bound,
        decreases high - low,
    ))]
    while step <= (high - low) / 2 {
        let probe = low + step - 1;
        if key(bytes, probe) <= bound {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: int| run.0 <= a <= probe implies #[trigger] key_of(bytes@, a) <= bound by {
                    assert(key_of(bytes@, a) <= key_of(bytes@, probe as int));
                }
            }
            low = probe + 1;
            step += step;
        } else {
            high = probe;
        }
    }
    let r = above_from(bytes, (low, high), bound);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(forall|a: int| run.0 <= a < r ==> #[trigger] key_of(bytes@, a) <= bound);
    }
    r
}

/// A leaf's targets and values as read, values `width` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Leaf<'a> {
    targets: &'a [u8],
    values: &'a [u8],
    width: usize,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'a> Leaf<'a> {
    /// The targets' bytes.
    pub(super) closed spec fn targets(self) -> Seq<u8> {
        self.targets@
    }

    /// The values' bytes.
    pub(super) closed spec fn view(self) -> Seq<u8> {
        self.values@
    }

    /// Bytes per value.
    pub(super) closed spec fn spec_width(self) -> int {
        self.width as int
    }
}

/// `bytes` hold edge `i`, of `width` bytes each.
pub(super) open spec fn holds(bytes: Seq<u8>, width: int, i: int) -> bool {
    0 <= i && width * i + width <= bytes.len()
}

/// The first `n` edges of `out` (targets, values of `width` bytes) are those `order` names in
/// `targets` and `values`.
pub(super) open spec fn copied(
    out: (Seq<u8>, Seq<u8>),
    from: (Seq<u8>, Seq<u8>),
    width: int,
    order: Seq<usize>,
) -> bool {
    forall|p: int| 0 <= p < order.len() ==> {
        &&& #[trigger] window(out.0, 4 * p, 4) == window(from.0, 4 * order[p], 4)
        &&& window(out.1, width * p, width) == window(from.1, width * order[p], width)
    }
}

/// A write of `data` at `at` that fits leaves the `len` bytes at `x`, apart from it, as they were.
proof fn lemma_put_apart(bytes: Seq<u8>, at: int, data: Seq<u8>, x: int, len: int)
    requires
        fits(bytes, at, data.len() as int),
        fits(bytes, x, len),
        x + len <= at || at + data.len() <= x,
    ensures
        window(placed(bytes, at, data), x, len) == window(bytes, x, len),
{
    assert(window(placed(bytes, at, data), x, len) =~= window(bytes, x, len));
}

/// A write of `data` at `at` that fits puts `data` there.
proof fn lemma_put_there(bytes: Seq<u8>, at: int, data: Seq<u8>)
    requires
        fits(bytes, at, data.len() as int),
    ensures
        window(placed(bytes, at, data), at, data.len() as int) == data,
{
    assert(window(placed(bytes, at, data), at, data.len() as int) =~= data);
}

/// Every target `out` names is at most the next of the sorted part (`run.0` of `run.1`) and of
/// the tail (entry `j`).
pub(super) open spec fn bounded(bytes: Seq<u8>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int), j: int) -> bool {
    forall|p: int| 0 <= p < out.len() ==> {
        &&& (run.0 < run.1 ==> #[trigger] key_of(bytes, out[p] as int) <= key_of(bytes, run.0))
        &&& (j < tail.len() ==> key_of(bytes, out[p] as int) <= tail[j].0)
    }
}

/// Taking tail entry `j`, below the next of the sorted part, keeps `out` in order and bounded.
proof fn lemma_took_tail(bytes: Seq<u8>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int), j: int)
    requires
        0 <= j < tail.len(),
        tail_wf(bytes, tail),
        in_order(bytes, out),
        bounded(bytes, tail, out, run, j),
        run.0 < run.1 ==> tail[j].0 < key_of(bytes, run.0),
    ensures
        in_order(bytes, out.push(tail[j].1)),
        named(tail, j + 1) == named(tail, j).push(tail[j].1),
        bounded(bytes, tail, out.push(tail[j].1), run, j + 1),
{
    let next = out.push(tail[j].1);
    assert(named(tail, j + 1) =~= named(tail, j).push(tail[j].1));
    assert(key_of(bytes, tail[j].1 as int) == tail[j].0);
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& (run.0 < run.1 ==> #[trigger] key_of(bytes, next[p] as int) <= key_of(bytes, run.0))
        &&& (j + 1 < tail.len() ==> key_of(bytes, next[p] as int) <= tail[j + 1].0)
    } by {
        if j + 1 < tail.len() {
            assert(tail[j].0 <= tail[j + 1].0);
        }
        if p < out.len() {
            assert(next[p] == out[p]);
        }
    }
}

/// Taking the next of the sorted part, not above tail entry `j`, keeps `out` in order and
/// bounded.
proof fn lemma_took_sorted(bytes: Seq<u8>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int), j: int)
    requires
        0 <= run.0 < run.1 <= usize::MAX,
        0 <= j <= tail.len(),
        ascending(bytes, run.0, run.1),
        in_order(bytes, out),
        bounded(bytes, tail, out, run, j),
        j < tail.len() ==> key_of(bytes, run.0) <= tail[j].0,
    ensures
        in_order(bytes, out.push(run.0 as usize)),
        bounded(bytes, tail, out.push(run.0 as usize), (run.0 + 1, run.1), j),
{
    let next = out.push(run.0 as usize);
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& (run.0 + 1 < run.1 ==> #[trigger] key_of(bytes, next[p] as int) <= key_of(bytes, run.0 + 1))
        &&& (j < tail.len() ==> key_of(bytes, next[p] as int) <= tail[j].0)
    } by {
        if run.0 + 1 < run.1 {
            assert(key_of(bytes, run.0) <= key_of(bytes, run.0 + 1));
        }
        if p < out.len() {
            assert(next[p] == out[p]);
        }
    }
}

/// Edge `written` of `count` fits buffers holding `count` edges of `width` bytes.
proof fn lemma_room(width: int, written: int, count: int)
    requires
        0 <= written < count,
        0 <= width,
    ensures
        width * written + width <= width * count,
        4 * written + 4 <= 4 * count,
{
    assert(width * written + width <= width * count) by (nonlinear_arith)
        requires written < count, 0 <= width;
}

/// Copying edge `from` after the edges `order` names keeps them copied and copies it.
proof fn lemma_copied(
    old_out: (Seq<u8>, Seq<u8>),
    out: (Seq<u8>, Seq<u8>),
    from_bytes: (Seq<u8>, Seq<u8>),
    width: int,
    order: Seq<usize>,
    from: usize,
)
    requires
        0 <= width,
        copied(old_out, from_bytes, width, order),
        holds(from_bytes.0, 4, from as int),
        holds(from_bytes.1, width, from as int),
        holds(old_out.0, 4, order.len() as int),
        holds(old_out.1, width, order.len() as int),
        out.0 == placed(old_out.0, 4 * order.len() as int, window(from_bytes.0, 4 * from, 4)),
        out.1 == placed(old_out.1, width * order.len() as int, window(from_bytes.1, width * from, width)),
    ensures
        copied(out, from_bytes, width, order.push(from)),
{
    let n = order.len() as int;
    let next = order.push(from);
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& #[trigger] window(out.0, 4 * p, 4) == window(from_bytes.0, 4 * next[p], 4)
        &&& window(out.1, width * p, width) == window(from_bytes.1, width * next[p], width)
    } by {
        if p < n {
            assert(width * p + width <= width * n) by (nonlinear_arith)
                requires p < n, 0 <= width;
            lemma_put_apart(old_out.0, 4 * n, window(from_bytes.0, 4 * from, 4), 4 * p, 4);
            lemma_put_apart(old_out.1, width * n, window(from_bytes.1, width * from, width), width * p, width);
            assert(next[p] == order[p]);
        } else {
            lemma_put_there(old_out.0, 4 * n, window(from_bytes.0, 4 * from, 4));
            lemma_put_there(old_out.1, width * n, window(from_bytes.1, width * from, width));
        }
    }
}

/// Edges `run.0..run.1` of `run.2`, copied after `out.0` of `out.1`, fit buffers holding
/// `out.1` edges of `width` bytes.
proof fn lemma_room_run(width: int, run: (int, int, int), out: (int, int))
    requires
        0 <= run.0 < run.1 <= run.2,
        0 <= out.0,
        out.0 + (run.1 - run.0) <= out.1,
        0 <= width,
    ensures
        width * (out.0 + (run.1 - run.0)) <= width * out.1,
        width * run.1 <= width * run.2,
{
    assert(width * (out.0 + (run.1 - run.0)) <= width * out.1) by (nonlinear_arith)
        requires out.0 + (run.1 - run.0) <= out.1, 0 <= width;
    assert(width * run.1 <= width * run.2) by (nonlinear_arith)
        requires run.1 <= run.2, 0 <= width;
}

/// Copying the `run.1` edges from `run.0` after the edges `order` names keeps them copied and
/// copies those.
proof fn lemma_copied_run(
    old_out: (Seq<u8>, Seq<u8>),
    out: (Seq<u8>, Seq<u8>),
    from_bytes: (Seq<u8>, Seq<u8>),
    width: int,
    order: Seq<usize>,
    run: (usize, usize),
)
    requires
        0 <= width,
        run.0 + run.1 <= usize::MAX,
        copied(old_out, from_bytes, width, order),
        4 * (run.0 + run.1) <= from_bytes.0.len(),
        width * (run.0 + run.1) <= from_bytes.1.len(),
        4 * (order.len() + run.1) <= old_out.0.len(),
        width * (order.len() + run.1) <= old_out.1.len(),
        out.0 == placed(old_out.0, 4 * order.len() as int, window(from_bytes.0, 4 * run.0, 4 * run.1)),
        out.1 == placed(old_out.1, width * order.len() as int, window(from_bytes.1, width * run.0, width * run.1)),
    ensures
        copied(out, from_bytes, width, order + indices(run.0 as int, run.0 + run.1)),
{
    let n = order.len() as int;
    let (from, len) = (run.0 as int, run.1 as int);
    let next = order + indices(from, from + len);
    let dt = window(from_bytes.0, 4 * from, 4 * len);
    let dv = window(from_bytes.1, width * from, width * len);
    assert(width * from + width * len == width * (from + len) && width * n + width * len == width * (n + len)) by (nonlinear_arith);
    assert(0 <= width * from && 0 <= width * len && 0 <= width * n) by (nonlinear_arith)
        requires 0 <= width, 0 <= from, 0 <= len, 0 <= n;
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& #[trigger] window(out.0, 4 * p, 4) == window(from_bytes.0, 4 * next[p], 4)
        &&& window(out.1, width * p, width) == window(from_bytes.1, width * next[p], width)
    } by {
        if p < n {
            assert(width * p + width <= width * n) by (nonlinear_arith)
                requires p < n, 0 <= width;
            assert(0 <= width * p) by (nonlinear_arith) requires 0 <= p, 0 <= width;
            lemma_put_apart(old_out.0, 4 * n, dt, 4 * p, 4);
            lemma_put_apart(old_out.1, width * n, dv, width * p, width);
            assert(next[p] == order[p]);
        } else {
            let q = p - n;
            assert(indices(from, from + len)[q] == (from + q) as usize);
            assert(next[p] == (from + q) as usize);
            assert(dt.len() == 4 * len && dv.len() == width * len);
            assert(out.0.len() == old_out.0.len() && out.1.len() == old_out.1.len());
            assert(width * p == width * n + width * q && width * (from + q) == width * from + width * q) by (nonlinear_arith)
                requires p == n + q;
            assert(width * q + width <= width * len && 0 <= width * q) by (nonlinear_arith)
                requires 0 <= q < len, 0 <= width;
            assert forall|k: int| 0 <= k < 4 implies #[trigger] out.0[4 * p + k] == from_bytes.0[4 * (from + q) + k] by {
                assert(out.0[4 * p + k] == dt[4 * q + k]);
            }
            assert(window(out.0, 4 * p, 4) =~= window(from_bytes.0, 4 * (from + q), 4));
            assert forall|k: int| 0 <= k < width implies #[trigger] out.1[width * p + k] == from_bytes.1[width * (from + q) + k] by {
                assert(out.1[width * p + k] == dv[width * q + k]);
            }
            assert(window(out.1, width * p, width) =~= window(from_bytes.1, width * (from + q), width));
        }
    }
}

/// Indices `at.0..at.2` are those to `at.1` and those from it, and `out` with the latter holds
/// both.
proof fn lemma_indices_split(out: Seq<usize>, at: (int, int, int))
    requires
        at.0 <= at.1 <= at.2,
    ensures
        indices(at.0, at.2).to_multiset() == indices(at.0, at.1).to_multiset().add(indices(at.1, at.2).to_multiset()),
        (out + indices(at.1, at.2)).to_multiset() == out.to_multiset().add(indices(at.1, at.2).to_multiset()),
{
    assert(indices(at.0, at.2) =~= indices(at.0, at.1) + indices(at.1, at.2));
    vstd::seq_lib::lemma_multiset_commutative(indices(at.0, at.1), indices(at.1, at.2));
    vstd::seq_lib::lemma_multiset_commutative(out, indices(at.1, at.2));
}

/// Taking the sorted part's `run.0..run.1` (of `run.2`), not above tail entry `j` and up to the
/// first above it, keeps `out` in order and bounded.
proof fn lemma_took_run(bytes: Seq<u8>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int, int), j: int)
    requires
        0 <= run.0 < run.1 <= run.2 <= usize::MAX,
        0 <= j <= tail.len(),
        ascending(bytes, run.0, run.2),
        in_order(bytes, out),
        bounded(bytes, tail, out, (run.0, run.2), j),
        j < tail.len() ==> forall|a: int| run.0 <= a < run.1 ==> #[trigger] key_of(bytes, a) <= tail[j].0,
        j < tail.len() && run.1 < run.2 ==> key_of(bytes, run.1) > tail[j].0,
        j == tail.len() ==> run.1 == run.2,
    ensures
        in_order(bytes, out + indices(run.0, run.1)),
        bounded(bytes, tail, out + indices(run.0, run.1), (run.1, run.2), j),
{
    let next = out + indices(run.0, run.1);
    let n = out.len() as int;
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& (run.1 < run.2 ==> #[trigger] key_of(bytes, next[p] as int) <= key_of(bytes, run.1))
        &&& (j < tail.len() ==> key_of(bytes, next[p] as int) <= tail[j].0)
    } by {
        if p < n {
            assert(next[p] == out[p]);
            assert(key_of(bytes, out[p] as int) <= key_of(bytes, run.0));
            if run.1 < run.2 {
                assert(key_of(bytes, run.0) <= key_of(bytes, run.1));
            }
        } else {
            assert(indices(run.0, run.1)[p - n] == (run.0 + (p - n)) as usize);
            assert(next[p] as int == run.0 + (p - n));
            if run.1 < run.2 {
                assert(key_of(bytes, run.0 + (p - n)) <= key_of(bytes, run.1));
            }
        }
    }
    assert forall|p: int, q: int| 0 <= p <= q < next.len() implies #[trigger] key_of(bytes, next[p] as int) <= #[trigger] key_of(
        bytes,
        next[q] as int,
    ) by {
        if q < n {
            assert(next[p] == out[p] && next[q] == out[q]);
        } else if p < n {
            assert(next[p] == out[p]);
            assert(indices(run.0, run.1)[q - n] == (run.0 + (q - n)) as usize);
            assert(next[q] as int == run.0 + (q - n));
            assert(key_of(bytes, out[p] as int) <= key_of(bytes, run.0));
            assert(key_of(bytes, run.0) <= key_of(bytes, run.0 + (q - n)));
        } else {
            assert(indices(run.0, run.1)[q - n] == (run.0 + (q - n)) as usize);
            assert(indices(run.0, run.1)[p - n] == (run.0 + (p - n)) as usize);
            assert(next[p] as int == run.0 + (p - n) && next[q] as int == run.0 + (q - n));
            assert(key_of(bytes, run.0 + (p - n)) <= key_of(bytes, run.0 + (q - n)));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Leaf<'a> {
    /// The leaf's `targets` and `values`, `width` bytes each.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.targets() == targets@,
            r.view() == values@,
            r.spec_width() == width,
    ))]
    pub(super) const fn new(targets: &'a [u8], values: &'a [u8], width: usize) -> Self {
        Self {
            targets,
            values,
            width,
        }
    }
}

/// Copies edge `edge.0` of `leaf` to edge `edge.1` of the outputs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        holds(leaf.targets(), 4, edge.0 as int),
        holds(leaf.view(), leaf.spec_width(), edge.0 as int),
        holds(old(out_targets)@, 4, edge.1 as int),
        holds(old(out_values)@, leaf.spec_width(), edge.1 as int),
    ensures
        final(out_targets)@ == placed(old(out_targets)@, 4 * edge.1, window(leaf.targets(), 4 * edge.0, 4)),
        final(out_values)@ == placed(
            old(out_values)@,
            leaf.spec_width() * edge.1,
            window(leaf.view(), leaf.spec_width() * edge.0, leaf.spec_width()),
        ),
))]
#[inline]
fn put(leaf: Leaf<'_>, out_targets: &mut [u8], out_values: &mut [u8], edge: (usize, usize)) {
    let (from, to) = edge;
    let width = leaf.width;
    #[cfg(verus_keep_ghost)]
    let _lens = (
        leaf.targets.len(),
        leaf.values.len(),
        out_targets.len(),
        out_values.len(),
    );
    le::put(out_targets, to * 4, le::slice(leaf.targets, from * 4, 4));
    le::put(
        out_values,
        to * width,
        le::slice(leaf.values, from * width, width),
    );
}

/// Copies to `out_targets` and `out_values` the edges `run.0..run.1` (`start..sorted`) and those `tail` names, of
/// `values`' targets and leaf, in ascending order of target, returning how many it copied;
/// `order` is the indices copied, in order.
/// Copies edges `run.0..run.0 + run.2` of `leaf` to edges `run.1..` of the output.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        4 * (run.0 + run.2) <= leaf.targets().len(),
        leaf.spec_width() * (run.0 + run.2) <= leaf.view().len(),
        4 * (run.1 + run.2) <= old(out_targets)@.len(),
        leaf.spec_width() * (run.1 + run.2) <= old(out_values)@.len(),
    ensures
        final(out_targets)@ == placed(old(out_targets)@, 4 * run.1, window(leaf.targets(), 4 * run.0, 4 * run.2)),
        final(out_values)@ == placed(
            old(out_values)@,
            leaf.spec_width() * run.1,
            window(leaf.view(), leaf.spec_width() * run.0, leaf.spec_width() * run.2),
        ),
))]
#[inline]
fn put_run(
    leaf: Leaf<'_>,
    out_targets: &mut [u8],
    out_values: &mut [u8],
    run: (usize, usize, usize),
) {
    let (from, to, n) = run;
    let width = leaf.width;
    #[cfg(verus_keep_ghost)]
    let _lens = (
        leaf.targets.len(),
        leaf.values.len(),
        out_targets.len(),
        out_values.len(),
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        let w = width as int;
        assert(w * from <= w * (from + n) && w * n <= w * (from + n) && w * to <= w * (to + n)) by (nonlinear_arith)
            requires 0 <= w, 0 <= from, 0 <= n, 0 <= to;
        assert(w * (from + n) <= usize::MAX && w * (to + n) <= usize::MAX);
    }
    le::put(
        out_targets,
        to * 4,
        le::slice(leaf.targets, from * 4, n * 4),
    );
    le::put(
        out_values,
        to * width,
        le::slice(leaf.values, from * width, n * width),
    );
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with -> order: Ghost<Seq<usize>>
    requires
        run.0 <= run.1,
        ascending(leaf.targets(), run.0 as int, run.1 as int),
        tail_wf(leaf.targets(), tail@),
        4 * run.1 <= leaf.targets().len(),
        leaf.spec_width() * run.1 <= leaf.view().len(),
        forall|k: int| 0 <= k < tail.len() ==> holds(leaf.targets(), 4, #[trigger] tail@[k].1 as int)
            && holds(leaf.view(), leaf.spec_width(), tail@[k].1 as int),
        4 * (run.1 - run.0 + tail.len()) <= old(out_targets)@.len(),
        leaf.spec_width() * (run.1 - run.0 + tail.len()) <= old(out_values)@.len(),
    ensures
        r == run.1 - run.0 + tail.len(),
        order@.len() == r,
        final(out_targets)@.len() == old(out_targets)@.len(),
        final(out_values)@.len() == old(out_values)@.len(),
        copied((final(out_targets)@, final(out_values)@), (leaf.targets(), leaf.view()), leaf.spec_width(), order@),
        in_order(leaf.targets(), order@),
        order@.to_multiset() == indices(run.0 as int, run.1 as int).to_multiset().add(
            named(tail@, tail.len() as int).to_multiset(),
        ),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the index in bounds, and has no specification for `get`"
)]
pub(super) fn merge_order(
    leaf: Leaf<'_>,
    run: (usize, usize),
    tail: &[(u32, usize)],
    out_targets: &mut [u8],
    out_values: &mut [u8],
) -> usize {
    let (start, sorted) = run;
    let bytes = leaf.targets;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@ == leaf.targets());
    }
    let mut i = start;
    let mut j = 0;
    #[cfg(verus_keep_ghost)]
    let _len = out_targets.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut out: Seq<usize> = Seq::empty();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(indices(start as int, start as int) =~= Seq::<usize>::empty());
        assert(named(tail@, 0) =~= Seq::<usize>::empty());
    }
    // Bound: slice: the sorted run and the tail lie in `bytes` and `tail`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == leaf.targets(),
            start <= i <= sorted,
            j <= tail.len(),
            out.len() == i - start + j,
            4 * sorted <= bytes@.len(),
            leaf.spec_width() * sorted <= leaf.view().len(),
            forall|k: int| 0 <= k < tail.len() ==> holds(bytes@, 4, #[trigger] tail@[k].1 as int)
                && holds(leaf.view(), leaf.spec_width(), tail@[k].1 as int),
            out_targets@.len() == old(out_targets)@.len(),
            out_targets@.len() <= usize::MAX,
            out_values@.len() == old(out_values)@.len(),
            4 * (sorted - start + tail.len()) <= out_targets@.len(),
            leaf.spec_width() * (sorted - start + tail.len()) <= out_values@.len(),
            copied((out_targets@, out_values@), (bytes@, leaf.view()), leaf.spec_width(), out),
            ascending(bytes@, start as int, sorted as int),
            tail_wf(bytes@, tail@),
            in_order(bytes@, out),
            bounded(bytes@, tail@, out, (i as int, sorted as int), j as int),
            out.to_multiset() == indices(start as int, i as int).to_multiset().add(
                named(tail@, j as int).to_multiset(),
            ),
        decreases sorted - i + tail.len() - j,
    ))]
    while i < sorted || j < tail.len() {
        let from_tail = j < tail.len() && (i >= sorted || tail[j].0 < key(bytes, i));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out;
            let ghost old_out = (out_targets@, out_values@);
        }
        let written = i - start + j;
        if from_tail {
            let from = tail[j].1;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_room(leaf.spec_width(), written as int, sorted - start + tail.len());
            }
            put(leaf, out_targets, out_values, (from, written));
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_copied(old_out, (out_targets@, out_values@), (bytes@, leaf.view()), leaf.spec_width(), before, from);
                lemma_took_tail(bytes@, tail@, before, (i as int, sorted as int), j as int);
                out = out.push(from);
            }
            j += 1;
        } else {
            // The sorted edges up to the next tail entry go at once.
            let end = if j < tail.len() {
                gallop_from(bytes, (i, sorted), tail[j].0)
            } else {
                sorted
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_room_run(leaf.spec_width(), (i as int, end as int, sorted as int), (written as int, sorted - start + tail.len()));
            }
            put_run(leaf, out_targets, out_values, (i, written, end - i));
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_copied_run(old_out, (out_targets@, out_values@), (bytes@, leaf.view()), leaf.spec_width(), before, (i, (end - i) as usize));
                lemma_took_run(bytes@, tail@, before, (i as int, end as int, sorted as int), j as int);
                lemma_indices_split(before, (start as int, i as int, end as int));
                out = before + indices(i as int, end as int);
            }
            i = end;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert(out.to_multiset() =~= indices(start as int, i as int).to_multiset().add(
                named(tail@, j as int).to_multiset(),
            ));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Ghost(out));
    i - start + j
}

#[cfg(verus_keep_ghost)]
verus! {

/// Sequences of the same items, as multisets, map to the same items, as multisets.
pub(crate) proof fn lemma_map_multiset<T, A>(a: Seq<T>, b: Seq<T>, f: spec_fn(T) -> A)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.map_values(f).to_multiset() == b.map_values(f).to_multiset(),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    if a.len() == 0 {
        assert(b.to_multiset().len() == 0);
        assert(a.map_values(f) =~= Seq::<A>::empty());
        assert(b.map_values(f) =~= Seq::<A>::empty());
    } else {
        let x = a.last();
        let a2 = a.drop_last();
        assert(a =~= a2.push(x));
        assert(a.to_multiset().count(x) > 0);
        assert(b.contains(x));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        let b2 = b.remove(j);
        assert(b2.to_multiset() =~= a2.to_multiset());
        lemma_map_multiset(a2, b2, f);
        assert(a.map_values(f) =~= a2.map_values(f).push(f(x)));
        assert(b.map_values(f).remove(j) =~= b2.map_values(f));
        assert(b.map_values(f).to_multiset() =~= b2.map_values(f).to_multiset().insert(f(x)));
    }
}

/// The entries of `tail` are in ascending order of target.
pub(super) open spec fn by_target(tail: Seq<(u32, usize)>, from: int, to: int) -> bool {
    forall|k: int, l: int| from <= k <= l < to ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0
}

} // verus!

/// Sorts a short `tail` by target: an insertion sort.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(tail)@.len() == old(tail)@.len(),
        final(tail)@.to_multiset() == old(tail)@.to_multiset(),
        by_target(final(tail)@, 0, final(tail)@.len() as int),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn insertion_sort(tail: &mut [(u32, usize)]) {
    let n = tail.len();
    let mut i = 0;
    // Bound: slice: `n` is the tail's length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == tail@.len(),
            tail@.to_multiset() == old(tail)@.to_multiset(),
            by_target(tail@, 0, i as int),
        decreases n - i,
    ))]
    while i < n {
        let lower = tail[i];
        let mut j = i;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(tail@.update(j as int, lower) =~= tail@);
        }
        // Bound: slice: `j` counts down an index into the tail.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < n,
                n == tail@.len(),
                tail@.update(j as int, lower).to_multiset() == old(tail)@.to_multiset(),
                by_target(tail@.update(j as int, lower), 0, j as int),
                by_target(tail@.update(j as int, lower), j as int, i + 1),
                forall|a: int, b: int| 0 <= a < j < b <= i ==> #[trigger] tail@.update(j as int, lower)[a].0
                    <= #[trigger] tail@.update(j as int, lower)[b].0,
            decreases j,
        ))]
        while j > 0 && tail[j - 1].0 > lower.0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = tail@.update(j as int, lower);
            }
            tail[j] = tail[j - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                broadcast use vstd::multiset::group_multiset_axioms;
                let now = tail@.update(j - 1, lower);
                assert(now =~= was.update(j as int, was[j - 1]).update(j - 1, was[j as int]));
                assert(now.to_multiset() =~= was.to_multiset());
                assert forall|a: int, b: int| j - 1 <= a <= b < i + 1 implies #[trigger] now[a].0 <= #[trigger] now[b].0 by {
                    if a == j - 1 && b > j {
                        assert(was[j as int].0 <= was[b].0);
                    } else if a == j && b > j {
                        assert(was[j - 1].0 <= was[b].0);
                    }
                }
                assert forall|a: int, b: int| 0 <= a < j - 1 < b <= i implies #[trigger] now[a].0 <= #[trigger] now[b].0 by {
                    if b == j {
                        assert(was[a].0 <= was[j - 1].0);
                    } else if b == j - 1 {
                    } else {
                        assert(was[a].0 <= was[b].0);
                    }
                }
            }
            j -= 1;
        }
        tail[j] = lower;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < i + 1 implies #[trigger] tail@[a].0 <= #[trigger] tail@[b].0 by {
                if a < j && b == j && j > 0 {
                    assert(tail@[a].0 <= tail@[j - 1].0);
                } else if a < j && b > j {
                    assert(tail@[a].0 <= tail@[b].0);
                }
            }
        }
        i += 1;
    }
}

/// Fills `tail` with the targets `run.0..run.1` of `bytes`, each with its index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(tail)@.len() == run.1 - run.0,
        run.0 <= run.1,
    ensures
        final(tail)@ == Seq::new((run.1 - run.0) as nat, |j: int| (key_of(bytes@, run.0 + j), (run.0 + j) as usize)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the index in bounds, and has no specification for `iter_mut`"
)]
pub(super) fn gather_tail(bytes: &[u8], run: (usize, usize), tail: &mut [(u32, usize)]) {
    let (from, to) = run;
    let n = to - from;
    let mut k = 0;
    // Bound: slice: the run lies in `bytes`, and `tail` holds as many.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == to - from,
            tail@.len() == n,
            forall|j: int| 0 <= j < k ==> #[trigger] tail@[j] == (key_of(bytes@, from + j), (from + j) as usize),
        decreases n - k,
    ))]
    while k < n {
        tail[k] = (key(bytes, from + k), from + k);
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(tail@ =~= Seq::new((to - from) as nat, |j: int| (key_of(bytes@, from + j), (from + j) as usize)));
    }
}

/// Sorts `tail` by target, with `spare` as room: a merge sort down to runs of eight, which an
/// insertion sort sorts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(spare)@.len() >= old(tail)@.len(),
    ensures
        final(tail)@.len() == old(tail)@.len(),
        final(tail)@.to_multiset() == old(tail)@.to_multiset(),
        by_target(final(tail)@, 0, final(tail)@.len() as int),
        final(spare)@.len() == old(spare)@.len(),
    decreases old(tail)@.len(),
))]
pub(super) fn sort_tail(tail: &mut [(u32, usize)], spare: &mut [(u32, usize)]) {
    let n = tail.len();
    if in_target_order(tail) {
        return;
    }
    if n <= 8 {
        insertion_sort(tail);
        return;
    }
    let mid = n / 2;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = tail@;
    }
    {
        let (low, high) = tail.split_at_mut(mid);
        sort_tail(low, spare);
        sort_tail(high, spare);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::lemma_multiset_commutative;
        assert(was =~= was.subrange(0, mid as int) + was.subrange(mid as int, n as int));
        assert(tail@.subrange(0, mid as int) + tail@.subrange(mid as int, n as int) =~= tail@);
    }
    merge_halves(tail, mid, spare);
}

/// Merges the ascending halves of `tail`, split at `mid`, through `spare`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        0 < mid < old(tail)@.len(),
        old(spare)@.len() >= old(tail)@.len(),
        by_target(old(tail)@, 0, mid as int),
        by_target(old(tail)@, mid as int, old(tail)@.len() as int),
    ensures
        final(tail)@.len() == old(tail)@.len(),
        final(tail)@.to_multiset() == old(tail)@.to_multiset(),
        by_target(final(tail)@, 0, final(tail)@.len() as int),
        final(spare)@.len() == old(spare)@.len(),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn merge_halves(tail: &mut [(u32, usize)], mid: usize, spare: &mut [(u32, usize)]) {
    let n = tail.len();
    if tail[mid - 1].0 <= tail[mid].0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] tail@[a].0 <= #[trigger] tail@[b].0 by {
                if a < mid && b >= mid {
                    assert(tail@[a].0 <= tail@[mid - 1].0);
                    assert(tail@[mid as int].0 <= tail@[b].0);
                }
            }
        }
        return;
    }
    let (mut i, mut j, mut k) = (0, mid, 0);
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(spare@.subrange(0, 0) =~= Seq::<(u32, usize)>::empty());
        assert(tail@.subrange(0, 0) =~= Seq::<(u32, usize)>::empty());
        assert(tail@.subrange(mid as int, mid as int) =~= Seq::<(u32, usize)>::empty());
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        broadcast use vstd::multiset::group_multiset_properties;
        assert(Seq::<(u32, usize)>::empty().to_multiset().len() == 0);
        assert(Seq::<(u32, usize)>::empty().to_multiset() =~= vstd::multiset::Multiset::empty());
    }
    // Bound: slice: both halves lie in `tail`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= mid <= j <= n,
            k == i + (j - mid),
            n == tail@.len(),
            n <= spare@.len(),
            spare@.len() == old(spare)@.len(),
            by_target(tail@, 0, mid as int),
            by_target(tail@, mid as int, n as int),
            spare@.subrange(0, k as int).to_multiset()
                == tail@.subrange(0, i as int).to_multiset().add(tail@.subrange(mid as int, j as int).to_multiset()),
            by_target(spare@, 0, k as int),
            k > 0 && i < mid ==> spare@[k - 1].0 <= tail@[i as int].0,
            k > 0 && j < n ==> spare@[k - 1].0 <= tail@[j as int].0,
        decreases (mid - i) + (n - j),
    ))]
    while i < mid {
        let from_low = j == n || tail[i].0 <= tail[j].0;
        let next = if from_low { tail[i] } else { tail[j] };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = spare@;
        }
        spare[k] = next;
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(spare@.subrange(0, k + 1) =~= before.subrange(0, k as int).push(next));
            if from_low {
                assert(tail@.subrange(0, i + 1) =~= tail@.subrange(0, i as int).push(next));
            } else {
                assert(tail@.subrange(mid as int, j + 1) =~= tail@.subrange(mid as int, j as int).push(next));
            }
        }
        if from_low {
            i += 1;
        } else {
            j += 1;
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost merged = tail@;
    }
    if let (Some(to), Some(from)) = (tail.get_mut(..k), spare.get(..k)) {
        to.copy_from_slice(from);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(tail@ =~= spare@.subrange(0, k as int) + merged.subrange(k as int, n as int));
        lemma_halves_merged(merged, spare@, tail@, (mid as int, k as int));
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The first `k` of `spare`, the merge of `t`'s halves split at `mid` up to `k`, then the rest of
/// `t`'s upper half: `t` sorted.
proof fn lemma_halves_merged(t: Seq<(u32, usize)>, spare: Seq<(u32, usize)>, after: Seq<(u32, usize)>, run: (int, int))
    requires
        0 < run.0 <= run.1 <= t.len(),
        run.1 <= spare.len(),
        by_target(t, run.0, t.len() as int),
        by_target(spare, 0, run.1),
        spare.subrange(0, run.1).to_multiset()
            == t.subrange(0, run.0).to_multiset().add(t.subrange(run.0, run.1).to_multiset()),
        run.1 < t.len() ==> spare[run.1 - 1].0 <= t[run.1].0,
        after == spare.subrange(0, run.1) + t.subrange(run.1, t.len() as int),
    ensures
        after.len() == t.len(),
        after.to_multiset() == t.to_multiset(),
        by_target(after, 0, after.len() as int),
{
    broadcast use vstd::seq_lib::lemma_multiset_commutative;
    broadcast use vstd::multiset::group_multiset_axioms;
    let (mid, k) = run;
    let n = t.len() as int;
    assert(t.subrange(0, mid) + t.subrange(mid, n) =~= t);
    assert(t.subrange(mid, k) + t.subrange(k, n) =~= t.subrange(mid, n));
    assert(after.to_multiset() =~= t.to_multiset());
    assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] after[a].0 <= #[trigger] after[b].0 by {
        if a < k && b >= k {
            assert(after[a].0 <= spare[k - 1].0);
            assert(t[k].0 <= t[b].0);
        }
    }
}

} // verus!

/// Whether `tail` is in ascending order of target already.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == by_target(tail@, 0, tail@.len() as int),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn in_target_order(tail: &[(u32, usize)]) -> bool {
    let n = tail.len();
    let mut k = 1;
    // Bound: slice: `n` is the tail's length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= k,
            n == tail@.len(),
            k <= n || n == 0,
            by_target(tail@, 0, if k <= n { k as int } else { n as int }),
        decreases n + 1 - k,
    ))]
    while k < n {
        if tail[k - 1].0 > tail[k].0 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < k + 1 implies #[trigger] tail@[a].0 <= #[trigger] tail@[b].0 by {
                if b == k && a < k {
                    assert(tail@[a].0 <= tail@[k - 1].0);
                }
            }
        }
        k += 1;
    }
    true
}
