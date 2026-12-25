//! The order of a hub leaf's edges once its unsorted tail merges into its sorted part.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`first_above`] finds where the merge starts, every
//! target before it being at most the tail's least; [`merge_order`] lists each index of the
//! sorted part from there and each index the sorted tail names, once each (as multisets), in
//! ascending order of target, the sorted part first among equals. Together: the leaf stays
//! sorted and keeps its edges; and the output buffers hold those edges, targets and values, in
//! that order. [`put`] copies an edge. [`sort_tail`] sorts
//! the tail (a merge sort) keeping its entries, and [`gather_tail`] lists them.
//!
//! [`blend`] merges two sorted runs read from places of their own, what a bucket holds and what a
//! batch adds to it: the output holds the edges of both, once each (as multisets), in ascending
//! order of target.

#[cfg(verus_keep_ghost)]
use super::{pairs, sorted};
use crate::store::ids::{Ids, Targets};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, placed, window};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Target `i` of a leaf's `targets`: 0 past their end.
pub(crate) open spec fn key_of(targets: Seq<u32>, i: int) -> u32 {
    if 0 <= i < targets.len() { targets[i] } else { 0 }
}

/// The indices `from..to`.
pub(super) open spec fn indices(from: int, to: int) -> Seq<usize> {
    Seq::new((to - from) as nat, |k: int| (from + k) as usize)
}

/// The indices the first `j` entries of `tail` name.
pub(super) open spec fn named(tail: Seq<(u32, usize)>, j: int) -> Seq<usize> {
    tail.subrange(0, j).map_values(|e: (u32, usize)| e.1)
}

/// The targets `from..to` are in ascending order.
pub(super) open spec fn ascending(targets: Seq<u32>, from: int, to: int) -> bool {
    forall|a: int, b: int|
        from <= a <= b < to ==> #[trigger] key_of(targets, a) <= #[trigger] key_of(targets, b)
}

/// `tail` is sorted by target, and each entry holds the target at the index it names.
pub(super) open spec fn tail_wf(targets: Seq<u32>, tail: Seq<(u32, usize)>) -> bool {
    &&& forall|k: int| 0 <= k < tail.len() ==> #[trigger] tail[k].0 == key_of(targets, tail[k].1 as int)
    &&& forall|k: int, l: int| 0 <= k <= l < tail.len() ==> #[trigger] tail[k].0 <= #[trigger] tail[l].0
}

/// The indices in `out` are in ascending order of target.
pub(super) open spec fn in_order(targets: Seq<u32>, out: Seq<usize>) -> bool {
    forall|p: int, q: int|
        0 <= p <= q < out.len() ==> #[trigger] key_of(targets, out[p] as int) <= #[trigger] key_of(
            targets,
            out[q] as int,
        )
}

} // verus!

/// The first index below `sorted` whose target is above `bound`, or `sorted`: where merging a
/// tail whose least target is `bound` starts. The targets below `sorted` are ascending.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sorted <= targets@.len(),
        ascending(targets@, 0, sorted as int),
    ensures
        r <= sorted,
        forall|a: int| 0 <= a < r ==> #[trigger] key_of(targets@, a) <= bound,
        r < sorted ==> key_of(targets@, r as int) > bound,
))]
pub(super) fn first_above(targets: Targets<'_>, sorted: usize, bound: u32) -> usize {
    above_from(targets, (0, sorted), bound)
}

/// The first index of `run.0..run.1` whose target is above `bound`, or `run.1`. The targets
/// there are ascending.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        run.0 <= run.1 <= targets@.len(),
        ascending(targets@, run.0 as int, run.1 as int),
    ensures
        run.0 <= r <= run.1,
        forall|a: int| run.0 <= a < r ==> #[trigger] key_of(targets@, a) <= bound,
        r < run.1 ==> key_of(targets@, r as int) > bound,
))]
pub(super) fn above_from(targets: Targets<'_>, run: (usize, usize), bound: u32) -> usize {
    let (mut low, mut high) = run;
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            run.0 <= low <= high <= run.1 <= targets@.len(),
            ascending(targets@, run.0 as int, run.1 as int),
            forall|a: int| run.0 <= a < low ==> #[trigger] key_of(targets@, a) <= bound,
            high < run.1 ==> key_of(targets@, high as int) > bound,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if targets.key(mid) <= bound {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: int| run.0 <= a <= mid implies #[trigger] key_of(targets@, a) <= bound by {
                    assert(key_of(targets@, a) <= key_of(targets@, mid as int));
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
        first >= 1,
        run.0 <= run.1 <= targets@.len(),
        ascending(targets@, run.0 as int, run.1 as int),
    ensures
        run.0 <= r <= run.1,
        forall|a: int| run.0 <= a < r ==> #[trigger] key_of(targets@, a) <= bound,
        r < run.1 ==> key_of(targets@, r as int) > bound,
))]
pub(super) fn gallop_from(
    targets: Targets<'_>,
    run: (usize, usize),
    bound: u32,
    first: usize,
) -> usize {
    let (mut low, mut high) = run;
    let mut step = first;
    // Bound: halves: the step doubles, and stays within what is left.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            run.0 <= low <= high <= run.1 <= targets@.len(),
            step >= 1,
            ascending(targets@, run.0 as int, run.1 as int),
            forall|a: int| run.0 <= a < low ==> #[trigger] key_of(targets@, a) <= bound,
            high < run.1 ==> key_of(targets@, high as int) > bound,
        decreases high - low,
    ))]
    while step <= (high - low) / 2 {
        let probe = low + step - 1;
        if targets.key(probe) <= bound {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: int| run.0 <= a <= probe implies #[trigger] key_of(targets@, a) <= bound by {
                    assert(key_of(targets@, a) <= key_of(targets@, probe as int));
                }
            }
            low = probe + 1;
            step += step;
        } else {
            high = probe;
        }
    }
    let r = above_from(targets, (low, high), bound);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(forall|a: int| run.0 <= a < r ==> #[trigger] key_of(targets@, a) <= bound);
    }
    r
}

/// A leaf's targets and values as read, values `width` bytes each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Leaf<'a> {
    targets: Targets<'a>,
    values: &'a [u8],
    width: usize,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'a> Leaf<'a> {
    /// The targets.
    pub(super) closed spec fn targets(self) -> Seq<u32> {
        self.targets@
    }

    /// How wide the targets are.
    pub(super) closed spec fn ids(self) -> Ids {
        self.targets.width_spec()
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
    out: (Seq<u32>, Seq<u8>),
    from: (Seq<u32>, Seq<u8>),
    width: int,
    order: Seq<usize>,
) -> bool {
    forall|p: int| 0 <= p < order.len() ==> {
        &&& #[trigger] key_of(out.0, p) == key_of(from.0, order[p] as int)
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
pub(super) open spec fn bounded(targets: Seq<u32>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int), j: int) -> bool {
    forall|p: int| 0 <= p < out.len() ==> {
        &&& (run.0 < run.1 ==> #[trigger] key_of(targets, out[p] as int) <= key_of(targets, run.0))
        &&& (j < tail.len() ==> key_of(targets, out[p] as int) <= tail[j].0)
    }
}

/// Taking tail entry `j`, below the next of the sorted part, keeps `out` in order and bounded.
proof fn lemma_took_tail(targets: Seq<u32>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int), j: int)
    requires
        0 <= j < tail.len(),
        tail_wf(targets, tail),
        in_order(targets, out),
        bounded(targets, tail, out, run, j),
        run.0 < run.1 ==> tail[j].0 < key_of(targets, run.0),
    ensures
        in_order(targets, out.push(tail[j].1)),
        named(tail, j + 1) == named(tail, j).push(tail[j].1),
        bounded(targets, tail, out.push(tail[j].1), run, j + 1),
{
    let next = out.push(tail[j].1);
    assert(named(tail, j + 1) =~= named(tail, j).push(tail[j].1));
    assert(key_of(targets, tail[j].1 as int) == tail[j].0);
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& (run.0 < run.1 ==> #[trigger] key_of(targets, next[p] as int) <= key_of(targets, run.0))
        &&& (j + 1 < tail.len() ==> key_of(targets, next[p] as int) <= tail[j + 1].0)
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
proof fn lemma_took_sorted(targets: Seq<u32>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int), j: int)
    requires
        0 <= run.0 < run.1 <= usize::MAX,
        0 <= j <= tail.len(),
        ascending(targets, run.0, run.1),
        in_order(targets, out),
        bounded(targets, tail, out, run, j),
        j < tail.len() ==> key_of(targets, run.0) <= tail[j].0,
    ensures
        in_order(targets, out.push(run.0 as usize)),
        bounded(targets, tail, out.push(run.0 as usize), (run.0 + 1, run.1), j),
{
    let next = out.push(run.0 as usize);
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& (run.0 + 1 < run.1 ==> #[trigger] key_of(targets, next[p] as int) <= key_of(targets, run.0 + 1))
        &&& (j < tail.len() ==> key_of(targets, next[p] as int) <= tail[j].0)
    } by {
        if run.0 + 1 < run.1 {
            assert(key_of(targets, run.0) <= key_of(targets, run.0 + 1));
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
{
    assert(width * written + width <= width * count) by (nonlinear_arith)
        requires written < count, 0 <= width;
}

/// Copying edge `from` after the edges `order` names keeps them copied and copies it.
proof fn lemma_copied(
    old_out: (Seq<u32>, Seq<u8>),
    out: (Seq<u32>, Seq<u8>),
    source: (Seq<u32>, Seq<u8>),
    width: int,
    order: Seq<usize>,
    from: usize,
)
    requires
        0 <= width,
        copied(old_out, source, width, order),
        from < source.0.len(),
        holds(source.1, width, from as int),
        order.len() < old_out.0.len(),
        holds(old_out.1, width, order.len() as int),
        out.0 == old_out.0.update(order.len() as int, source.0[from as int]),
        out.1 == placed(old_out.1, width * order.len() as int, window(source.1, width * from, width)),
    ensures
        copied(out, source, width, order.push(from)),
{
    let n = order.len() as int;
    let next = order.push(from);
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& #[trigger] key_of(out.0, p) == key_of(source.0, next[p] as int)
        &&& window(out.1, width * p, width) == window(source.1, width * next[p], width)
    } by {
        if p < n {
            assert(width * p + width <= width * n) by (nonlinear_arith)
                requires p < n, 0 <= width;
            lemma_put_apart(old_out.1, width * n, window(source.1, width * from, width), width * p, width);
            assert(next[p] == order[p]);
            assert(key_of(old_out.0, p) == key_of(source.0, order[p] as int));
        } else {
            lemma_put_there(old_out.1, width * n, window(source.1, width * from, width));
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
    old_out: (Seq<u32>, Seq<u8>),
    out: (Seq<u32>, Seq<u8>),
    source: (Seq<u32>, Seq<u8>),
    width: int,
    order: Seq<usize>,
    run: (usize, usize),
)
    requires
        0 <= width,
        run.0 + run.1 <= usize::MAX,
        copied(old_out, source, width, order),
        run.0 + run.1 <= source.0.len(),
        width * (run.0 + run.1) <= source.1.len(),
        order.len() + run.1 <= old_out.0.len(),
        width * (order.len() + run.1) <= old_out.1.len(),
        out.0 == old_out.0.take(order.len() as int) + source.0.subrange(run.0 as int, run.0 + run.1)
            + old_out.0.skip(order.len() + run.1),
        out.1 == placed(old_out.1, width * order.len() as int, window(source.1, width * run.0, width * run.1)),
    ensures
        copied(out, source, width, order + indices(run.0 as int, run.0 + run.1)),
{
    let n = order.len() as int;
    let (from, len) = (run.0 as int, run.1 as int);
    let next = order + indices(from, from + len);
    let dv = window(source.1, width * from, width * len);
    assert(width * from + width * len == width * (from + len) && width * n + width * len == width * (n + len)) by (nonlinear_arith);
    assert(0 <= width * from && 0 <= width * len && 0 <= width * n) by (nonlinear_arith)
        requires 0 <= width, 0 <= from, 0 <= len, 0 <= n;
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& #[trigger] key_of(out.0, p) == key_of(source.0, next[p] as int)
        &&& window(out.1, width * p, width) == window(source.1, width * next[p], width)
    } by {
        if p < n {
            assert(width * p + width <= width * n) by (nonlinear_arith)
                requires p < n, 0 <= width;
            assert(0 <= width * p) by (nonlinear_arith) requires 0 <= p, 0 <= width;
            lemma_put_apart(old_out.1, width * n, dv, width * p, width);
            assert(next[p] == order[p]);
            assert(key_of(old_out.0, p) == key_of(source.0, order[p] as int));
        } else {
            let q = p - n;
            assert(indices(from, from + len)[q] == (from + q) as usize);
            assert(next[p] == (from + q) as usize);
            assert(dv.len() == width * len);
            assert(out.1.len() == old_out.1.len());
            assert(width * p == width * n + width * q && width * (from + q) == width * from + width * q) by (nonlinear_arith)
                requires p == n + q;
            assert(width * q + width <= width * len && 0 <= width * q) by (nonlinear_arith)
                requires 0 <= q < len, 0 <= width;
            assert forall|k: int| 0 <= k < width implies #[trigger] out.1[width * p + k] == source.1[width * (from + q) + k] by {
                assert(out.1[width * p + k] == dv[width * q + k]);
            }
            assert(window(out.1, width * p, width) =~= window(source.1, width * (from + q), width));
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
proof fn lemma_took_run(targets: Seq<u32>, tail: Seq<(u32, usize)>, out: Seq<usize>, run: (int, int, int), j: int)
    requires
        0 <= run.0 < run.1 <= run.2 <= usize::MAX,
        0 <= j <= tail.len(),
        ascending(targets, run.0, run.2),
        in_order(targets, out),
        bounded(targets, tail, out, (run.0, run.2), j),
        j < tail.len() ==> forall|a: int| run.0 <= a < run.1 ==> #[trigger] key_of(targets, a) <= tail[j].0,
        j < tail.len() && run.1 < run.2 ==> key_of(targets, run.1) > tail[j].0,
        j == tail.len() ==> run.1 == run.2,
    ensures
        in_order(targets, out + indices(run.0, run.1)),
        bounded(targets, tail, out + indices(run.0, run.1), (run.1, run.2), j),
{
    let next = out + indices(run.0, run.1);
    let n = out.len() as int;
    assert forall|p: int| 0 <= p < next.len() implies {
        &&& (run.1 < run.2 ==> #[trigger] key_of(targets, next[p] as int) <= key_of(targets, run.1))
        &&& (j < tail.len() ==> key_of(targets, next[p] as int) <= tail[j].0)
    } by {
        if p < n {
            assert(next[p] == out[p]);
            assert(key_of(targets, out[p] as int) <= key_of(targets, run.0));
            if run.1 < run.2 {
                assert(key_of(targets, run.0) <= key_of(targets, run.1));
            }
        } else {
            assert(indices(run.0, run.1)[p - n] == (run.0 + (p - n)) as usize);
            assert(next[p] as int == run.0 + (p - n));
            if run.1 < run.2 {
                assert(key_of(targets, run.0 + (p - n)) <= key_of(targets, run.1));
            }
        }
    }
    assert forall|p: int, q: int| 0 <= p <= q < next.len() implies #[trigger] key_of(targets, next[p] as int) <= #[trigger] key_of(
        targets,
        next[q] as int,
    ) by {
        if q < n {
            assert(next[p] == out[p] && next[q] == out[q]);
        } else if p < n {
            assert(next[p] == out[p]);
            assert(indices(run.0, run.1)[q - n] == (run.0 + (q - n)) as usize);
            assert(next[q] as int == run.0 + (q - n));
            assert(key_of(targets, out[p] as int) <= key_of(targets, run.0));
            assert(key_of(targets, run.0) <= key_of(targets, run.0 + (q - n)));
        } else {
            assert(indices(run.0, run.1)[q - n] == (run.0 + (q - n)) as usize);
            assert(indices(run.0, run.1)[p - n] == (run.0 + (p - n)) as usize);
            assert(next[p] as int == run.0 + (p - n) && next[q] as int == run.0 + (q - n));
            assert(key_of(targets, run.0 + (p - n)) <= key_of(targets, run.0 + (q - n)));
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
            r.ids() == targets.width_spec(),
            r.view() == values@,
            r.spec_width() == width,
    ))]
    pub(super) const fn new(targets: Targets<'a>, values: &'a [u8], width: usize) -> Self {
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
        edge.0 < leaf.targets().len(),
        holds(leaf.view(), leaf.spec_width(), edge.0 as int),
        edge.1 < leaf.ids().all(old(out_targets)@).len(),
        holds(old(out_values)@, leaf.spec_width(), edge.1 as int),
    ensures
        final(out_targets)@.len() == old(out_targets)@.len(),
        leaf.ids().all(final(out_targets)@)
            == leaf.ids().all(old(out_targets)@).update(edge.1 as int, leaf.targets()[edge.0 as int]),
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
    let (one, ids) = leaf.targets.part(from, 1).parts();
    #[cfg(verus_keep_ghost)]
    proof! {
        let was = ids.all(out_targets@);
        ids.lemma_placed(out_targets@, to as int, one@, 1);
        assert(to * width == width * to && from * width == width * from) by (nonlinear_arith);
        assert(was.take(to as int) + ids.all(one@) + was.skip(to + 1) =~= was.update(to as int, leaf.targets()[from as int]));
    }
    le::put(out_targets, ids.span(to), one);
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
        run.0 + run.2 <= leaf.targets().len(),
        leaf.spec_width() * (run.0 + run.2) <= leaf.view().len(),
        run.1 + run.2 <= leaf.ids().all(old(out_targets)@).len(),
        leaf.spec_width() * (run.1 + run.2) <= old(out_values)@.len(),
    ensures
        final(out_targets)@.len() == old(out_targets)@.len(),
        leaf.ids().all(final(out_targets)@) == leaf.ids().all(old(out_targets)@).take(run.1 as int)
            + leaf.targets().subrange(run.0 as int, run.0 + run.2) + leaf.ids().all(old(out_targets)@).skip(run.1 + run.2),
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
        assert(from * w == w * from && n * w == w * n && to * w == w * to) by (nonlinear_arith);
    }
    let (many, ids) = leaf.targets.part(from, n).parts();
    #[cfg(verus_keep_ghost)]
    proof! {
        ids.lemma_placed(out_targets@, to as int, many@, n as int);
    }
    le::put(out_targets, ids.span(to), many);
    le::put(
        out_values,
        to * width,
        le::slice(leaf.values, from * width, n * width),
    );
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with -> order: Ghost<Seq<usize>>
    requires
        run.0 <= run.1 <= leaf.targets().len(),
        ascending(leaf.targets(), run.0 as int, run.1 as int),
        tail_wf(leaf.targets(), tail@),
        leaf.spec_width() * run.1 <= leaf.view().len(),
        forall|k: int| 0 <= k < tail.len() ==> #[trigger] tail@[k].1 < leaf.targets().len()
            && holds(leaf.view(), leaf.spec_width(), tail@[k].1 as int),
        run.1 - run.0 + tail.len() <= leaf.ids().all(old(out_targets)@).len(),
        leaf.spec_width() * (run.1 - run.0 + tail.len()) <= old(out_values)@.len(),
    ensures
        r == run.1 - run.0 + tail.len(),
        order@.len() == r,
        final(out_targets)@.len() == old(out_targets)@.len(),
        final(out_values)@.len() == old(out_values)@.len(),
        copied((leaf.ids().all(final(out_targets)@), final(out_values)@), (leaf.targets(), leaf.view()), leaf.spec_width(), order@),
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
    let targets = leaf.targets;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(targets@ == leaf.targets());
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
    // Bound: slice: the sorted run and the tail lie in `targets` and `tail`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            targets@ == leaf.targets(),
            start <= i <= sorted,
            j <= tail.len(),
            out.len() == i - start + j,
            sorted <= targets@.len(),
            leaf.spec_width() * sorted <= leaf.view().len(),
            forall|k: int| 0 <= k < tail.len() ==> #[trigger] tail@[k].1 < targets@.len()
                && holds(leaf.view(), leaf.spec_width(), tail@[k].1 as int),
            out_targets@.len() == old(out_targets)@.len(),
            out_values@.len() == old(out_values)@.len(),
            out_targets@.len() <= usize::MAX,
            sorted - start + tail.len() <= leaf.ids().all(out_targets@).len(),
            leaf.spec_width() * (sorted - start + tail.len()) <= out_values@.len(),
            copied((leaf.ids().all(out_targets@), out_values@), (targets@, leaf.view()), leaf.spec_width(), out),
            ascending(targets@, start as int, sorted as int),
            tail_wf(targets@, tail@),
            in_order(targets@, out),
            bounded(targets@, tail@, out, (i as int, sorted as int), j as int),
            out.to_multiset() == indices(start as int, i as int).to_multiset().add(
                named(tail@, j as int).to_multiset(),
            ),
        decreases sorted - i + tail.len() - j,
    ))]
    while i < sorted || j < tail.len() {
        let from_tail = j < tail.len() && (i >= sorted || tail[j].0 < targets.key(i));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out;
            let ghost old_out = (leaf.ids().all(out_targets@), out_values@);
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
                lemma_copied(old_out, (leaf.ids().all(out_targets@), out_values@), (targets@, leaf.view()), leaf.spec_width(), before, from);
                lemma_took_tail(targets@, tail@, before, (i as int, sorted as int), j as int);
                out = out.push(from);
            }
            j += 1;
        } else {
            // The sorted edges up to the next tail entry go at once.
            let end = if j < tail.len() {
                gallop_from(targets, (i, sorted), tail[j].0, 1)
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
                lemma_copied_run(old_out, (leaf.ids().all(out_targets@), out_values@), (targets@, leaf.view()), leaf.spec_width(), before, (i, (end - i) as usize));
                lemma_took_run(targets@, tail@, before, (i as int, end as int, sorted as int), j as int);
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

/// Fills `tail` with the targets `run.0..run.1` of `targets`, each with its index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(tail)@.len() == run.1 - run.0,
        run.0 <= run.1 <= targets@.len(),
    ensures
        final(tail)@ == Seq::new((run.1 - run.0) as nat, |j: int| (key_of(targets@, run.0 + j), (run.0 + j) as usize)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the index in bounds, and has no specification for `iter_mut`"
)]
pub(super) fn gather_tail(targets: Targets<'_>, run: (usize, usize), tail: &mut [(u32, usize)]) {
    let (from, to) = run;
    let n = to - from;
    let mut k = 0;
    // Bound: slice: the run lies in `targets`, and `tail` holds as many.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == to - from,
            tail@.len() == n,
            from <= to <= targets@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] tail@[j] == (key_of(targets@, from + j), (from + j) as usize),
        decreases n - k,
    ))]
    while k < n {
        tail[k] = (targets.key(from + k), from + k);
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(tail@ =~= Seq::new((to - from) as nat, |j: int| (key_of(targets@, from + j), (from + j) as usize)));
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

#[cfg(verus_keep_ghost)]
verus! {

/// An edge as a proof sees it: its target and its value.
type Pair = (u32, Seq<u8>);

/// The first edges of `out` (targets, values of `width` bytes) are `made`.
spec fn spells(out: (Seq<u32>, Seq<u8>), width: int, made: Seq<Pair>) -> bool {
    forall|p: int| 0 <= p < made.len() ==> key_of(out.0, p) == (#[trigger] made[p]).0
        && window(out.1, width * p, width) == made[p].1
}

/// No edge of `made` is above `bound`.
spec fn upto(made: Seq<Pair>, bound: u32) -> bool {
    forall|p: int| 0 <= p < made.len() ==> (#[trigger] made[p]).0 <= bound
}

/// Edges `run.0..run.0 + run.1` of `source`, copied after the edges `made` of the output, follow
/// them there.
proof fn lemma_spelled_more(
    old_out: (Seq<u32>, Seq<u8>),
    out: (Seq<u32>, Seq<u8>),
    source: (Seq<u32>, Seq<u8>),
    width: int,
    made: Seq<Pair>,
    run: (int, int),
)
    requires
        0 <= width,
        0 <= run.0,
        0 <= run.1,
        spells(old_out, width, made),
        run.0 + run.1 <= source.0.len(),
        width * (run.0 + run.1) <= source.1.len(),
        made.len() + run.1 <= old_out.0.len(),
        width * (made.len() + run.1) <= old_out.1.len(),
        out.0 == old_out.0.take(made.len() as int) + source.0.subrange(run.0, run.0 + run.1)
            + old_out.0.skip(made.len() + run.1),
        out.1 == placed(old_out.1, width * made.len(), window(source.1, width * run.0, width * run.1)),
    ensures
        spells(out, width, made + pairs(source.0, source.1, width).subrange(run.0, run.0 + run.1)),
{
    let n = made.len() as int;
    let (from, len) = run;
    let next = made + pairs(source.0, source.1, width).subrange(from, from + len);
    let data = window(source.1, width * from, width * len);
    assert(width * from + width * len == width * (from + len) && width * n + width * len == width * (n + len)) by (nonlinear_arith);
    assert(0 <= width * from && 0 <= width * len && 0 <= width * n) by (nonlinear_arith)
        requires 0 <= width, 0 <= from, 0 <= len, 0 <= n;
    assert forall|p: int| 0 <= p < next.len() implies key_of(out.0, p) == (#[trigger] next[p]).0
        && window(out.1, width * p, width) == next[p].1 by {
        if p < n {
            assert(width * p + width <= width * n && 0 <= width * p) by (nonlinear_arith)
                requires 0 <= p < n, 0 <= width;
            lemma_put_apart(old_out.1, width * n, data, width * p, width);
            assert(next[p] == made[p]);
        } else {
            let q = p - n;
            assert(width * p == width * n + width * q && width * (from + q) == width * from + width * q) by (nonlinear_arith)
                requires p == n + q;
            assert(width * q + width <= width * len && 0 <= width * q) by (nonlinear_arith)
                requires 0 <= q < len, 0 <= width;
            assert(next[p] == pairs(source.0, source.1, width)[from + q]);
            assert(window(out.1, width * p, width) =~= source.1.subrange(width * (from + q), width * (from + q) + width));
        }
    }
}

/// The edges `made` after which `run`, none below them and in order, follow, are in order.
proof fn lemma_follow(made: Seq<Pair>, run: Seq<Pair>)
    requires
        sorted(made),
        sorted(run),
        run.len() > 0 ==> upto(made, run[0].0),
    ensures
        sorted(made + run),
{
    let next = made + run;
    let n = made.len();
    assert forall|a: int, b: int| 0 <= a <= b < next.len() implies #[trigger] next[a].0 <= #[trigger] next[b].0 by {
        if a < n && b >= n {
            assert(made[a].0 <= run[0].0 && run[0].0 <= run[b - n].0);
        } else if a >= n {
            assert(run[a - n].0 <= run[b - n].0);
        } else {
            assert(made[a].0 <= made[b].0);
        }
    }
}

/// The edges up to `at.1` are those up to `at.0` and those from there.
proof fn lemma_taken(edges: Seq<Pair>, at: (int, int))
    requires
        0 <= at.0 <= at.1 <= edges.len(),
    ensures
        edges.take(at.1).to_multiset() == edges.take(at.0).to_multiset().add(edges.subrange(at.0, at.1).to_multiset()),
{
    assert(edges.take(at.1) =~= edges.take(at.0) + edges.subrange(at.0, at.1));
    vstd::seq_lib::lemma_multiset_commutative(edges.take(at.0), edges.subrange(at.0, at.1));
}

/// What a merge holds once it took `at.0` edges of `both.0` and `at.1` of `both.1`.
spec fn taken(made: Seq<Pair>, both: (Seq<Pair>, Seq<Pair>), at: (int, int)) -> bool {
    &&& made.len() == at.0 + at.1
    &&& sorted(made)
    &&& made.to_multiset() == both.0.take(at.0).to_multiset().add(both.1.take(at.1).to_multiset())
}

/// Taking the edges of `both.0` from `at.0` to `end`, none of `made` above them, keeps a merge.
proof fn lemma_take_old(made: Seq<Pair>, both: (Seq<Pair>, Seq<Pair>), at: (int, int), end: int)
    requires
        taken(made, both, at),
        sorted(both.0),
        0 <= at.0 <= end <= both.0.len(),
        0 <= at.1 <= both.1.len(),
        at.0 < both.0.len() ==> upto(made, both.0[at.0].0),
    ensures
        taken(made + both.0.subrange(at.0, end), both, (end, at.1)),
{
    let more = both.0.subrange(at.0, end);
    assert forall|a: int, b: int| 0 <= a <= b < more.len() implies #[trigger] more[a].0 <= #[trigger] more[b].0 by {
        assert(both.0[at.0 + a].0 <= both.0[at.0 + b].0);
    }
    lemma_follow(made, more);
    lemma_taken(both.0, (at.0, end));
    vstd::seq_lib::lemma_multiset_commutative(made, more);
    assert((made + more).to_multiset() =~= both.0.take(end).to_multiset().add(both.1.take(at.1).to_multiset()));
}

/// Taking edge `at.1` of `both.1`, none of `made` above it, keeps a merge.
proof fn lemma_take_new(made: Seq<Pair>, both: (Seq<Pair>, Seq<Pair>), at: (int, int))
    requires
        taken(made, both, at),
        0 <= at.0 <= both.0.len(),
        0 <= at.1 < both.1.len(),
        upto(made, both.1[at.1].0),
    ensures
        taken(made + both.1.subrange(at.1, at.1 + 1), both, (at.0, at.1 + 1)),
{
    let more = both.1.subrange(at.1, at.1 + 1);
    lemma_follow(made, more);
    lemma_taken(both.1, (at.1, at.1 + 1));
    vstd::seq_lib::lemma_multiset_commutative(made, more);
    assert((made + more).to_multiset() =~= both.0.take(at.0).to_multiset().add(both.1.take(at.1 + 1).to_multiset()));
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Leaf<'_> {
    /// How many edges the leaf holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.targets().len(),
    ))]
    pub(super) const fn len(&self) -> usize {
        self.targets.len()
    }

    /// Bytes per value.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_width(),
    ))]
    pub(super) const fn width(&self) -> usize {
        self.width
    }

    /// The target of edge `i`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            i < self.targets().len(),
        ensures
            r == self.targets()[i as int],
    ))]
    pub(super) fn key(&self, i: usize) -> u32 {
        self.targets.key(i)
    }
}

/// Copies edges `run.0..run.0 + run.2` of `leaf` to edges `run.1..` of the output, whose targets
/// are `ids` wide.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.0 + run.2 <= leaf.targets().len(),
        leaf.spec_width() * (run.0 + run.2) <= leaf.view().len(),
        ids.holds_all(leaf.targets()),
        run.1 + run.2 <= ids.all(old(out_targets)@).len(),
        leaf.spec_width() * (run.1 + run.2) <= old(out_values)@.len(),
    ensures
        final(out_targets)@.len() == old(out_targets)@.len(),
        ids.all(final(out_targets)@) == ids.all(old(out_targets)@).take(run.1 as int)
            + leaf.targets().subrange(run.0 as int, run.0 + run.2) + ids.all(old(out_targets)@).skip(run.1 + run.2),
        final(out_values)@ == placed(
            old(out_values)@,
            leaf.spec_width() * run.1,
            window(leaf.view(), leaf.spec_width() * run.0, leaf.spec_width() * run.2),
        ),
))]
#[inline]
fn put_as(
    leaf: Leaf<'_>,
    ids: Ids,
    out_targets: &mut [u8],
    out_values: &mut [u8],
    run: (usize, usize, usize),
) {
    let (from, to, n) = run;
    let width = leaf.width;
    let (_, own) = leaf.targets.parts();
    if n > 1 && own.same(ids) {
        put_run(leaf, out_targets, out_values, run);
        return;
    }
    #[cfg(verus_keep_ghost)]
    let _lens = (
        leaf.targets.len(),
        leaf.values.len(),
        out_values.len(),
        out_targets.len(),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = ids.all(out_targets@);
        let ghost w = width as int;
        ids.lemma_off(was.len() as int);
        assert(was.len() <= usize::MAX);
        assert(w * from <= w * (from + n) && w * n <= w * (from + n) && w * to <= w * (to + n)) by (nonlinear_arith)
            requires 0 <= w, 0 <= from, 0 <= n, 0 <= to;
        assert(w * (from + n) <= usize::MAX && w * (to + n) <= usize::MAX);
    }
    let mut k = 0;
    // Bound: slice: the edges lie in `leaf`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            from + n <= leaf.targets().len() <= usize::MAX,
            ids.holds_all(leaf.targets()),
            to + n <= was.len() <= usize::MAX,
            out_targets@.len() == old(out_targets)@.len(),
            ids.all(out_targets@).len() == was.len(),
            forall|p: int| 0 <= p < was.len() ==> #[trigger] ids.all(out_targets@)[p]
                == if to <= p < to + k { leaf.targets()[from + (p - to)] } else { was[p] },
        decreases n - k,
    ))]
    while k < n {
        ids.put(out_targets, to + k, leaf.targets.key(from + k));
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ids.all(out_targets@) =~= was.take(to as int) + leaf.targets().subrange(from as int, from + n) + was.skip(to + n));
        assert(to * width == w * to && from * width == w * from && n * width == w * n) by (nonlinear_arith)
            requires w == width;
    }
    le::put(
        out_values,
        to * width,
        le::slice(leaf.values, from * width, n * width),
    );
}

/// Writes the edges of `old` and `run`, each in ascending order of target, to the output in that
/// order, those of `old` first among equals, its targets `ids` wide.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.spec_width() == held.spec_width(),
        ids.holds_all(held.targets()),
        ids.holds_all(run.targets()),
        sorted(pairs(held.targets(), held.view(), held.spec_width())),
        sorted(pairs(run.targets(), run.view(), held.spec_width())),
        held.view().len() == held.spec_width() * held.targets().len(),
        run.view().len() == held.spec_width() * run.targets().len(),
        ids.all(old(out_targets)@).len() == held.targets().len() + run.targets().len(),
        old(out_values)@.len() == held.spec_width() * (held.targets().len() + run.targets().len()),
    ensures
        final(out_targets)@.len() == old(out_targets)@.len(),
        final(out_values)@.len() == old(out_values)@.len(),
        sorted(pairs(ids.all(final(out_targets)@), final(out_values)@, held.spec_width())),
        pairs(ids.all(final(out_targets)@), final(out_values)@, held.spec_width()).to_multiset()
            == pairs(held.targets(), held.view(), held.spec_width()).to_multiset()
                .add(pairs(run.targets(), run.view(), held.spec_width()).to_multiset()),
))]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that both runs come out, in order"
)]
pub(super) fn blend(
    held: Leaf<'_>,
    run: Leaf<'_>,
    ids: Ids,
    out_targets: &mut [u8],
    out_values: &mut [u8],
) {
    let (n, m) = (held.targets.len(), run.targets.len());
    #[cfg(verus_keep_ghost)]
    let _len = out_targets.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost w = held.spec_width();
        let ghost both = (pairs(held.targets(), held.view(), w), pairs(run.targets(), run.view(), w));
        let ghost mut made: Seq<Pair> = Seq::empty();
        ids.lemma_off(n + m);
        assert forall|a: int, b: int| 0 <= a <= b < n implies #[trigger] key_of(held.targets(), a) <= #[trigger] key_of(held.targets(), b) by {
            assert(both.0[a].0 <= both.0[b].0);
        }
        assert(both.0.take(0) =~= Seq::<Pair>::empty() && both.1.take(0) =~= Seq::<Pair>::empty());
        assert(made.to_multiset() =~= both.0.take(0).to_multiset().add(both.1.take(0).to_multiset())) by {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
        }
    }
    let (mut i, mut j) = (0, 0);
    // Bound: slice: `j` walks the edges of `run`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            j <= m,
            n == held.targets().len(),
            m == run.targets().len(),
            n + m <= usize::MAX,
            w == held.spec_width(),
            w == run.spec_width(),
            0 <= w,
            both == (pairs(held.targets(), held.view(), w), pairs(run.targets(), run.view(), w)),
            ids.holds_all(held.targets()),
            ids.holds_all(run.targets()),
            sorted(both.0),
            sorted(both.1),
            ascending(held.targets(), 0, n as int),
            held.view().len() == w * n,
            run.view().len() == w * m,
            out_targets@.len() == old(out_targets)@.len(),
            ids.all(out_targets@).len() == n + m,
            out_values@.len() == w * (n + m),
            taken(made, both, (i as int, j as int)),
            spells((ids.all(out_targets@), out_values@), w, made),
            i < n ==> upto(made, both.0[i as int].0),
            j < m ==> upto(made, both.1[j as int].0),
        decreases m - j,
    ))]
    while j < m {
        let target = run.targets.key(j);
        let end = if i < n && held.targets.key(i) <= target {
            gallop_from(held.targets, (i, n), target, 1)
        } else {
            i
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost out0 = (ids.all(out_targets@), out_values@);
            let ghost more = both.0.subrange(i as int, end as int);
            let ghost one = both.1.subrange(j as int, j + 1);
            assert(w * (i + (end - i)) <= w * n && w * (i + j + (end - i)) <= w * (n + m)
                && w * (j + 1) <= w * m && w * (end + j + 1) <= w * (n + m)) by (nonlinear_arith)
                requires 0 <= w, i <= end <= n, j + 1 <= m;
        }
        if end > i {
            put_as(held, ids, out_targets, out_values, (i, i + j, end - i));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost out1 = (ids.all(out_targets@), out_values@);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if end > i {
                lemma_spelled_more(out0, out1, (held.targets(), held.view()), w, made, (i as int, end - i));
                lemma_take_old(made, both, (i as int, j as int), end as int);
            } else {
                assert(made + more =~= made);
            }
            assert(upto(made + more, target)) by {
                assert forall|p: int| 0 <= p < (made + more).len() implies (#[trigger] (made + more)[p]).0 <= target by {
                    if p >= made.len() {
                        assert(key_of(held.targets(), i + (p - made.len())) <= target);
                    }
                }
            }
        }
        put_as(run, ids, out_targets, out_values, (j, end + j, 1));
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_spelled_more(out1, (ids.all(out_targets@), out_values@), (run.targets(), run.view()), w, made + more, (j as int, 1));
            lemma_take_new(made + more, both, (end as int, j as int));
            made = made + more + one;
            assert(both.1[j as int].0 == target);
            if end < n {
                assert(key_of(held.targets(), end as int) >= target);
                assert(both.0[end as int].0 >= target);
            }
            if j + 1 < m {
                assert(both.1[j as int].0 <= both.1[j + 1].0);
            }
        }
        i = end;
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out0 = (ids.all(out_targets@), out_values@);
        assert(w * (i + (n - i)) <= w * n && w * (i + j + (n - i)) <= w * (n + m)) by (nonlinear_arith)
            requires 0 <= w, j <= m;
    }
    if i < n {
        put_as(held, ids, out_targets, out_values, (i, i + j, n - i));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if i < n {
            lemma_spelled_more(out0, (ids.all(out_targets@), out_values@), (held.targets(), held.view()), w, made, (i as int, n - i));
            lemma_take_old(made, both, (i as int, j as int), n as int);
            made = made + both.0.subrange(i as int, n as int);
        }
        assert(both.0.take(n as int) =~= both.0 && both.1.take(m as int) =~= both.1);
        let out = pairs(ids.all(out_targets@), out_values@, w);
        assert forall|p: int| 0 <= p < n + m implies #[trigger] out[p] == made[p] by {
            assert(0 <= w * p && w * p + w <= w * (n + m)) by (nonlinear_arith) requires 0 <= p < n + m, 0 <= w;
            assert(key_of(ids.all(out_targets@), p) == made[p].0);
        }
        assert(out =~= made);
    }
}
