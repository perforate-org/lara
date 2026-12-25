//! Edges as rows, as the check that a graph's buckets agree reads them: sorting rows, keeping
//! every one, and comparing two sorted sides.

use crate::edge::Label;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_insert, lemma_no_loops, loops, one_in};
#[cfg(verus_keep_ghost)]
use crate::graph::model::{Edge, edge_of, edges_from, mirror};
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::record::width_for;
use crate::store::spell::Keep;
#[cfg(verus_keep_ghost)]
use crate::store::spell::{be, lemma_be_order};
use alloc::vec::Vec;

mod group;

pub(in crate::graph::nodes) use group::grouped;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An edge as the check compares it: its ends, its label, and its value of `size` bytes spelled
/// as a big-endian number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::graph::nodes) struct Row<N> {
    from: u32,
    to: u32,
    label: Label,
    size: u8,
    value: N,
    /// The value's bytes.
    #[cfg(verus_keep_ghost)]
    bytes: Ghost<Seq<u8>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The edge `r` is.
pub(in crate::graph::nodes) closed spec fn edge<N: Keep>(r: Row<N>) -> Edge {
    (r.from, r.label, r.to, r.bytes@)
}

/// The edges `rows` are.
pub(in crate::graph::nodes) open spec fn edges<N: Keep>(rows: Seq<Row<N>>) -> Multiset<Edge>
    decreases rows.len(),
{
    if rows.len() == 0 { Multiset::empty() } else { edges(rows.drop_last()).insert(edge(rows.last())) }
}

/// `r` spells its value: as many bytes as it says, of a width its kind keeps, and the number
/// they are.
pub(in crate::graph::nodes) closed spec fn row_ok<N: Keep>(r: Row<N>) -> bool {
    &&& r.value.spells() == be(r.bytes@)
    &&& r.bytes@.len() == r.size
    &&& N::holds(r.size as nat)
}

/// Every row of `rows` spells its value.
pub(in crate::graph::nodes) open spec fn rows_ok<N: Keep>(rows: Seq<Row<N>>) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> row_ok(#[trigger] rows[k])
}

/// A row more adds its edge.
pub(in crate::graph::nodes) proof fn lemma_edges_push<N: Keep>(rows: Seq<Row<N>>, r: Row<N>)
    ensures
        edges(rows.push(r)) == edges(rows).insert(edge(r)),
{
    assert(rows.push(r).drop_last() =~= rows);
}

/// Each row's edge is among the edges of the rows.
pub(in crate::graph::nodes) proof fn lemma_edges_in<N: Keep>(rows: Seq<Row<N>>, k: int)
    requires
        0 <= k < rows.len(),
    ensures
        edges(rows).count(edge(rows[k])) > 0,
    decreases rows.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if k < rows.len() - 1 {
        lemma_edges_in(rows.drop_last(), k);
        assert(rows.drop_last()[k] == rows[k]);
    }
}

/// Rows one after another hold the edges of each.
proof fn lemma_edges_concat<N: Keep>(a: Seq<Row<N>>, b: Seq<Row<N>>)
    ensures
        edges(a + b) == edges(a).add(edges(b)),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(edges(a).add(edges(b)) =~= edges(a));
    } else {
        lemma_edges_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(edges(a).add(edges(b)) =~= edges(a).add(edges(b.drop_last())).insert(edge(b.last())));
    }
}

/// Rows that are the same edges one by one hold the same edges.
proof fn lemma_edges_same<N: Keep>(a: Seq<Row<N>>, b: Seq<Row<N>>)
    requires
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> edge(#[trigger] a[k]) == edge(b[k]),
    ensures
        edges(a) == edges(b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|k: int| 0 <= k < a.len() - 1 implies edge(#[trigger] a.drop_last()[k]) == edge(b.drop_last()[k]) by {
            assert(a.drop_last()[k] == a[k] && b.drop_last()[k] == b[k]);
        }
        lemma_edges_same(a.drop_last(), b.drop_last());
    }
}

/// An edge the rows hold is one of theirs.
proof fn lemma_edges_has<N: Keep>(rows: Seq<Row<N>>, x: Edge)
    requires
        edges(rows).count(x) > 0,
    ensures
        exists|k: int| 0 <= k < rows.len() && edge(#[trigger] rows[k]) == x,
    decreases rows.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if edge(rows.last()) != x {
        lemma_edges_has(rows.drop_last(), x);
        let k = choose|k: int| 0 <= k < rows.drop_last().len() && edge(#[trigger] rows.drop_last()[k]) == x;
        assert(rows[k] == rows.drop_last()[k]);
    }
}

/// The value of an edge the rows hold is of a width their kind keeps.
pub(in crate::graph::nodes) proof fn lemma_edges_held<N: Keep>(rows: Seq<Row<N>>, x: Edge)
    requires
        rows_ok(rows),
        edges(rows).count(x) > 0,
    ensures
        N::holds(x.3.len()),
{
    lemma_edges_has(rows, x);
    let k = choose|k: int| 0 <= k < rows.len() && edge(#[trigger] rows[k]) == x;
    assert(row_ok(rows[k]));
}

/// Rows that spell their values and agree field by field are the same edge.
proof fn lemma_alike<N: Keep>(a: Row<N>, b: Row<N>)
    requires
        row_ok(a),
        row_ok(b),
        a.from == b.from && a.to == b.to && a.label.number() == b.label.number(),
        a.size == b.size && a.value.spells() == b.value.spells(),
    ensures
        edge(a) == edge(b),
{
    Label::lemma_numbered(a.label, b.label);
    lemma_be_order(a.bytes@, b.bytes@);
}

/// How often `m` holds each edge's mirror, `n` holds the edge.
pub(in crate::graph::nodes) open spec fn mirrored(m: Multiset<Edge>, n: Multiset<Edge>) -> bool {
    forall|x: Edge| #[trigger] n.count(x) == m.count(mirror(x))
}

/// How many of the first `k` of `marks` mark a node in `state`.
pub(in crate::graph::nodes) open spec fn marked(marks: Seq<u8>, k: int, state: NodeState) -> nat
    decreases k,
{
    if k <= 0 { 0 } else { marked(marks, k - 1, state) + one_in(marks[k - 1], state) }
}

/// Edge `x` comes no later than `y`: by where they start and end, their labels, and their
/// values, by length and then as numbers, as [`Row::ahead`] orders rows.
pub(in crate::graph::nodes) open spec fn precedes(x: Edge, y: Edge) -> bool {
    if x.0 != y.0 {
        x.0 < y.0
    } else if x.2 != y.2 {
        x.2 < y.2
    } else if x.1.number() != y.1.number() {
        x.1.number() < y.1.number()
    } else if x.3.len() != y.3.len() {
        x.3.len() < y.3.len()
    } else {
        be(x.3) <= be(y.3)
    }
}

/// The rows of `s` from `lo` to `hi` come in order.
pub(in crate::graph::nodes) open spec fn run_up<N: Keep>(s: Seq<Row<N>>, lo: int, hi: int) -> bool {
    forall|i: int, j: int| lo <= i <= j < hi ==> precedes(#[trigger] edge(s[i]), #[trigger] edge(s[j]))
}

/// The rows of `s` come in order.
pub(in crate::graph::nodes) open spec fn ascending<N: Keep>(s: Seq<Row<N>>) -> bool {
    run_up(s, 0, s.len() as int)
}

/// Where run `k` of the runs ending at `ends` starts.
spec fn run_start(ends: Seq<usize>, k: int) -> int {
    if k == 0 { 0 } else { ends[k - 1] as int }
}

/// Each run of `s`, ending at `ends`, comes in order.
spec fn runs_up<N: Keep>(s: Seq<Row<N>>, ends: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < ends.len() ==> run_up(s, run_start(ends, k), #[trigger] ends[k] as int)
}

/// Runs of `s` ending at `was`, each in order, and one more in order up to `end`, are each in
/// order.
proof fn lemma_run_ended<N: Keep>(s: Seq<Row<N>>, was: Seq<usize>, end: usize)
    requires
        runs_up(s, was),
        run_up(s, run_start(was, was.len() as int), end as int),
    ensures
        runs_up(s, was.push(end)),
{
    let now = was.push(end);
    assert forall|q: int| 0 <= q < now.len() implies run_up(s, run_start(now, q), #[trigger] now[q] as int) by {
        if q < was.len() {
            assert(now[q] == was[q]);
            assert(run_up(s, run_start(was, q), was[q] as int));
        }
        if q > 0 {
            assert(now[q - 1] == was[q - 1]);
        }
    }
}

/// Of two edges, one comes no later than the other; each comes no later than itself.
proof fn lemma_precedes_total(x: Edge, y: Edge)
    ensures
        precedes(x, y) || precedes(y, x),
        precedes(x, x),
{
}

/// Coming no later is transitive.
proof fn lemma_precedes_trans(x: Edge, y: Edge, z: Edge)
    requires
        precedes(x, y),
        precedes(y, z),
    ensures
        precedes(x, z),
{
}

/// Edges that each come no later than the other are the same.
proof fn lemma_precedes_same(x: Edge, y: Edge)
    requires
        precedes(x, y),
        precedes(y, x),
    ensures
        x == y,
{
    Label::lemma_numbered(x.1, y.1);
    lemma_be_order(x.3, y.3);
}

/// Rows in order between `lo` and `hi` stay so in rows that start with them.
proof fn lemma_run_kept<N: Keep>(s: Seq<Row<N>>, t: Seq<Row<N>>, lo: int, hi: int)
    requires
        run_up(s, lo, hi),
        0 <= lo,
        0 <= hi <= s.len() <= t.len(),
        t.take(s.len() as int) == s,
    ensures
        run_up(t, lo, hi),
{
    assert forall|i: int, j: int| lo <= i <= j < hi implies precedes(#[trigger] edge(t[i]), #[trigger] edge(t[j])) by {
        assert(t.take(s.len() as int)[i] == t[i] && t.take(s.len() as int)[j] == t[j]);
    }
}

/// Rows `dst` from `d` on, merged so far from runs of `src` up to `at.0` of the first, which
/// ends at `at.1`, and `at.2` of the second, which ends at `at.3`: they come in order, the last
/// no later than any row left in either run.
spec fn merged<N: Keep>(src: Seq<Row<N>>, dst: Seq<Row<N>>, d: int, at: (int, int, int, int)) -> bool {
    &&& run_up(dst, d, dst.len() as int)
    &&& dst.len() > d ==> {
        &&& forall|i: int| at.0 <= i < at.1 ==> precedes(edge(dst.last()), #[trigger] edge(src[i]))
        &&& forall|j: int| at.2 <= j < at.3 ==> precedes(edge(dst.last()), #[trigger] edge(src[j]))
    }
}

/// Taking the first row left of either run, the one of the first if it comes no later or the
/// second is spent, keeps the merge [`merged`].
proof fn lemma_merge_step<N: Keep>(src: Seq<Row<N>>, dst: Seq<Row<N>>, d: int, at: (int, int, int, int), left: bool)
    requires
        rows_ok(src),
        0 <= d <= dst.len(),
        0 <= at.0 <= at.1 <= at.2 <= at.3 <= src.len(),
        at.0 < at.1 || at.2 < at.3,
        run_up(src, at.0, at.1),
        run_up(src, at.2, at.3),
        merged(src, dst, d, at),
        left ==> at.0 < at.1 && (at.2 < at.3 ==> precedes(edge(src[at.0]), edge(src[at.2]))),
        !left ==> at.2 < at.3 && (at.0 < at.1 ==> !precedes(edge(src[at.0]), edge(src[at.2]))),
    ensures
        merged(src, dst.push(if left { src[at.0] } else { src[at.2] }), d,
            if left { (at.0 + 1, at.1, at.2, at.3) } else { (at.0, at.1, at.2 + 1, at.3) }),
{
    let r = if left { src[at.0] } else { src[at.2] };
    let next = dst.push(r);
    let x = edge(r);
    lemma_precedes_total(x, x);
    if !left && at.0 < at.1 {
        lemma_precedes_total(edge(src[at.0]), x);
    }
    assert(next.last() == r);
    assert forall|i: int, j: int| d <= i <= j < next.len() implies precedes(#[trigger] edge(next[i]), #[trigger] edge(next[j])) by {
        if j < dst.len() {
            assert(next[i] == dst[i] && next[j] == dst[j]);
        } else if i < dst.len() {
            assert(next[i] == dst[i]);
            assert(precedes(edge(dst[i]), edge(dst.last())));
            lemma_precedes_trans(edge(dst[i]), edge(dst.last()), x);
        }
    }
    let at2 = if left { (at.0 + 1, at.1, at.2, at.3) } else { (at.0, at.1, at.2 + 1, at.3) };
    assert forall|i: int| at2.0 <= i < at2.1 implies precedes(x, #[trigger] edge(src[i])) by {
        if left {
            assert(precedes(x, edge(src[i])));
        } else {
            lemma_precedes_trans(x, edge(src[at.0]), edge(src[i]));
        }
    }
    assert forall|j: int| at2.2 <= j < at2.3 implies precedes(x, #[trigger] edge(src[j])) by {
        if left {
            lemma_precedes_trans(x, edge(src[at.2]), edge(src[j]));
        } else {
            assert(precedes(x, edge(src[j])));
        }
    }
}

/// Rows in order, the first `k` of them are.
proof fn lemma_ascending_take<N: Keep>(s: Seq<Row<N>>, k: int)
    requires
        ascending(s),
        0 <= k <= s.len(),
    ensures
        ascending(s.take(k)),
{
    assert forall|i: int, j: int| 0 <= i <= j < k implies precedes(#[trigger] edge(s.take(k)[i]), #[trigger] edge(s.take(k)[j])) by {
        assert(s.take(k)[i] == s[i] && s.take(k)[j] == s[j]);
    }
}

/// Rows in order that hold the same edges are the same edges one by one.
pub(in crate::graph::nodes) proof fn lemma_ascending_same<N: Keep>(a: Seq<Row<N>>, b: Seq<Row<N>>)
    requires
        ascending(a),
        ascending(b),
        edges(a) == edges(b),
    ensures
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> edge(#[trigger] a[k]) == edge(b[k]),
    decreases a.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    lemma_edges_len(a);
    lemma_edges_len(b);
    if a.len() > 0 {
        let n = a.len() - 1;
        let (x, y) = (edge(a.last()), edge(b.last()));
        assert(edges(a).count(x) > 0);
        lemma_edges_has(b, x);
        let i = choose|i: int| 0 <= i < b.len() && edge(#[trigger] b[i]) == x;
        assert(precedes(edge(b[i]), edge(b[n])));
        assert(edges(b).count(y) > 0);
        lemma_edges_has(a, y);
        let j = choose|j: int| 0 <= j < a.len() && edge(#[trigger] a[j]) == y;
        assert(precedes(edge(a[j]), edge(a[n])));
        lemma_precedes_same(x, y);
        assert(edges(a.drop_last()) =~= edges(a).remove(x));
        assert(edges(b.drop_last()) =~= edges(b).remove(y));
        lemma_ascending_take(a, n);
        lemma_ascending_take(b, n);
        assert(a.drop_last() =~= a.take(n));
        assert(b.drop_last() =~= b.take(n));
        lemma_ascending_same(a.drop_last(), b.drop_last());
        assert forall|k: int| 0 <= k < a.len() implies edge(#[trigger] a[k]) == edge(b[k]) by {
            if k < n {
                assert(a.drop_last()[k] == a[k] && b.drop_last()[k] == b[k]);
            }
        }
    }
}

/// The rows hold as many edges as they are.
pub(super) proof fn lemma_edges_len<N: Keep>(rows: Seq<Row<N>>)
    ensures
        edges(rows).len() == rows.len(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_edges_len(rows.drop_last());
        lemma_loops_insert(edges(rows.drop_last()), edge(rows.last()));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<N: Keep> Row<N> {
    /// The edge from `from` to `to` of `label`, its value of `size` bytes spelling `value`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>
        requires
            value.spells() == be(bytes),
            bytes.len() == size,
            N::holds(size as nat),
        ensures
            row_ok(r),
            edge(r) == (from, label, to, bytes),
    ))]
    pub(in crate::graph::nodes) fn new(
        from: u32,
        to: u32,
        label: Label,
        size: u8,
        value: N,
    ) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {bytes: Ghost(bytes)}
        Self {
            from,
            to,
            label,
            size,
            value,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            bytes: erased!(Ghost),
        }
    }

    /// The edge seen from its other end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            row_ok(*self),
        ensures
            row_ok(r),
            edge(r) == mirror(edge(*self)),
    ))]
    pub(in crate::graph::nodes) fn mirror(&self) -> Self {
        Self {
            from: self.to,
            to: self.from,
            ..*self
        }
    }

    /// Whether `self` comes no later than `other`: by their ends, label and value.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            row_ok(*self) && row_ok(*other) ==> r == precedes(edge(*self), edge(*other)),
    ))]
    fn ahead(&self, other: &Self) -> bool {
        if self.from != other.from {
            return self.from < other.from;
        }
        if self.to != other.to {
            return self.to < other.to;
        }
        if self.label.id() != other.label.id() {
            return self.label.id() < other.label.id();
        }
        if self.size != other.size {
            return self.size < other.size;
        }
        self.value.up_to(&other.value)
    }

    /// Whether `self` and `other` are the same edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            row_ok(*self),
            row_ok(*other),
        ensures
            r <==> edge(*self) == edge(*other),
    ))]
    fn same(&self, other: &Self) -> bool {
        let ends = self.from == other.from && self.to == other.to;
        let held = self.label.id() == other.label.id() && self.size == other.size;
        let r = ends && held && self.value.equals(&other.value);
        #[cfg(verus_keep_ghost)]
        proof! {
            if r {
                lemma_alike(*self, *other);
            }
        }
        r
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::expl_impl_clone_on_copy,
    reason = "Verus gives a derived `Clone` of a generic type no specification"
)]
impl<N: Keep> Clone for Row<N> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == *self,
    ))]
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<N: Keep> Copy for Row<N> {}

/// `rows` sorted by [`Row::ahead`]: the same rows. A merge sort that starts from the runs the
/// rows already rise in, so rows that come nearly in order sort in a pass or two.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        edges(r@) == edges(rows@),
        rows_ok(rows@) ==> rows_ok(r@) && ascending(r@),
))]
pub(in crate::graph::nodes) fn sorted<N: Keep>(rows: Vec<Row<N>>) -> Vec<Row<N>> {
    let n = rows.len();
    let mut ends = rises(&rows);
    let mut src = rows;
    let mut dst: Vec<Row<N>> = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            src@.len() == n,
            ends_of(ends@, n as int),
            edges(src@) == edges(rows@),
            rows_ok(rows@) ==> rows_ok(src@) && runs_up(src@, ends@),
        decreases ends@.len(),
    ))]
    while ends.len() > 1 {
        ends = pass(&src, &ends, &mut dst);
        core::mem::swap(&mut src, &mut dst);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if rows_ok(rows@) && ends@.len() == 1 {
            assert(run_up(src@, run_start(ends@, 0), ends@[0] as int));
        }
    }
    src
}

#[cfg(verus_keep_ghost)]
verus! {

/// The rows of `s` up to `hi` are those up to `lo`, those from `lo` to `mid`, and those from
/// `mid` to `hi`.
proof fn lemma_take_runs<N: Keep>(s: Seq<Row<N>>, lo: int, mid: int, hi: int)
    requires
        0 <= lo <= mid <= hi <= s.len(),
    ensures
        edges(s.take(hi)) == edges(s.take(lo)).add(edges(s.subrange(lo, mid))).add(edges(s.subrange(mid, hi))),
{
    assert(s.take(hi) =~= s.take(lo) + s.subrange(lo, mid) + s.subrange(mid, hi));
    lemma_edges_concat(s.take(lo) + s.subrange(lo, mid), s.subrange(mid, hi));
    lemma_edges_concat(s.take(lo), s.subrange(lo, mid));
}

/// `ends` end runs that cover `n` rows: they rise, the last at `n`, and there are some when
/// there are rows.
spec fn ends_of(ends: Seq<usize>, n: int) -> bool {
    &&& ends.len() == 0 ==> n == 0
    &&& ends.len() > 0 ==> ends.last() == n
    &&& forall|k: int| 0 <= k < ends.len() ==> #[trigger] ends[k] <= n
    &&& forall|a: int, b: int| 0 <= a <= b < ends.len() ==> #[trigger] ends[a] <= #[trigger] ends[b]
}

} // verus!

/// Where each run of `rows` that rises by [`Row::ahead`] ends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        ends_of(r@, rows@.len() as int),
        rows_ok(rows@) ==> runs_up(rows@, r@),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn rises<N: Keep>(rows: &[Row<N>]) -> Vec<usize> {
    let n = rows.len();
    let mut ends: Vec<usize> = Vec::new();
    if n == 0 {
        return ends;
    }
    let mut k: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_precedes_total(edge(rows@[0]), edge(rows@[0]));
    }
    // Bound: slice: `n` is the rows' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= k <= n == rows@.len(),
            forall|j: int| 0 <= j < ends@.len() ==> #[trigger] ends@[j] < k,
            forall|a: int, b: int| 0 <= a <= b < ends@.len() ==> #[trigger] ends@[a] <= #[trigger] ends@[b],
            rows_ok(rows@) ==> runs_up(rows@, ends@),
            rows_ok(rows@) ==> run_up(rows@, run_start(ends@, ends@.len() as int), k as int),
        decreases n - k,
    ))]
    while k < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = ends@;
            let ghost cur = run_start(was, was.len() as int);
            if was.len() > 0 {
                assert(was[was.len() - 1] < k);
            }
        }
        let up = rows[k - 1].ahead(&rows[k]);
        if !up {
            ends.push(k);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if rows_ok(rows@) {
                let last = edge(rows@[k as int]);
                lemma_precedes_total(last, last);
                if up {
                    assert forall|i: int, j: int| cur <= i <= j < k + 1
                        implies precedes(#[trigger] edge(rows@[i]), #[trigger] edge(rows@[j])) by {
                        if j == k && i < k {
                            lemma_precedes_trans(edge(rows@[i]), edge(rows@[k - 1]), last);
                        }
                    }
                } else {
                    assert(ends@ == was.push(k));
                    lemma_run_ended(rows@, was, k);
                    assert(run_start(ends@, ends@.len() as int) == k);
                }
            }
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = ends@;
    }
    ends.push(n);
    #[cfg(verus_keep_ghost)]
    proof! {
        if rows_ok(rows@) {
            assert(ends@ == was.push(n));
            lemma_run_ended(rows@, was, n);
        }
    }
    ends
}

/// One pass of the merge sort: `src`'s runs, ending at `ends`, merged two by two onto `dst`.
/// Returns where the merged runs end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ends_of(ends@, src@.len() as int),
        ends@.len() > 1,
    ensures
        final(dst)@.len() == src@.len(),
        edges(final(dst)@) == edges(src@),
        rows_ok(src@) ==> rows_ok(final(dst)@),
        ends_of(r@, src@.len() as int),
        r@.len() < ends@.len(),
        rows_ok(src@) && runs_up(src@, ends@) ==> runs_up(final(dst)@, r@),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that a merge pass keeps the rows in order"
)]
fn pass<N: Keep>(src: &[Row<N>], ends: &[usize], dst: &mut Vec<Row<N>>) -> Vec<usize> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = src@.len();
        let ghost good = rows_ok(src@) && runs_up(src@, ends@);
    }
    let len = ends.len();
    dst.clear();
    let mut next: Vec<usize> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(src@.take(0) =~= Seq::<Row<N>>::empty());
        assert(dst@ =~= Seq::<Row<N>>::empty());
    }
    // Bound: slice: `len` is the ends' length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            len == ends@.len(),
            len > 1,
            ends_of(ends@, n as int),
            k <= len,
            next@.len() * 2 == k || (k == len && next@.len() * 2 == k + 1),
            lo as int == (if k == 0 { 0 } else { ends@[k - 1] as int }),
            lo <= n,
            dst@.len() == lo,
            edges(dst@) == edges(src@.take(lo as int)),
            rows_ok(src@) ==> rows_ok(dst@),
            next@.len() > 0 ==> next@.last() == lo,
            forall|j: int| 0 <= j < next@.len() ==> #[trigger] next@[j] <= lo,
            forall|a: int, b: int| 0 <= a <= b < next@.len() ==> #[trigger] next@[a] <= #[trigger] next@[b],
            good == (rows_ok(src@) && runs_up(src@, ends@)),
            good ==> runs_up(dst@, next@),
            next@.len() == 0 ==> lo == 0,
        decreases len - k,
    ))]
    while k < len {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost k0 = k as int;
        }
        let mid = ends[k];
        k += 1;
        let hi = if k < len {
            let end = ends[k];
            k += 1;
            end
        } else {
            mid
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if k0 > 0 {
                assert(ends@[k0 - 1] <= ends@[k0]);
            }
            if k0 + 1 < len {
                assert(ends@[k0] <= ends@[k0 + 1]);
                assert(ends@[k0 + 1] <= n);
            }
            assert(ends@[k0] <= n);
            assert(lo <= mid <= hi <= n);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost had = dst@;
            if good {
                assert(run_up(src@, run_start(ends@, k0), ends@[k0] as int));
                if k0 + 1 < len {
                    assert(run_up(src@, run_start(ends@, k0 + 1), ends@[k0 + 1] as int));
                }
            }
        }
        merge(src, (lo, mid, hi), dst);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_take_runs(src@, lo as int, mid as int, hi as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = next@;
        }
        next.push(hi);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(next@ == was.push(hi));
            assert forall|a: int, b: int| 0 <= a <= b < next@.len() implies #[trigger] next@[a] <= #[trigger] next@[b] by {
                if b < was.len() {
                    assert(next@[a] == was[a] && next@[b] == was[b]);
                } else if a < was.len() {
                    assert(next@[a] == was[a]);
                }
            }
            if good {
                assert forall|q: int| 0 <= q < next@.len() implies run_up(dst@, run_start(next@, q), #[trigger] next@[q] as int) by {
                    if q < was.len() {
                        assert(next@[q] == was[q]);
                        assert(run_up(had, run_start(was, q), was[q] as int));
                        assert(was[q] <= lo);
                        if q > 0 {
                            assert(next@[q - 1] == was[q - 1]);
                        }
                        lemma_run_kept(had, dst@, run_start(was, q), was[q] as int);
                    } else if q > 0 {
                        assert(next@[q - 1] == was[q - 1]);
                    }
                }
            }
        }
        lo = hi;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(lo == n);
        assert(src@.take(n as int) =~= src@);
    }
    next
}

/// Merges `src`'s rows from `run.0` to `run.1` and from `run.1` to `run.2` onto `dst`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.0 <= run.1 <= run.2 <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len() + (run.2 - run.0),
        edges(final(dst)@) == edges(old(dst)@)
            .add(edges(src@.subrange(run.0 as int, run.1 as int)))
            .add(edges(src@.subrange(run.1 as int, run.2 as int))),
        rows_ok(src@) && rows_ok(old(dst)@) ==> rows_ok(final(dst)@),
        final(dst)@.take(old(dst)@.len() as int) == old(dst)@,
        rows_ok(src@) && run_up(src@, run.0 as int, run.1 as int) && run_up(src@, run.1 as int, run.2 as int)
            ==> run_up(final(dst)@, old(dst)@.len() as int, final(dst)@.len() as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn merge<N: Keep>(src: &[Row<N>], run: (usize, usize, usize), dst: &mut Vec<Row<N>>) {
    let (lo, mid, hi) = run;
    let mut i = lo;
    let mut j = mid;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d0 = dst@;
        let ghost good = rows_ok(src@) && run_up(src@, lo as int, mid as int) && run_up(src@, mid as int, hi as int);
        assert(dst@.take(d0.len() as int) =~= d0);
    }
    // Bound: slice: both runs lie in `src`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= mid <= j <= hi <= src@.len(),
            dst@.len() == d0.len() + (i - lo) + (j - mid),
            edges(dst@) == edges(d0).add(edges(src@.subrange(lo as int, i as int)))
                .add(edges(src@.subrange(mid as int, j as int))),
            rows_ok(src@) && rows_ok(d0) ==> rows_ok(dst@),
            dst@.take(d0.len() as int) == d0,
            good == (rows_ok(src@) && run_up(src@, lo as int, mid as int) && run_up(src@, mid as int, hi as int)),
            good ==> merged(src@, dst@, d0.len() as int, (i as int, mid as int, j as int, hi as int)),
        decreases (mid - i) + (hi - j),
    ))]
    while i < mid || j < hi {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = dst@;
        }
        let left = j >= hi || (i < mid && src[i].ahead(&src[j]));
        let r = if left { src[i] } else { src[j] };
        dst.push(r);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(dst@.take(d0.len() as int) =~= before.take(d0.len() as int));
            if good {
                lemma_merge_step(src@, before, d0.len() as int, (i as int, mid as int, j as int, hi as int), left);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            lemma_edges_push(before, r);
            let a = src@.subrange(lo as int, i as int);
            let b = src@.subrange(mid as int, j as int);
            if left {
                assert(src@.subrange(lo as int, i + 1) =~= a.push(r));
                lemma_edges_push(a, r);
                assert(edges(before).insert(edge(r)) =~= edges(d0).add(edges(a.push(r))).add(edges(b)));
            } else {
                assert(src@.subrange(mid as int, j + 1) =~= b.push(r));
                lemma_edges_push(b, r);
                assert(edges(before).insert(edge(r)) =~= edges(d0).add(edges(a)).add(edges(b.push(r))));
            }
        }
        if left {
            i += 1;
        } else {
            j += 1;
        }
    }
}

/// Whether `a` and `b` are the same rows, one by one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        rows_ok(a@),
        rows_ok(b@),
    ensures
        r ==> edges(a@) == edges(b@),
        ascending(a@) && ascending(b@) && edges(a@) == edges(b@) ==> r,
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(in crate::graph::nodes) fn same<N: Keep>(a: &[Row<N>], b: &[Row<N>]) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost alike = ascending(a@) && ascending(b@) && edges(a@) == edges(b@);
        if alike {
            lemma_ascending_same(a@, b@);
        }
    }
    if a.len() != b.len() {
        return false;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= a@.len() == b@.len(),
            rows_ok(a@),
            rows_ok(b@),
            forall|l: int| 0 <= l < k ==> edge(#[trigger] a@[l]) == edge(b@[l]),
            alike == (ascending(a@) && ascending(b@) && edges(a@) == edges(b@)),
            alike ==> forall|l: int| 0 <= l < a@.len() ==> edge(#[trigger] a@[l]) == edge(b@[l]),
        decreases a@.len() - k,
    ))]
    while k < a.len() {
        if !a[k].same(&b[k]) {
            return false;
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_edges_same(a@, b@);
    }
    true
}

/// Whether both ends of every row are among the nodes, whose marks are `marks`, and none is
/// deleted.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <==> forall|x: Edge| #[trigger] edges(rows@).count(x) > 0 ==> {
            &&& x.0 < marks@.len() && x.2 < marks@.len()
            &&& NodeState::of_mark(marks@[x.0 as int]) != NodeState::Deleted
            &&& NodeState::of_mark(marks@[x.2 as int]) != NodeState::Deleted
        },
))]
#[expect(
    clippy::indexing_slicing,
    clippy::as_conversions,
    reason = "Verus proves the index in bounds; a `u32` fits a `usize` where this builds"
)]
pub(in crate::graph::nodes) fn alive<N: Keep>(rows: &[Row<N>], marks: &[u8]) -> bool {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= rows@.len(),
            forall|l: int| 0 <= l < k ==> {
                &&& (#[trigger] rows@[l]).from < marks@.len() && rows@[l].to < marks@.len()
                &&& NodeState::of_mark(marks@[rows@[l].from as int]) != NodeState::Deleted
                &&& NodeState::of_mark(marks@[rows@[l].to as int]) != NodeState::Deleted
            },
        decreases rows@.len() - k,
    ))]
    while k < rows.len() {
        let r = rows[k];
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_edges_in(rows@, k as int);
        }
        let (Some(&from), Some(&to)) = (marks.get(r.from as usize), marks.get(r.to as usize))
        else {
            return false;
        };
        if matches!(NodeState::of(from), NodeState::Deleted)
            || matches!(NodeState::of(to), NodeState::Deleted)
        {
            return false;
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|x: Edge| #[trigger] edges(rows@).count(x) > 0 implies {
            &&& x.0 < marks@.len() && x.2 < marks@.len()
            &&& NodeState::of_mark(marks@[x.0 as int]) != NodeState::Deleted
            &&& NodeState::of_mark(marks@[x.2 as int]) != NodeState::Deleted
        } by {
            lemma_edges_has(rows@, x);
        }
    }
    true
}

/// How many rows are self-loops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == loops(edges(rows@)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
pub(super) fn loops_in<N: Keep>(rows: &[Row<N>]) -> u64 {
    let mut count: u64 = 0;
    let mut k: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows@.take(0) =~= Seq::<Row<N>>::empty());
        lemma_edges_len(rows@.take(0));
        lemma_no_loops(edges(rows@.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= rows@.len(),
            count <= k,
            count == loops(edges(rows@.take(k as int))),
        decreases rows@.len() - k,
    ))]
    while k < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.take(k + 1) =~= rows@.take(k as int).push(rows@[k as int]));
            lemma_edges_push(rows@.take(k as int), rows@[k as int]);
            lemma_loops_insert(edges(rows@.take(k as int)), edge(rows@[k as int]));
        }
        if rows[k].from == rows[k].to {
            count += 1;
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows@.take(k as int) =~= rows@);
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::spell::Number;
    use proptest::prelude::*;

    /// A 32-byte value that differs from others in its first half, its second or both.
    fn wide(value: u8) -> [u8; 32] {
        let mut bytes = [value >> 4; 32];
        bytes[16..].fill(value & 15);
        bytes
    }

    proptest! {
        /// Sorting keeps every row and leaves them in the order of [`Row::ahead`], from rows in
        /// any order, or in runs that already rise.
        #[test]
        fn sorts_every_row_in_order(
            drawn in proptest::collection::vec((0_u32..6, 0_u32..6, 0_u16..3, any::<u8>()), 0..120),
            rising in any::<bool>(),
        ) {
            let mut drawn = drawn;
            if rising {
                let half = drawn.len() / 2;
                drawn[..half].sort_unstable();
                drawn[half..].sort_unstable();
            }
            let given: Vec<Row<Number>> = drawn
                .iter()
                .map(|&(from, to, label, value)| Row::new(from, to, Label::new(label), 32, Number::of(&wide(value))))
                .collect();
            let mut want: Vec<_> = drawn.iter().map(|&(f, t, l, v)| (f, t, l, wide(v))).collect();
            want.sort_unstable();
            let want: Vec<_> = want.iter().map(|(f, t, l, v)| (*f, *t, *l, Number::of(v))).collect();
            let sorted = sorted(given);
            let got: Vec<_> = sorted.iter().map(|r| (r.from, r.to, r.label.id(), r.value)).collect();
            prop_assert_eq!(got, want);
            for pair in sorted.windows(2) {
                prop_assert!(pair[0].ahead(&pair[1]));
            }
        }
    }
}
