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
#[cfg(verus_keep_ghost)]
use crate::store::spell::{be, lemma_be_order};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An edge as the check compares it: its ends, its label, and its value of `size` bytes spelled
/// as a big-endian number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(in crate::graph::nodes) struct Row {
    from: u32,
    to: u32,
    label: Label,
    size: u8,
    value: u128,
    /// The value's bytes.
    #[cfg(verus_keep_ghost)]
    bytes: Ghost<Seq<u8>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The edge `r` is.
pub(in crate::graph::nodes) closed spec fn edge(r: Row) -> Edge {
    (r.from, r.label, r.to, r.bytes@)
}

/// The edges `rows` are.
pub(in crate::graph::nodes) open spec fn edges(rows: Seq<Row>) -> Multiset<Edge>
    decreases rows.len(),
{
    if rows.len() == 0 { Multiset::empty() } else { edges(rows.drop_last()).insert(edge(rows.last())) }
}

/// `r` spells its value: as many bytes as it says, and the number they are.
pub(in crate::graph::nodes) closed spec fn row_ok(r: Row) -> bool {
    &&& r.value == be(r.bytes@)
    &&& r.bytes@.len() == r.size
}

/// Every row of `rows` spells its value.
pub(in crate::graph::nodes) open spec fn rows_ok(rows: Seq<Row>) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> row_ok(#[trigger] rows[k])
}

/// A row more adds its edge.
pub(in crate::graph::nodes) proof fn lemma_edges_push(rows: Seq<Row>, r: Row)
    ensures
        edges(rows.push(r)) == edges(rows).insert(edge(r)),
{
    assert(rows.push(r).drop_last() =~= rows);
}

/// Rows one after another hold the edges of each.
proof fn lemma_edges_concat(a: Seq<Row>, b: Seq<Row>)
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
proof fn lemma_edges_same(a: Seq<Row>, b: Seq<Row>)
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
proof fn lemma_edges_has(rows: Seq<Row>, x: Edge)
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

/// Rows that spell their values and agree field by field are the same edge.
proof fn lemma_alike(a: Row, b: Row)
    requires
        row_ok(a),
        row_ok(b),
        a.from == b.from && a.to == b.to && a.label.number() == b.label.number(),
        a.size == b.size && a.value == b.value,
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

/// The rows hold as many edges as they are.
pub(super) proof fn lemma_edges_len(rows: Seq<Row>)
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
impl Row {
    /// The edge from `from` to `to` of `label`, its value of `size` bytes spelling `value`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(bytes): Ghost<Seq<u8>>
        requires
            value == be(bytes),
            bytes.len() == size,
        ensures
            row_ok(r),
            edge(r) == (from, label, to, bytes),
    ))]
    pub(in crate::graph::nodes) fn new(
        from: u32,
        to: u32,
        label: Label,
        size: u8,
        value: u128,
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
        self.value <= other.value
    }

    /// Whether `self` and `other` are the same edge.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            row_ok(*self),
            row_ok(*other),
        ensures
            r ==> edge(*self) == edge(*other),
    ))]
    fn same(&self, other: &Self) -> bool {
        let ends = self.from == other.from && self.to == other.to;
        let held = self.label.id() == other.label.id() && self.size == other.size;
        let r = ends && held && self.value == other.value;
        #[cfg(verus_keep_ghost)]
        proof! {
            if r {
                lemma_alike(*self, *other);
            }
        }
        r
    }
}

/// `rows` sorted by [`Row::ahead`]: the same rows.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        edges(r@) == edges(rows@),
        rows_ok(rows@) ==> rows_ok(r@),
))]
pub(in crate::graph::nodes) fn sorted(rows: Vec<Row>) -> Vec<Row> {
    let n = rows.len();
    let mut src = rows;
    let mut dst: Vec<Row> = Vec::with_capacity(n);
    let mut width: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            src@.len() == n,
            edges(src@) == edges(rows@),
            rows_ok(rows@) ==> rows_ok(src@),
            1 <= width,
        decreases n - width,
    ))]
    while width < n {
        pass(&src, width, &mut dst);
        core::mem::swap(&mut src, &mut dst);
        if width >= n - width {
            break;
        }
        width *= 2;
    }
    src
}

/// One pass of the sort: merges each two runs of `width` rows of `src` into `dst`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1 <= width < src@.len(),
    ensures
        final(dst)@.len() == src@.len(),
        edges(final(dst)@) == edges(src@),
        rows_ok(src@) ==> rows_ok(final(dst)@),
))]
fn pass(src: &[Row], width: usize, dst: &mut Vec<Row>) {
    let n = src.len();
    dst.clear();
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= n,
            src@.len() == n,
            1 <= width < n,
            dst@.len() == lo,
            edges(dst@) == edges(src@.take(lo as int)),
            rows_ok(src@) ==> rows_ok(dst@),
        decreases n - lo,
    ))]
    while lo < n {
        let mid = if n - lo > width { lo + width } else { n };
        let hi = if n - mid > width { mid + width } else { n };
        merge(src, (lo, mid, hi), dst);
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = src@;
            assert(s.take(hi as int) =~= s.take(lo as int) + s.subrange(lo as int, mid as int) + s.subrange(mid as int, hi as int));
            lemma_edges_concat(s.take(lo as int) + s.subrange(lo as int, mid as int), s.subrange(mid as int, hi as int));
            lemma_edges_concat(s.take(lo as int), s.subrange(lo as int, mid as int));
        }
        lo = hi;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(src@.take(n as int) =~= src@);
    }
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
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn merge(src: &[Row], run: (usize, usize, usize), dst: &mut Vec<Row>) {
    let (lo, mid, hi) = run;
    let mut i = lo;
    let mut j = mid;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d0 = dst@;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= mid <= j <= hi <= src@.len(),
            dst@.len() == d0.len() + (i - lo) + (j - mid),
            edges(dst@) == edges(d0).add(edges(src@.subrange(lo as int, i as int)))
                .add(edges(src@.subrange(mid as int, j as int))),
            rows_ok(src@) && rows_ok(d0) ==> rows_ok(dst@),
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
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(in crate::graph::nodes) fn same(a: &[Row], b: &[Row]) -> bool {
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
        r ==> forall|x: Edge| #[trigger] edges(rows@).count(x) > 0 ==> {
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
pub(in crate::graph::nodes) fn alive(rows: &[Row], marks: &[u8]) -> bool {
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
pub(super) fn loops_in(rows: &[Row]) -> u64 {
    let mut count: u64 = 0;
    let mut k: usize = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows@.take(0) =~= Seq::<Row>::empty());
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
