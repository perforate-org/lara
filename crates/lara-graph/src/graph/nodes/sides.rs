//! The check that a graph's buckets agree with each other, for a graph opened with nothing saved:
//! the edges the out-buckets hold are those the in-buckets hold, as often; each undirected edge
//! is held from both its ends; no edge has a deleted end or one past the last node.
//!
//! Every edge is read into a row as each bucket holds it, the rows of each side are sorted, and
//! the sides are compared row by row. The sort is proved to keep the rows, not to order them:
//! sides that match after it hold the same edges, whatever order it left them in.

use crate::bucket::Bucket;
use crate::bucket::read::collect;
use crate::edge::{Direction, Key, Label};
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_insert, lemma_no_loops, loops, one_in};
#[cfg(verus_keep_ghost)]
use crate::graph::model::{Edge, edge_of, edges_from, mirror};
use crate::labels::Labels;
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::record::width_for;
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::spell::{be, lemma_be_order};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use collect::spelled;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An edge as the check compares it: its ends, its label, and its value of `size` bytes spelled
/// as a big-endian number.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) struct Row {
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
pub(super) closed spec fn edge(r: Row) -> Edge {
    (r.from, r.label, r.to, r.bytes@)
}

/// The edges `rows` are.
pub(super) open spec fn edges(rows: Seq<Row>) -> Multiset<Edge>
    decreases rows.len(),
{
    if rows.len() == 0 { Multiset::empty() } else { edges(rows.drop_last()).insert(edge(rows.last())) }
}

/// `r` spells its value: as many bytes as it says, and the number they are.
pub(super) closed spec fn row_ok(r: Row) -> bool {
    &&& r.value == be(r.bytes@)
    &&& r.bytes@.len() == r.size
}

/// Every row of `rows` spells its value.
pub(super) open spec fn rows_ok(rows: Seq<Row>) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> row_ok(#[trigger] rows[k])
}

/// A row more adds its edge.
pub(super) proof fn lemma_edges_push(rows: Seq<Row>, r: Row)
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
pub(super) open spec fn mirrored(m: Multiset<Edge>, n: Multiset<Edge>) -> bool {
    forall|x: Edge| #[trigger] n.count(x) == m.count(mirror(x))
}

/// How many of the first `k` of `marks` mark a node in `state`.
pub(super) open spec fn marked(marks: Seq<u8>, k: int, state: NodeState) -> nat
    decreases k,
{
    if k <= 0 { 0 } else { marked(marks, k - 1, state) + one_in(marks[k - 1], state) }
}

/// The rows hold as many edges as they are.
proof fn lemma_edges_len(rows: Seq<Row>)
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
    pub(super) fn new(from: u32, to: u32, label: Label, size: u8, value: u128) -> Self {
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
    pub(super) fn mirror(&self) -> Self {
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
        let r = self.from == other.from
            && self.to == other.to
            && self.label.id() == other.label.id()
            && self.size == other.size
            && self.value == other.value;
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
pub(super) fn sorted(rows: Vec<Row>) -> Vec<Row> {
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
            merge(&src, (lo, mid, hi), &mut dst);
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
        core::mem::swap(&mut src, &mut dst);
        if width >= n - width {
            break;
        }
        width *= 2;
    }
    src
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
pub(super) fn same(a: &[Row], b: &[Row]) -> bool {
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
pub(super) fn alive(rows: &[Row], marks: &[u8]) -> bool {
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

#[cfg(verus_keep_ghost)]
verus! {

/// The edges bucket `b` of node `n` holds, if its direction is `d`: what it adds to that half.
pub(super) open spec fn held_as<M: Memory>(store: &Store<M>, labels: &Labels, b: Bucket, n: int, d: Direction) -> Multiset<Edge> {
    let key = b.head_of().spec_key();
    if key.direction_of() == d {
        edges_from(n, key, b.edges_in(store, width_for(labels, b.head_of())))
    } else {
        Multiset::empty()
    }
}

/// One edge more in `m` and its mirror in `n` keep `n` the mirror of `m`.
proof fn lemma_mirrored_insert(m: Multiset<Edge>, n: Multiset<Edge>, e: Edge)
    requires
        mirrored(m, n),
    ensures
        mirrored(m.insert(e), n.insert(mirror(e))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|x: Edge| #[trigger] n.insert(mirror(e)).count(x) == m.insert(e).count(mirror(x)) by {
        assert(mirror(mirror(x)) == x);
        assert(mirror(mirror(e)) == e);
    }
}

} // verus!

/// Whether an edge's rows are kept from its other end too: those of an undirected edge are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Turn {
    /// Only the edge's rows, as its bucket holds it.
    Kept,
    /// Its mirror's rows too.
    Mirrored,
}

/// Appends the rows of the edges `pairs` spells, `es`, held at node `n` in its bucket of `key`
/// with values of `size` bytes, to `rows`; with [`Turn::Mirrored`], each one's mirror to
/// `mirrors` too.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(es): Ghost<Seq<(u32, Seq<u8>)>>
    requires
        spelled(pairs@, 0, es, size as int),
        rows_ok(old(rows)@),
        rows_ok(old(mirrors)@),
        turn is Mirrored ==> mirrored(edges(old(rows)@), edges(old(mirrors)@)),
    ensures
        rows_ok(final(rows)@),
        rows_ok(final(mirrors)@),
        edges(final(rows)@) == edges(old(rows)@).add(edges_from(n as int, key, es)),
        turn is Kept ==> final(mirrors)@ == old(mirrors)@,
        turn is Mirrored ==> mirrored(edges(final(rows)@), edges(final(mirrors)@)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn push_rows(
    pairs: &[(u32, u128)],
    n: u32,
    key: Key,
    size: u8,
    turn: Turn,
    rows: &mut Vec<Row>,
    mirrors: &mut Vec<Row>,
) {
    let label = key.label();
    let into = matches!(key.direction(), Direction::Incoming);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r0 = rows@;
        let ghost m0 = mirrors@;
        assert(es.take(0) =~= Seq::<(u32, Seq<u8>)>::empty());
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= pairs@.len() == es.len(),
            spelled(pairs@, 0, es, size as int),
            label == key.label_of(),
            into == (key.direction_of() == Direction::Incoming),
            rows_ok(rows@),
            rows_ok(mirrors@),
            edges(rows@) == edges(r0).add(edges_from(n as int, key, es.take(k as int))),
            turn is Kept ==> mirrors@ == m0,
            turn is Mirrored ==> mirrored(edges(rows@), edges(mirrors@)),
        decreases pairs@.len() - k,
    ))]
    while k < pairs.len() {
        let (t, v) = pairs[k];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost e = es[k as int];
            assert(pairs@[0 + k as int] == pairs@[k as int]);
            let ghost before = rows@;
        }
        let row = if into {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(e.1));
            Row::new(t, n, label, size, v)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(e.1));
            Row::new(n, t, label, size, v)
        };
        rows.push(row);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(row_ok(rows@.last()));
            assert(rows_ok(rows@)) by {
                assert forall|l: int| 0 <= l < rows@.len() implies row_ok(#[trigger] rows@[l]) by {
                    if l < before.len() {
                        assert(rows@[l] == before[l]);
                    }
                }
            }
            assert(edge(row) == edge_of(n as int, key, e));
            assert(es.take(k + 1).drop_last() =~= es.take(k as int));
            lemma_edges_push(before, row);
            assert(edges(rows@) =~= edges(r0).add(edges_from(n as int, key, es.take(k + 1))));
        }
        if matches!(turn, Turn::Mirrored) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost had = mirrors@;
                lemma_mirrored_insert(edges(before), edges(had), edge(row));
            }
            let turned = row.mirror();
            mirrors.push(turned);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_edges_push(had, turned);
                assert forall|l: int| 0 <= l < mirrors@.len() implies row_ok(#[trigger] mirrors@[l]) by {
                    if l < had.len() {
                        assert(mirrors@[l] == had[l]);
                    }
                }
            }
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(es.take(es.len() as int) =~= es);
    }
}

/// How many rows are self-loops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == loops(edges(rows@)),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn loops_in(rows: &[Row]) -> u64 {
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

/// How many of `marks` mark a node being deleted, and how many a deleted one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == marked(marks@, marks@.len() as int, NodeState::Deleting),
        r.1 == marked(marks@, marks@.len() as int, NodeState::Deleted),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
fn census(marks: &[u8]) -> (u64, u64) {
    let mut deleting: u64 = 0;
    let mut deleted: u64 = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= marks@.len(),
            deleting + deleted <= k,
            deleting == marked(marks@, k as int, NodeState::Deleting),
            deleted == marked(marks@, k as int, NodeState::Deleted),
        decreases marks@.len() - k,
    ))]
    while k < marks.len() {
        match NodeState::of(marks[k]) {
            NodeState::Deleting => deleting += 1,
            NodeState::Deleted => deleted += 1,
            NodeState::Live => {}
        }
        k += 1;
    }
    (deleting, deleted)
}

/// What the graph's buckets and marks count: its directed edges, undirected ends and self-loops,
/// then its nodes being deleted and deleted.
pub(in crate::graph) type Recount = ((u64, u64, u64), (u64, u64));

/// The rows of every edge the buckets checked so far hold, each side apart, and the marks of
/// their nodes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) struct Sides {
    /// The edges as the out-buckets hold them.
    out: Vec<Row>,
    /// As the in-buckets hold them.
    into: Vec<Row>,
    /// As the undirected buckets hold them.
    both: Vec<Row>,
    /// The mirrors of those.
    mirrors: Vec<Row>,
    /// Each node's mark, in order.
    marks: Vec<u8>,
    /// A bucket's edges, read.
    pairs: Vec<(u32, u128)>,
    /// The buffer reads go through.
    buffer: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Sides {
    /// The edges of direction `d`.
    pub(super) closed spec fn side(self, d: Direction) -> Multiset<Edge> {
        match d {
            Direction::Outgoing => edges(self.out@),
            Direction::Incoming => edges(self.into@),
            Direction::Undirected => edges(self.both@),
        }
    }

    /// The nodes' marks.
    pub(super) closed spec fn marks_of(self) -> Seq<u8> {
        self.marks@
    }

    /// Every row spells its value, and the mirrors are those of the undirected edges.
    pub(super) closed spec fn wf(self) -> bool {
        &&& rows_ok(self.out@)
        &&& rows_ok(self.into@)
        &&& rows_ok(self.both@)
        &&& rows_ok(self.mirrors@)
        &&& mirrored(edges(self.both@), edges(self.mirrors@))
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sides {
    /// No rows and no marks.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.wf(),
            r.marks_of() == Seq::<u8>::empty(),
            forall|d: Direction| #[trigger] r.side(d) == Multiset::<Edge>::empty(),
    ))]
    pub(super) fn new() -> Self {
        let r = Self {
            out: Vec::new(),
            into: Vec::new(),
            both: Vec::new(),
            mirrors: Vec::new(),
            marks: Vec::new(),
            pairs: Vec::new(),
            buffer: Vec::new(),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(mirrored(edges(r.both@), edges(r.mirrors@)));
        }
        r
    }

    /// Notes the next node's mark.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).wf() == old(self).wf(),
            final(self).marks_of() == old(self).marks_of().push(mark),
            forall|d: Direction| #[trigger] final(self).side(d) == old(self).side(d),
    ))]
    pub(super) fn note(&mut self, mark: u8) {
        self.marks.push(mark);
    }

    /// Adds the rows of `bucket`'s edges, at node `n`, if its label is one the table marks
    /// used; whether it is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).wf(),
            store.wf(),
            bucket.ok(store, n as int, width_for(labels, bucket.head_of())),
        ensures
            final(self).wf(),
            final(self).marks_of() == old(self).marks_of(),
            r ==> labels.used(bucket.head_of().spec_key().label_of()),
            r ==> forall|d: Direction| #[trigger] final(self).side(d)
                == old(self).side(d).add(held_as(store, labels, *bucket, n as int, d)),
    ))]
    pub(super) fn take<M: Memory>(
        &mut self,
        store: &Store<M>,
        labels: &Labels,
        bucket: &Bucket,
        n: u32,
    ) -> bool {
        let key = bucket.key();
        let label = key.label();
        if !labels.is_used(label) {
            return false;
        }
        let width = labels.width(label);
        let size = width.bytes();
        self.pairs.clear();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost model = width_for(labels, bucket.head_of());
            let ghost es = bucket.edges_in(store, model);
            let ghost was = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n as int), Ghost(model));
        collect::collect(
            bucket,
            store,
            &mut self.buffer,
            usize::from(size),
            &mut self.pairs,
        );
        match key.direction() {
            Direction::Outgoing => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(es));
                push_rows(
                    &self.pairs,
                    n,
                    key,
                    size,
                    Turn::Kept,
                    &mut self.out,
                    &mut self.mirrors,
                );
            }
            Direction::Incoming => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(es));
                push_rows(
                    &self.pairs,
                    n,
                    key,
                    size,
                    Turn::Kept,
                    &mut self.into,
                    &mut self.mirrors,
                );
            }
            Direction::Undirected => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(es));
                push_rows(
                    &self.pairs,
                    n,
                    key,
                    size,
                    Turn::Mirrored,
                    &mut self.both,
                    &mut self.mirrors,
                );
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert forall|d: Direction| #[trigger] self.side(d)
                == was.side(d).add(held_as(store, labels, *bucket, n as int, d)) by {
                assert(was.side(d).add(Multiset::empty()) =~= was.side(d));
            }
        }
        true
    }

    /// Whether the sides agree: the out-buckets hold the edges the in-buckets do, each
    /// undirected edge is held as often from both ends, and every edge has both ends among the
    /// nodes, neither deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is Some ==> self.side(Direction::Outgoing) == self.side(Direction::Incoming),
            r is Some ==> forall|x: Edge| #[trigger] self.side(Direction::Undirected).count(x)
                == self.side(Direction::Undirected).count(mirror(x)),
            r is Some ==> forall|d: Direction, x: Edge| d != Direction::Incoming && #[trigger] self.side(d).count(x) > 0 ==> {
                &&& x.0 < self.marks_of().len() && x.2 < self.marks_of().len()
                &&& NodeState::of_mark(self.marks_of()[x.0 as int]) != NodeState::Deleted
                &&& NodeState::of_mark(self.marks_of()[x.2 as int]) != NodeState::Deleted
            },
            r matches Some(c) ==> {
                &&& c.0.0 == self.side(Direction::Outgoing).len()
                &&& c.0.1 == self.side(Direction::Undirected).len()
                &&& c.0.2 == loops(self.side(Direction::Undirected))
                &&& c.1.0 == marked(self.marks_of(), self.marks_of().len() as int, NodeState::Deleting)
                &&& c.1.1 == marked(self.marks_of(), self.marks_of().len() as int, NodeState::Deleted)
            },
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "a `usize` fits a `u64` where this builds; Verus has no `u64::try_from`"
    )]
    pub(super) fn agree(self) -> Option<Recount> {
        let Self {
            out,
            into,
            both,
            mirrors,
            marks,
            ..
        } = self;
        let out = sorted(out);
        let into = sorted(into);
        if !same(&out, &into) || !alive(&out, &marks) {
            return None;
        }
        let both = sorted(both);
        let mirrors = sorted(mirrors);
        if !same(&both, &mirrors) || !alive(&both, &marks) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_edges_len(out@);
            lemma_edges_len(both@);
        }
        Some((
            (out.len() as u64, both.len() as u64, loops_in(&both)),
            census(&marks),
        ))
    }
}
