//! Checking every node's record, list of heads and buckets, for a graph opened with nothing
//! saved: each node's heads are tidy, each bucket right, and no two take a byte, nor a bucket a
//! byte of a list.

use super::sides::{Recount, Sides};
#[cfg(verus_keep_ghost)]
use super::sides::{held_as, marked};
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::bucket::{Bucket, Place, in_place, sits};
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{in_state, loops};
#[cfg(verus_keep_ghost)]
use crate::graph::model::counted::{lemma_half_rows, terms, widths};
#[cfg(verus_keep_ghost)]
use crate::graph::model::{
    Edge, alive, apart, back, bucket_at, edge_of, gone, half, half_at, is_at, labeled,
    lemma_edges_from, lemma_row_same, lemma_rows_found, lemma_rows_lens, lemma_rows_same,
    lemma_sits, listed_at, mark_of, mirror, node_ok, row, set_at, undirected_ok, whole, width_at,
};
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::node::NodeState;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{bytes_at, entry_ok, held, in_list, lemma_place, places, tidy, width_for};
use crate::store::memory::Memory;
use crate::store::{Marks, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{NODE_RECORD, anew};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Node `n`'s bucket `i`, its heads `hs`.
pub(in crate::graph) open spec fn bucket_of<M: Memory>(store: &Store<M>, hs: Seq<Head>, n: int, i: int) -> Bucket {
    Bucket::of(places(store, n)[i], hs[i])
}

/// Bucket `j` of node `n`, its heads `hs`, which took only its own bytes from `m.1` to `m.2`,
/// leaves the later buckets free, and all taken since `m.0` is the node's.
proof fn lemma_bucket_left<M: Memory>(store: &Store<M>, hs: Seq<Head>, n: int, j: int, m: (Marks, Marks, Marks), kept: Seq<Head>)
    requires
        hs == kept,
        0 <= j < hs.len(),
        m.1.len() == m.0.len(),
        m.2.len() == m.1.len(),
        forall|i: int, k: int, x: nat| 0 <= i < hs.len() && 0 <= k < hs.len() && i != k
            && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
            ==> !#[trigger] bucket_of(store, hs, n, k).set_in(store).contains(x),
        forall|i: int, x: nat| j <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
            ==> m.1.free_at(x as int),
        forall|a: int| #[trigger] anew(m.0, m.1, a) ==> node_holds(store, kept, n, a),
        forall|x: int| #[trigger] anew(m.1, m.2, x) ==> bucket_of(store, hs, n, j).set_in(store).contains(x as nat),
    ensures
        forall|i: int, x: nat| j + 1 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
            ==> m.2.free_at(x as int),
        forall|a: int| #[trigger] anew(m.0, m.2, a) ==> node_holds(store, kept, n, a),
{
    let (m0, m1, m2) = m;
    assert forall|i: int, x: nat| j + 1 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        implies m2.free_at(x as int) by {
        assert(m1.free_at(x as int));
        if m2.taken(x as int / 16) {
            assert(anew(m1, m2, x as int));
            assert(bucket_of(store, hs, n, j).set_in(store).contains(((x as int) as nat)));
        }
    }
    assert forall|a: int| #[trigger] anew(m0, m2, a) implies node_holds(store, kept, n, a) by {
        if m1.taken(a / 16) {
            assert(anew(m0, m1, a));
        } else {
            assert(anew(m1, m2, a));
            assert(bucket_of(store, hs, n, j).set_in(store).contains(a as nat));
        }
    }
}

/// Node `n`, its heads `hs`, is right on its own: tidy, each bucket right, the buckets apart
/// from each other and from the node's list.
pub(in crate::graph) open spec fn node_right<M: Memory>(store: &Store<M>, labels: &Labels, hs: Seq<Head>, n: int) -> bool {
    &&& tidy(store, labels, n, hs)
    &&& forall|i: int| 0 <= i < hs.len() ==> #[trigger] bucket_of(store, hs, n, i).ok(store, n, width_for(labels, hs[i]))
    &&& forall|i: int, j: int, x: nat| 0 <= i < hs.len() && 0 <= j < hs.len() && i != j
        && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        ==> !#[trigger] bucket_of(store, hs, n, j).set_in(store).contains(x)
    &&& forall|i: int, x: nat| 0 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        ==> !listed_at(store, n, x as int)
}

/// Every byte node `n`'s list and buckets take, its heads `hs`, is in a unit `before` had not
/// taken and `after` has.
pub(in crate::graph) open spec fn taken_anew<M: Memory>(store: &Store<M>, hs: Seq<Head>, n: int, before: Marks, after: Marks) -> bool {
    &&& forall|a: int| #[trigger] listed_at(store, n, a) ==> !before.taken(a / 16) && after.taken(a / 16)
    &&& forall|i: int, x: nat| 0 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        ==> !before.taken(x as int / 16) && after.taken(x as int / 16)
}

/// Every byte the lists and buckets of the nodes with heads `all` take is in a unit `marks` took.
pub(in crate::graph) open spec fn held_in<M: Memory>(store: &Store<M>, all: Seq<Seq<Head>>, marks: Marks) -> bool {
    &&& forall|m: int, a: int| 0 <= m < all.len() && #[trigger] listed_at(store, m, a) ==> marks.taken(a / 16)
    &&& forall|m: int, i: int, x: nat| is_at(all, m, i) && #[trigger] set_at(store, all, m, i).contains(x)
        ==> marks.taken(x as int / 16)
}

/// What node `n`'s buckets, its heads `hs`, add to the half of direction `d`, each a term.
pub(super) open spec fn part<M: Memory>(store: &Store<M>, labels: &Labels, hs: Seq<Head>, n: int, d: Direction) -> spec_fn(int, int) -> Multiset<Edge> {
    |m: int, j: int| held_as(store, labels, bucket_of(store, hs, n, j), n, d)
}

/// A node more adds its buckets' edges to each half.
proof fn lemma_half_push<M: Memory>(store: &Store<M>, labels: &Labels, all: Seq<Seq<Head>>, hs: Seq<Head>, d: Direction)
    ensures
        half(store, labels, all.push(hs), d)
            == half(store, labels, all, d).add(row(part(store, labels, hs, all.len() as int, d), all.len() as int, hs.len() as int)),
{
    let n = all.len() as int;
    let next = all.push(hs);
    let f = terms(store, labels, all, d);
    let g = terms(store, labels, next, d);
    lemma_half_rows(store, labels, all, d);
    lemma_half_rows(store, labels, next, d);
    assert forall|m: int, j: int| 0 <= m < n && 0 <= j < widths(next)(m) implies #[trigger] g(m, j) == f(m, j) by {
        assert(next[m] == all[m]);
    }
    lemma_rows_same(g, f, widths(next), n);
    assert forall|m: int| 0 <= m < n implies #[trigger] widths(next)(m) == widths(all)(m) by {
        assert(next[m] == all[m]);
    }
    lemma_rows_lens(f, widths(next), widths(all), n);
    let p = part(store, labels, hs, n, d);
    assert forall|j: int| 0 <= j < hs.len() implies #[trigger] g(n, j) == p(n, j) by {
        assert(next[n] == hs);
        Bucket::lemma_of(places(store, n)[j], hs[j]);
        assert(bucket_at(store, next, n, j) == bucket_of(store, hs, n, j));
    }
    lemma_row_same(g, p, n, hs.len() as int);
    assert(widths(next)(n) == hs.len());
}

/// Bucket `j` of node `n`, its heads `hs`, checked from `m.1` to `m.2`, is apart from the ones
/// before it, which took their bytes from `m.0` on.
proof fn lemma_bucket_taken<M: Memory>(store: &Store<M>, hs: Seq<Head>, n: int, j: int, m: (Marks, Marks, Marks))
    requires
        0 <= j < hs.len(),
        m.1.grew(&m.0),
        m.2.grew(&m.1),
        forall|x: nat| #[trigger] bucket_of(store, hs, n, j).set_in(store).contains(x)
            ==> !m.1.taken(x as int / 16) && m.2.taken(x as int / 16),
        forall|k: int, x: nat| 0 <= k < j && #[trigger] bucket_of(store, hs, n, k).set_in(store).contains(x)
            ==> !m.0.taken(x as int / 16) && m.1.taken(x as int / 16),
        forall|k: int, l: int, x: nat| 0 <= k < j && 0 <= l < j && k != l
            && #[trigger] bucket_of(store, hs, n, k).set_in(store).contains(x)
            ==> !#[trigger] bucket_of(store, hs, n, l).set_in(store).contains(x),
    ensures
        m.2.grew(&m.0),
        forall|k: int, x: nat| 0 <= k < j + 1 && #[trigger] bucket_of(store, hs, n, k).set_in(store).contains(x)
            ==> !m.0.taken(x as int / 16) && m.2.taken(x as int / 16),
        forall|k: int, l: int, x: nat| 0 <= k < j + 1 && 0 <= l < j + 1 && k != l
            && #[trigger] bucket_of(store, hs, n, k).set_in(store).contains(x)
            ==> !#[trigger] bucket_of(store, hs, n, l).set_in(store).contains(x),
{
    let (m0, before, after) = m;
    after.lemma_grown(&before, &m0);
    assert forall|k: int, x: nat| 0 <= k < j + 1 && #[trigger] bucket_of(store, hs, n, k).set_in(store).contains(x)
        implies !m0.taken(x as int / 16) && after.taken(x as int / 16) by {
        if k == j {
            if m0.taken(x as int / 16) {
                before.lemma_grown(&m0, &m0);
            }
        }
    }
    assert forall|k: int, l: int, x: nat| 0 <= k < j + 1 && 0 <= l < j + 1 && k != l
        && #[trigger] bucket_of(store, hs, n, k).set_in(store).contains(x)
        implies !#[trigger] bucket_of(store, hs, n, l).set_in(store).contains(x) by {
        if k == j && bucket_of(store, hs, n, l).set_in(store).contains(x) {
            assert(before.taken(x as int / 16));
        } else if l == j && bucket_of(store, hs, n, l).set_in(store).contains(x) {
            assert(before.taken(x as int / 16));
        }
    }
}

/// Node `at.1`'s bucket `at.2`, its heads `at.0`, taken by the sides `s.1` to `s.2`, adds its
/// term to their rows since `s.0`.
proof fn lemma_part_step<M: Memory>(store: &Store<M>, labels: &Labels, at: (Seq<Head>, int, int), s: (Sides, Sides, Sides))
    requires
        0 <= at.2,
        forall|d: Direction| #[trigger] s.1.side(d) == s.0.side(d).add(row(part(store, labels, at.0, at.1, d), at.1, at.2)),
        forall|d: Direction| #[trigger] s.2.side(d)
            == s.1.side(d).add(held_as(store, labels, bucket_of(store, at.0, at.1, at.2), at.1, d)),
    ensures
        forall|d: Direction| #[trigger] s.2.side(d) == s.0.side(d).add(row(part(store, labels, at.0, at.1, d), at.1, at.2 + 1)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (hs, n, j) = at;
    assert forall|d: Direction| #[trigger] s.2.side(d) == s.0.side(d).add(row(part(store, labels, hs, n, d), n, j + 1)) by {
        let p = part(store, labels, hs, n, d);
        assert(row(p, n, j + 1) == row(p, n, j).add(p(n, j)));
        assert(s.0.side(d).add(row(p, n, j)).add(p(n, j)) =~= s.0.side(d).add(row(p, n, j + 1)));
    }
}

/// The sides of every node's buckets agreeing, the graph's halves do.
proof fn lemma_agreed<M: Memory>(store: &Store<M>, labels: &Labels, all: Seq<Seq<Head>>, sides: Sides)
    requires
        forall|d: Direction| #[trigger] sides.side(d) == half(store, labels, all, d),
        sides.marks_of().len() == store.nodes(),
        forall|k: int| 0 <= k < store.nodes() ==> #[trigger] sides.marks_of()[k] == mark_of(store, k),
        sides.side(Direction::Outgoing) == sides.side(Direction::Incoming),
        forall|x: Edge| #[trigger] sides.side(Direction::Undirected).count(x)
            == sides.side(Direction::Undirected).count(mirror(x)),
        forall|d: Direction, x: Edge| d != Direction::Incoming && #[trigger] sides.side(d).count(x) > 0 ==> {
            &&& x.0 < sides.marks_of().len() && x.2 < sides.marks_of().len()
            &&& NodeState::of_mark(sides.marks_of()[x.0 as int]) != NodeState::Deleted
            &&& NodeState::of_mark(sides.marks_of()[x.2 as int]) != NodeState::Deleted
        },
    ensures
        half(store, labels, all, Direction::Outgoing) == half(store, labels, all, Direction::Incoming),
        alive(store, half(store, labels, all, Direction::Outgoing)),
        undirected_ok(store, half(store, labels, all, Direction::Undirected)),
{
    let o = half(store, labels, all, Direction::Outgoing);
    let u = half(store, labels, all, Direction::Undirected);
    assert(o == sides.side(Direction::Outgoing));
    assert(u == sides.side(Direction::Undirected));
    assert forall|x: Edge| #[trigger] o.count(x) > 0 implies !gone(store, x.0 as int) && !gone(store, x.2 as int) by {
        assert(sides.side(Direction::Outgoing).count(x) > 0);
    }
    assert forall|x: Edge| #[trigger] u.count(x) > 0
        implies !gone(store, x.0 as int) && !gone(store, x.2 as int) && x.0 < store.nodes() && x.2 < store.nodes() by {
        assert(sides.side(Direction::Undirected).count(x) > 0);
    }
}

/// The marks of the first `k` nodes count as many in a state as the nodes are.
proof fn lemma_marked<M: Memory>(store: &Store<M>, marks: Seq<u8>, k: nat, state: NodeState)
    requires
        k <= marks.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] marks[j] == mark_of(store, j),
    ensures
        marked(marks, k as int, state) == in_state(store, k, state),
    decreases k,
{
    if k > 0 {
        lemma_marked(store, marks, (k - 1) as nat, state);
        assert(marks[k - 1] == mark_of(store, k - 1));
    }
}

/// A node more, its heads `hs` right, its labels used and its rows taken by the sides from
/// `s.0` to `s.1`, keeps every node right, labeled and its rows taken.
proof fn lemma_node_push<M: Memory>(store: &Store<M>, labels: &Labels, all: Seq<Seq<Head>>, hs: Seq<Head>, s: (Sides, Sides))
    requires
        forall|m: int| 0 <= m < all.len() ==> #[trigger] node_right(store, labels, all[m], m),
        node_right(store, labels, hs, all.len() as int),
        labeled(labels, all),
        forall|j: int| 0 <= j < hs.len() ==> labels.used((#[trigger] hs[j]).spec_key().label_of()),
        forall|d: Direction| #[trigger] s.0.side(d) == half(store, labels, all, d),
        forall|d: Direction| #[trigger] s.1.side(d)
            == s.0.side(d).add(row(part(store, labels, hs, all.len() as int, d), all.len() as int, hs.len() as int)),
        s.0.marks_of().len() == all.len(),
        forall|k: int| 0 <= k < all.len() ==> #[trigger] s.0.marks_of()[k] == mark_of(store, k),
        s.1.marks_of() == s.0.marks_of().push(mark_of(store, all.len() as int)),
    ensures
        forall|m: int| 0 <= m < all.len() + 1 ==> #[trigger] node_right(store, labels, all.push(hs)[m], m),
        labeled(labels, all.push(hs)),
        forall|d: Direction| #[trigger] s.1.side(d) == half(store, labels, all.push(hs), d),
        s.1.marks_of().len() == all.len() + 1,
        forall|k: int| 0 <= k < all.len() + 1 ==> #[trigger] s.1.marks_of()[k] == mark_of(store, k),
{
    let n = all.len() as int;
    let next = all.push(hs);
    assert forall|d: Direction| #[trigger] s.1.side(d) == half(store, labels, next, d) by {
        lemma_half_push(store, labels, all, hs, d);
    }
    assert forall|k: int| 0 <= k < n + 1 implies #[trigger] s.1.marks_of()[k] == mark_of(store, k) by {
        if k < n {
            assert(s.1.marks_of()[k] == s.0.marks_of()[k]);
        }
    }
    assert forall|m: int, i: int| is_at(next, m, i) implies #[trigger] labels.used(next[m][i].spec_key().label_of()) by {
        if m < n {
            assert(next[m] == all[m]);
            assert(is_at(all, m, i));
        } else {
            assert(next[m] == hs);
            assert(labels.used(hs[i].spec_key().label_of()));
        }
    }
    assert forall|m: int| 0 <= m < n + 1 implies #[trigger] node_right(store, labels, next[m], m) by {
        if m < n {
            assert(next[m] == all[m]);
        }
    }
}

/// What grown marks took they still take.
proof fn lemma_held_grown<M: Memory>(store: &Store<M>, all: Seq<Seq<Head>>, before: Marks, after: Marks)
    requires
        held_in(store, all, before),
        after.grew(&before),
    ensures
        held_in(store, all, after),
{
    after.lemma_grown(&before, &before);
}

/// A node right on its own, whose bytes were all untaken before its check, is apart from the
/// nodes before it, whose bytes were taken then.
proof fn lemma_apart_push<M: Memory>(store: &Store<M>, labels: &Labels, all: Seq<Seq<Head>>, hs: Seq<Head>, before: Marks, after: Marks)
    requires
        apart(store, all),
        held_in(store, all, before),
        node_right(store, labels, hs, all.len() as int),
        taken_anew(store, hs, all.len() as int, before, after),
        after.grew(&before),
    ensures
        apart(store, all.push(hs)),
        held_in(store, all.push(hs), after),
{
    let n = all.len() as int;
    let next = all.push(hs);
    assert(next[n] == hs);
    assert forall|m: int| 0 <= m < n implies #[trigger] next[m] == all[m] by {}
    assert forall|m: int, i: int| is_at(next, m, i) implies #[trigger] set_at(store, next, m, i)
        == if m == n { bucket_of(store, hs, n, i).set_in(store) } else { set_at(store, all, m, i) } by {
        if m < n {
            assert(next[m] == all[m]);
        }
    }
    assert forall|n1: int, i1: int, n2: int, i2: int, x: nat|
        is_at(next, n1, i1) && is_at(next, n2, i2) && (n1 != n2 || i1 != i2)
            && #[trigger] set_at(store, next, n1, i1).contains(x)
        implies !#[trigger] set_at(store, next, n2, i2).contains(x) by {
        if n1 < n && n2 < n {
            assert(is_at(all, n1, i1) && is_at(all, n2, i2));
        } else if n1 < n && set_at(store, next, n2, i2).contains(x) {
            assert(is_at(all, n1, i1));
            assert(before.taken(x as int / 16));
        } else if n2 < n && set_at(store, next, n2, i2).contains(x) {
            assert(is_at(all, n2, i2));
            assert(before.taken(x as int / 16));
        }
    }
    assert forall|n1: int, i1: int, n2: int, x: nat|
        is_at(next, n1, i1) && 0 <= n2 < next.len() && #[trigger] set_at(store, next, n1, i1).contains(x)
        implies !#[trigger] listed_at(store, n2, x as int) by {
        if n1 < n && n2 < n {
            assert(is_at(all, n1, i1));
        } else if n1 < n && listed_at(store, n2, x as int) {
            assert(is_at(all, n1, i1));
            assert(before.taken(x as int / 16));
        } else if n2 < n && listed_at(store, n2, x as int) {
            assert(before.taken(x as int / 16));
        }
    }
    assert forall|n1: int, n2: int, x: int|
        0 <= n1 < next.len() && 0 <= n2 < next.len() && n1 != n2 && #[trigger] listed_at(store, n1, x)
        implies !#[trigger] listed_at(store, n2, x) by {
        if n1 == n && listed_at(store, n2, x) {
            assert(before.taken(x / 16));
        } else if n2 == n && listed_at(store, n2, x) {
            assert(before.taken(x / 16));
        }
    }
    after.lemma_grown(&before, &before);
    assert forall|m: int, i: int, x: nat| is_at(next, m, i) && #[trigger] set_at(store, next, m, i).contains(x)
        implies after.taken(x as int / 16) by {
        if m < n {
            assert(is_at(all, m, i));
        }
    }
}

/// A node right on its own is right in the graph.
proof fn lemma_node_ok<M: Memory>(store: &Store<M>, labels: &Labels, all: Seq<Seq<Head>>, n: int)
    requires
        0 <= n < all.len(),
        node_right(store, labels, all[n], n),
    ensures
        node_ok(store, labels, all, n),
{
    assert forall|i: int| 0 <= i < all[n].len()
        implies #[trigger] bucket_at(store, all, n, i).ok(store, n, width_at(labels, all, n, i)) by {
        assert(bucket_at(store, all, n, i) == bucket_of(store, all[n], n, i));
    }
}

/// The bucket a tidy node's record holds at its place `i` is the one its heads say: its head
/// sits there, fits it and is laid out for its label's width, and its place is in the node's
/// list.
proof fn lemma_held<M: Memory>(store: &Store<M>, labels: &Labels, hs: Seq<Head>, n: int, i: int, b: Bucket)
    requires
        store.wf(),
        tidy(store, labels, n, hs),
        n <= u32::MAX,
        0 <= i < hs.len(),
        b.place_of() == places(store, n)[i],
        held(store, n, b),
    ensures
        b == bucket_of(store, hs, n, i),
        b.head_of() == hs[i],
        sits(store, n, b.place_of()),
        b.place_of() matches Place::Record { .. } ==> store.record_bytes(n).len() == NODE_RECORD,
        b.head_of().fits(b.place_of().slot_of()),
        b.head_of().laid(b.place_of().slot_of(), width_for(labels, hs[i])),
        forall|x: int| #[trigger] in_place(b.place_of(), x) ==> listed_at(store, n, x),
{
    assert(entry_ok(store, labels, n, hs, i));
    lemma_place(store, labels, n, hs, i);
    lemma_sits(store, labels, hs, n, i);
    let place = places(store, n)[i];
    Head::lemma_unique(b.head_of(), hs[i], place.slot_of(), bytes_at(store, n, place));
    b.lemma_parts();
}

/// Node `n`, its heads `hs`, is right on its own, its labels used, and every byte its list and
/// buckets take free in `marks`: what [`buckets_checked`] needs to find it.
pub(in crate::graph) open spec fn node_left<M: Memory>(store: &Store<M>, labels: &Labels, hs: Seq<Head>, n: int, marks: Marks) -> bool {
    &&& node_right(store, labels, hs, n)
    &&& forall|j: int| 0 <= j < hs.len() ==> labels.used((#[trigger] hs[j]).spec_key().label_of())
    &&& forall|a: int| #[trigger] listed_at(store, n, a) ==> marks.free_at(a)
    &&& forall|i: int, x: nat| 0 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        ==> marks.free_at(x as int)
}

/// Byte `a` is in node `n`'s list or one of its buckets, its heads `hs`.
pub(in crate::graph) open spec fn node_holds<M: Memory>(store: &Store<M>, hs: Seq<Head>, n: int, a: int) -> bool {
    ||| listed_at(store, n, a)
    ||| exists|i: int| 0 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(a as nat)
}

/// Byte `a` is in the list or a bucket of one of the first `k` nodes, their heads `all`.
pub(in crate::graph) open spec fn held_below<M: Memory>(store: &Store<M>, all: Seq<Seq<Head>>, k: int, a: int) -> bool {
    exists|m: int| 0 <= m < k && #[trigger] node_holds(store, all[m], m, a)
}

/// The graph whose nodes have heads `kept` is whole, has fewer nodes than `usize` counts, and
/// every byte its lists and buckets take is free in `marks`: what [`nodes_checked`] needs to
/// find it.
pub(in crate::graph) open spec fn nodes_left<M: Memory>(store: &Store<M>, labels: &Labels, kept: Seq<Seq<Head>>, marks: Marks) -> bool {
    &&& whole(store, labels, kept)
    &&& store.nodes() < usize::MAX
    &&& forall|m: int, a: int| 0 <= m < kept.len() && #[trigger] listed_at(store, m, a) ==> marks.free_at(a)
    &&& forall|m: int, i: int, x: nat| is_at(kept, m, i) && #[trigger] set_at(store, kept, m, i).contains(x)
        ==> marks.free_at(x as int)
}

/// An edge a half holds starts at one of the nodes, or, in the in-half, ends at one.
pub(in crate::graph) proof fn lemma_half_ends<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, d: Direction, x: Edge)
    requires
        heads.len() <= u32::MAX + 1,
        half(store, labels, heads, d).count(x) > 0,
    ensures
        d == Direction::Incoming ==> x.2 < heads.len(),
        d != Direction::Incoming ==> x.0 < heads.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let f = |m: int, j: int| half_at(store, labels, heads, d, m, j);
    let lens = |m: int| heads[m].len() as int;
    lemma_rows_found(f, lens, heads.len() as int, x);
    let (m, j) = choose|m: int, j: int| 0 <= m < heads.len() as int && 0 <= j < lens(m) && #[trigger] f(m, j).count(x) > 0;
    let key = heads[m][j].spec_key();
    assert(key.direction_of() == d);
    let es = bucket_at(store, heads, m, j).edges_in(store, width_at(labels, heads, m, j));
    lemma_edges_from(m, key, es, x);
    assert(edge_of(m, key, back(key, x)) == x);
}

/// The sides of a whole graph's buckets fit: they agree.
proof fn lemma_fits<M: Memory>(store: &Store<M>, labels: &Labels, kept: Seq<Seq<Head>>, sides: Sides)
    requires
        whole(store, labels, kept),
        store.nodes() < usize::MAX,
        forall|d: Direction| #[trigger] sides.side(d) == half(store, labels, kept, d),
        sides.marks_of().len() == store.nodes(),
        forall|k: int| 0 <= k < store.nodes() ==> #[trigger] sides.marks_of()[k] == mark_of(store, k),
    ensures
        sides.fits(),
{
    let o = half(store, labels, kept, Direction::Outgoing);
    let u = half(store, labels, kept, Direction::Undirected);
    assert(sides.side(Direction::Outgoing) == o);
    assert(sides.side(Direction::Incoming) == half(store, labels, kept, Direction::Incoming));
    assert(sides.side(Direction::Undirected) == u);
    assert forall|d: Direction, x: Edge| d != Direction::Incoming && #[trigger] sides.side(d).count(x) > 0 implies {
        &&& x.0 < sides.marks_of().len() && x.2 < sides.marks_of().len()
        &&& NodeState::of_mark(sides.marks_of()[x.0 as int]) != NodeState::Deleted
        &&& NodeState::of_mark(sides.marks_of()[x.2 as int]) != NodeState::Deleted
    } by {
        if d == Direction::Outgoing {
            assert(o.count(x) > 0);
            lemma_half_ends(store, labels, kept, Direction::Outgoing, x);
            lemma_half_ends(store, labels, kept, Direction::Incoming, x);
        } else {
            assert(u.count(x) > 0);
        }
        assert(sides.marks_of()[x.0 as int] == mark_of(store, x.0 as int));
        assert(sides.marks_of()[x.2 as int] == mark_of(store, x.2 as int));
    }
}

/// Node `n`'s bucket `i` among heads `all` is the one its own heads say.
proof fn lemma_bucket_at<M: Memory>(store: &Store<M>, all: Seq<Seq<Head>>, n: int, i: int)
    ensures
        bucket_at(store, all, n, i) == bucket_of(store, all[n], n, i),
        set_at(store, all, n, i) == bucket_of(store, all[n], n, i).set_in(store),
{
}

/// A whole graph's node `n`, whose bytes are free, is left to find.
proof fn lemma_node_left<M: Memory>(store: &Store<M>, labels: &Labels, kept: Seq<Seq<Head>>, n: int, marks: Marks)
    requires
        whole(store, labels, kept),
        0 <= n < kept.len(),
        forall|a: int| #[trigger] listed_at(store, n, a) ==> marks.free_at(a),
        forall|i: int, x: nat| 0 <= i < kept[n].len() && #[trigger] set_at(store, kept, n, i).contains(x)
            ==> marks.free_at(x as int),
    ensures
        node_left(store, labels, kept[n], n, marks),
{
    let hs = kept[n];
    assert(node_ok(store, labels, kept, n));
    assert forall|i: int| 0 <= i < hs.len() implies #[trigger] bucket_of(store, hs, n, i).ok(store, n, width_for(labels, hs[i])) by {
        lemma_bucket_at(store, kept, n, i);
        assert(bucket_at(store, kept, n, i).ok(store, n, width_at(labels, kept, n, i)));
    }
    assert forall|i: int, j: int, x: nat| 0 <= i < hs.len() && 0 <= j < hs.len() && i != j
        && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        implies !#[trigger] bucket_of(store, hs, n, j).set_in(store).contains(x) by {
        lemma_bucket_at(store, kept, n, i);
        lemma_bucket_at(store, kept, n, j);
        assert(is_at(kept, n, i) && is_at(kept, n, j));
    }
    assert forall|i: int, x: nat| 0 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        implies !listed_at(store, n, x as int) by {
        lemma_bucket_at(store, kept, n, i);
        assert(is_at(kept, n, i));
    }
    assert forall|j: int| 0 <= j < hs.len() implies labels.used((#[trigger] hs[j]).spec_key().label_of()) by {
        assert(is_at(kept, n, j));
    }
    assert forall|i: int, x: nat| 0 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(x)
        implies marks.free_at(x as int) by {
        lemma_bucket_at(store, kept, n, i);
    }
}

/// What node `n` takes, its bytes those [`node_holds`] says, leaves the bytes of every later
/// node of a whole graph free.
proof fn lemma_later_free<M: Memory>(store: &Store<M>, labels: &Labels, kept: Seq<Seq<Head>>, n: int, before: Marks, now: Marks)
    requires
        whole(store, labels, kept),
        0 <= n < kept.len(),
        now.len() == before.len(),
        forall|a: int| #[trigger] anew(before, now, a) ==> node_holds(store, kept[n], n, a),
        forall|m: int, a: int| n < m < kept.len() && #[trigger] listed_at(store, m, a) ==> before.free_at(a),
        forall|m: int, i: int, x: nat| n < m < kept.len() && is_at(kept, m, i) && #[trigger] set_at(store, kept, m, i).contains(x)
            ==> before.free_at(x as int),
    ensures
        forall|m: int, a: int| n < m < kept.len() && #[trigger] listed_at(store, m, a) ==> now.free_at(a),
        forall|m: int, i: int, x: nat| n < m < kept.len() && is_at(kept, m, i) && #[trigger] set_at(store, kept, m, i).contains(x)
            ==> now.free_at(x as int),
{
    let hs = kept[n];
    assert forall|m: int, a: int| n < m < kept.len() && #[trigger] listed_at(store, m, a) implies now.free_at(a) by {
        if now.taken(a / 16) {
            assert(anew(before, now, a));
            if !listed_at(store, n, a) {
                let i = choose|i: int| 0 <= i < hs.len() && #[trigger] bucket_of(store, hs, n, i).set_in(store).contains(a as nat);
                lemma_bucket_at(store, kept, n, i);
                assert(is_at(kept, n, i));
                assert(listed_at(store, m, (a as nat) as int));
            }
        }
    }
    assert forall|m: int, i: int, x: nat| n < m < kept.len() && is_at(kept, m, i) && #[trigger] set_at(store, kept, m, i).contains(x)
        implies now.free_at(x as int) by {
        if now.taken(x as int / 16) {
            assert(anew(before, now, x as int));
            if listed_at(store, n, x as int) {
                assert(0 <= n < kept.len());
            } else {
                let j = choose|j: int| 0 <= j < hs.len() && #[trigger] bucket_of(store, hs, n, j).set_in(store).contains(x);
                lemma_bucket_at(store, kept, n, j);
                assert(is_at(kept, n, j));
            }
        }
    }
}

} // verus!

/// Node `n`'s heads, if its record names a list and heads that are right, each bucket is right,
/// and every byte they take is the graph's, in a unit none took before in `marks`, which takes
/// it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Seq<Head>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
        n < store.nodes(),
        old(sides).wf(),
    ensures
        final(marks).spares(store.owned()),
        final(marks).grew(old(marks)),
        r matches Some(hs) ==> {
            &&& node_right(store, labels, hs@, n as int)
            &&& taken_anew(store, hs@, n as int, *old(marks), *final(marks))
            &&& final(sides).wf()
            &&& final(sides).marks_of() == old(sides).marks_of().push(mark_of(store, n as int))
            &&& forall|d: Direction| #[trigger] final(sides).side(d)
                == old(sides).side(d).add(row(part(store, labels, hs@, n as int, d), n as int, hs@.len() as int))
            &&& forall|j: int| 0 <= j < hs@.len() ==> labels.used((#[trigger] hs@[j]).spec_key().label_of())
        },
        node_left(store, labels, kept, n as int, *old(marks)) ==> {
            &&& r matches Some(hs) && hs@ == kept
            &&& forall|a: int| #[trigger] anew(*old(marks), *final(marks), a) ==> node_holds(store, kept, n as int, a)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a node's number fits a `u32` (proved); Verus has no `u32::try_from`"
)]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that a node's buckets a graph left are found"
)]
fn buckets_checked<M: Memory>(
    store: &Store<M>,
    labels: &Labels,
    marks: &mut Marks,
    sides: &mut Sides,
    n: u64,
) -> Option<Vec<Head>> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *marks;
        let ghost s0 = *sides;
        let ghost left = node_left(store, labels, kept, n as int, m0);
        store.lemma_most_nodes();
    }
    let record = Record::read(store, n as u32)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        record.lemma_mark(store);
    }
    sides.note(record.mark());
    #[cfg(verus_keep_ghost)]
    proof! {
        if left {
            assert forall|a: int| #[trigger] in_list(store.owned(), store.record_bytes(record.node_of()), a)
                implies m0.free_at(a) by {
                assert(listed_at(store, n as int, a));
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(kept));
    let heads = record.checked(store, labels, marks)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost node = n as int;
        let ghost hs = heads@;
        let ghost m1 = *marks;
        let ghost s1 = *sides;
        record.lemma_heads(store, labels, hs);
        record.lemma_count(store);
        if left {
            assert forall|j: int, x: nat| 0 <= j < hs.len() && #[trigger] bucket_of(store, hs, node, j).set_in(store).contains(x)
                implies m1.free_at(x as int) by {
                if m1.taken(x as int / 16) {
                    assert(anew(m0, m1, x as int));
                }
            }
            assert forall|a: int| #[trigger] anew(m0, m1, a) implies node_holds(store, kept, node, a) by {}
        }
    }
    let len = record.len();
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len,
            len == hs.len(),
            heads@ == hs,
            record.read_from(store),
            record.lists_owned(store),
            record.node_of() == node,
            record.count() == hs.len(),
            tidy(store, labels, node, hs),
            marks.spares(store.owned()),
            marks.grew(&m1),
            m1.grew(&m0),
            forall|a: int| #[trigger] listed_at(store, node, a) ==> !m0.taken(a / 16) && m1.taken(a / 16),
            forall|j: int| 0 <= j < i ==> #[trigger] bucket_of(store, hs, node, j).ok(store, node, width_for(labels, hs[j])),
            forall|j: int, x: nat| 0 <= j < i && #[trigger] bucket_of(store, hs, node, j).set_in(store).contains(x)
                ==> !m1.taken(x as int / 16) && marks.taken(x as int / 16),
            forall|j: int, k: int, x: nat| 0 <= j < i && 0 <= k < i && j != k
                && #[trigger] bucket_of(store, hs, node, j).set_in(store).contains(x)
                ==> !#[trigger] bucket_of(store, hs, node, k).set_in(store).contains(x),
            sides.wf(),
            sides.marks_of() == s1.marks_of(),
            forall|d: Direction| #[trigger] sides.side(d) == s1.side(d).add(row(part(store, labels, hs, node, d), node, i as int)),
            forall|j: int| 0 <= j < i ==> labels.used((#[trigger] hs[j]).spec_key().label_of()),
            left == node_left(store, labels, kept, node, m0),
            left ==> hs == kept,
            left ==> forall|j: int, x: nat| i <= j < hs.len() && #[trigger] bucket_of(store, hs, node, j).set_in(store).contains(x)
                ==> marks.free_at(x as int),
            left ==> forall|a: int| #[trigger] anew(m0, *marks, a) ==> node_holds(store, kept, node, a),
        decreases hs.len() - i,
    ))]
    while i < len {
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                Bucket::lemma_of(places(store, node)[i as int], hs[i as int]);
                assert(held(store, node, Bucket::of(places(store, node)[i as int], hs[i as int])));
            }
        }
        let bucket = record.nth(store, i)?;
        let width = labels.width(bucket.key().label());
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost j = i as int;
            Bucket::lemma_of(places(store, node)[j], hs[j]);
            assert(held(store, node, Bucket::of(places(store, node)[j], hs[j])));
            lemma_held(store, labels, hs, node, j, bucket);
            let ghost before = *marks;
            marks.lemma_grown(&m1, &m1);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node));
        let ok = bucket.checked(store, width, marks);
        if !ok {
            #[cfg(verus_keep_ghost)]
            proof! {
                marks.lemma_grown(&before, &m1);
            }
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_bucket_taken(store, hs, node, j, (m1, before, *marks));
            let ghost had = *sides;
            if left {
                lemma_bucket_left(store, hs, node, j, (m0, before, *marks), kept);
                assert(forall|a: int| #[trigger] anew(m0, *marks, a) ==> node_holds(store, kept, node, a));
            }
        }
        if !sides.take(store, labels, &bucket, n as u32) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_part_step(store, labels, (hs, node, j), (s1, had, *sides));
            if left {
                assert(forall|a: int| #[trigger] anew(m0, *marks, a) ==> node_holds(store, kept, node, a));
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        marks.lemma_grown(&m1, &m0);
        assert forall|k: int, x: nat| 0 <= k < hs.len() && #[trigger] bucket_of(store, hs, node, k).set_in(store).contains(x)
            implies !listed_at(store, node, x as int) && !m0.taken(x as int / 16) && marks.taken(x as int / 16) by {
            if m0.taken(x as int / 16) {
                m1.lemma_grown(&m0, &m0);
            }
        }
    }
    Some(heads)
}

/// Whether every node's record, list of heads and buckets are right, and no two take a byte,
/// taking the units of the bytes they take in `marks`; the nodes' heads, when they are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Seq<Seq<Head>>> -> all: Ghost<Seq<Seq<Head>>>
    requires
        store.wf(),
        old(marks).spares(store.owned()),
    ensures
        final(marks).spares(store.owned()),
        final(marks).grew(old(marks)),
        r is Some ==> {
            &&& all@.len() == store.nodes()
            &&& forall|n: int| 0 <= n < all@.len() ==> #[trigger] node_ok(store, labels, all@, n)
            &&& apart(store, all@)
            &&& labeled(labels, all@)
            &&& half(store, labels, all@, Direction::Outgoing) == half(store, labels, all@, Direction::Incoming)
            &&& alive(store, half(store, labels, all@, Direction::Outgoing))
            &&& undirected_ok(store, half(store, labels, all@, Direction::Undirected))
        },
        r matches Some(c) ==> {
            &&& c.0.0 == half(store, labels, all@, Direction::Outgoing).len()
            &&& c.0.1 == half(store, labels, all@, Direction::Undirected).len()
            &&& c.0.2 == loops(half(store, labels, all@, Direction::Undirected))
            &&& c.1.0 == in_state(store, store.nodes(), NodeState::Deleting)
            &&& c.1.1 == in_state(store, store.nodes(), NodeState::Deleted)
        },
        nodes_left(store, labels, kept, *old(marks)) ==> {
            &&& r is Some
            &&& all@ == kept
            &&& forall|a: int| #[trigger] anew(*old(marks), *final(marks), a) ==> held_below(store, kept, kept.len() as int, a)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proofs keep each node's heads")
)]
#[expect(
    clippy::too_many_lines,
    reason = "most of the lines are the proof that every node a graph left is found"
)]
pub(in crate::graph) fn nodes_checked<M: Memory>(
    store: &Store<M>,
    labels: &Labels,
    marks: &mut Marks,
) -> Option<Recount> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m0 = *marks;
        let ghost mut all: Seq<Seq<Head>> = Seq::empty();
        let ghost left = nodes_left(store, labels, kept, m0);
        if left {
            assert(kept.take(0) =~= all);
        }
    }
    let mut sides = Sides::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert forall|d: Direction| #[trigger] sides.side(d) == half(store, labels, all, d) by {
            assert(half(store, labels, all, d) =~= Multiset::<Edge>::empty());
        }
    }
    let count = store.node_count();
    let mut n: u64 = 0;
    let mut ok = true;
    // Bound: nodes: once a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= count,
            count == store.nodes(),
            all.len() == n,
            marks.spares(store.owned()),
            marks.grew(&m0),
            forall|m: int| 0 <= m < n ==> #[trigger] node_right(store, labels, all[m], m),
            apart(store, all),
            held_in(store, all, *marks),
            sides.wf(),
            forall|d: Direction| #[trigger] sides.side(d) == half(store, labels, all, d),
            sides.marks_of().len() == n,
            forall|k: int| 0 <= k < n ==> #[trigger] sides.marks_of()[k] == mark_of(store, k),
            labeled(labels, all),
            left == nodes_left(store, labels, kept, m0),
            left ==> all == kept.take(n as int),
            left ==> forall|m: int, a: int| n <= m < kept.len() && #[trigger] listed_at(store, m, a) ==> marks.free_at(a),
            left ==> forall|m: int, i: int, x: nat| n <= m < kept.len() && is_at(kept, m, i)
                && #[trigger] set_at(store, kept, m, i).contains(x) ==> marks.free_at(x as int),
            left ==> forall|a: int| #[trigger] anew(m0, *marks, a) ==> held_below(store, kept, n as int, a),
            ok,
        decreases count - n,
    ))]
    while n < count {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *marks;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost had = sides;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                assert forall|a: int| #[trigger] listed_at(store, n as int, a) implies before.free_at(a) by {}
                assert forall|i: int, x: nat| 0 <= i < kept[n as int].len() && #[trigger] set_at(store, kept, n as int, i).contains(x)
                    implies before.free_at(x as int) by {
                    assert(is_at(kept, n as int, i));
                }
                lemma_node_left(store, labels, kept, n as int, before);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(if left { kept[n as int] } else { arbitrary() }));
        let Some(heads) = buckets_checked(store, labels, marks, &mut sides, n) else {
            ok = false;
            #[cfg(verus_keep_ghost)]
            proof! {
                marks.lemma_grown(&before, &m0);
                assert(!left);
            }
            break;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                assert(heads@ == kept[n as int]);
                assert(forall|a: int| #[trigger] anew(before, *marks, a) ==> node_holds(store, kept[n as int], n as int, a));
                lemma_later_free(store, labels, kept, n as int, before, *marks);
                let ghost mk = *marks;
                assert forall|a: int| #[trigger] anew(m0, mk, a) implies held_below(store, kept, n as int + 1, a) by {
                    if before.taken(a / 16) {
                        assert(anew(m0, before, a));
                        assert(held_below(store, kept, n as int, a));
                        let k = choose|k: int| 0 <= k < n && #[trigger] node_holds(store, kept[k], k, a);
                        assert(node_holds(store, kept[k], k, a));
                    } else {
                        assert(anew(before, mk, a));
                        assert(node_holds(store, kept[n as int], n as int, a));
                    }
                }
                assert(all.push(heads@) =~= kept.take(n + 1));
            }
            marks.lemma_grown(&before, &m0);
            lemma_apart_push(store, labels, all, heads@, before, *marks);
            lemma_node_push(store, labels, all, heads@, (had, sides));
            all = all.push(heads@);
        }
        n += 1;
    }
    let mut found = None;
    if ok {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost had = sides;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                assert(all =~= kept);
                lemma_fits(store, labels, kept, sides);
            }
        }
        found = sides.agree();
        #[cfg(verus_keep_ghost)]
        proof! {
            if found is Some {
                assert forall|m: int| 0 <= m < all.len() implies #[trigger] node_ok(store, labels, all, m) by {
                    lemma_node_ok(store, labels, all, m);
                }
                lemma_agreed(store, labels, all, had);
                lemma_marked(store, had.marks_of(), store.nodes(), NodeState::Deleting);
                lemma_marked(store, had.marks_of(), store.nodes(), NodeState::Deleted);
            }
            if left {
                assert(found is Some);
                assert(all == kept);
                assert(n == kept.len());
                assert(forall|a: int| #[trigger] anew(m0, *marks, a) ==> held_below(store, kept, kept.len() as int, a));
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(|= Ghost(all));
    found
}
