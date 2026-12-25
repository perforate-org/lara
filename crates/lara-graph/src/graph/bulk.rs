//! [`Graph::bulk_load`]: many edges into buckets no node has yet, each bucket filled at once
//! from its edges, sorted, rather than edge by edge.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::Edge as Link;
#[cfg(verus_keep_ghost)]
use super::model::*;
use crate::bucket::fill_pages;
#[cfg(verus_keep_ghost)]
use crate::bucket::{fill_cost, fill_fits, lemma_fill_cost, pairs, sorted};
use crate::edge::{Direction, Edge, Key, Label, MAX_LEN};
#[cfg(verus_keep_ghost)]
use crate::edge::{MAX_WIDTH, NodeId};
use crate::error::{BatchError, Error};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::record::{Record, rank};
#[cfg(verus_keep_ghost)]
use crate::record::{lemma_rank_unique, made_as, places, rank_of, room_of};
#[cfg(verus_keep_ghost)]
use batch::lemma_grown;

use crate::graph::count::{Counts, Tally};
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_add, lemma_no_loops};
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_of};
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod batch;
#[cfg(verus_keep_ghost)]
mod loaded;
mod node;
#[cfg(verus_keep_ghost)]
mod order;
mod pack;
mod packed;
mod plain;
mod run;
mod sort;
mod swell;
mod undo;
mod worth;
pub(crate) use plain::Plain;
#[cfg(verus_keep_ghost)]
use plain::whole_of;
use sort::sorted_halves;
#[cfg(verus_keep_ghost)]
mod total;
#[cfg(verus_keep_ghost)]
use order::*;
#[cfg(verus_keep_ghost)]
use total::*;

/// One end's half of an edge to load: kept at `node` in its bucket of `key`, naming `other`;
/// `edge` is the edge's index, which also finds the value it carries. Sixteen bytes, so that
/// sorting the halves moves little.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Half {
    node: u32,
    key: Key,
    other: u32,
    edge: u32,
    /// The value the half carries.
    #[cfg(verus_keep_ghost)]
    value: Ghost<Seq<u8>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Half {
    /// The half kept at `node` in its bucket of `key`, naming `other` and carrying `value`, of
    /// the edge at `edge`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(value): Ghost<Seq<u8>>
        ensures
            r.node == node && r.key == key && r.other == other && r.value@ == value && r.edge == edge,
    ))]
    fn new(node: u32, key: Key, other: u32, edge: u32) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {value: Ghost(value)}
        Self {
            node,
            key,
            other,
            edge,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            value: erased!(Ghost),
        }
    }

    /// The label of the edge the half is of.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.key.label_of(),
    ))]
    const fn label(&self) -> Label {
        self.key.label()
    }

    /// The index of the edge the half is of.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.edge,
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "Verus has no specification of `usize::try_from(u32)`; usize has at least 32 bits"
    )]
    const fn index(&self) -> usize {
        self.edge as usize
    }
}

/// `n`, as wide as a count of edges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == n,
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::try_from(usize)`; usize has at most 64 bits"
)]
const fn wide(n: usize) -> u64 {
    n as u64
}

/// The edges to load: whole edges, each with its value and direction, or plain ones.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Rows<'a> {
    /// Edges as a caller of the lower layer gives them.
    Whole(&'a [Edge<'a>]),
    /// Edges that carry no value of their own.
    Plain(&'a [Plain]),
}

/// What a load does with the buckets its edges go to.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Way {
    /// Makes them all: a node that has one already is an error.
    Fresh,
    /// Joins the edges to those there are, and makes the others.
    Join,
}

/// Where the values of the halves are: the edges loaded, and zeros for an edge that carries
/// none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Source<'a> {
    /// The edges that carry values of their own: all of them, or none when none carries one.
    own: &'a [Edge<'a>],
    zeros: &'a [u8; MAX_LEN],
    /// The edges loaded.
    #[cfg(verus_keep_ghost)]
    all: Ghost<Seq<Edge<'a>>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Source<'a> {
    /// Where the values of the halves of `edges` are, `zeros` being zeros.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|i: int| 0 <= i < 32 ==> zeros@[i] == 0u8,
        ensures
            r.zeroed(),
            r.rows() == edges.seq(),
    ))]
    fn of(edges: Rows<'a>, zeros: &'a [u8; MAX_LEN]) -> Self {
        let own: &'a [Edge<'a>] = match edges {
            Rows::Whole(whole) => whole,
            Rows::Plain(_) => &[],
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Rows::Plain(plain) = edges {
                assert forall|k: int| 0 <= k < edges.seq().len() implies (#[trigger] edges.seq()[k]).value_of() is None by {
                    plain@[k].lemma_edge();
                }
            }
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {all: Ghost(edges.seq())}
        Self {
            own,
            zeros,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            all: erased!(Ghost),
        }
    }

    /// The value half `h` carries, `width` bytes: its edge's own, or zeros. Always some: none
    /// only when the half's edge or the width is out of range, which it is not.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.zeroed(),
            self.carries(*h),
            h.value@.len() == width,
            width <= 32,
        ensures
            r is Some,
            r matches Some(v) ==> v@ == h.value@,
    ))]
    fn value(&self, h: &Half, width: usize) -> Option<&'a [u8]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.rows()[h.edge as int].value_of() is None || self.own@ == self.rows());
        }
        if width != 0 {
            let own = match self.own.get(h.index()) {
                Some(edge) => edge.value(),
                None => None,
            };
            if own.is_some() {
                return own;
            }
        }
        let zeros = self.zeros.get(..width)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(zeros@ =~= h.value@);
        }
        Some(zeros)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'a> Rows<'a> {
    /// The edges, whole.
    spec fn seq(self) -> Seq<Edge<'a>> {
        match self {
            Rows::Whole(edges) => edges@,
            Rows::Plain(edges) => whole_of(edges@),
        }
    }
}

impl<'a> Source<'a> {
    /// The edges loaded.
    spec fn rows(self) -> Seq<Edge<'a>> {
        self.all@
    }

    /// Half `h` names an edge loaded and carries its value: its own, or else zeros.
    spec fn carries(self, h: Half) -> bool {
        &&& h.edge < self.rows().len()
        &&& match self.rows()[h.edge as int].value_of() {
            Some(v) => h.value@ == v,
            None => forall|i: int| 0 <= i < h.value@.len() ==> h.value@[i] == 0u8,
        }
    }

    /// A half of the first edge that carries no byte carries its value, when no edge has one of
    /// its own.
    proof fn lemma_bare(self, h: Half)
        requires
            self.rows().len() > 0,
            self.rows()[0].value_of() is None,
            h.edge == 0,
            h.value@.len() == 0,
        ensures
            self.carries(h),
    {
    }

    /// The zeros are zeros, and the edges that carry values of their own are all the edges,
    /// or else no edge carries one.
    spec fn zeroed(self) -> bool {
        &&& forall|i: int| 0 <= i < 32 ==> self.zeros@[i] == 0u8
        &&& self.own@ == self.rows() || (self.own@.len() == 0
            && forall|k: int| 0 <= k < self.rows().len() ==> (#[trigger] self.rows()[k]).value_of() is None)
    }

    /// The zeros are zeros, and every half of `hs` carries its value.
    spec fn holds(self, hs: Seq<Half>) -> bool {
        &&& self.zeroed()
        &&& forall|k: int| 0 <= k < hs.len() ==> #[trigger] self.carries(hs[k])
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

impl Half {
    /// The half, for the proofs.
    spec fn seen(self) -> Seen {
        (self.node, self.key, self.other, self.value@)
    }
}

/// The halves, for the proofs.
spec fn seen_all(hs: Seq<Half>) -> Seq<Seen> {
    Seq::new(hs.len(), |k: int| hs[k].seen())
}

/// Halves the same but for their order are seen the same but for their order.
proof fn lemma_seen_perm(a: Seq<Half>, b: Seq<Half>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        seen_all(a).to_multiset() == seen_all(b).to_multiset(),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    if a.len() == 0 {
        assert(b.len() == 0);
        assert(seen_all(a) =~= seen_all(b));
    } else {
        let x = a.last();
        assert(b.to_multiset().count(x) > 0);
        assert(b.contains(x));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        assert(a.drop_last().to_multiset() =~= b.remove(j).to_multiset()) by {
            assert(a =~= a.drop_last().push(x));
        }
        lemma_seen_perm(a.drop_last(), b.remove(j));
        assert(seen_all(a) =~= seen_all(a.drop_last()).push(x.seen()));
        assert(seen_all(b.remove(j)) =~= seen_all(b).remove(j));
        assert(seen_all(b)[j] == x.seen());
    }
}

/// A half of `a` is one of `b`, which holds the same halves: the one at `j`.
proof fn lemma_in_perm(a: Seq<Half>, b: Seq<Half>, k: int) -> (j: int)
    requires
        a.to_multiset() == b.to_multiset(),
        0 <= k < a.len(),
    ensures
        0 <= j < b.len(),
        b[j] == a[k],
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert(a.contains(a[k]));
    assert(a.to_multiset().count(a[k]) > 0);
    assert(b.to_multiset().count(a[k]) > 0);
    assert(b.contains(a[k]));
    choose|j: int| 0 <= j < b.len() && b[j] == a[k]
}

/// The halves of two sequences, one after the other, are those of each.
proof fn lemma_seen_split(a: Seq<Half>, b: Seq<Half>)
    ensures
        seen_all(a + b) == seen_all(a) + seen_all(b),
        seen_all(a + b).to_multiset() == seen_all(a).to_multiset().add(seen_all(b).to_multiset()),
{
    assert(seen_all(a + b) =~= seen_all(a) + seen_all(b));
    vstd::seq_lib::lemma_multiset_commutative(seen_all(a), seen_all(b));
}

/// Halves that carried their values, with more that do, carry their values.
proof fn lemma_holds_more(origin: Source<'_>, was: Seq<Half>, now: Seq<Half>)
    requires
        origin.holds(was),
        was.len() <= now.len(),
        forall|k: int| 0 <= k < was.len() ==> #[trigger] now[k] == was[k],
        forall|k: int| was.len() <= k < now.len() ==> #[trigger] origin.carries(now[k]),
    ensures
        origin.holds(now),
{
    assert forall|k: int| 0 <= k < now.len() implies #[trigger] origin.carries(now[k]) by {
        if k < was.len() {
            assert(now[k] == was[k]);
        }
    }
}

/// The undirected edges of `m` are there as often as their mirrors.
spec fn mirrored(m: Multiset<Link>) -> bool {
    forall|x: Link| #[trigger] m.count(x) == m.count(mirror(x))
}

impl<M: Memory> Graph<M> {
    /// The halves of edge `e`: out at its source and in at its target for a directed one, at
    /// each end for an undirected one, once for a self-loop.
    spec fn halves_for<'a>(&self, e: Edge<'a>) -> Seq<Seen> {
        let s = e.source_of().number();
        let l = e.label_of();
        let t = e.target_of().number();
        let v = self.edge_from(e).3;
        if e.direction_of() == Direction::Undirected {
            if s == t {
                seq![(s, Key::of(l, Direction::Undirected), t, v)]
            } else {
                seq![(s, Key::of(l, Direction::Undirected), t, v), (t, Key::of(l, Direction::Undirected), s, v)]
            }
        } else {
            seq![(s, Key::of(l, Direction::Outgoing), t, v), (t, Key::of(l, Direction::Incoming), s, v)]
        }
    }

    /// The halves of `es`, in order.
    spec fn halves_of<'a>(&self, es: Seq<Edge<'a>>) -> Seq<Seen>
        decreases es.len(),
    {
        if es.len() == 0 {
            Seq::empty()
        } else {
            self.halves_of(es.drop_last()) + self.halves_for(es.last())
        }
    }

    /// Half `v` is kept at a live node and names one, carries a value of its label's width, and
    /// the label table has a place for its label.
    spec fn half_ok(&self, v: Seen) -> bool {
        &&& v.0 < self.store.nodes()
        &&& v.2 < self.store.nodes()
        &&& v.3.len() == self.labels.width_of(v.1.label_of()).size()
        &&& self.labels.ready(v.1.label_of())
    }

    /// The pages filling the run from `p` takes, with the page making its bucket may take.
    spec fn cost_at(&self, s: Seq<Seen>, p: int) -> int {
        3 + fill_cost(span(s, p), self.labels.width_of(s[p].1.label_of()).size() as int)
    }

    /// The pages the runs from `p` on take.
    spec fn need(&self, s: Seq<Seen>, p: int) -> int
        decreases s.len() - p,
    {
        if p < 0 || p >= s.len() {
            0
        } else {
            (if starts(s, p) { self.cost_at(s, p) } else { 0 }) + self.need(s, p + 1)
        }
    }

    /// A bucket can hold the run from `p`, filled at once, and its bytes fit in memory.
    spec fn run_fits(&self, s: Seq<Seen>, p: int) -> bool {
        let w = self.labels.width_of(s[p].1.label_of()).size() as int;
        &&& fill_fits(span(s, p), w)
        &&& span(s, p) <= u32::MAX
        &&& span(s, p) * (4 + w) <= usize::MAX
    }

    /// Loading `s`, in order, takes `pages` and can be done: no node has a bucket a half goes
    /// to yet, every node has room for the buckets its runs make, and every run fits its bucket.
    spec fn planned(&self, s: Seq<Seen>, pages: int) -> bool {
        &&& pages == self.need(s, 0)
        &&& forall|p: int| 0 <= p < s.len() ==> !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1)
            && mark_of(&self.store, s[p].0 as int) == 0
        &&& forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, s.len() as int, m) > 0
            ==> runs_before(s, s.len() as int, m) <= room_of(self.store.record_bytes(m as int))
        &&& forall|p: int| 0 <= p < s.len() && #[trigger] starts(s, p) ==> self.run_fits(s, p)
    }

    /// The halves `es` have add, in the half of each direction, the edges they add there.
    proof fn lemma_halves_add<'a>(&self, es: Seq<Edge<'a>>, d: Direction)
        ensures
            total(self.halves_of(es), |v: Seen| gain(v, d))
                == if d == Direction::Undirected { self.added_undirected(es) } else { self.added(es) },
        decreases es.len(),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        self.lemma_added_last(es);
        if es.len() > 0 {
            let e = es.last();
            let x = self.edge_from(e);
            self.lemma_halves_add(es.drop_last(), d);
            lemma_total_append(self.halves_of(es.drop_last()), self.halves_for(e), |v: Seen| gain(v, d));
            let hs = self.halves_for(e);
            let l = e.label_of();
            Key::lemma_of(l, Direction::Outgoing);
            Key::lemma_of(l, Direction::Incoming);
            Key::lemma_of(l, Direction::Undirected);
            assert(hs.drop_last().drop_last() =~= Seq::<Seen>::empty() || hs.drop_last() =~= Seq::<Seen>::empty());
            let f = |v: Seen| gain(v, d);
            assert(total(Seq::<Seen>::empty(), f) == Multiset::<Link>::empty());
            if hs.len() == 2 {
                assert(hs.drop_last() =~= seq![hs[0]]);
                assert(seq![hs[0]].drop_last() =~= Seq::<Seen>::empty());
                assert(seq![hs[0]].last() == hs[0]);
                assert(total(seq![hs[0]], f) == total(Seq::<Seen>::empty(), f).add(f(hs[0])));
                assert(total(hs, f) == total(seq![hs[0]], f).add(f(hs[1])));
                assert(total(hs, f) =~= gain(hs[0], d).add(gain(hs[1], d)));
            } else {
                assert(hs.drop_last() =~= Seq::<Seen>::empty());
                assert(total(hs, f) == total(Seq::<Seen>::empty(), f).add(f(hs[0])));
                assert(total(hs, f) =~= gain(hs[0], d));
            }
            assert(total(self.halves_of(es), |v: Seen| gain(v, d))
                =~= if d == Direction::Undirected { self.added_undirected(es) } else { self.added(es) });
        }
    }

    /// Each undirected edge `es` add is added as often as its mirror.
    proof fn lemma_added_mirrored<'a>(&self, es: Seq<Edge<'a>>)
        ensures
            mirrored(self.added_undirected(es)),
        decreases es.len(),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        self.lemma_added_last(es);
        if es.len() > 0 {
            self.lemma_added_mirrored(es.drop_last());
            let m = self.added_undirected(es.drop_last());
            let x = self.edge_from(es.last());
            assert forall|z: Link| #[trigger] self.added_undirected(es).count(z) == self.added_undirected(es).count(mirror(z)) by {
                assert(mirror(mirror(z)) == z);
                assert(m.count(z) == m.count(mirror(z)));
                if x.0 == x.2 {
                    assert(mirror(x) == x);
                }
            }
        }
    }

    /// The graph holds what `before` did, its nodes and their labels as they were, its label
    /// table maybe grown.
    spec fn steady(&self, before: &Self) -> bool {
        &&& self.inv()
        &&& self.nodes() == before.nodes()
        &&& forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l)
        &&& self.keeps_nodes(before)
        &&& self.edges() == before.edges()
        &&& self.undirected() == before.undirected()
        &&& marks_kept(&self.store, &before.store)
        &&& self.keeps_columns(before)
    }

    /// Holding what `mid` held, which held what `before` did, the graph holds what `before` did.
    proof fn lemma_steady_trans(&self, mid: &Self, before: &Self)
        requires
            self.steady(mid),
            mid.steady(before),
        ensures
            self.steady(before),
    {
        assert forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l) by {
            assert(mid.width_of(l) == before.width_of(l));
        }
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n)
            && self.labels_of(n) == before.labels_of(n) by {
            assert(mid.state(n) == before.state(n) && mid.labels_of(n) == before.labels_of(n));
        }
        assert forall|m: int| 0 <= m < before.store.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&before.store, m)
            && tail_of(&self.store, m) == tail_of(&before.store, m) by {
            assert(mark_of(&mid.store, m) == mark_of(&before.store, m) && tail_of(&mid.store, m) == tail_of(&before.store, m));
        }
    }

    /// The halves `now`, those of `was`, right in `before`, then more right in the graph, are
    /// right in the graph: it has the nodes and label widths `before` had, and more labels placed.
    proof fn lemma_ok_kept(&self, before: &Self, was: Seq<Half>, now: Seq<Half>, n: int)
        requires
            forall|k: int| 0 <= k < was.len() ==> #[trigger] before.half_ok(was[k].seen()),
            forall|k: int| 0 <= k < was.len() ==> #[trigger] was[k].edge < n,
            was.len() <= now.len(),
            forall|k: int| 0 <= k < was.len() ==> #[trigger] now[k] == was[k],
            forall|k: int| was.len() <= k < now.len() ==> #[trigger] self.half_ok(now[k].seen()),
            forall|k: int| was.len() <= k < now.len() ==> #[trigger] now[k].edge < n,
            self.store.nodes() == before.store.nodes(),
            forall|l: Label| #[trigger] self.labels.width_of(l) == before.labels.width_of(l),
            forall|l: Label| before.labels.ready(l) ==> #[trigger] self.labels.ready(l),
        ensures
            forall|k: int| 0 <= k < now.len() ==> #[trigger] self.half_ok(now[k].seen()),
            forall|k: int| 0 <= k < now.len() ==> #[trigger] now[k].edge < n,
    {
        assert forall|k: int| 0 <= k < now.len() implies #[trigger] self.half_ok(now[k].seen()) by {
            if k < was.len() {
                assert(now[k] == was[k]);
                assert(before.half_ok(was[k].seen()));
            }
        }
        assert forall|k: int| 0 <= k < now.len() implies #[trigger] now[k].edge < n by {
            if k < was.len() {
                assert(now[k] == was[k]);
            }
        }
    }

    /// Halves right in the graph, one after the other, are right in it.
    proof fn lemma_ok_append(&self, a: Seq<Half>, b: Seq<Half>, n: int)
        requires
            forall|k: int| 0 <= k < a.len() ==> #[trigger] self.half_ok(a[k].seen()),
            forall|k: int| 0 <= k < a.len() ==> #[trigger] a[k].edge < n,
            forall|k: int| 0 <= k < b.len() ==> #[trigger] self.half_ok(b[k].seen()),
            forall|k: int| 0 <= k < b.len() ==> #[trigger] b[k].edge < n,
        ensures
            forall|k: int| 0 <= k < a.len() + b.len() ==> #[trigger] self.half_ok((a + b)[k].seen()),
            forall|k: int| 0 <= k < a.len() + b.len() ==> #[trigger] (a + b)[k].edge < n,
    {
        assert forall|k: int| 0 <= k < a.len() + b.len() implies #[trigger] self.half_ok((a + b)[k].seen())
            && (a + b)[k].edge < n by {
            if k < a.len() {
                assert((a + b)[k] == a[k]);
            } else {
                assert((a + b)[k] == b[k - a.len()]);
            }
        }
    }

    /// The halves of the first `i` edges of `es`, in front and back, with those of the edge at
    /// `i`, `f` in front and `bs` at the back, are those of the first `i + 1`.
    proof fn lemma_more_halves<'a>(&self, es: Seq<Edge<'a>>, i: int, front: (Seq<Half>, Half), back: (Seq<Half>, Seq<Half>))
        requires
            0 <= i < es.len(),
            seen_all(front.0 + back.0).to_multiset() == self.halves_of(es.take(i)).to_multiset(),
            self.halves_for(es[i]) == seq![front.1.seen()] + seen_all(back.1),
        ensures
            seen_all((front.0 + seq![front.1]) + (back.0 + back.1)).to_multiset() == self.halves_of(es.take(i + 1)).to_multiset(),
    {
        let (was, f) = front;
        let (bwas, bs) = back;
        let now = es.take(i + 1);
        assert(now.drop_last() =~= es.take(i));
        assert(now.last() == es[i]);
        self.lemma_added_last(now);
        let hs = self.halves_for(es[i]);
        let past = self.halves_of(es.take(i));
        assert(self.halves_of(now) == past + hs);
        lemma_seen_split(was + seq![f], bwas + bs);
        lemma_seen_split(was, bwas);
        lemma_seen_split(bwas, bs);
        lemma_seen_split(was, seq![f]);
        assert(seen_all(seq![f]) =~= seq![f.seen()]);
        vstd::seq_lib::lemma_multiset_commutative(seq![f.seen()], seen_all(bs));
        vstd::seq_lib::lemma_multiset_commutative(past, hs);
        let mw = seen_all(was).to_multiset();
        let mb = seen_all(bwas).to_multiset();
        let mf = seq![f.seen()].to_multiset();
        let ms = seen_all(bs).to_multiset();
        assert(past.to_multiset() == mw.add(mb));
        assert(hs.to_multiset() == mf.add(ms));
        assert(seen_all((was + seq![f]) + (bwas + bs)).to_multiset() == mw.add(mf).add(mb.add(ms)));
        assert(self.halves_of(now).to_multiset() == mw.add(mb).add(mf.add(ms)));
        assert(seen_all((was + seq![f]) + (bwas + bs)).to_multiset() =~= self.halves_of(now).to_multiset()) by {
            broadcast use vstd::multiset::group_multiset_axioms;
        }
    }

    /// The width of each label, and so the edge each adds, is the same in `other`.
    proof fn lemma_halves_same<'a>(&self, other: &Self, es: Seq<Edge<'a>>)
        requires
            forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l),
        ensures
            self.halves_of(es) == other.halves_of(es),
        decreases es.len(),
    {
        if es.len() > 0 {
            self.lemma_halves_same(other, es.drop_last());
            self.lemma_edge_from_same(other, es.last());
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Adds `edges` all at once, as [`Self::add_edges`] would, into buckets no node has yet:
    /// every bucket the edges go to is filled from its edges at once, sorted, rather than edge by
    /// edge. Nothing changes when it fails.
    ///
    /// # Errors
    ///
    /// As [`Self::add_edges`], for the edge at the error's index, and [`Error::NotEmpty`] when a
    /// node already has a bucket an edge goes to: one of its label in its direction. An error of
    /// the load as a whole, such as the memory failing to grow, has the index `edges.len()`.
    /// [`Error::TooManyEdges`], at index `u32::MAX`, when there are that many edges or more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            match r {
                Ok(()) => final(self).edges() == old(self).edges().add(old(self).added(edges@))
                    && final(self).undirected() == old(self).undirected().add(old(self).added_undirected(edges@)),
                Err(e) => e.spec_index() <= edges@.len()
                    && final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            },
    ))]
    pub(crate) fn bulk_load(&mut self, edges: &[Edge<'_>]) -> Result<(), BatchError> {
        self.load_rows(Rows::Whole(edges), Way::Fresh)
    }

    /// [`Self::bulk_load`] of the plain edges `edges`, which take less room than whole ones while
    /// the load sorts their halves.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            match r {
                Ok(()) => final(self).edges() == old(self).edges().add(old(self).added(whole_of(edges@)))
                    && final(self).undirected() == old(self).undirected(),
                Err(e) => e.spec_index() <= edges@.len()
                    && final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            },
    ))]
    pub(crate) fn load_plain(&mut self, edges: &[Plain]) -> Result<(), BatchError> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_plain_added(edges@);
        }
        self.load_rows(Rows::Plain(edges), Way::Fresh)
    }

    /// [`Self::bulk_load`] of `edges`, whole or plain, in the way `way`: [`Way::Join`] adds edges
    /// to the buckets there are too, and an error of it may name another edge than the first that
    /// fails.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            match r {
                Ok(()) => final(self).edges() == old(self).edges().add(old(self).added(edges.seq()))
                    && final(self).undirected() == old(self).undirected().add(old(self).added_undirected(edges.seq())),
                Err(e) => e.spec_index() <= edges.seq().len()
                    && final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            },
    ))]
    #[expect(
        clippy::let_and_return,
        reason = "`proof_with!` gives the counts only to a `let`"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the halves loaded are the edges"
    )]
    fn load_rows(&mut self, edges: Rows<'_>, way: Way) -> Result<(), BatchError> {
        self.stain();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = *self;
        }
        let tally = self.tally;
        let (added, count) = match edges {
            Rows::Whole(whole) => (self.added_counts(whole), whole.len()),
            Rows::Plain(plain) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_plain_added(plain@);
                    lemma_no_loops(self.added_undirected(edges.seq()));
                }
                (Some(Counts::new(wide(plain.len()), 0, 0)), plain.len())
            }
        };
        let zeros = [0; MAX_LEN];
        let origin = Source::of(edges, &zeros);
        let halves = self.halves(origin, edges)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost hs = halves@;
            let ghost g1 = *self;
            assert(forall|k: int| 0 <= k < hs.len() ==> #[trigger] g1.half_ok(hs[k].seen()) && hs[k].edge < edges.seq().len());
            assert(origin.holds(hs));
        }
        let sorted = sorted_halves(halves);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            lemma_seen_perm(sorted@, hs);
            assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] self.half_ok(sorted@[k].seen())
                && sorted@[k].edge < edges.seq().len() by {
                let j = lemma_in_perm(sorted@, hs, k);
                assert(g1.half_ok(hs[j].seen()) && hs[j].edge < edges.seq().len());
            }
            assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] sorted@[k].edge < edges.seq().len() by {
                assert(self.half_ok(sorted@[k].seen()));
            }
            assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] origin.carries(sorted@[k]) by {
                let j = lemma_in_perm(sorted@, hs, k);
                assert(origin.carries(hs[j]));
            }
        }
        if matches!(way, Way::Fresh) {
            self.plan(&sorted)?;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost grown = *self;
            assert forall|l: Label| #[trigger] self.width_of(l) == g0.width_of(l) by {
                assert(g1.width_of(l) == g0.width_of(l));
            }
            if way is Fresh {
                self.lemma_planned_kept(&grown, s);
            }
            assert(self.kept_from(&grown));
            assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] self.half_ok(sorted@[k].seen()) by {
                assert(s[k] == sorted@[k].seen());
            }
        }
        let loaded = match way {
            Way::Fresh => self.load_runs(&sorted, origin),
            Way::Join => self.join_runs(&sorted, origin),
        };
        if let Err(error) = loaded {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms;
                let none = Seq::<Seen>::empty();
                let no = edges.seq().take(0);
                assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&grown.store, &grown.labels, grown.heads@, d).add(total(none, |v: Seen| gain(v, d))) by {
                    assert(total(none, |v: Seen| gain(v, d)) == Multiset::<Link>::empty());
                }
                assert(g0.halves_of(no) =~= none);
                self.lemma_loaded(&grown, &g0, none, no);
                g0.lemma_added_same(old(self), no);
                self.lemma_census_same(&g0);
            }
            self.retally(tally);
            return Err(BatchError::new(count, error));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_loaded(&grown, &g0, s, edges.seq());
            lemma_loops_add(g0.edges(), g0.added(edges.seq()));
            lemma_loops_add(g0.undirected(), g0.added_undirected(edges.seq()));
            g0.lemma_added_same(old(self), edges.seq());
            self.lemma_census_same(&g0);
        }
        let grown = match added {
            Some(by) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(g0.counts()));
                let grown = tally.grown(by);
                grown
            }
            None => Tally::Unknown,
        };
        self.retally(grown);
        Ok(())
    }

    /// Makes sure the label table has a place for `label`, as it has for the label numbered
    /// `reached`, if any, so that a run of edges of one label looks for its place once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            *old(reached) matches Some(id) ==> forall|l: Label| #[trigger] l.number() == id ==> old(self).labels.ready(l),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).steady(old(self)),
            final(self).store.nodes() == old(self).store.nodes(),
            forall|l: Label| #[trigger] final(self).labels.width_of(l) == old(self).labels.width_of(l),
            forall|l: Label| old(self).labels.ready(l) ==> #[trigger] final(self).labels.ready(l),
            *final(reached) matches Some(id) ==> forall|l: Label| #[trigger] l.number() == id ==> final(self).labels.ready(l),
            r is Ok ==> final(self).labels.ready(label),
    ))]
    fn ready_once(&mut self, label: Label, reached: &mut Option<u16>) -> Result<(), Error> {
        if *reached == Some(label.id()) {
            return Ok(());
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        let reach = self.reach(label);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|m: int| 0 <= m < old(self).store.nodes() implies #[trigger] mark_of(&self.store, m)
                == mark_of(&old(self).store, m) && tail_of(&self.store, m) == tail_of(&old(self).store, m) by {
                assert(self.store.record_bytes(m) == mid.store.record_bytes(m));
            }
        }
        reach?;
        *reached = Some(label.id());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|l: Label| #[trigger] l.number() == label.number() implies self.labels.ready(l) by {
                Label::lemma_numbered(l, label);
            }
        }
        Ok(())
    }

    /// The halves of the edges of `origin`, each edge checked as adding it would: its ends live
    /// nodes, its value as wide as its label's, and a place in the label table for its label.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            origin.zeroed(),
            origin.rows() == edges.seq(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            marks_kept(&final(self).store, &old(self).store),
            match r {
                Ok(hs) => seen_all(hs@).to_multiset() == old(self).halves_of(origin.rows()).to_multiset()
                    && (forall|k: int| 0 <= k < hs@.len() ==> #[trigger] final(self).half_ok(hs@[k].seen()))
                    && forall|k: int| 0 <= k < hs@.len() ==> #[trigger] hs@[k].edge < origin.rows().len()
                    && origin.holds(hs@),
                Err(e) => e.spec_index() < origin.rows().len(),
            },
    ))]
    fn halves(&mut self, origin: Source<'_>, edges: Rows<'_>) -> Result<Vec<Half>, BatchError> {
        let (mut halves, mut backs) = self.halves_apart(origin, edges)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost fronts = halves@;
            let ghost rest = backs@;
            lemma_seen_split(fronts, rest);
        }
        halves.append(&mut backs);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(halves@ =~= fronts + rest);
            assert forall|k: int| 0 <= k < halves@.len() implies #[trigger] origin.carries(halves@[k]) by {
                if k < fronts.len() {
                    assert(halves@[k] == fronts[k]);
                } else {
                    assert(halves@[k] == rest[k - fronts.len()]);
                }
            }
            self.lemma_ok_append(fronts, rest, origin.rows().len() as int);
        }
        Ok(halves)
    }

    /// The halves of the edges of `origin`, each edge checked as adding it would: those kept at
    /// each edge's source, then those kept at its target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            origin.zeroed(),
            origin.rows() == edges.seq(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).steady(old(self)),
            match r {
                Ok((hs, bs)) => seen_all(hs@ + bs@).to_multiset() == old(self).halves_of(origin.rows()).to_multiset()
                    && (forall|k: int| 0 <= k < hs@.len() ==> #[trigger] final(self).half_ok(hs@[k].seen()))
                    && (forall|k: int| 0 <= k < bs@.len() ==> #[trigger] final(self).half_ok(bs@[k].seen()))
                    && (forall|k: int| 0 <= k < hs@.len() ==> #[trigger] hs@[k].edge < origin.rows().len())
                    && (forall|k: int| 0 <= k < bs@.len() ==> #[trigger] bs@[k].edge < origin.rows().len())
                    && origin.holds(hs@) && origin.holds(bs@),
                Err(e) => e.spec_index() < origin.rows().len(),
            },
    ))]
    fn halves_apart(
        &mut self,
        origin: Source<'_>,
        edges: Rows<'_>,
    ) -> Result<(Vec<Half>, Vec<Half>), BatchError> {
        match edges {
            Rows::Whole(whole) => {
                let mut halves: Vec<Half> = Vec::with_capacity(whole.len().saturating_mul(2));
                let mut backs: Vec<Half> = Vec::with_capacity(whole.len());
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(origin.rows().take(0).len() == 0);
                    assert(seen_all(halves@ + backs@) =~= Seq::<Seen>::empty());
                    assert(whole@ =~= origin.rows().subrange(0, whole@.len() as int));
                }
                self.halves_more(origin, whole, (0, 0), &mut halves, &mut backs)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(origin.rows().take(whole@.len() as int) =~= origin.rows());
                }
                Ok((halves, backs))
            }
            Rows::Plain(plain) => self.halves_plain(origin, plain),
        }
    }

    /// The halves of the plain edges `plain`, the edges of `origin`, as [`Self::halves_apart`]
    /// gives them: taken a few edges at a time, made whole for the while.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            origin.zeroed(),
            origin.rows() == whole_of(plain@),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).steady(old(self)),
            match r {
                Ok((hs, bs)) => seen_all(hs@ + bs@).to_multiset() == old(self).halves_of(origin.rows()).to_multiset()
                    && (forall|k: int| 0 <= k < hs@.len() ==> #[trigger] final(self).half_ok(hs@[k].seen()))
                    && (forall|k: int| 0 <= k < bs@.len() ==> #[trigger] final(self).half_ok(bs@[k].seen()))
                    && (forall|k: int| 0 <= k < hs@.len() ==> #[trigger] hs@[k].edge < origin.rows().len())
                    && (forall|k: int| 0 <= k < bs@.len() ==> #[trigger] bs@[k].edge < origin.rows().len())
                    && origin.holds(hs@) && origin.holds(bs@),
                Err(e) => e.spec_index() < origin.rows().len(),
            },
    ))]
    fn halves_plain(
        &mut self,
        origin: Source<'_>,
        plain: &[Plain],
    ) -> Result<(Vec<Half>, Vec<Half>), BatchError> {
        let mut halves: Vec<Half> = Vec::with_capacity(plain.len().saturating_mul(2));
        let mut backs: Vec<Half> = Vec::with_capacity(plain.len());
        let mut chunk: Vec<Edge<'_>> = Vec::new();
        let mut done: usize = 0;
        let mut number: u32 = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(origin.rows().take(0).len() == 0);
            assert(seen_all(halves@ + backs@) =~= Seq::<Seen>::empty());
            assert(self.steady(old(self))) by {
                self.lemma_census_same(old(self));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                done <= plain@.len(),
                number == done,
                origin.zeroed(),
                origin.rows() == whole_of(plain@),
                origin.holds(halves@),
                origin.holds(backs@),
                self.steady(old(self)),
                seen_all(halves@ + backs@).to_multiset() == old(self).halves_of(origin.rows().take(done as int)).to_multiset(),
                forall|k: int| 0 <= k < halves@.len() ==> #[trigger] self.half_ok(halves@[k].seen()),
                forall|k: int| 0 <= k < halves@.len() ==> #[trigger] halves@[k].edge < origin.rows().len(),
                forall|k: int| 0 <= k < backs@.len() ==> #[trigger] self.half_ok(backs@[k].seen()),
                forall|k: int| 0 <= k < backs@.len() ==> #[trigger] backs@[k].edge < origin.rows().len(),
            decreases plain@.len() - done,
        ))]
        while done < plain.len() {
            plain::whole_into(plain, done, &mut chunk);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                before.lemma_halves_same(old(self), origin.rows().take(done as int));
            }
            number = self.halves_more(
                origin,
                chunk.as_slice(),
                (done, number),
                &mut halves,
                &mut backs,
            )?;
            #[cfg(verus_keep_ghost)]
            proof! {
                before.lemma_halves_same(old(self), origin.rows().take(done + chunk@.len()));
                self.lemma_steady_trans(&before, old(self));
            }
            done += chunk.len();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(origin.rows().take(done as int) =~= origin.rows());
        }
        Ok((halves, backs))
    }

    /// Adds to `halves` and `backs` the halves of the edges `chunk`, those of `origin` from
    /// the one at `at.0` on, which is also its number `at.1`: each edge checked as adding it
    /// would. Returns the number of the edge after them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            origin.zeroed(),
            at.0 == at.1,
            at.0 + chunk@.len() <= origin.rows().len(),
            chunk@ == origin.rows().subrange(at.0 as int, at.0 + chunk@.len()),
            origin.holds(old(halves)@),
            origin.holds(old(backs)@),
            seen_all(old(halves)@ + old(backs)@).to_multiset()
                == old(self).halves_of(origin.rows().take(at.0 as int)).to_multiset(),
            forall|k: int| 0 <= k < old(halves)@.len() ==> #[trigger] old(self).half_ok(old(halves)@[k].seen()),
            forall|k: int| 0 <= k < old(halves)@.len() ==> #[trigger] old(halves)@[k].edge < origin.rows().len(),
            forall|k: int| 0 <= k < old(backs)@.len() ==> #[trigger] old(self).half_ok(old(backs)@[k].seen()),
            forall|k: int| 0 <= k < old(backs)@.len() ==> #[trigger] old(backs)@[k].edge < origin.rows().len(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).steady(old(self)),
            match r {
                Ok(next) => next == at.0 + chunk@.len()
                    && seen_all(final(halves)@ + final(backs)@).to_multiset()
                        == old(self).halves_of(origin.rows().take(at.0 + chunk@.len())).to_multiset()
                    && (forall|k: int| 0 <= k < final(halves)@.len() ==> #[trigger] final(self).half_ok(final(halves)@[k].seen()))
                    && (forall|k: int| 0 <= k < final(backs)@.len() ==> #[trigger] final(self).half_ok(final(backs)@[k].seen()))
                    && (forall|k: int| 0 <= k < final(halves)@.len() ==> #[trigger] final(halves)@[k].edge < origin.rows().len())
                    && (forall|k: int| 0 <= k < final(backs)@.len() ==> #[trigger] final(backs)@[k].edge < origin.rows().len())
                    && origin.holds(final(halves)@) && origin.holds(final(backs)@),
                Err(e) => e.spec_index() < origin.rows().len(),
            },
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[expect(
        clippy::inline_always,
        reason = "one loop for both callers, in each as if written there: a call here costs the \
                  Internet Computer a few instructions an edge"
    )]
    #[inline(always)]
    fn halves_more(
        &mut self,
        origin: Source<'_>,
        chunk: &[Edge<'_>],
        at: (usize, u32),
        halves: &mut Vec<Half>,
        backs: &mut Vec<Half>,
    ) -> Result<u32, BatchError> {
        let zeros = origin.zeros;
        let (base, mut number) = at;
        let mut reached: Option<u16> = None;
        let mut i: usize = 0;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost all = origin.rows();
            assert(self.steady(old(self))) by {
                self.lemma_census_same(old(self));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= chunk@.len(),
                number == base + i,
                base + chunk@.len() <= all.len(),
                all == origin.rows(),
                chunk@ == all.subrange(base as int, base + chunk@.len()),
                origin.zeroed(),
                zeros == origin.zeros,
                origin.holds(halves@),
                origin.holds(backs@),
                self.steady(old(self)),
                reached matches Some(id) ==> forall|l: Label| #[trigger] l.number() == id ==> self.labels.ready(l),
                seen_all(halves@ + backs@).to_multiset() == old(self).halves_of(all.take(base + i)).to_multiset(),
                forall|k: int| 0 <= k < halves@.len() ==> #[trigger] self.half_ok(halves@[k].seen()),
                forall|k: int| 0 <= k < halves@.len() ==> #[trigger] halves@[k].edge < all.len(),
                forall|k: int| 0 <= k < backs@.len() ==> #[trigger] self.half_ok(backs@[k].seen()),
                forall|k: int| 0 <= k < backs@.len() ==> #[trigger] backs@[k].edge < all.len(),
            decreases chunk@.len() - i,
        ))]
        while i < chunk.len() {
            let edge = &chunk[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(*edge == all[base + i]);
            }
            if number == u32::MAX {
                return Err(BatchError::new(base + i, Error::TooManyEdges));
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost was = halves@;
                let ghost bwas = backs@;
            }
            let _value = match self.check_edge(edge, zeros) {
                Ok(v) => v,
                Err(error) => return Err(BatchError::new(base + i, error)),
            };
            if let Err(error) = self.ready_once(edge.label(), &mut reached) {
                return Err(BatchError::new(base + i, error));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_steady_trans(&before, old(self));
            }
            let source = edge.source().id();
            let target = edge.target().id();
            let label = edge.label();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.labels.ready(label));
                assert forall|d: Direction| #[trigger] self.half_ok((source, Key::of(label, d), target, _value@))
                    && self.half_ok((target, Key::of(label, d), source, _value@)) by {
                    Key::lemma_of(label, d);
                }
            }
            let (front, back) = sides(edge.kind());
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(_value@));
            let at_source = Half::new(source, Key::new(label, front), target, number);
            halves.push(at_source);
            if source != target || !matches!(front, Direction::Undirected) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(_value@));
                let at_target = Half::new(target, Key::new(label, back), source, number);
                backs.push(at_target);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                before.lemma_edge_from_same(old(self), *edge);
                let bs = backs@.subrange(bwas.len() as int, backs@.len() as int);
                let f = halves@.last();
                before.lemma_edge_value(*edge);
                lemma_holds_more(origin, was, halves@);
                lemma_holds_more(origin, bwas, backs@);
                assert(halves@ =~= was + seq![f]);
                assert(backs@ =~= bwas + bs);
                assert(old(self).halves_for(all[base + i]) =~= seq![f.seen()] + seen_all(bs));
                old(self).lemma_more_halves(all, base + i, (was, f), (bwas, bs));
                self.lemma_ok_kept(&before, was, halves@, all.len() as int);
                self.lemma_ok_kept(&before, bwas, backs@, all.len() as int);
            }
            i += 1;
            number += 1;
        }
        Ok(number)
    }

    /// The value `edge` carries, having checked that it can be added: its ends are nodes and its
    /// value is as wide as its label's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|i: int| 0 <= i < 32 ==> zeros@[i] == 0u8,
        ensures
            r matches Ok(v) ==> {
                &&& v@ == self.edge_from(*edge).3
                &&& v@.len() == self.labels.width_of(edge.label_of()).size()
                &&& edge.source_of().number() < self.store.nodes()
                &&& edge.target_of().number() < self.store.nodes()
            },
    ))]
    fn check_edge<'a>(&self, edge: &Edge<'a>, zeros: &'a [u8; MAX_LEN]) -> Result<&'a [u8], Error> {
        let label = edge.label();
        let value = self.value_for(edge, zeros)?;
        if value.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        let nodes = self.store.node_count();
        if u64::from(edge.source().id()) >= nodes || u64::from(edge.target().id()) >= nodes {
            return Err(Error::UnknownNode);
        }
        Ok(value)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Checks that node `node` can take a bucket of `key`, its `count`th: it is live, lacks one
    /// of `key` and has room for `count` buckets.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `node` is not a node, [`Error::Deleted`] or
    /// [`Error::Deleting`] when it is not live, [`Error::NotEmpty`] when it has a bucket of `key`,
    /// and [`Error::TooManyKeys`] when it has no room.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
        ensures
            r is Ok ==> {
                &&& !has_key(self.heads@, node as int, key)
                &&& mark_of(&self.store, node as int) == 0
                &&& count <= room_of(self.store.record_bytes(node as int))
            },
    ))]
    fn node_takes(&self, node: u32, key: Key, count: usize) -> Result<(), Error> {
        let Some(record) = Record::read(&self.store, node) else {
            return Err(Error::UnknownNode);
        };
        if record.mark() != 0 {
            return Err(Self::refused(record.mark()));
        }
        if self.find_key(&record, key).is_some() {
            return Err(Error::NotEmpty);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            record.lemma_room(&self.store);
            record.lemma_mark(&self.store);
        }
        if record.has_room_for(count) {
            Ok(())
        } else {
            Err(Error::TooManyKeys)
        }
    }

    /// Checks that the run of halves of `sorted` from `run.0` to `run.1`, the `count`th of its
    /// node, can be loaded: the node is live, lacks the run's bucket and has room for `count`
    /// buckets, and a bucket filled at once holds the run. Returns the pages filling it takes.
    ///
    /// # Errors
    ///
    /// For the edge of the run's first half, as [`Self::plan`] says.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
            run.0 < run.1 <= sorted@.len(),
            self.half_ok(sorted@[run.0 as int].seen()),
        ensures
            match r {
                Ok(fill) => {
                    let (n, key) = (sorted@[run.0 as int].node as int, sorted@[run.0 as int].key);
                    let w = self.labels.width_of(key.label_of()).size() as int;
                    &&& !has_key(self.heads@, n, key)
                    &&& mark_of(&self.store, n) == 0
                    &&& count <= room_of(self.store.record_bytes(n))
                    &&& fill_fits(run.1 - run.0, w)
                    &&& fill == fill_cost(run.1 - run.0, w)
                    &&& run.1 - run.0 <= u32::MAX
                    &&& (run.1 - run.0) * (4 + w) <= usize::MAX
                },
                Err(e) => e.spec_index() == sorted@[run.0 as int].edge,
            },
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn check_run(
        &self,
        sorted: &[Half],
        run: (usize, usize),
        count: usize,
    ) -> Result<u64, BatchError> {
        let first = sorted[run.0];
        if let Err(error) = self.node_takes(first.node, first.key, count) {
            return Err(BatchError::new(first.index(), error));
        }
        let width = self.labels.width(first.label()).len();
        let Some(fill) = fill_for(run.1 - run.0, width) else {
            return Err(BatchError::new(first.index(), Error::BucketFull));
        };
        Ok(fill)
    }

    /// The pages loading `sorted` takes, having checked that it can be loaded: no node has a
    /// bucket a half goes to yet, every node has room for the buckets its runs make, and every
    /// run fits a bucket filled at once.
    ///
    /// # Errors
    ///
    /// [`Error::NotEmpty`], [`Error::TooManyKeys`] or [`Error::BucketFull`] for the edge of the
    /// first half of a run that cannot be loaded, [`Error::AddressSpaceExhausted`] when the pages
    /// are too many to count.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(&self.store, &self.labels, self.heads@),
            in_order(seen_all(sorted@)),
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] self.half_ok(sorted@[k].seen()),
        ensures
            match r {
                Ok(p) => self.planned(seen_all(sorted@), p as int),
                Err(e) => exists|k: int| 0 <= k < sorted@.len() && e.spec_index() == #[trigger] sorted@[k].edge,
            },
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves the indices in bounds"
    )]
    fn plan(&self, sorted: &[Half]) -> Result<u64, BatchError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost len = s.len() as int;
        }
        let mut at: usize = 0;
        let mut pages: u64 = 0;
        let mut count: usize = 0;
        // Bound: slice: `at` walks `sorted`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                sound(&self.store, &self.labels, self.heads@),
                in_order(s),
                s == seen_all(sorted@),
                len == sorted@.len(),
                forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] self.half_ok(sorted@[k].seen()),
                0 <= at <= len,
                at == len || starts(s, at as int),
                at > 0 ==> count == runs_before(s, at as int, s[at - 1].0),
                count <= at,
                pages + self.need(s, at as int) == self.need(s, 0),
                forall|p: int| 0 <= p < at ==> !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1)
                    && mark_of(&self.store, s[p].0 as int) == 0,
                forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, at as int, m) > 0
                    ==> runs_before(s, at as int, m) <= room_of(self.store.record_bytes(m as int)),
                forall|p: int| 0 <= p < at && #[trigger] starts(s, p) ==> self.run_fits(s, p),
            decreases len - at,
        ))]
        while at < sorted.len() {
            let first = sorted[at];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(first.edge == sorted@[at as int].edge);
            }
            let end = run_end(sorted, at);
            let after_same = at > 0 && sorted[at - 1].node == first.node;
            count = if after_same { count + 1 } else { 1 };
            let fill = self.check_run(sorted, (at, end), count)?;
            let Some(more) = pages.checked_add(fill) else {
                return Err(BatchError::new(first.index(), Error::AddressSpaceExhausted));
            };
            let Some(next) = more.checked_add(3) else {
                return Err(BatchError::new(first.index(), Error::AddressSpaceExhausted));
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let n0 = s[at as int].0;
                assert(s[at as int] == first.seen());
                lemma_run(s, at as int, end as int);
                self.lemma_need_run(s, at as int, end as int);
                if after_same {
                    assert(s[at - 1].0 == n0);
                } else if at > 0 {
                    assert forall|i: int| 0 <= i < at implies #[trigger] s[i].0 != n0 by {
                        assert(sorts_before(s[i], s[at - 1]));
                        assert(sorts_before(s[at - 1], s[at as int]));
                    }
                    lemma_runs_none(s, at as int, n0);
                } else {
                    lemma_runs_none(s, 0, n0);
                }
                assert forall|p: int| 0 <= p < end implies !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1)
                    && mark_of(&self.store, s[p].0 as int) == 0 by {
                    if p >= at {
                        assert(alike(s[p], s[at as int]));
                    }
                }
                assert forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, end as int, m) > 0
                    implies runs_before(s, end as int, m) <= room_of(self.store.record_bytes(m as int)) by {
                    if m != n0 {
                        assert(runs_before(s, at as int, m) == runs_before(s, end as int, m));
                    }
                }
                assert(s[end - 1].0 == n0) by {
                    assert(alike(s[end - 1], s[at as int]));
                }
                assert forall|p: int| 0 <= p < end && #[trigger] starts(s, p) implies self.run_fits(s, p) by {
                    if p >= at {
                        if p > at {
                            assert(alike(s[p - 1], s[at as int]) && alike(s[p], s[at as int]));
                        }
                        assert(p == at);
                    }
                }
            }
            pages = next;
            at = end;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.need(s, len) == 0);
        }
        Ok(pages)
    }
}

/// The directions of the buckets an edge of `kind` goes in: its source's, then its target's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == if kind == Direction::Undirected {
            (Direction::Undirected, Direction::Undirected)
        } else {
            (Direction::Outgoing, Direction::Incoming)
        },
))]
const fn sides(kind: Direction) -> (Direction, Direction) {
    match kind {
        Direction::Undirected => (Direction::Undirected, Direction::Undirected),
        Direction::Outgoing | Direction::Incoming => (Direction::Outgoing, Direction::Incoming),
    }
}

/// The pages filling a bucket at once with `count` edges of `width` bytes takes, if a bucket
/// filled at once holds them and their bytes fit in memory.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        width <= MAX_WIDTH,
    ensures
        r matches Some(p) ==> fill_fits(count as int, width as int) && p == fill_cost(count as int, width as int)
            && count <= u32::MAX && count * (4 + width) <= usize::MAX,
))]
fn fill_for(count: usize, width: usize) -> Option<u64> {
    let Ok(n) = u32::try_from(count) else {
        return None;
    };
    count.checked_mul(4 + width)?;
    fill_pages(n, width)
}

/// Where the run of halves of `sorted` from `at`, all to one bucket, ends.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at < sorted@.len(),
    ensures
        at < r <= sorted@.len(),
        forall|q: int| at <= q < r ==> alike(#[trigger] seen_all(sorted@)[q], seen_all(sorted@)[at as int]),
        r == sorted@.len() || !alike(seen_all(sorted@)[r - 1], seen_all(sorted@)[r as int]),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
#[inline]
fn run_end(sorted: &[Half], at: usize) -> usize {
    let node = sorted[at].node;
    let key = rank(sorted[at].key);
    let mut end = at + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < end <= sorted@.len(),
            node == sorted@[at as int].node,
            key == rank_of(sorted@[at as int].key),
            forall|q: int| at <= q < end ==> alike(#[trigger] seen_all(sorted@)[q], seen_all(sorted@)[at as int]),
        decreases sorted@.len() - end,
    ))]
    while end < sorted.len() && sorted[end].node == node && rank(sorted[end].key) == key {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_rank_unique(sorted@[end as int].key, sorted@[at as int].key);
        }
        end += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if end < sorted@.len() {
            let a = seen_all(sorted@)[at as int];
            let b = seen_all(sorted@)[end as int];
            assert(alike(seen_all(sorted@)[end - 1], a));
            if alike(seen_all(sorted@)[end - 1], b) {
                assert(b.1 == a.1);
            }
        }
    }
    end
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// The graph's store and labels hold what they did in `before` and the buckets made since:
    /// the label table, the node marks, the label lists and the scratch as they were or grown.
    spec fn kept_from(&self, before: &Self) -> bool {
        &&& sound(&self.store, &self.labels, self.heads@)
        &&& labeled(&self.labels, self.heads@)
        &&& self.labels.wf()
        &&& self.labels.at(self.store.id())
        &&& self.scratch.ready()
        &&& self.spills == before.spills
        &&& self.postings == before.postings
        &&& self.columns == before.columns
        &&& self.store.id() == before.store.id()
        &&& self.store.nodes() == before.store.nodes()
        &&& forall|l: Label| #[trigger] self.labels.width_of(l) == before.labels.width_of(l)
        &&& forall|l: Label| before.labels.ready(l) ==> #[trigger] self.labels.ready(l)
        &&& marks_kept(&self.store, &before.store)
    }

    /// A run takes no pages fewer than none, nor do the runs from `p` on.
    proof fn lemma_need_nonneg(&self, s: Seq<Seen>, p: int)
        requires
            0 <= p,
        ensures
            self.need(s, p) >= 0,
        decreases s.len() - p,
    {
        if p < s.len() {
            self.labels.lemma_narrow(s[p].1.label_of());
            lemma_span_pos(s, p);
            lemma_fill_cost(span(s, p), self.labels.width_of(s[p].1.label_of()).size() as int);
            self.lemma_need_nonneg(s, p + 1);
        }
    }

    /// No starts between the start of the run at `at` and its end `e`: the runs from `at` take
    /// what it takes and what the runs from `e` take.
    proof fn lemma_need_run(&self, s: Seq<Seen>, at: int, e: int)
        requires
            0 <= at < e <= s.len(),
            forall|q: int| at <= q < e ==> alike(#[trigger] s[q], s[at]),
            starts(s, at),
        ensures
            self.need(s, at) == self.cost_at(s, at) + self.need(s, e),
    {
        self.lemma_need_flat(s, at, e, at + 1);
    }

    /// No run starts from `q` to `e`, so the runs from `q` take what those from `e` do.
    proof fn lemma_need_flat(&self, s: Seq<Seen>, at: int, e: int, q: int)
        requires
            0 <= at < q <= e <= s.len(),
            forall|p: int| at <= p < e ==> alike(#[trigger] s[p], s[at]),
        ensures
            self.need(s, q) == self.need(s, e),
        decreases e - q,
    {
        if q < e {
            assert(alike(s[q - 1], s[at]) && alike(s[q], s[at]));
            self.lemma_need_flat(s, at, e, q + 1);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Loads `sorted`, which [`Self::plan`] planned, run by run, growing the memory before each
    /// run by what it may take. When the memory cannot grow, the runs loaded so far are taken
    /// out again and the halves are as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            origin.holds(sorted@),
            old(self).kept_from(old(self)),
            in_order(seen_all(sorted@)),
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] old(self).half_ok(sorted@[k].seen()),
            old(self).planned(seen_all(sorted@), old(self).need(seen_all(sorted@), 0)),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).kept_from(old(self)),
            r is Ok ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d).add(total(seen_all(sorted@), |v: Seen| gain(v, d))),
            r is Err ==> forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d),
    ))]
    fn load_runs(&mut self, sorted: &[Half], origin: Source<'_>) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost len = s.len() as int;
            let ghost g0 = *self;
            assert(forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(0), |v: Seen| gain(v, d))));
        }
        let (mut targets, mut values): (Vec<u8>, Vec<u8>) = (Vec::new(), Vec::new());
        let mut side = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut at: usize = 0;
        // Bound: slice: `at` walks `sorted`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s == seen_all(sorted@),
                origin.holds(sorted@),
                len == sorted@.len(),
                in_order(s),
                g0.kept_from(&g0),
                g0 == *old(self),
                forall|k: int| 0 <= k < len ==> #[trigger] g0.half_ok(sorted@[k].seen()),
                g0.planned(s, g0.need(s, 0)),
                self.kept_from(&g0),
                0 <= at <= len,
                at == len || starts(s, at as int),
                self.loaded_to(&g0, sorted@, at as int),
            decreases len - at,
        ))]
        while at < sorted.len() {
            let room = (&mut side.0, &mut side.1, &mut side.2, &mut side.3);
            let end = run_end(sorted, at);
            if node::leads(sorted, (at, end)) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(g0));
                let whole = self.load_bare(sorted, (at, end), room, origin);
                if let Some(next) = whole? {
                    at = next;
                    continue;
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost pre = *self;
                lemma_run(s, at as int, end as int);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(g0));
            let grown = self.grow_or_undo(sorted, (at, end), origin);
            grown?;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, len, m) - runs_before(s, at as int, m) > 0
                    implies runs_before(s, len, m) - runs_before(s, at as int, m) <= room_of(self.store.record_bytes(m as int)) by {
                    assert(self.store.record_bytes(m as int) == pre.store.record_bytes(m as int));
                }
                let ghost before = *self;
                let ghost n0 = s[at as int].0;
                g0.lemma_need_run(s, at as int, end as int);
                g0.lemma_need_nonneg(s, end as int);
                lemma_runs_rise(s, end as int, len, n0);
                assert(g0.half_ok(sorted@[at as int].seen()));
                assert forall|q: int| at <= q < end implies (#[trigger] s[q]).3.len()
                    == self.labels.width_of(s[at as int].1.label_of()).size() by {
                    assert(g0.half_ok(sorted@[q].seen()));
                    assert(alike(s[q], s[at as int]));
                }
                assert forall|a: int, b: int| at <= a <= b < end implies (#[trigger] s[a]).2 <= (#[trigger] s[b]).2 by {
                    assert(sorts_before(s[a], s[b]));
                    assert(alike(s[a], s[at as int]) && alike(s[b], s[at as int]));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(g0));
            self.fill_run(sorted, (at, end), (&mut targets, &mut values), origin);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(end as int), |v: Seen| gain(v, d))) by {
                    lemma_total_append(s.take(at as int), s.subrange(at as int, end as int), |v: Seen| gain(v, d));
                    assert(s.take(at as int) + s.subrange(at as int, end as int) =~= s.take(end as int));
                    broadcast use vstd::multiset::group_multiset_axioms;
                    assert(half(&self.store, &self.labels, self.heads@, d)
                        =~= half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(end as int), |v: Seen| gain(v, d))));
                }
                assert forall|p: int| end <= p < len implies !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1) by {
                    lemma_apart(s, at as int, end as int, p);
                    assert(alike(s[end - 1], s[at as int]));
                    assert(!has_key(before.heads@, s[p].0 as int, s[p].1));
                }
                assert forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, len, m) - runs_before(s, end as int, m) > 0
                    implies runs_before(s, len, m) - runs_before(s, end as int, m) <= room_of(self.store.record_bytes(m as int)) by {
                    assert(runs_before(s, len, m) - runs_before(s, at as int, m) <= room_of(before.store.record_bytes(m as int)));
                }
            }
            at = end;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(s.take(len) =~= s);
        }
        Ok(())
    }
}
