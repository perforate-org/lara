//! [`Graph::bulk_load`]: many edges into buckets no node has yet, each bucket filled at once
//! from its edges, sorted, rather than edge by edge.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::batch::lemma_grown;
#[cfg(verus_keep_ghost)]
use super::model::Edge as Link;
#[cfg(verus_keep_ghost)]
use super::model::*;
use crate::bucket::fill_pages;
#[cfg(verus_keep_ghost)]
use crate::bucket::{fill_cost, fill_fits, lemma_fill_cost, pairs, sorted};
#[cfg(verus_keep_ghost)]
use crate::edge::NodeId;
use crate::edge::{Direction, Edge, Key, Label};
use crate::error::{BatchError, Error};
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::record::{Record, rank};
#[cfg(verus_keep_ghost)]
use crate::record::{lemma_rank_unique, made_as, places, rank_of, room_of};
use crate::store::MAX_PAGES;

#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u32, u32_of};
use alloc::vec::Vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod loaded;
#[cfg(verus_keep_ghost)]
mod order;
mod run;
#[cfg(verus_keep_ghost)]
mod total;
#[cfg(verus_keep_ghost)]
use order::*;
#[cfg(verus_keep_ghost)]
use total::*;

/// One end's half of an edge to load: kept at `node` in its bucket of `key`, naming `other`,
/// the edge's other end, and carrying `value`; `edge` is the edge's index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Half<'a> {
    node: u32,
    key: Key,
    other: u32,
    value: &'a [u8],
    edge: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Half<'a> {
    /// The half kept at `node` in its bucket of `key`, naming `other` and carrying `value`, of
    /// the edge at `edge`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.node == node && r.key == key && r.other == other && r.value == value && r.edge == edge,
    ))]
    const fn new(node: u32, key: Key, other: u32, value: &'a [u8], edge: usize) -> Self {
        Self {
            node,
            key,
            other,
            value,
            edge,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Half<'_> {
    /// The half, for the proofs.
    spec fn seen(self) -> Seen {
        (self.node, self.key, self.other, self.value@)
    }
}

/// The halves, for the proofs.
spec fn seen_all<'a>(hs: Seq<Half<'a>>) -> Seq<Seen> {
    Seq::new(hs.len(), |k: int| hs[k].seen())
}

/// Halves the same but for their order are seen the same but for their order.
proof fn lemma_seen_perm<'a>(a: Seq<Half<'a>>, b: Seq<Half<'a>>)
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
proof fn lemma_in_perm<'a>(a: Seq<Half<'a>>, b: Seq<Half<'a>>, k: int) -> (j: int)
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
proof fn lemma_seen_split<'a>(a: Seq<Half<'a>>, b: Seq<Half<'a>>)
    ensures
        seen_all(a + b) == seen_all(a) + seen_all(b),
        seen_all(a + b).to_multiset() == seen_all(a).to_multiset().add(seen_all(b).to_multiset()),
{
    assert(seen_all(a + b) =~= seen_all(a) + seen_all(b));
    vstd::seq_lib::lemma_multiset_commutative(seen_all(a), seen_all(b));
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
            seq![(s, Key::of(l, Direction::Out), t, v), (t, Key::of(l, Direction::In), s, v)]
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
        2 + fill_cost(span(s, p), self.labels.width_of(s[p].1.label_of()).size() as int)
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
            Key::lemma_of(l, Direction::Out);
            Key::lemma_of(l, Direction::In);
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
    proof fn lemma_ok_kept<'a>(&self, before: &Self, was: Seq<Half<'a>>, now: Seq<Half<'a>>, n: int)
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
    proof fn lemma_ok_append<'a>(&self, a: Seq<Half<'a>>, b: Seq<Half<'a>>, n: int)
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
    proof fn lemma_more_halves<'a>(&self, es: Seq<Edge<'a>>, i: int, front: (Seq<Half<'a>>, Half<'a>), back: (Seq<Half<'a>>, Seq<Half<'a>>))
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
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
    pub fn bulk_load(&mut self, edges: &[Edge<'_>]) -> Result<(), BatchError> {
        let zeros = [0; 16];
        let halves = self.halves(edges, &zeros)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost hs = halves@;
            let ghost g1 = *self;
            assert(forall|k: int| 0 <= k < hs.len() ==> #[trigger] g1.half_ok(hs[k].seen()) && hs[k].edge < edges@.len());
        }
        let sorted = sorted_halves(halves);
        let Some(sorted) = sorted else {
            return Err(BatchError::new(edges.len(), Error::Corrupt));
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            lemma_seen_perm(sorted@, hs);
            assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] self.half_ok(sorted@[k].seen())
                && sorted@[k].edge < edges@.len() by {
                let j = lemma_in_perm(sorted@, hs, k);
                assert(g1.half_ok(hs[j].seen()) && hs[j].edge < edges@.len());
            }
            assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] sorted@[k].edge < edges@.len() by {
                assert(self.half_ok(sorted@[k].seen()));
            }
        }
        let pages = self.plan(&sorted)?;
        if pages > MAX_PAGES {
            return Err(BatchError::new(edges.len(), Error::AddressSpaceExhausted));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        let ensured = self.store.ensure(pages);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_grown(&self.store, &before.store, &self.labels, self.heads@);
            lemma_rise_same(&self.store, &before.store, self.spills@, &self.postings);
            let ghost wo = half(&before.store, &before.labels, before.heads@, Direction::Out);
            lemma_ends_same(wo);
            lemma_alive(&self.store, &before.store, &self.labels, self.heads@, wo);
            lemma_undirected_kept(&self.store, &before.store, half(&before.store, &before.labels, before.heads@, Direction::Undirected));
            assert forall|n: NodeId| n.number() < old(self).nodes() implies #[trigger] self.state(n) == old(self).state(n)
                && self.labels_of(n) == old(self).labels_of(n) by {
                assert(self.store.record_bytes(n.number() as int) == before.store.record_bytes(n.number() as int));
                assert(before.state(n) == old(self).state(n) && before.labels_of(n) == old(self).labels_of(n));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l) by {
                assert(g1.width_of(l) == old(self).width_of(l));
            }
        }
        if let Err(error) = ensured {
            return Err(BatchError::new(edges.len(), error));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost grown = *self;
            self.lemma_planned_kept(&before, s);
            assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] self.half_ok(sorted@[k].seen()) by {
                assert(s[k] == sorted@[k].seen());
            }
        }
        self.load_runs(&sorted);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_loaded(&grown, &*old(self), s, edges@);
        }
        Ok(())
    }

    /// Makes sure the label table has a place for `label`, as it has for the label numbered
    /// `reached`, if any, so that a run of edges of one label looks for its place once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            *old(reached) matches Some(id) ==> forall|l: Label| #[trigger] l.number() == id ==> old(self).labels.ready(l),
        ensures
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

    /// The halves of `edges`, each edge checked as adding it would: its ends live nodes, its
    /// value as wide as its label's, and a place in the label table for its label.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            forall|i: int| 0 <= i < 16 ==> zeros@[i] == 0u8,
        ensures
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_nodes(old(self)),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            marks_kept(&final(self).store, &old(self).store),
            match r {
                Ok(hs) => seen_all(hs@).to_multiset() == old(self).halves_of(edges@).to_multiset()
                    && (forall|k: int| 0 <= k < hs@.len() ==> #[trigger] final(self).half_ok(hs@[k].seen()))
                    && forall|k: int| 0 <= k < hs@.len() ==> #[trigger] hs@[k].edge < edges@.len(),
                Err(e) => e.spec_index() < edges@.len(),
            },
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn halves<'a>(
        &mut self,
        edges: &[Edge<'a>],
        zeros: &'a [u8; 16],
    ) -> Result<Vec<Half<'a>>, BatchError> {
        let mut halves: Vec<Half<'a>> = Vec::with_capacity(edges.len().saturating_mul(2));
        let mut backs: Vec<Half<'a>> = Vec::with_capacity(edges.len());
        let mut reached: Option<u16> = None;
        let mut i: usize = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(edges@.take(0) =~= Seq::<Edge<'a>>::empty());
            assert(seen_all(halves@ + backs@) =~= Seq::<Seen>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= edges@.len(),
                forall|j: int| 0 <= j < 16 ==> zeros@[j] == 0u8,
                self.steady(old(self)),
                reached matches Some(id) ==> forall|l: Label| #[trigger] l.number() == id ==> self.labels.ready(l),
                seen_all(halves@ + backs@).to_multiset() == old(self).halves_of(edges@.take(i as int)).to_multiset(),
                forall|k: int| 0 <= k < halves@.len() ==> #[trigger] self.half_ok(halves@[k].seen()),
                forall|k: int| 0 <= k < halves@.len() ==> #[trigger] halves@[k].edge < edges@.len(),
                forall|k: int| 0 <= k < backs@.len() ==> #[trigger] self.half_ok(backs@[k].seen()),
                forall|k: int| 0 <= k < backs@.len() ==> #[trigger] backs@[k].edge < edges@.len(),
            decreases edges@.len() - i,
        ))]
        while i < edges.len() {
            let edge = &edges[i];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost was = halves@;
                let ghost bwas = backs@;
            }
            let value = match self.check_edge(edge, zeros) {
                Ok(v) => v,
                Err(error) => return Err(BatchError::new(i, error)),
            };
            if let Err(error) = self.ready_once(edge.label(), &mut reached) {
                return Err(BatchError::new(i, error));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_steady_trans(&before, old(self));
            }
            let source = edge.source().index();
            let target = edge.target().index();
            let label = edge.label();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.labels.ready(label));
                assert forall|d: Direction| #[trigger] self.half_ok((source, Key::of(label, d), target, value@))
                    && self.half_ok((target, Key::of(label, d), source, value@)) by {
                    Key::lemma_of(label, d);
                }
            }
            if matches!(edge.kind(), Direction::Undirected) {
                let key = Key::new(label, Direction::Undirected);
                halves.push(Half::new(source, key, target, value, i));
                if source != target {
                    backs.push(Half::new(target, key, source, value, i));
                }
            } else {
                let (out, into) = (
                    Key::new(label, Direction::Out),
                    Key::new(label, Direction::In),
                );
                halves.push(Half::new(source, out, target, value, i));
                backs.push(Half::new(target, into, source, value, i));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                before.lemma_edge_from_same(old(self), *edge);
                let bs = backs@.subrange(bwas.len() as int, backs@.len() as int);
                let f = halves@.last();
                assert(halves@ =~= was + seq![f]);
                assert(backs@ =~= bwas + bs);
                assert(old(self).halves_for(edges@[i as int]) =~= seq![f.seen()] + seen_all(bs));
                old(self).lemma_more_halves(edges@, i as int, (was, f), (bwas, bs));
                self.lemma_ok_kept(&before, was, halves@, edges@.len() as int);
                self.lemma_ok_kept(&before, bwas, backs@, edges@.len() as int);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(edges@.take(edges@.len() as int) =~= edges@);
            let ghost fronts = halves@;
            let ghost rest = backs@;
        }
        halves.append(&mut backs);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(halves@ =~= fronts + rest);
            self.lemma_ok_append(fronts, rest, edges@.len() as int);
        }
        Ok(halves)
    }

    /// The value `edge` carries, having checked that it can be added: its ends are nodes and its
    /// value is as wide as its label's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            forall|i: int| 0 <= i < 16 ==> zeros@[i] == 0u8,
        ensures
            r matches Ok(v) ==> {
                &&& v@ == self.edge_from(*edge).3
                &&& v@.len() == self.labels.width_of(edge.label_of()).size()
                &&& edge.source_of().number() < self.store.nodes()
                &&& edge.target_of().number() < self.store.nodes()
            },
    ))]
    fn check_edge<'a>(&self, edge: &Edge<'a>, zeros: &'a [u8; 16]) -> Result<&'a [u8], Error> {
        let label = edge.label();
        let value = self.value_for(edge, zeros)?;
        if value.len() != self.labels.width(label).len() {
            return Err(Error::WrongWidth);
        }
        let nodes = self.store.node_count();
        if u64::from(edge.source().index()) >= nodes || u64::from(edge.target().index()) >= nodes {
            return Err(Error::UnknownNode);
        }
        Ok(value)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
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
        sorted: &[Half<'_>],
        run: (usize, usize),
        count: usize,
    ) -> Result<u64, BatchError> {
        let first = sorted[run.0];
        let Some(record) = Record::read(&self.store, first.node) else {
            return Err(BatchError::new(first.edge, Error::UnknownNode));
        };
        if record.mark() != 0 {
            return Err(BatchError::new(first.edge, Self::refused(record.mark())));
        }
        if self.find_key(&record, first.key).is_some() {
            return Err(BatchError::new(first.edge, Error::NotEmpty));
        }
        if !record.has_room_for(count) {
            return Err(BatchError::new(first.edge, Error::TooManyKeys));
        }
        let width = self.labels.width(first.key.label()).len();
        let Ok(n) = u32::try_from(run.1 - run.0) else {
            return Err(BatchError::new(first.edge, Error::BucketFull));
        };
        let Some(fill) = fill_pages(n, width) else {
            return Err(BatchError::new(first.edge, Error::BucketFull));
        };
        if (run.1 - run.0).checked_mul(4 + width).is_none() {
            return Err(BatchError::new(first.edge, Error::BucketFull));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            record.lemma_room(&self.store);
            record.lemma_mark(&self.store);
        }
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
    fn plan(&self, sorted: &[Half<'_>]) -> Result<u64, BatchError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost len = s.len() as int;
        }
        let mut at: usize = 0;
        let mut pages: u64 = 0;
        let mut count: usize = 0;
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
                return Err(BatchError::new(first.edge, Error::AddressSpaceExhausted));
            };
            let Some(next) = more.checked_add(2) else {
                return Err(BatchError::new(first.edge, Error::AddressSpaceExhausted));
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
fn run_end(sorted: &[Half<'_>], at: usize) -> usize {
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

/// `halves` in order: by node, the rank of the key, then the other end; none if sorting did not
/// put them in order, which it does. A merge sort of the runs already in order, so that halves
/// mostly in order, as those of a hub's edges are, sort in a pass or two.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Some(s) ==> s@.to_multiset() == halves@.to_multiset() && in_order(seen_all(s@)),
))]
fn sorted_halves(halves: Vec<Half<'_>>) -> Option<Vec<Half<'_>>> {
    let mut bounds = runs_of(&halves);
    if bounds.len() <= 2 {
        return Some(halves);
    }
    let mut from = halves;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = from@;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bounded(bounds@, from@.len() as int),
            from@.to_multiset() == all.to_multiset(),
        decreases bounds@.len(),
    ))]
    while bounds.len() > 2 {
        let (to, merged) = merge_runs(&from, &bounds);
        from = to;
        bounds = merged;
    }
    if in_order_all(&from) {
        Some(from)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// `b` cuts `0..n` into runs: it rises strictly from 0 to `n`.
spec fn bounded(b: Seq<usize>, n: int) -> bool {
    &&& b.len() >= 1
    &&& b[0] == 0
    &&& b.last() == n
    &&& forall|i: int, j: int| 0 <= i < j < b.len() ==> #[trigger] b[i] < #[trigger] b[j]
}

} // verus!

/// Where the runs of `halves` already in order start, and their end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        bounded(r@, halves@.len() as int),
        r@.len() <= 2 ==> in_order(seen_all(halves@)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn runs_of(halves: &[Half<'_>]) -> Vec<usize> {
    let mut bounds = Vec::new();
    bounds.push(0);
    let mut i: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(seen_all(halves@.take(1)).len() == 1);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            i <= halves@.len() || halves@.len() == 0 && i == 1 && bounds@.len() == 1,
            bounds@.len() >= 1,
            bounds@[0] == 0,
            bounds@.last() < i,
            forall|a: int, b: int| 0 <= a < b < bounds@.len() ==> #[trigger] bounds@[a] < #[trigger] bounds@[b],
            bounds@.len() == 1 && halves@.len() > 0 ==> in_order(seen_all(halves@.take(i as int))),
        decreases halves@.len() - i,
    ))]
    while i < halves.len() {
        if in_turn(&halves[i - 1], &halves[i]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if bounds@.len() == 1 {
                    lemma_in_order_push(halves@, i as int);
                }
            }
        } else {
            bounds.push(i);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(halves@.take(halves@.len() as int) =~= halves@);
        } else {
            assert(seen_all(halves@).len() == 0);
        }
    }
    if !halves.is_empty() {
        bounds.push(halves.len());
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bounds@.last() == halves@.len());
    }
    bounds
}

#[cfg(verus_keep_ghost)]
verus! {

/// Halves in order up to `k`, and half `k` after half `k - 1`, are in order up to `k + 1`.
proof fn lemma_in_order_push<'a>(halves: Seq<Half<'a>>, k: int)
    requires
        1 <= k < halves.len(),
        in_order(seen_all(halves.take(k))),
        sorts_before(halves[k - 1].seen(), halves[k].seen()),
    ensures
        in_order(seen_all(halves.take(k + 1))),
{
    let was = seen_all(halves.take(k));
    let s = seen_all(halves.take(k + 1));
    assert forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a <= b < s.len() implies sorts_before(s[a], s[b]) by {
        if b == k && a < k {
            assert(was[a] == s[a] && was[k - 1] == s[k - 1]);
            assert(sorts_before(s[a], s[k - 1]));
        } else if b < k {
            assert(was[a] == s[a] && was[b] == s[b]);
        }
    }
}

} // verus!

/// `from` with each two neighbouring runs of `bounds` merged into one, and where the merged
/// runs start, and their end: fewer runs, when there were two or more.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        bounded(bounds@, from@.len() as int),
        bounds@.len() > 2,
    ensures
        r.0@.to_multiset() == from@.to_multiset(),
        r.0@.len() == from@.len(),
        bounded(r.1@, from@.len() as int),
        r.1@.len() < bounds@.len(),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn merge_runs<'a>(from: &[Half<'a>], bounds: &[usize]) -> (Vec<Half<'a>>, Vec<usize>) {
    let mut to: Vec<Half<'a>> = Vec::with_capacity(from.len());
    let mut merged = Vec::new();
    merged.push(0);
    let mut k: usize = 0;
    let runs = bounds.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(0) =~= Seq::<Half<'a>>::empty());
        assert(to@ =~= Seq::<Half<'a>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            runs == bounds@.len(),
            bounded(bounds@, from@.len() as int),
            k < bounds@.len(),
            k % 2 == 0 || k == bounds@.len() - 1,
            to@.len() == bounds@[k as int],
            to@.to_multiset() == from@.take(bounds@[k as int] as int).to_multiset(),
            merged@.len() >= 1,
            merged@.len() - 1 <= (k + 1) / 2,
            merged@[0] == 0,
            merged@.last() == bounds@[k as int],
            forall|a: int, b: int| 0 <= a < b < merged@.len() ==> #[trigger] merged@[a] < #[trigger] merged@[b],
        decreases bounds@.len() - k,
    ))]
    while k + 1 < runs {
        let lo = bounds[k];
        let mid = bounds[k + 1];
        let step = if k + 2 < runs { 2 } else { 1 };
        let hi = bounds[k + step];
        merge(from, (lo, mid, hi), &mut to);
        merged.push(hi);
        k += step;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(from@.take(from@.len() as int) =~= from@);
    }
    (to, merged)
}

/// Pushes onto `to` the halves of `from` from `run.0` to `run.1` and from `run.1` to `run.2`,
/// merged: each two runs in order make one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        run.0 <= run.1 <= run.2 <= from@.len(),
        old(to)@.len() == run.0,
        old(to)@.to_multiset() == from@.take(run.0 as int).to_multiset(),
    ensures
        final(to)@.len() == run.2,
        final(to)@.to_multiset() == from@.take(run.2 as int).to_multiset(),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn merge<'a>(from: &[Half<'a>], run: (usize, usize, usize), to: &mut Vec<Half<'a>>) {
    let (lo, mid, hi) = run;
    let mut i = lo;
    let mut j = mid;
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(from@.subrange(lo as int, lo as int) =~= Seq::<Half<'a>>::empty());
        assert(from@.subrange(mid as int, mid as int) =~= Seq::<Half<'a>>::empty());
        Seq::<Half<'a>>::empty().to_multiset_ensures();
        vstd::multiset::lemma_multiset_empty_len(Seq::<Half<'a>>::empty().to_multiset());
        assert(Seq::<Half<'a>>::empty().to_multiset() =~= Multiset::<Half<'a>>::empty());
        assert(to@.to_multiset() =~= from@.take(lo as int).to_multiset()
            .add(from@.subrange(lo as int, i as int).to_multiset())
            .add(from@.subrange(mid as int, j as int).to_multiset()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= i <= mid <= j <= hi <= from@.len(),
            to@.len() == lo + (i - lo) + (j - mid),
            to@.to_multiset() == from@.take(lo as int).to_multiset()
                .add(from@.subrange(lo as int, i as int).to_multiset())
                .add(from@.subrange(mid as int, j as int).to_multiset()),
        decreases (mid - i) + (hi - j),
    ))]
    while i < mid || j < hi {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = to@;
        }
        if j >= hi || i < mid && in_turn(&from[i], &from[j]) {
            to.push(from[i]);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(from@.subrange(lo as int, i + 1) =~= from@.subrange(lo as int, i as int).push(from@[i as int]));
                assert(to@.to_multiset() =~= from@.take(lo as int).to_multiset()
                    .add(from@.subrange(lo as int, i + 1).to_multiset())
                    .add(from@.subrange(mid as int, j as int).to_multiset()));
            }
            i += 1;
        } else {
            to.push(from[j]);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                broadcast use vstd::multiset::group_multiset_axioms;
                assert(from@.subrange(mid as int, j + 1) =~= from@.subrange(mid as int, j as int).push(from@[j as int]));
                assert(to@.to_multiset() =~= from@.take(lo as int).to_multiset()
                    .add(from@.subrange(lo as int, i as int).to_multiset())
                    .add(from@.subrange(mid as int, j + 1).to_multiset()));
            }
            j += 1;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::lemma_multiset_commutative;
        broadcast use vstd::multiset::group_multiset_axioms;
        assert(from@.take(hi as int) =~= from@.take(lo as int) + from@.subrange(lo as int, mid as int) + from@.subrange(mid as int, hi as int));
        assert(to@.to_multiset() =~= from@.take(hi as int).to_multiset());
    }
}

/// Whether `halves` are in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r ==> in_order(seen_all(halves@)),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
fn in_order_all(halves: &[Half<'_>]) -> bool {
    let mut k: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(seen_all(halves@.take(1)).len() == 1);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= k,
            k <= halves@.len() || halves@.len() == 0,
            halves@.len() > 0 ==> in_order(seen_all(halves@.take(k as int))),
        decreases halves@.len() - k,
    ))]
    while k < halves.len() {
        if !in_turn(&halves[k - 1], &halves[k]) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_in_order_push(halves@, k as int);
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if halves@.len() > 0 {
            assert(halves@.take(halves@.len() as int) =~= halves@);
        } else {
            assert(seen_all(halves@).len() == 0);
        }
    }
    true
}

/// Whether half `a` sorts no later than `b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == sorts_before(a.seen(), b.seen()),
))]
fn in_turn(a: &Half<'_>, b: &Half<'_>) -> bool {
    let (ra, rb) = (rank(a.key), rank(b.key));
    a.node < b.node || a.node == b.node && (ra < rb || ra == rb && a.other <= b.other)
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
    /// Loads `sorted`, which [`Self::plan`] planned, run by run.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).kept_from(old(self)),
            in_order(seen_all(sorted@)),
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] old(self).half_ok(sorted@[k].seen()),
            old(self).planned(seen_all(sorted@), old(self).need(seen_all(sorted@), 0)),
            old(self).store.spare() >= old(self).need(seen_all(sorted@), 0),
        ensures
            final(self).kept_from(old(self)),
            forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                == half(&old(self).store, &old(self).labels, old(self).heads@, d).add(total(seen_all(sorted@), |v: Seen| gain(v, d))),
    ))]
    fn load_runs(&mut self, sorted: &[Half<'_>]) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s = seen_all(sorted@);
            let ghost len = s.len() as int;
            let ghost g0 = *self;
        }
        let mut targets: Vec<u8> = Vec::new();
        let mut values: Vec<u8> = Vec::new();
        let mut at: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s == seen_all(sorted@),
                len == sorted@.len(),
                in_order(s),
                g0.kept_from(&g0),
                forall|k: int| 0 <= k < len ==> #[trigger] g0.half_ok(sorted@[k].seen()),
                g0.planned(s, g0.need(s, 0)),
                self.kept_from(&g0),
                0 <= at <= len,
                at == len || starts(s, at as int),
                forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(at as int), |v: Seen| gain(v, d))),
                forall|p: int| at <= p < len ==> !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1),
                forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, len, m) - runs_before(s, at as int, m) > 0
                    ==> runs_before(s, len, m) - runs_before(s, at as int, m) <= room_of(self.store.record_bytes(m as int)),
                self.store.spare() >= g0.need(s, at as int),
            decreases len - at,
        ))]
        while at < sorted.len() {
            let end = run_end(sorted, at);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                let ghost n0 = s[at as int].0;
                lemma_run(s, at as int, end as int);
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
            self.fill_run(sorted, at, end, (&mut targets, &mut values));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                    == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(end as int), |v: Seen| gain(v, d))) by {
                    lemma_total_append(s.take(at as int), s.subrange(at as int, end as int), |v: Seen| gain(v, d));
                    assert(s.take(at as int) + s.subrange(at as int, end as int) =~= s.take(end as int));
                    assert(half(&before.store, &before.labels, before.heads@, d)
                        == half(&g0.store, &g0.labels, g0.heads@, d).add(total(s.take(at as int), |v: Seen| gain(v, d))));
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
    }
}
