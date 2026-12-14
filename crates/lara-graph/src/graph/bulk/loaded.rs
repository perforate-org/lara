//! Why the graph is right once its runs are loaded: the halves of the edges, sorted, are the
//! halves the edges have, so each half of the graph took the edges they add, and every node a
//! half went to was live.

use super::super::Graph;
use super::super::model::*;
use super::{Seen, gain, lemma_total_has, lemma_total_perm, runs_before, starts, total};
use crate::edge::{Direction, Edge as Line, Label, NodeId};
use crate::record::room_of;
use crate::store::memory::Memory;
use vstd::multiset::Multiset;
use vstd::prelude::*;

verus! {

/// What half `v` adds to the half of direction `d`, if any, is edge `x`: kept at `v`'s node,
/// the source but for an in half.
proof fn lemma_gain_of(v: Seen, d: Direction, x: Edge)
    requires
        gain(v, d).count(x) > 0,
    ensures
        v.1.direction_of() == d,
        x.1 == v.1.label_of(),
        d == Direction::Incoming ==> x.2 == v.0 && x.0 == v.2,
        d != Direction::Incoming ==> x.0 == v.0 && x.2 == v.2,
{
    broadcast use vstd::multiset::group_multiset_axioms;
}

impl<M: Memory> Graph<M> {
    /// Each half of `s` is at a live node of `grown` and names one.
    pub(super) open spec fn live_halves(&self, s: Seq<Seen>) -> bool {
        forall|p: int| 0 <= p < s.len() ==> (#[trigger] s[p]).0 < self.store.nodes() && s[p].2 < self.store.nodes()
            && mark_of(&self.store, s[p].0 as int) == 0
    }

    /// An edge the halves `s` added to the half of direction `d` has its ends in the graph, and
    /// the end its half was kept at is not deleted.
    proof fn lemma_new_end(&self, grown: &Self, s: Seq<Seen>, d: Direction, x: Edge)
        requires
            grown.live_halves(s),
            marks_kept(&self.store, &grown.store),
            total(s, |v: Seen| gain(v, d)).count(x) > 0,
        ensures
            x.0 < grown.store.nodes(),
            x.2 < grown.store.nodes(),
            !gone(&self.store, if d == Direction::Incoming { x.2 as int } else { x.0 as int }),
    {
        lemma_total_has(s, |v: Seen| gain(v, d), x);
        let k = choose|k: int| 0 <= k < s.len() && #[trigger] gain(s[k], d).count(x) > 0;
        lemma_gain_of(s[k], d, x);
        assert(mark_of(&self.store, s[k].0 as int) == mark_of(&grown.store, s[k].0 as int));
    }

    /// An edge of the graph `grown` held has its ends in it, and neither is deleted in `self`.
    proof fn lemma_old_end(&self, grown: &Self, x: Edge)
        requires
            grown.inv(),
            marks_kept(&self.store, &grown.store),
            grown.edges().count(x) > 0,
        ensures
            x.0 < grown.store.nodes(),
            x.2 < grown.store.nodes(),
            !gone(&self.store, x.0 as int),
            !gone(&self.store, x.2 as int),
    {
        grown.lemma_alive(x);
        NodeId::lemma_number(x.0);
        NodeId::lemma_number(x.2);
        assert(mark_of(&self.store, x.0 as int) == mark_of(&grown.store, x.0 as int));
        assert(mark_of(&self.store, x.2 as int) == mark_of(&grown.store, x.2 as int));
    }

    /// The plan for `s` made for `before` holds for `self`, its store grown, and each half of
    /// `s` is at a live node and names one.
    pub(super) proof fn lemma_planned_kept(&self, before: &Self, s: Seq<Seen>)
        requires
            before.inv(),
            before.planned(s, before.need(s, 0)),
            forall|p: int| 0 <= p < s.len() ==> #[trigger] before.half_ok(s[p]),
            self.inv(),
            self.labels == before.labels,
            self.heads@ == before.heads@,
            self.spills == before.spills,
            self.postings == before.postings,
            self.columns == before.columns,
            self.store.id() == before.store.id(),
            self.store.nodes() == before.store.nodes(),
            forall|i: int| #[trigger] self.store.record_bytes(i) == before.store.record_bytes(i),
        ensures
            self.kept_from(self),
            self.planned(s, self.need(s, 0)),
            self.need(s, 0) == before.need(s, 0),
            forall|p: int| 0 <= p < s.len() ==> #[trigger] self.half_ok(s[p]),
            self.live_halves(s),
    {
        self.lemma_need_same(before, s, 0);
        assert forall|p: int| 0 <= p < s.len() implies !has_key(self.heads@, (#[trigger] s[p]).0 as int, s[p].1)
            && mark_of(&self.store, s[p].0 as int) == 0 by {
            assert(self.store.record_bytes(s[p].0 as int) == before.store.record_bytes(s[p].0 as int));
        }
        assert forall|m: u32| m < self.store.nodes() && #[trigger] runs_before(s, s.len() as int, m) > 0
            implies runs_before(s, s.len() as int, m) <= room_of(self.store.record_bytes(m as int)) by {
            assert(self.store.record_bytes(m as int) == before.store.record_bytes(m as int));
        }
        assert forall|p: int| 0 <= p < s.len() && #[trigger] starts(s, p) implies self.run_fits(s, p) by {
            assert(before.run_fits(s, p));
        }
        assert forall|p: int| 0 <= p < s.len() implies #[trigger] self.half_ok(s[p]) by {
            assert(before.half_ok(s[p]));
        }
        assert forall|p: int| 0 <= p < s.len() implies (#[trigger] s[p]).0 < self.store.nodes() && s[p].2 < self.store.nodes()
            && mark_of(&self.store, s[p].0 as int) == 0 by {
            assert(before.half_ok(s[p]));
            assert(self.store.record_bytes(s[p].0 as int) == before.store.record_bytes(s[p].0 as int));
        }
    }

    /// The pages the runs from `p` take are the same for graphs of the same labels.
    proof fn lemma_need_same(&self, other: &Self, s: Seq<Seen>, p: int)
        requires
            self.labels == other.labels,
        ensures
            self.need(s, p) == other.need(s, p),
        decreases s.len() - p,
    {
        if 0 <= p < s.len() {
            self.lemma_need_same(other, s, p + 1);
        }
    }

    /// What the halves `s` of the edges `es` add to the half of direction `d`.
    proof fn lemma_totals<'a>(&self, s: Seq<Seen>, es: Seq<Line<'a>>, d: Direction)
        requires
            s.to_multiset() == self.halves_of(es).to_multiset(),
        ensures
            total(s, |v: Seen| gain(v, d))
                == if d == Direction::Undirected { self.added_undirected(es) } else { self.added(es) },
    {
        lemma_total_perm(s, self.halves_of(es), |v: Seen| gain(v, d));
        self.lemma_halves_add(es, d);
    }

    /// Loading the halves `s` of the edges `es` into `grown`, as `g0` had them, made `self`:
    /// the graph is right again, with the edges and undirected edges `es` add.
    pub(super) proof fn lemma_loaded<'a>(&self, grown: &Self, g0: &Self, s: Seq<Seen>, es: Seq<Line<'a>>)
        requires
            grown.inv(),
            grown.nodes() == g0.nodes(),
            forall|l: Label| #[trigger] grown.width_of(l) == g0.width_of(l),
            grown.keeps_nodes(g0),
            grown.edges() == g0.edges(),
            grown.undirected() == g0.undirected(),
            self.kept_from(grown),
            forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&grown.store, &grown.labels, grown.heads@, d).add(total(s, |v: Seen| gain(v, d))),
            s.to_multiset() == g0.halves_of(es).to_multiset(),
            grown.live_halves(s),
        ensures
            self.fit(),
            self.nodes() == g0.nodes(),
            forall|l: Label| #[trigger] self.width_of(l) == g0.width_of(l),
            self.keeps_nodes(g0),
            self.edges() == g0.edges().add(g0.added(es)),
            self.undirected() == g0.undirected().add(g0.added_undirected(es)),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        let (o, i, u) = (Direction::Outgoing, Direction::Incoming, Direction::Undirected);
        g0.lemma_totals(s, es, o);
        g0.lemma_totals(s, es, i);
        g0.lemma_totals(s, es, u);
        let added = g0.added(es);
        let more = g0.added_undirected(es);
        let now = half(&self.store, &self.labels, self.heads@, o);
        let un = half(&self.store, &self.labels, self.heads@, u);
        let wu = half(&grown.store, &grown.labels, grown.heads@, u);
        assert(now == grown.edges().add(added));
        assert(half(&self.store, &self.labels, self.heads@, i) == grown.edges().add(added));
        assert(un == wu.add(more));
        assert forall|x: Edge| #[trigger] now.count(x) > 0 implies !gone(&self.store, x.0 as int)
            && !gone(&self.store, x.2 as int) by {
            if grown.edges().count(x) > 0 {
                self.lemma_old_end(grown, x);
            } else {
                assert(total(s, |v: Seen| gain(v, o)).count(x) > 0);
                assert(total(s, |v: Seen| gain(v, i)).count(x) > 0);
                self.lemma_new_end(grown, s, o, x);
                self.lemma_new_end(grown, s, i, x);
            }
        }
        g0.lemma_added_mirrored(es);
        assert(undirected_ok(&grown.store, wu));
        assert forall|x: Edge| #[trigger] un.count(x) == un.count(mirror(x)) by {
            assert(more.count(x) == more.count(mirror(x)));
            assert(wu.count(x) == wu.count(mirror(x)));
        }
        assert forall|x: Edge| #[trigger] un.count(x) > 0 implies x.0 < self.store.nodes() && x.2 < self.store.nodes()
            && !gone(&self.store, x.0 as int) by {
            if wu.count(x) > 0 {
                assert(mark_of(&self.store, x.0 as int) == mark_of(&grown.store, x.0 as int));
            } else {
                assert(total(s, |v: Seen| gain(v, u)).count(x) > 0);
                self.lemma_new_end(grown, s, u, x);
            }
        }
        assert forall|x: Edge| #[trigger] un.count(x) > 0 implies !gone(&self.store, x.0 as int)
            && !gone(&self.store, x.2 as int) by {
            assert(un.count(mirror(x)) > 0);
            assert(mirror(x).0 == x.2);
        }
        lemma_rise_same(&self.store, &grown.store, self.spills@, &self.postings);
        assert forall|n: NodeId| n.number() < g0.nodes() implies #[trigger] self.state(n) == g0.state(n)
            && self.labels_of(n) == g0.labels_of(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&grown.store, n.number() as int));
            assert(tail_of(&self.store, n.number() as int) == tail_of(&grown.store, n.number() as int));
            assert(grown.state(n) == g0.state(n) && grown.labels_of(n) == g0.labels_of(n));
        }
        assert forall|l: Label| #[trigger] self.width_of(l) == g0.width_of(l) by {
            assert(grown.width_of(l) == g0.width_of(l));
        }
    }
}

} // verus!
