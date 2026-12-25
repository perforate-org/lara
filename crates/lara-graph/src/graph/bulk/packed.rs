//! Loading plain edges of labels without values into a new graph: their halves packed into
//! numbers of eight bytes ([`Pack`]), spread straight from the edges into groups, and each group
//! sorted and written while the cache still holds it. A load of whole halves
//! ([`Graph::load_plain`]) sorts twice the bytes, all of them before it writes any.
//!
//! # Proof
//!
//! Checked by Verus: the groups written so far added what their halves add
//! (`Graph::packed_to`), and once all are, those are the halves of the edges.

use super::pack::{Numbers, Pack};
#[cfg(verus_keep_ghost)]
use super::pack::{half_at, halves_at};
use super::sort::Groups;
#[cfg(verus_keep_ghost)]
use super::sort::{Listed, lemma_kept, two};
#[cfg(verus_keep_ghost)]
use super::{Edge, Seen, gain, in_order, lemma_total_append, seen_all, total, whole_of};
use super::{Graph, Half, Plain, Rows, Source, wide};
use crate::edge::{Direction, Key, Label, MAX_LEN};
use crate::graph::count::Counts;
#[cfg(verus_keep_ghost)]
use crate::graph::count::{lemma_loops_add, lemma_no_loops};
#[cfg(verus_keep_ghost)]
use crate::graph::model::Edge as Link;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
use crate::record::rank;
#[cfg(verus_keep_ghost)]
use crate::record::rank_of;
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The most edges a packed load takes: their halves can be counted.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MOST: usize = 0x7fff_ffff;

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// The ends of `e` are nodes, and its label carries no values, has a place in the label table
    /// and keys that rank at most `top`.
    spec fn packable(&self, e: Plain, top: u32) -> bool {
        let (s, l, t) = e.parts_of();
        &&& s < self.store.nodes()
        &&& t < self.store.nodes()
        &&& self.unvalued(l, top)
    }

    /// Label `l` carries no values, has a place in the label table and keys that rank at most
    /// `top`.
    spec fn unvalued(&self, l: Label, top: u32) -> bool {
        &&& self.labels.ready(l)
        &&& self.labels.width_of(l).size() == 0
        &&& l.number() * 4 + 1 <= top
    }

    /// The graph is `grown` with the halves `s` written.
    spec fn packed_to(&self, grown: &Self, s: Seq<Seen>) -> bool {
        &&& self.kept_from(grown)
        &&& grown.live_halves(s)
        &&& forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&grown.store, &grown.labels, grown.heads@, d).add(total(s, |v: Seen| gain(v, d)))
    }

    /// The halves of plain edges whose labels carry no values are those packed.
    proof fn lemma_packed_halves(&self, plain: Seq<Plain>)
        requires
            forall|k: int| 0 <= k < plain.len()
                ==> self.width_of((#[trigger] plain[k]).parts_of().1).size() == 0,
        ensures
            self.halves_of(whole_of(plain)) == halves_at(plain),
        decreases plain.len(),
    {
        let es: Seq<Edge<'_>> = whole_of(plain);
        if plain.len() > 0 {
            let (rest, e) = (plain.drop_last(), plain.last());
            assert forall|k: int| 0 <= k < rest.len()
                implies self.width_of((#[trigger] rest[k]).parts_of().1).size() == 0 by {
                assert(rest[k] == plain[k]);
            }
            self.lemma_packed_halves(rest);
            assert(es.drop_last() =~= whole_of(rest));
            e.lemma_edge();
            assert(self.width_of(plain[plain.len() - 1].parts_of().1).size() == 0);
            self.lemma_bare_edge(es.last());
            assert(self.edge_from(es.last()).3 =~= Seq::<u8>::empty());
            let n = 2 * rest.len() as int;
            assert forall|i: int| 0 <= i < n implies #[trigger] halves_at(plain)[i] == halves_at(rest)[i] by {
                assert(plain[i / 2] == rest[i / 2]);
            }
            assert(plain[n / 2] == e && plain[(n + 1) / 2] == e);
            assert(self.halves_of(es) =~= halves_at(plain));
        } else {
            assert(self.halves_of(es) =~= halves_at(plain));
        }
    }

    /// A graph is itself with no halves written.
    proof fn lemma_packed_none(&self)
        requires
            self.inv(),
        ensures
            self.packed_to(self, Seq::empty()),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        let none = Seq::<Seen>::empty();
        assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&self.store, &self.labels, self.heads@, d).add(total(none, |v: Seen| gain(v, d))) by {
            assert(total(none, |v: Seen| gain(v, d)) == Multiset::<Link>::empty());
            assert(half(&self.store, &self.labels, self.heads@, d).add(Multiset::<Link>::empty())
                =~= half(&self.store, &self.labels, self.heads@, d));
        }
    }

    /// A graph with the halves `s` written, then those of `more`, has `s + more` written.
    proof fn lemma_packed_more(&self, before: &Self, grown: &Self, s: Seq<Seen>, more: Seq<Seen>)
        requires
            before.packed_to(grown, s),
            self.kept_from(before),
            before.live_halves(more),
            forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
                == half(&before.store, &before.labels, before.heads@, d).add(total(more, |v: Seen| gain(v, d))),
        ensures
            self.packed_to(grown, s + more),
    {
        assert forall|l: Label| #[trigger] self.labels.width_of(l) == grown.labels.width_of(l) by {
            assert(self.labels.width_of(l) == before.labels.width_of(l));
        }
        assert forall|l: Label| grown.labels.ready(l) implies #[trigger] self.labels.ready(l) by {
            assert(before.labels.ready(l));
        }
        assert forall|n: int| 0 <= n < grown.store.nodes() implies #[trigger] mark_of(&self.store, n) == mark_of(&grown.store, n)
            && tail_of(&self.store, n) == tail_of(&grown.store, n) by {
            assert(mark_of(&before.store, n) == mark_of(&grown.store, n));
        }
        assert(marks_kept(&self.store, &grown.store));
        let all = s + more;
        assert forall|p: int| 0 <= p < all.len() implies (#[trigger] all[p]).0 < grown.store.nodes()
            && all[p].2 < grown.store.nodes() && mark_of(&grown.store, all[p].0 as int) == 0 by {
            if p < s.len() {
                assert(all[p] == s[p]);
            } else {
                assert(all[p] == more[p - s.len()]);
                assert(mark_of(&before.store, all[p].0 as int) == mark_of(&grown.store, all[p].0 as int));
            }
        }
        assert forall|d: Direction| #[trigger] half(&self.store, &self.labels, self.heads@, d)
            == half(&grown.store, &grown.labels, grown.heads@, d).add(total(all, |v: Seen| gain(v, d))) by {
            broadcast use vstd::multiset::group_multiset_axioms;
            assert(half(&before.store, &before.labels, before.heads@, d)
                == half(&grown.store, &grown.labels, grown.heads@, d).add(total(s, |v: Seen| gain(v, d))));
            lemma_total_append(s, more, |v: Seen| gain(v, d));
            assert(half(&self.store, &self.labels, self.heads@, d)
                =~= half(&grown.store, &grown.labels, grown.heads@, d).add(total(all, |v: Seen| gain(v, d))));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The graph with `edges` added all at once, as [`Self::load_plain`] would add them, or none
    /// when a packed load is not for them or fails: the graph is gone then, and
    /// [`Self::load_plain`] into another says why.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Some(g) ==> {
                &&& g.inv()
                &&& g.nodes() == self.nodes()
                &&& g.keeps_nodes(&self)
                &&& g.edges() == self.edges().add(self.added(whole_of(edges@)))
                &&& g.undirected() == self.undirected()
            },
    ))]
    pub(crate) fn load_packed(self, edges: &[Plain]) -> Option<Self> {
        let mut graph = self;
        graph.stain();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g0 = graph;
            graph.lemma_census_same(&self);
        }
        let tally = graph.tally;
        let numbers = graph.numbered(edges)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost grown = graph;
            let ghost es: Seq<Edge<'_>> = whole_of(edges@);
            let ghost s = halves_at(edges@);
        }
        graph.write_packed(&numbers)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < edges@.len()
                implies g0.width_of((#[trigger] edges@[k]).parts_of().1).size() == 0 by {
                assert(grown.width_of(edges@[k].parts_of().1) == g0.width_of(edges@[k].parts_of().1));
            }
            g0.lemma_packed_halves(edges@);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost done = choose|t: Seq<Seen>| t.to_multiset() == s.to_multiset() && #[trigger] graph.packed_to(&grown, t);
            graph.lemma_loaded(&grown, &g0, done, es);
            lemma_loops_add(g0.edges(), g0.added(es));
            lemma_loops_add(g0.undirected(), g0.added_undirected(es));
            g0.lemma_added_same(&self, es);
            g0.lemma_plain_added(edges@);
            lemma_no_loops(g0.added_undirected(es));
            graph.lemma_census_same(&g0);
            assert(g0.undirected().add(Multiset::empty()) =~= g0.undirected());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(g0.counts()));
        let more = tally.grown(Counts::new(wide(edges.len()), 0, 0));
        graph.retally(more);
        Some(graph)
    }

    /// The numbers of the halves of `edges`, each edge checked as adding it would and the label
    /// table given a place for its label, or none when one fails or they do not pack.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).steady(old(self)),
            r matches Some(numbers) ==> {
                &&& numbers.ready()
                &&& numbers.edges@ == edges@
                &&& edges@.len() > 0
                &&& forall|k: int| 0 <= k < edges@.len()
                    ==> final(self).labels.width_of((#[trigger] edges@[k]).parts_of().1).size() == 0
                &&& forall|i: int| 0 <= i < 2 * edges@.len() ==> final(self).half_ok(#[trigger] half_at(edges@, i))
            },
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a graph has fewer than 2 to the 32 nodes; Verus has no `u32::try_from(u64)`"
    )]
    fn numbered<'a>(&mut self, edges: &'a [Plain]) -> Option<Numbers<'a>> {
        if edges.is_empty() || edges.len() > MOST {
            return None;
        }
        let top = self.survey(edges)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.packable(edges@[0], top));
            self.store.lemma_most_nodes();
        }
        let last = (self.store.node_count() - 1) as u32;
        let pack = Pack::of(last, top)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < 2 * edges@.len() implies pack.holds(#[trigger] half_at(edges@, i))
                && self.half_ok(half_at(edges@, i)) by {
                let e = edges@[i / 2];
                assert(self.packable(e, top));
                Key::lemma_of(e.parts_of().1, Direction::Outgoing);
                Key::lemma_of(e.parts_of().1, Direction::Incoming);
            }
            assert forall|k: int| 0 <= k < edges@.len()
                implies self.labels.width_of((#[trigger] edges@[k]).parts_of().1).size() == 0 by {
                assert(self.packable(edges@[k], top));
            }
        }
        Some(Numbers { edges, pack })
    }

    /// The highest rank of a key of `edges`, having checked that their ends are nodes and their
    /// labels carry no values, and given the label table a place for each, or none when one
    /// fails.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).steady(old(self)),
            r matches Some(top) ==> top < 0x4_0000
                && forall|k: int| 0 <= k < edges@.len() ==> final(self).packable(#[trigger] edges@[k], top),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn survey(&mut self, edges: &[Plain]) -> Option<u32> {
        let nodes = self.store.node_count();
        let mut reached: Option<u16> = None;
        let mut top: u32 = 0;
        let mut i: usize = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.steady(old(self))) by {
                self.lemma_census_same(old(self));
            }
        }
        // Bound: slice: `i` walks `edges`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= edges@.len(),
                self.steady(old(self)),
                self.store.nodes() == nodes,
                top < 0x4_0000,
                forall|k: int| 0 <= k < i ==> self.packable(#[trigger] edges@[k], top),
                reached matches Some(id) ==> forall|l: Label| #[trigger] l.number() == id ==> self.unvalued(l, top),
            decreases edges@.len() - i,
        ))]
        while i < edges.len() {
            let (source, label, target) = edges[i].parts();
            if u64::from(source) >= nodes || u64::from(target) >= nodes {
                return None;
            }
            if reached != Some(label.id()) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost before = *self;
                    let ghost was = top;
                }
                let placed = self.place_unvalued(label, top);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_steady_trans(&before, old(self));
                }
                top = placed?;
                reached = Some(label.id());
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|l: Label| #[trigger] l.number() == label.number() implies self.unvalued(l, top) by {
                        Label::lemma_numbered(l, label);
                    }
                    assert forall|k: int| 0 <= k < i implies self.packable(#[trigger] edges@[k], top) by {
                        assert(before.packable(edges@[k], was));
                    }
                }
            }
            i += 1;
        }
        Some(top)
    }

    /// Gives the label table a place for `label`, having checked that it carries no values, and
    /// returns the higher of `top` and the ranks of its keys, or none when one fails.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            top < 0x4_0000,
        ensures
            final(self).steady(old(self)),
            final(self).store.nodes() == old(self).store.nodes(),
            forall|l: Label| #[trigger] final(self).labels.width_of(l) == old(self).labels.width_of(l),
            forall|l: Label| old(self).labels.ready(l) ==> #[trigger] final(self).labels.ready(l),
            r matches Some(t) ==> top <= t < 0x4_0000 && final(self).unvalued(label, t),
    ))]
    fn place_unvalued(&mut self, label: Label, top: u32) -> Option<u32> {
        if self.labels.width(label).len() != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_census_same(old(self));
            }
            return None;
        }
        self.ready_once(label, &mut None).ok()?;
        let highest = rank(Key::new(label, Direction::Incoming));
        Some(if highest > top { highest } else { top })
    }

    /// Writes the halves of `numbers`, a group at a time, or gives up with some written.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
            numbers.ready(),
            numbers.edges@.len() > 0,
            forall|k: int| 0 <= k < numbers.edges@.len()
                ==> old(self).labels.width_of((#[trigger] numbers.edges@[k]).parts_of().1).size() == 0,
            forall|i: int| 0 <= i < 2 * numbers.edges@.len() ==> old(self).half_ok(#[trigger] half_at(numbers.edges@, i)),
        ensures
            r is Some ==> exists|t: Seq<Seen>| t.to_multiset() == halves_at(numbers.edges@).to_multiset()
                && #[trigger] final(self).packed_to(old(self), t),
    ))]
    #[expect(
        clippy::while_let_loop,
        reason = "the proof reads the groups before each takes its turn"
    )]
    fn write_packed(&mut self, numbers: &Numbers<'_>) -> Option<()> {
        let pack = numbers.pack;
        let zeros = [0; MAX_LEN];
        let origin = Source::of(Rows::Plain(numbers.edges), &zeros);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g1 = *self;
            let ghost listed = numbers.listed();
            let ghost fine = |x: u64| pack.good(x) && g1.half_ok(pack.half_of(x));
            numbers.lemma_listed();
            assert forall|k: int| 0 <= k < listed.len() implies #[trigger] fine(listed[k]) by {
                assert(g1.half_ok(half_at(numbers.edges@, k)));
            }
        }
        let mut groups = Groups::of(numbers, pack.total(), pack.node_bits());
        let mut sorted: Vec<Half> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_kept(listed, groups.all(), fine);
            self.lemma_packed_none();
            assert(pack.halves_of(groups.all().take(0)) =~= Seq::<Seen>::empty());
        }
        // Bound: constant: at most 2,048 groups.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                groups.wf(),
                pack.wf(),
                pack == numbers.pack,
                0 <= groups.done() <= groups.all().len(),
                fine == (|x: u64| pack.good(x) && g1.half_ok(pack.half_of(x))),
                forall|k: int| 0 <= k < groups.all().len() ==> #[trigger] fine(groups.all()[k]),
                groups.all().to_multiset() == listed.to_multiset(),
                origin.zeroed(),
                origin.rows() == whole_of(numbers.edges@),
                numbers.edges@.len() > 0,
                self.packed_to(&g1, pack.halves_of(groups.all().take(groups.done()))),
            ensures
                groups.done() == groups.all().len(),
            decreases groups.left(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost (was, lo) = (groups.all(), groups.done());
                let ghost before = *self;
            }
            let Some(group) = groups.next() else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost part = group@;
                assert forall|k: int| 0 <= k < part.len() implies pack.good(#[trigger] part[k]) by {
                    assert(was.contains(part[k]));
                    assert(fine(part[k]));
                }
            }
            pack.unpack_all(group, &mut sorted);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept(was, groups.all(), fine);
                pack.lemma_in_order(part);
                let s = pack.halves_of(part);
                assert(sorted@.len() == seen_all(sorted@).len());
                assert(sorted@.len() == part.len());
                assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] before.half_ok(sorted@[k].seen())
                    && origin.carries(sorted@[k]) by {
                    assert(sorted@[k].seen() == seen_all(sorted@)[k]);
                    assert(s[k] == pack.half_of(part[k]));
                    assert(was.contains(part[k]));
                    assert(fine(part[k]));
                    pack.lemma_bare(part[k]);
                    numbers.edges@[0].lemma_edge();
                    origin.lemma_bare(sorted@[k]);
                }
                assert forall|k: int| 0 <= k < sorted@.len() implies #[trigger] origin.carries(sorted@[k]) by {
                    assert(before.half_ok(sorted@[k].seen()));
                }
            }
            self.write_group(&sorted, origin)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let (all, hi) = (groups.all(), groups.done());
                let (s, more) = (pack.halves_of(was.take(lo)), pack.halves_of(part));
                self.lemma_packed_more(&before, &g1, s, more);
                assert(all.take(hi) =~= all.take(lo) + part);
                assert(s + more =~= pack.halves_of(all.take(hi)));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let all = groups.all();
            assert(all.take(all.len() as int) =~= all);
            pack.lemma_perm(all, listed);
        }
        Some(())
    }

    /// Writes the halves `sorted`, or gives up with some written.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).kept_from(old(self)),
            origin.holds(sorted@),
            in_order(seen_all(sorted@)),
            forall|k: int| 0 <= k < sorted@.len() ==> #[trigger] old(self).half_ok(sorted@[k].seen()),
        ensures
            r is Some ==> {
                &&& final(self).kept_from(old(self))
                &&& old(self).live_halves(seen_all(sorted@))
                &&& forall|d: Direction| #[trigger] half(&final(self).store, &final(self).labels, final(self).heads@, d)
                    == half(&old(self).store, &old(self).labels, old(self).heads@, d)
                        .add(total(seen_all(sorted@), |v: Seen| gain(v, d)))
            },
    ))]
    fn write_group(&mut self, sorted: &[Half], origin: Source<'_>) -> Option<()> {
        self.plan(sorted).ok()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = seen_all(sorted@);
            assert forall|p: int| 0 <= p < s.len() implies (#[trigger] s[p]).0 < self.store.nodes()
                && s[p].2 < self.store.nodes() && mark_of(&self.store, s[p].0 as int) == 0 by {
                assert(self.half_ok(sorted@[p].seen()));
            }
        }
        self.load_runs(sorted, origin).ok()
    }
}
