//! What a graph saved is apart in memory: every token it held, the bytes it owned of the store's
//! own and the store's parts share no byte, so that a check reading the memory back finds each
//! where nothing else took it.

use super::Kept;
use crate::store::memory::Memory;
use crate::store::{
    GRAPH_AREA, GRAPH_ROOTS, PAGE, Span, agrees, gather_map, in_unit, minted_in, parts_unit, reach,
    stored, view,
};
use vstd::prelude::*;

pub(super) mod left;
mod opens;

verus! {

/// The token maps a graph kept: its label table's, its labels' spills, its postings' pages and
/// lists, and its columns' pages and bodies.
pub(super) open spec fn maps<M>(kept: Kept<M>) -> Seq<Map<int, Span>> {
    seq![kept.tokens, kept.spills, kept.index.0, kept.index.1, kept.values.0, kept.values.1]
}

/// Map `t` of `maps` holds under `k` a token of authority `id`.
pub(super) open spec fn held(maps: Seq<Map<int, Span>>, id: vstd::resource::Loc, t: int, k: int) -> bool {
    &&& 0 <= t < maps.len()
    &&& maps[t].contains_key(k)
    &&& maps[t][k].id() == id
}

/// Map `t`'s token under `k` is one of those page 0 holds: the label table's area or the roots it
/// leaves, or the postings' or columns' root slot.
pub(super) open spec fn in_page_zero(t: int, k: int) -> bool {
    ||| t == 0 && (k == -1 || k == -2)
    ||| (t == 2 || t == 4) && k == -2
}

impl<M: Memory> Kept<M> {
    /// What the memory bytes `contents` the graph saved hold of it: what its store saved, and
    /// every token the graph kept of it past the store's fields, outside its parts' units and the
    /// bytes the graph owned of the store's own, apart from every other, and holding what the
    /// memory does.
    pub(super) open spec fn apart_in(self, contents: Seq<u8>) -> bool {
        &&& stored(contents, self.saved.model())
        &&& agrees(self.saved.owned(), contents)
        &&& forall|a: nat| #[trigger] self.saved.owned().dom().contains(a) ==> GRAPH_ROOTS <= a
        &&& forall|a: nat, u: int| #[trigger] self.saved.owned().dom().contains(a) && #[trigger] in_unit(u, a)
            ==> !parts_unit(self.saved.model(), minted_in(contents), u)
        &&& forall|t: int, k: int, a: nat| held(maps(self), self.saved.id(), t, k) && #[trigger] reach(maps(self)[t], k).contains(a) ==> {
            &&& GRAPH_ROOTS <= a < contents.len()
            &&& contents[a as int] == maps(self)[t][k].bytes()[a - maps(self)[t][k].start()]
            &&& !self.saved.owned().dom().contains(a)
            &&& forall|u: int| #[trigger] in_unit(u, a) ==> !parts_unit(self.saved.model(), minted_in(contents), u)
        }
        &&& forall|t: int, k: int, s: int, j: int| held(maps(self), self.saved.id(), t, k) && held(maps(self), self.saved.id(), s, j)
            && (t != s || k != j) ==> #[trigger] reach(maps(self)[t], k).disjoint(#[trigger] reach(maps(self)[s], j))
        &&& forall|t: int, k: int, a: nat| held(maps(self), self.saved.id(), t, k) && !in_page_zero(t, k)
            && #[trigger] reach(maps(self)[t], k).contains(a) ==> PAGE <= a
        &&& forall|a: nat| #[trigger] self.saved.owned().dom().contains(a) ==> PAGE <= a
        &&& self.store.read_from(contents)
        &&& self.store.model().2.2 == self.saved.model().2.2
        &&& self.store.owned() == self.saved.owned()
        &&& self.store.id() == self.saved.id()
    }

    /// The memory the graph saved holds what its store saved, and every token the graph kept of
    /// it lies past the store's fields, outside its parts' units and the bytes the graph owned of
    /// the store's own, apart from every other, and holding what the memory does.
    pub(super) proof fn lemma_apart(tracked self, memory: &M)
        requires
            self.holds(memory),
        ensures
            self.apart_in(view(memory)),
    {
        let ghost kept_saved = self.saved;
        let ghost kept_store = self.store;
        self.saved.lemma_id(&self.store, view(memory));
        self.labels.lemma_page_zero(self.store.id());
        self.postings.lemma_slot_of(&self.store);
        self.postings.lemma_slot(self.store.id());
        self.columns.lemma_slot_of(&self.store);
        self.columns.lemma_slot(self.store.id());
        let ghost contents = view(memory);
        let ghost ms = maps(self);
        let ghost id = self.saved.id();
        let ghost model = self.saved.model();
        let ghost owned = self.saved.owned();
        let tracked Kept { saved, tokens, spills, index, values, .. } = self;
        let tracked (i0, i1) = index;
        let tracked (v0, v1) = values;
        let tracked mut into = saved.empty();
        let ghost g0 = into@;
        gather_map(tokens, &mut into);
        let ghost g1 = into@;
        gather_map(spills, &mut into);
        let ghost g2 = into@;
        gather_map(i0, &mut into);
        let ghost g3 = into@;
        gather_map(i1, &mut into);
        let ghost g4 = into@;
        gather_map(v0, &mut into);
        let ghost g5 = into@;
        gather_map(v1, &mut into);
        let ghost g6 = into@;
        let ghost gs = seq![g0, g1, g2, g3, g4, g5, g6];
        assert forall|i: int, b: nat| 0 <= i < gs.len() - 1 && #[trigger] gs[i].dom().contains(b)
            implies gs[i + 1].dom().contains(b) && gs[i + 1][b] == gs[i][b] by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else {}
        }
        assert forall|t: int, k: int, a: nat| held(ms, id, t, k) && #[trigger] reach(ms[t], k).contains(a)
            implies gs[t + 1].dom().contains(a) && gs[t + 1][a] == ms[t][k].bytes()[a - ms[t][k].start()]
            && gs[t].dom().disjoint(reach(ms[t], k)) by {
            if t == 0 {} else if t == 1 {} else if t == 2 {} else if t == 3 {} else if t == 4 {} else {}
        }
        assert forall|t: int, k: int, j: int| held(ms, id, t, k) && held(ms, id, t, j) && k != j
            implies #[trigger] reach(ms[t], k).disjoint(#[trigger] reach(ms[t], j)) by {
            if t == 0 {} else if t == 1 {} else if t == 2 {} else if t == 3 {} else if t == 4 {} else {}
        }
        assert forall|t: int, s: int, a: nat| 0 <= t <= s <= 6 && #[trigger] gs[t].dom().contains(a)
            implies #[trigger] gs[s].dom().contains(a) && gs[s][a] == gs[t][a] by {
            lemma_grows(gs, t, s, a);
        }
        saved.lemma_stored(contents, into);
        kept_saved.lemma_was_read(&kept_store, contents);
        assert forall|t: int, k: int, a: nat| held(ms, id, t, k) && #[trigger] reach(ms[t], k).contains(a) implies {
            &&& GRAPH_ROOTS <= a < contents.len()
            &&& contents[a as int] == ms[t][k].bytes()[a - ms[t][k].start()]
            &&& !owned.dom().contains(a)
            &&& forall|u: int| #[trigger] in_unit(u, a) ==> !parts_unit(model, minted_in(contents), u)
        } by {
            assert(gs[t + 1].dom().contains(a));
            assert(g6.dom().contains(a) && g6[a] == gs[t + 1][a]);
        }
        assert forall|t: int, k: int, s: int, j: int| held(ms, id, t, k) && held(ms, id, s, j) && (t != s || k != j)
            implies #[trigger] reach(ms[t], k).disjoint(#[trigger] reach(ms[s], j)) by {
            if t < s {
                assert forall|a: nat| reach(ms[t], k).contains(a) implies !reach(ms[s], j).contains(a) by {
                    assert(gs[t + 1].dom().contains(a));
                    assert(gs[s].dom().contains(a));
                    if reach(ms[s], j).contains(a) {
                        assert(gs[s].dom().disjoint(reach(ms[s], j)));
                    }
                }
            } else if s < t {
                assert forall|a: nat| reach(ms[s], j).contains(a) implies !reach(ms[t], k).contains(a) by {
                    assert(gs[s + 1].dom().contains(a));
                    assert(gs[t].dom().contains(a));
                    if reach(ms[t], k).contains(a) {
                        assert(gs[t].dom().disjoint(reach(ms[t], k)));
                    }
                }
            }
        }
        assert(held(ms, id, 0, -1) && held(ms, id, 0, -2) && held(ms, id, 2, -2) && held(ms, id, 4, -2));
        assert forall|a: nat| GRAPH_ROOTS <= a < PAGE implies {
            ||| #[trigger] reach(ms[0], -1).contains(a)
            ||| reach(ms[0], -2).contains(a)
            ||| reach(ms[2], -2).contains(a)
            ||| reach(ms[4], -2).contains(a)
        } by {
            assert(GRAPH_AREA == 2048 && GRAPH_ROOTS == 1024);
        }
        assert forall|t: int, k: int, a: nat| held(ms, id, t, k) && !in_page_zero(t, k)
            && #[trigger] reach(ms[t], k).contains(a) implies PAGE <= a by {
            if a < PAGE {
                assert(GRAPH_ROOTS <= a);
                if reach(ms[0], -1).contains(a) {
                    assert(reach(ms[t], k).disjoint(reach(ms[0], -1)));
                } else if reach(ms[0], -2).contains(a) {
                    assert(reach(ms[t], k).disjoint(reach(ms[0], -2)));
                } else if reach(ms[2], -2).contains(a) {
                    assert(reach(ms[t], k).disjoint(reach(ms[2], -2)));
                } else {
                    assert(reach(ms[t], k).disjoint(reach(ms[4], -2)));
                }
            }
        }
        assert forall|a: nat| #[trigger] owned.dom().contains(a) implies PAGE <= a by {
            if a < PAGE {
                assert(GRAPH_ROOTS <= a);
                if reach(ms[0], -1).contains(a) {
                } else if reach(ms[0], -2).contains(a) {
                } else if reach(ms[2], -2).contains(a) {
                } else {
                    assert(reach(ms[4], -2).contains(a));
                }
            }
        }
    }
}

/// The graph a checked open of `memory` is given as saved, if any, and whether it holds: then
/// what [`Kept::apart_in`] says of the memory holds.
pub(super) proof fn lemma_opening<M: Memory>(tracked kept: Option<Kept<M>>, memory: &M) -> (tracked r: Ghost<(Kept<M>, bool)>)
    ensures
        r@.1 == (kept matches Some(w) && w.holds(memory)),
        kept matches Some(w) ==> r@.0 == w,
        r@.1 ==> r@.0.holds(memory) && r@.0.apart_in(view(memory)),
{
    match kept {
        Some(w) => {
            let ghost g = w;
            let ghost ok = g.holds(memory);
            if ok {
                w.lemma_apart(memory);
            }
            Ghost((g, ok))
        },
        None => Ghost((arbitrary(), false)),
    }
}

/// What `gs[t]` holds, each later one holds, the same.
proof fn lemma_grows(gs: Seq<Map<nat, u8>>, t: int, s: int, a: nat)
    requires
        0 <= t <= s < gs.len(),
        forall|i: int, b: nat| 0 <= i < gs.len() - 1 && #[trigger] gs[i].dom().contains(b) ==> gs[i + 1].dom().contains(b) && gs[i + 1][b] == gs[i][b],
        gs[t].dom().contains(a),
    ensures
        gs[s].dom().contains(a),
        gs[s][a] == gs[t][a],
    decreases s - t,
{
    if t < s {
        lemma_grows(gs, t, s - 1, a);
    }
}

} // verus!
