//! Opening a graph checked through, taking nothing on trust: the header, the label table, every
//! node's labels, record and buckets, the label postings, the columns, and that the buckets
//! agree on every edge.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
use crate::error::OpenError;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::Kept;
use crate::graph::count::Tally;
#[cfg(verus_keep_ghost)]
use crate::graph::count::in_state;
#[cfg(verus_keep_ghost)]
use crate::graph::kept::{lemma_opening, maps};
#[cfg(verus_keep_ghost)]
use crate::graph::model::{half, lemma_rise_same, mark_of, tail_of, word_of};
#[cfg(verus_keep_ghost)]
use crate::graph::nodes::inline::is_inline;
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::node::NodeState;
use crate::node::columns::Columns;
use crate::node::postings::Postings;
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{GRAPH_AREA, GRAPH_ROOTS, PAGE, Span, lemma_narrowed, view};
#[cfg(verus_keep_ghost)]
use saved::{
    lemma_labels_read, lemma_nodes_left, lemma_opened, lemma_spills_left, lemma_spills_took,
    spills_as,
};
#[cfg(verus_keep_ghost)]
use taken::{
    index_as, lemma_index_alike, lemma_index_left, lemma_index_took, lemma_values_left, values_as,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod saved;
#[cfg(verus_keep_ghost)]
mod taken;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The graph a memory holds, checked through first: unlike [`Self::open`], this takes
    /// nothing on trust, and opens any memory whose bytes are a graph's, however it got them.
    ///
    /// Every node's record, list of buckets and labels is read and checked, every bucket and
    /// every page of the label postings and columns, that no two of them share a byte, that each
    /// edge is held at both of its ends, and that the postings and the header's counts say what
    /// the nodes do. That reads the whole graph and sorts its edges, so it costs time and memory
    /// in proportion to the graph: [`Self::open`] costs neither, and fits a memory that only
    /// this library wrote, such as a canister's stable memory across an upgrade.
    ///
    /// # Errors
    ///
    /// [`OpenError::NotAGraph`], [`OpenError::Corrupt`] and [`OpenError::UnsupportedVersion`]
    /// as [`Self::open`] returns them, and [`OpenError::Damaged`] when anything past the header
    /// is not right.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(kept): Tracked<Option<Kept<M>>>
        ensures
            r matches Ok(g) ==> g.inv(),
            kept matches Some(k) && k.holds(&memory) && k.nodes() < usize::MAX ==> r is Ok,
    ))]
    #[expect(
        clippy::let_and_return,
        reason = "`proof_with!` gives the slot only to a `let`"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that a graph the library saved always opens"
    )]
    pub fn open_checked(memory: M) -> Result<Self, OpenError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost contents = view(&memory);
            let ghost mem = memory;
            let tracked given = lemma_opening(kept, &memory);
            let ghost k = given@.0;
            let ghost ok = given@.1;
            let ghost ms = maps(k);
            let ghost id0 = k.saved.id();
            let ghost owned0 = k.saved.owned();
            let ghost model = k.saved.model();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(model) => Tracked(rest)))]
        let opened = Store::open_checked(memory);
        let (mut store, mut marks) = opened?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = store;
            let ghost m0 = marks;
            let ghost whole = rest.bytes();
            let tracked (roots, area) = rest.split((GRAPH_AREA - GRAPH_ROOTS) as nat);
            let tracked (index_slot, roots) = roots.split(8);
            let tracked (column_slot, gap) = roots.split(8);
            let tracked mut spills = Map::<int, Span>::tracked_empty();
            if ok {
                assert(area.bytes() =~= contents.subrange(GRAPH_AREA as int, PAGE as int));
                lemma_opened(k, &mem, &s0, m0, area);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area), Tracked(gap), Ghost(contents));
        let Some(labels) = Labels::checked(&mut store, &mut marks) else {
            return Err(OpenError::Damaged);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = store;
            let ghost m1 = marks;
            if ok {
                lemma_labels_read(k, &mem, m0, m1, area, &labels);
                assert forall|i: int| 0 <= i < s1.nodes() implies #[trigger] s1.record_bytes(i)
                    == k.store.record_bytes(i) by {
                    assert(s1.record_bytes(i) == s0.record_bytes(i));
                    assert(s0.spec_record_at(i) == k.store.spec_record_at(i));
                }
                lemma_spills_left(k, &mem, &s1, m1);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Tracked(&mut spills),
            Ghost(spills_as(k, &s1)),
            Ghost(contents)
        );
        let rise = super::check::spills_checked(&mut store, &mut marks);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = store;
            let ghost m2 = marks;
            let ghost kp = index_as(k, &s2, index_slot);
            let ghost kc_slot = column_slot;
            if ok {
                assert(rise);
                lemma_spills_took(k, &mem, &s1, m1, m2);
                assert(index_slot.bytes() =~= contents.subrange(GRAPH_ROOTS as int, GRAPH_ROOTS + 8));
                assert(column_slot.bytes() =~= contents.subrange(GRAPH_ROOTS + 8, GRAPH_ROOTS + 16));
                assert(s2.nodes() == k.store.nodes());
                lemma_index_left(k, &mem, &s2, m2, index_slot);
            }
        }
        let postings = if rise {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(index_slot), Ghost(kp), Ghost(contents));
            let checked = Postings::checked(&mut store, &mut marks);
            checked
        } else {
            None
        };
        let Some(postings) = postings else {
            return Err(OpenError::Damaged);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s3 = store;
            let ghost m3 = marks;
            let ghost kc = values_as(k, &s3, kc_slot);
            if ok {
                postings.lemma_left_alike(&kp, &s3, m3, contents);
                lemma_index_took(k, &mem, m2, m3, 2, k.postings.named().parts(), kp.parts(), s2.id());
                lemma_values_left(k, &mem, &s3, m3, kc_slot);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(column_slot), Ghost(kc), Ghost(contents));
        let Some(columns) = Columns::checked(&mut store, &mut marks) else {
            return Err(OpenError::Damaged);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s4 = store;
            let ghost m4 = marks;
            if ok {
                lemma_index_took(k, &mem, m3, m4, 4, k.columns.named().parts(), kc.parts(), s3.id());
                if s4.nodes() < usize::MAX {
                    assert forall|i: int| 0 <= i < s4.nodes() implies #[trigger] s4.spec_record_at(i)
                        == k.store.spec_record_at(i) && s4.record_bytes(i) == k.store.record_bytes(i) by {
                        assert(s4.spec_record_at(i) == s0.spec_record_at(i));
                        assert(s4.record_bytes(i) == s0.record_bytes(i));
                        assert(s0.spec_record_at(i) == k.store.spec_record_at(i));
                    }
                    lemma_nodes_left(k, &mem, &s4, m4, &labels);
                }
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(k.heads) => Ghost(all)))]
        let found = super::buckets::nodes_checked(&store, &labels, &mut marks);
        let Some((edges, census)) = found else {
            return Err(OpenError::Damaged);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost fine = ok && s4.nodes() < usize::MAX;
            if fine {
                assert(store.tally_fields() == k.store.tally_fields());
                assert(store.census_fields() == k.store.census_fields());
                assert(half(&store, &labels, k.heads, Direction::Outgoing) == half(&k.store, &k.labels, k.heads, Direction::Outgoing));
                assert(half(&store, &labels, k.heads, Direction::Undirected) == half(&k.store, &k.labels, k.heads, Direction::Undirected));
                assert(in_state(&store, store.nodes(), NodeState::Deleting) == in_state(&k.store, k.store.nodes(), NodeState::Deleting));
                assert(in_state(&store, store.nodes(), NodeState::Deleted) == in_state(&k.store, k.store.nodes(), NodeState::Deleted));
            }
        }
        let Some(tally) = Tally::checked(store.read_tally(), store.read_census(), (edges, census))
        else {
            return Err(OpenError::Damaged);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_most_nodes();
            postings.lemma_wf_moved(&store, &s3);
            assert forall|n: int| 0 <= n < s2.nodes() implies mark_of(&store, n) == mark_of(&s2, n)
                && tail_of(&store, n) == tail_of(&s2, n) by {
                assert(store.record_bytes(n) == s2.record_bytes(n));
            }
            lemma_rise_same(&store, &s2, spills, &postings);
            if fine {
                assert forall|n: int| 0 <= n < store.nodes() implies #[trigger] word_of(&store, n) == word_of(&k.store, n) by {
                    assert(store.record_bytes(n) == s0.record_bytes(n));
                    assert(s0.spec_record_at(n) == k.store.spec_record_at(n));
                    assert(word_of(&store, n) == word_of(&s1, n));
                }
                assert forall|n: int| 0 <= n < store.nodes() && !is_inline(#[trigger] word_of(&store, n))
                    implies spills[n].bytes() == k.spills[n].bytes() by {
                    assert(word_of(&store, n) == word_of(&s1, n));
                }
                lemma_index_alike(k, &mem, &postings, &store, spills);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(all), Tracked(spills));
        let graph = Self::assemble(store, labels, (postings, columns), tally);
        if graph.index_checked() {
            Ok(graph)
        } else {
            Err(OpenError::Damaged)
        }
    }
}
