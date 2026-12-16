//! Opening a graph checked through, taking nothing on trust: the header, the label table, every
//! node's labels, record and buckets, the label postings, the columns, and that the buckets
//! agree on every edge.

#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
use crate::error::OpenError;
use crate::graph::Graph;
use crate::graph::count::Tally;
#[cfg(verus_keep_ghost)]
use crate::graph::model::{lemma_rise_same, mark_of, tail_of};
use crate::labels::Labels;
use crate::node::columns::Columns;
use crate::node::postings::Postings;
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{GRAPH_AREA, GRAPH_ROOTS, Span, lemma_narrowed};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(g) ==> g.inv(),
    ))]
    pub fn open_checked(memory: M) -> Result<Self, OpenError> {
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(rest)))]
        let opened = Store::open_checked(memory);
        let (mut store, mut marks) = opened?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = store;
            let ghost m0 = marks;
            let tracked (roots, area) = rest.split((GRAPH_AREA - GRAPH_ROOTS) as nat);
            let tracked (index_slot, roots) = roots.split(8);
            let tracked (column_slot, _) = roots.split(8);
            let tracked mut spills = Map::<int, Span>::tracked_empty();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area));
        let Some(labels) = Labels::checked(&mut store, &mut marks) else {
            return Err(OpenError::Damaged);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = store;
            let ghost m1 = marks;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut spills));
        let rise = super::check::spills_checked(&mut store, &mut marks);
        if !rise {
            return Err(OpenError::Damaged);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(index_slot));
        let Some(postings) = Postings::checked(&mut store, &mut marks) else {
            return Err(OpenError::Damaged);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s3 = store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(column_slot));
        let Some(columns) = Columns::checked(&mut store, &mut marks) else {
            return Err(OpenError::Damaged);
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Ghost(all)))]
        let found = super::buckets::nodes_checked(&store, &labels, &mut marks);
        let Some((edges, census)) = found else {
            return Err(OpenError::Damaged);
        };
        let (fields, nodes) = (store.read_tally(), store.read_census());
        if fields.3 == 0
            && (fields.0 != edges.0
                || fields.1 != edges.1
                || fields.2 != edges.2
                || nodes.0 != census.0
                || nodes.1 != census.1)
        {
            return Err(OpenError::Damaged);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_most_nodes();
            postings.lemma_wf_moved(&store, &s3);
            assert forall|n: int| 0 <= n < s2.nodes() implies mark_of(&store, n) == mark_of(&s2, n)
                && tail_of(&store, n) == tail_of(&s2, n) by {
                assert(store.record_bytes(n) == s2.record_bytes(n));
            }
            lemma_rise_same(&store, &s2, spills, &postings);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(
            Ghost((edges.0 as nat, edges.1 as nat, edges.2 as nat)),
            Ghost((census.0 as nat, census.1 as nat))
        );
        let tally = Tally::read(fields, nodes);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(all), Tracked(spills));
        let graph = Self::assemble(store, labels, (postings, columns), tally);
        if !graph.index_checked() {
            return Err(OpenError::Damaged);
        }
        Ok(graph)
    }
}
