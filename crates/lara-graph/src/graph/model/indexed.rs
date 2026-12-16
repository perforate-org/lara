//! What the label postings say of the graph: which nodes have each label, and how many do.

use super::node_labels;
use crate::node::postings::Postings;
#[cfg(verus_keep_ghost)]
use crate::store::memory::Memory;
use crate::store::{Span, Store};
use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

verus! {

/// The nodes below `nodes` that `has` says have label `l`.
pub(in crate::graph) open spec fn with_label(nodes: nat, marked: spec_fn(int, int) -> bool, l: int) -> Set<int> {
    set_int_range(0, nodes as int).filter(|n: int| marked(n, l))
}

/// The postings say which nodes below `nodes` have each label, as `marked(n, l)` does, and how
/// many do.
pub(in crate::graph) open spec fn index_by(postings: &Postings, nodes: nat, marked: spec_fn(int, int) -> bool) -> bool {
    &&& forall|l: int, n: int| 0 <= l < 65536 && 0 <= n < 0x1_0000_0000 ==> #[trigger] postings.has(l, n) == (n < nodes && marked(n, l))
    &&& forall|l: int| 0 <= l < 65536 ==> #[trigger] postings.spec_count(l) as int == with_label(nodes, marked, l).len()
}

/// Whether node `n`'s labels hold `l`.
pub(in crate::graph) open spec fn has_label<M: Memory>(store: &Store<M>, spills: Map<int, Span>) -> spec_fn(int, int) -> bool {
    |n: int, l: int| node_labels(store, spills, n).contains(l as u16)
}

/// The postings are held, and say which nodes have each label, and how many do.
pub(in crate::graph) open spec fn indexed<M: Memory>(store: &Store<M>, spills: Map<int, Span>, postings: &Postings) -> bool {
    &&& postings.wf(store)
    &&& index_by(postings, store.nodes(), has_label(store, spills))
}

/// The postings say as much of nodes that say the same, and of more nodes that have no labels.
pub(in crate::graph) proof fn lemma_index_same(postings: &Postings, nodes: nat, marked: spec_fn(int, int) -> bool, more: nat, now: spec_fn(int, int) -> bool)
    requires
        index_by(postings, nodes, marked),
        nodes <= more,
        forall|n: int, l: int| 0 <= n < nodes && 0 <= l < 65536 ==> #[trigger] now(n, l) == marked(n, l),
        forall|n: int, l: int| nodes <= n < more && 0 <= l < 65536 ==> !#[trigger] now(n, l),
    ensures
        index_by(postings, more, now),
{
    assert forall|l: int| 0 <= l < 65536 implies #[trigger] postings.spec_count(l) as int == with_label(more, now, l).len() by {
        assert(with_label(more, now, l) =~= with_label(nodes, marked, l));
    }
}

/// Fewer nodes have a label than there are nodes, when node `v` lacks it.
pub(in crate::graph) proof fn lemma_at_most(nodes: nat, marked: spec_fn(int, int) -> bool, l: int, v: int)
    requires
        0 <= v < nodes,
        !marked(v, l),
    ensures
        with_label(nodes, marked, l).len() < nodes,
{
    let all = set_int_range(0, nodes as int);
    lemma_int_range(0, nodes as int);
    assert(all.contains(v));
    lemma_len_subset(with_label(nodes, marked, l), all.remove(v));
}

/// The postings say as much once node `v` has label `l` besides, where they recorded it.
pub(in crate::graph) proof fn lemma_index_added(after: &Postings, before: &Postings, nodes: nat, marked: spec_fn(int, int) -> bool,
    now: spec_fn(int, int) -> bool, v: int, l: int)
    requires
        index_by(before, nodes, marked),
        0 <= v < nodes,
        0 <= l < 65536,
        !marked(v, l),
        now(v, l),
        forall|n: int, m: int| 0 <= n < nodes && 0 <= m < 65536 && (n != v || m != l) ==> #[trigger] now(n, m) == marked(n, m),
        forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x1_0000_0000 ==> #[trigger] after.has(m, k)
            == (before.has(m, k) || (m == l && k == v)),
        forall|m: int| 0 <= m < 65536 ==> #[trigger] after.spec_count(m)
            == if m == l { before.spec_count(m) + 1 } else { before.spec_count(m) as int },
    ensures
        index_by(after, nodes, now),
{
    assert forall|m: int| 0 <= m < 65536 implies #[trigger] after.spec_count(m) as int == with_label(nodes, now, m).len() by {
        if m == l {
            assert(with_label(nodes, now, m) =~= with_label(nodes, marked, m).insert(v));
        } else {
            assert(with_label(nodes, now, m) =~= with_label(nodes, marked, m));
        }
    }
}

/// The postings say as much once node `v` no longer has label `l`, where they recorded it.
pub(in crate::graph) proof fn lemma_index_removed(after: &Postings, before: &Postings, nodes: nat, marked: spec_fn(int, int) -> bool,
    now: spec_fn(int, int) -> bool, v: int, l: int)
    requires
        index_by(before, nodes, marked),
        0 <= v < nodes,
        0 <= l < 65536,
        marked(v, l),
        !now(v, l),
        forall|n: int, m: int| 0 <= n < nodes && 0 <= m < 65536 && (n != v || m != l) ==> #[trigger] now(n, m) == marked(n, m),
        forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 0x1_0000_0000 ==> #[trigger] after.has(m, k)
            == (before.has(m, k) && !(m == l && k == v)),
        forall|m: int| 0 <= m < 65536 ==> #[trigger] after.spec_count(m)
            == if m == l { before.spec_count(m) - 1 } else { before.spec_count(m) as int },
    ensures
        index_by(after, nodes, now),
{
    assert forall|m: int| 0 <= m < 65536 implies #[trigger] after.spec_count(m) as int == with_label(nodes, now, m).len() by {
        if m == l {
            assert(with_label(nodes, now, m) =~= with_label(nodes, marked, m).remove(v));
        } else {
            assert(with_label(nodes, now, m) =~= with_label(nodes, marked, m));
        }
    }
}

/// A node that has a label is counted with it.
pub(in crate::graph) proof fn lemma_counted(postings: &Postings, nodes: nat, marked: spec_fn(int, int) -> bool, v: int, l: int)
    requires
        index_by(postings, nodes, marked),
        0 <= v < nodes,
        0 <= l < 65536,
        marked(v, l),
    ensures
        postings.spec_count(l) >= 1,
{
    assert(with_label(nodes, marked, l).contains(v));
}

} // verus!
