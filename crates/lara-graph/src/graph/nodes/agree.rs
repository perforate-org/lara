//! Checking the label postings against the nodes' own labels, for a graph opened with nothing
//! saved: every label a node has, the postings say it has, and they count as many nodes with
//! each label as have it, so that they say no more.

use crate::edge::NodeId;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::indexed::{has_label, index_by, with_label};
#[cfg(verus_keep_ghost)]
use crate::graph::model::{labels_at, node_labels};
use crate::node::label::NodeLabel;
#[cfg(verus_keep_ghost)]
use crate::node::label::{label_numbers, rising};
#[cfg(verus_keep_ghost)]
use crate::node::postings::Postings;
#[cfg(verus_keep_ghost)]
use crate::node::postings::check::held_below;
use crate::store::memory::Memory;
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{lemma_int_range, lemma_subset_equality, set_int_range};

#[cfg(verus_keep_ghost)]
verus! {

/// The nodes below `k + 1` with a label are those below `k`, and node `k` if it has it.
proof fn lemma_with_next(k: nat, marked: spec_fn(int, int) -> bool, l: int)
    ensures
        with_label(k + 1, marked, l).len()
            == with_label(k, marked, l).len() + if marked(k as int, l) { 1nat } else { 0nat },
{
    broadcast use vstd::set::group_set_lemmas;
    lemma_int_range(0, k as int);
    lemma_int_range(0, k as int + 1);
    let a = with_label(k, marked, l);
    let b = with_label(k + 1, marked, l);
    if marked(k as int, l) {
        assert(b =~= a.insert(k as int));
        assert(!a.contains(k as int));
    } else {
        assert(b =~= a);
    }
}

/// Postings that say every node with a label has it, and count no more than have it, say
/// which nodes have it and no others.
proof fn lemma_indexed(p: &Postings, nodes: nat, marked: spec_fn(int, int) -> bool)
    requires
        nodes <= 0x1_0000_0000,
        forall|l: int| 0 <= l < 65536 ==> #[trigger] held_below(p, l, 0x1_0000_0000).len() == p.spec_count(l),
        forall|l: int| 0 <= l < 65536 ==> #[trigger] with_label(nodes, marked, l).len() == p.spec_count(l),
        forall|n: int, l: int| 0 <= n < nodes && 0 <= l < 65536 && #[trigger] marked(n, l) ==> p.has(l, n),
    ensures
        index_by(p, nodes, marked),
{
    lemma_int_range(0, nodes as int);
    lemma_int_range(0, 0x1_0000_0000);
    assert forall|l: int| 0 <= l < 65536 implies #[trigger] with_label(nodes, marked, l) == held_below(p, l, 0x1_0000_0000) by {
        let a = with_label(nodes, marked, l);
        let b = held_below(p, l, 0x1_0000_0000);
        assert(a.subset_of(b)) by {
            assert forall|n: int| a.contains(n) implies b.contains(n) by {
                assert(marked(n, l));
            }
        }
        lemma_subset_equality(a, b);
    }
    assert forall|l: int, n: int| 0 <= l < 65536 && 0 <= n < 0x1_0000_0000
        implies #[trigger] p.has(l, n) == (n < nodes && marked(n, l)) by {
        assert(held_below(p, l, 0x1_0000_0000).contains(n) == p.has(l, n));
        assert(with_label(nodes, marked, l).contains(n) == (n < nodes && marked(n, l)));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Whether the label postings say of every node what its labels say, and count as many
    /// nodes with each label as have it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.shaped(),
            self.postings.wf(&self.store),
            forall|l: int| 0 <= l < 65536
                ==> #[trigger] held_below(&self.postings, l, 0x1_0000_0000).len() == self.postings.spec_count(l),
        ensures
            r <==> index_by(&self.postings, self.store.nodes(), has_label(&self.store, self.spills@)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::indexing_slicing,
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "Verus proves the indices in bounds and a node's number a `u32`"
    )]
    pub(in crate::graph) fn index_checked(&self) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost marked = has_label(&self.store, self.spills@);
            let ghost idx = index_by(&self.postings, self.store.nodes(), marked);
            self.store.lemma_most_nodes();
        }
        let count = self.store.node_count();
        let mut counts: Vec<u64> = vec![0; 65536];
        let mut ls: Vec<NodeLabel> = Vec::new();
        let mut n: u64 = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|l: int| 0 <= l < 65536 implies #[trigger] counts@[l] == with_label(0, marked, l).len() by {
                lemma_int_range(0, 0);
                assert(with_label(0, marked, l) =~= Set::<int>::empty());
            }
        }
        // Bound: nodes: once a node.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= count,
                count == self.store.nodes(),
                counts@.len() == 65536,
                forall|l: int| 0 <= l < 65536 ==> #[trigger] counts@[l] == with_label(n as nat, marked, l).len(),
                forall|l: int| 0 <= l < 65536 ==> #[trigger] counts@[l] <= n,
                forall|m: int, l: int| 0 <= m < n && 0 <= l < 65536 && #[trigger] marked(m, l)
                    ==> self.postings.has(l, m),
            decreases count - n,
        ))]
        while n < count {
            let v = NodeId::new(n as u32);
            let Ok(tail) = self.tail(v) else {
                return false;
            };
            ls.clear();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(label_numbers(ls@) =~= Seq::<u16>::empty());
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(v));
            self.read_labels(tail.word, &mut ls);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost labels = label_numbers(ls@);
                assert(labels =~= node_labels(&self.store, self.spills@, n as int));
                assert(labels_at(&self.store, self.spills@, n as int));
                assert(rising(labels));
                let ghost base = counts@;
                if idx {
                    assert forall|i: int| 0 <= i < ls@.len() implies self.postings.has(labels[i] as int, n as int) by {
                        assert(labels.contains(labels[i]));
                        assert(marked(n as int, labels[i] as int));
                    }
                }
            }
            if !self.labels_checked(&ls, n, &mut counts) {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|l: int| 0 <= l < 65536 implies #[trigger] counts@[l] == with_label((n + 1) as nat, marked, l).len() by {
                    lemma_with_next(n as nat, marked, l);
                    assert(marked(n as int, l) == labels.contains(l as u16));
                }
            }
            n += 1;
        }
        let mut l: u16 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == count == self.store.nodes(),
                counts@.len() == 65536,
                forall|k: int| 0 <= k < 65536 ==> #[trigger] counts@[k] == with_label(n as nat, marked, k).len(),
                forall|k: int| 0 <= k < l ==> #[trigger] with_label(n as nat, marked, k).len() == self.postings.spec_count(k),
            decreases 65536 - l,
        ))]
        loop {
            if counts[usize::from(l)] != u64::from(self.postings.count(&self.store, l)) {
                return false;
            }
            if l == u16::MAX {
                break;
            }
            l += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_indexed(&self.postings, n as nat, marked);
        }
        true
    }

    /// Whether the postings say node `n` has each of `ls`, its labels, which rise: counted in
    /// `counts` when they do.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.shaped(),
            self.postings.wf(&self.store),
            n < 0x1_0000_0000,
            old(counts)@.len() == 65536,
            forall|l: int| 0 <= l < 65536 ==> #[trigger] old(counts)@[l] <= n,
            rising(label_numbers(ls@)),
        ensures
            final(counts)@.len() == 65536,
            r ==> forall|l: int| 0 <= l < 65536 ==> #[trigger] final(counts)@[l]
                == old(counts)@[l] + if label_numbers(ls@).contains(l as u16) { 1int } else { 0 },
            r ==> forall|l: int| 0 <= l < 65536 ==> #[trigger] final(counts)@[l] <= n + 1,
            r <==> forall|i: int| 0 <= i < ls@.len() ==> self.postings.has(label_numbers(ls@)[i] as int, n as int),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves the indices in bounds"
    )]
    #[expect(
        clippy::ptr_arg,
        reason = "Verus updates an element of a `Vec` in place, not of a slice"
    )]
    fn labels_checked(&self, ls: &[NodeLabel], n: u64, counts: &mut Vec<u64>) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost labels = label_numbers(ls@);
            let ghost base = counts@;
        }
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= ls@.len(),
                labels == label_numbers(ls@),
                counts@.len() == 65536,
                forall|l: int| 0 <= l < 65536 ==> #[trigger] counts@[l]
                    == base[l] + if labels.take(j as int).contains(l as u16) { 1int } else { 0 },
                forall|i: int| 0 <= i < j ==> self.postings.has(labels[i] as int, n as int),
            decreases ls@.len() - j,
        ))]
        while j < ls.len() {
            let label = ls[j].id();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(labels[j as int] == label);
            }
            if !self.postings.has_node(&self.store, label, n) {
                return false;
            }
            let k = usize::from(label);
            counts[k] += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(labels[j as int] == label);
                assert(!labels.take(j as int).contains(label)) by {
                    if labels.take(j as int).contains(label) {
                        let i = choose|i: int| 0 <= i < j && #[trigger] labels.take(j as int)[i] == label;
                        assert(labels[i] < labels[j as int]);
                    }
                }
                assert(labels.take(j + 1) =~= labels.take(j as int).push(label));
                assert forall|l: int| 0 <= l < 65536 implies #[trigger] counts@[l]
                    == base[l] + if labels.take(j + 1).contains(l as u16) { 1int } else { 0 } by {
                    let x = l as u16;
                    if labels.take(j as int).contains(x) {
                        let i = choose|i: int| 0 <= i < j && #[trigger] labels.take(j as int)[i] == x;
                        assert(labels.take(j + 1)[i] == x);
                    }
                    if x == label {
                        assert(labels.take(j + 1)[j as int] == x);
                    }
                    if labels.take(j + 1).contains(x) {
                        let i = choose|i: int| 0 <= i < j + 1 && #[trigger] labels.take(j + 1)[i] == x;
                        if i < j {
                            assert(labels.take(j as int)[i] == x);
                        }
                    }
                    assert((x == label) == (l == k));
                }
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(labels.take(j as int) =~= labels);
        }
        true
    }
}
