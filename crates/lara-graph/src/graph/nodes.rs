//! What a node holds besides its edges: its labels and its values in columns ([`columns`]).
//!
//! A node's labels are a set of them, rising, kept in the seven bytes of its record past its
//! mark while they fit ([`inline`]), else in an extent held aside ([`aside`]).

mod agree;
mod aside;
mod buckets;
mod check;
mod columns;
mod first;
pub(super) mod fresh;
mod index;
mod inline;
mod open;
mod pair;
mod sides;
mod spill;
mod visit;

#[cfg(verus_keep_ghost)]
pub(super) use crate::node::listed::listed;
#[cfg(verus_keep_ghost)]
pub(super) use columns::{kind_in, value_in, width_in};
#[cfg(verus_keep_ghost)]
pub(super) use inline::{count_of, is_inline, unpacked};
#[cfg(verus_keep_ghost)]
pub(super) use spill::{class_of, spilled_at, spilled_count};

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::*;
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
use crate::edge::NodeId;
use crate::error::Error;
use crate::node::NodeState;
use crate::node::label::NodeLabel;
use crate::node::label::{copied, found, gather, rises, seek};
#[cfg(verus_keep_ghost)]
use crate::node::label::{label_numbers, rising};
#[cfg(verus_keep_ghost)]
use crate::node::label::{
    lemma_insert_set, lemma_remove_set, lemma_rising_insert, lemma_rising_remove,
};
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A node's record's offset, mark and word of labels, as read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Tail {
    at: u64,
    mark: u8,
    word: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// The graph is `before` but for `v`'s labels: the same nodes, edges, widths and states, and
    /// every other node's labels.
    pub open spec fn relabeled(&self, before: &Self, v: NodeId) -> bool {
        &&& self.nodes() == before.nodes()
        &&& self.edges() == before.edges()
        &&& self.undirected() == before.undirected()
        &&& forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l)
        &&& forall|n: NodeId| n.number() < before.nodes() ==> #[trigger] self.state(n) == before.state(n)
        &&& forall|n: NodeId| n.number() < before.nodes() && n.number() != v.number()
            ==> #[trigger] self.labels_of(n) == before.labels_of(n)
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Replaces `out` with `v`'s labels, rising.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r is Ok ==> v.number() < self.nodes() && label_numbers(final(out)@) == self.labels_of(v),
            r is Err ==> v.number() >= self.nodes() && r == Err::<(), Error>(Error::UnknownNode),
    ))]
    pub(crate) fn node_labels_into(
        &self,
        v: NodeId,
        out: &mut Vec<NodeLabel>,
    ) -> Result<(), Error> {
        let tail = self.tail(v)?;
        out.clear();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(label_numbers(out@) =~= Seq::<u16>::empty());
            assert(label_numbers(out@) + self.labels_of(v) =~= self.labels_of(v));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        self.read_labels(tail.word, out);
        Ok(())
    }

    /// Whether `v` has `label`.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(has) ==> v.number() < self.nodes() && has == self.labels_of(v).contains(label.number()),
            r is Err ==> v.number() >= self.nodes() && r == Err::<bool, Error>(Error::UnknownNode),
    ))]
    #[inline]
    pub fn has_node_label(&self, v: NodeId, label: NodeLabel) -> Result<bool, Error> {
        let tail = self.tail(v)?;
        if spill::fields(tail.word).is_none() {
            return Ok(inline::has(tail.word, label));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        let has = self.holds_label(tail.word, label);
        Ok(has)
    }

    /// Makes `labels` `v`'s labels (in any order; repeats count once).
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted,
    /// [`Error::TooManyLabels`] when there are more than a node keeps,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when they need room there is
    /// none of. On error its labels are as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).relabeled(old(self), v),
            r is Ok ==> final(self).labels_of(v).to_set() == label_numbers(labels@).to_set(),
            r is Err ==> final(self).labels_of(v) == old(self).labels_of(v),
            v.number() >= old(self).nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
            v.number() < old(self).nodes() && old(self).state(v) == NodeState::Deleted
                ==> r == Err::<(), Error>(Error::Deleted),
    ))]
    pub(crate) fn set_node_labels(&mut self, v: NodeId, labels: &[NodeLabel]) -> Result<(), Error> {
        let tail = self.labelable(v)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        let was = self.labels_read(&tail);
        if rises(labels) {
            self.relabel(v, &tail, &was, labels)?;
            return Ok(());
        }
        let set = gather(labels);
        self.relabel(v, &tail, &was, &set)?;
        Ok(())
    }

    /// Gives `v` `label`; `Ok(false)` when it had it.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted,
    /// [`Error::TooManyLabels`] when it has the most labels a node keeps,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when its labels need room
    /// there is none of. On error its labels are as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).relabeled(old(self), v),
            r == Ok::<bool, Error>(true) ==> !old(self).labels_of(v).contains(label.number())
                && final(self).labels_of(v).len() == old(self).labels_of(v).len() + 1
                && final(self).labels_of(v).to_set() == old(self).labels_of(v).to_set().insert(label.number()),
            r == Ok::<bool, Error>(false) ==> old(self).labels_of(v).contains(label.number())
                && final(self).labels_of(v) == old(self).labels_of(v),
            r is Err ==> final(self).labels_of(v) == old(self).labels_of(v),
            v.number() >= old(self).nodes() ==> r == Err::<bool, Error>(Error::UnknownNode),
            v.number() < old(self).nodes() && old(self).state(v) == NodeState::Deleted
                ==> r == Err::<bool, Error>(Error::Deleted),
    ))]
    pub fn add_node_label(&mut self, v: NodeId, label: NodeLabel) -> Result<bool, Error> {
        let tail = self.labelable(v)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        let mut ls = self.labels_read(&tail);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.labels_of(v);
        }
        let i = seek(&ls, label);
        if found(&ls, i, label) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(was[i as int] == label.number());
            }
            return Ok(false);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < was.len() implies #[trigger] was[j] != label.number() by {
                if j < i {
                    assert(ls@[j].number() < label.number());
                } else {
                    assert(was[i as int] <= was[j]);
                }
            }
        }
        let before = copied(&ls);
        ls.insert(i, label);
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = label_numbers(ls@);
            assert(now =~= was.insert(i as int, label.number()));
            lemma_rising_insert(was, i as int, label.number());
            lemma_insert_set(was, i as int, label.number());
        }
        self.relabel(v, &tail, &before, &ls)?;
        Ok(true)
    }

    /// Takes `label` from `v`; `Ok(false)` when it did not have it.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when its labels need room
    /// there is none of. On error its labels are as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).relabeled(old(self), v),
            r == Ok::<bool, Error>(true) ==> old(self).labels_of(v).contains(label.number())
                && final(self).labels_of(v).len() + 1 == old(self).labels_of(v).len()
                && final(self).labels_of(v).to_set() == old(self).labels_of(v).to_set().remove(label.number()),
            r == Ok::<bool, Error>(false) ==> !old(self).labels_of(v).contains(label.number())
                && final(self).labels_of(v) == old(self).labels_of(v),
            r is Err ==> final(self).labels_of(v) == old(self).labels_of(v),
            v.number() >= old(self).nodes() ==> r == Err::<bool, Error>(Error::UnknownNode),
            v.number() < old(self).nodes() && old(self).state(v) == NodeState::Deleted
                ==> r == Err::<bool, Error>(Error::Deleted),
    ))]
    pub fn remove_node_label(&mut self, v: NodeId, label: NodeLabel) -> Result<bool, Error> {
        let tail = self.labelable(v)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        let mut ls = self.labels_read(&tail);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.labels_of(v);
        }
        let i = seek(&ls, label);
        if !found(&ls, i, label) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| 0 <= j < was.len() implies #[trigger] was[j] != label.number() by {
                    if j < i {
                        assert(ls@[j].number() < label.number());
                    } else if j > i {
                        assert(was[i as int] < was[j]);
                    }
                }
            }
            return Ok(false);
        }
        let before = copied(&ls);
        ls.remove(i);
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = label_numbers(ls@);
            assert(now =~= was.remove(i as int));
            lemma_rising_remove(was, i as int);
            lemma_remove_set(was, i as int);
        }
        self.relabel(v, &tail, &before, &ls)?;
        Ok(true)
    }

    /// Takes all of `v`'s labels away, and `v` from their postings.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            old(self).state(v) != NodeState::Deleted,
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).relabeled(old(self), v),
            final(self).labels_of(v).len() == 0,
    ))]
    pub(super) fn unlabel(&mut self, v: NodeId) {
        let Ok(tail) = self.labelable(v) else {
            return;
        };
        if tail.word == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(count_of(0) == 0);
                assert(labels_in(self.spills@, v.number() as int, 0) =~= Seq::<u16>::empty());
            }
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        let was = self.labels_read(&tail);
        let cleared = self.relabel(v, &tail, &was, &[]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cleared is Ok);
            assert(label_numbers(Seq::<NodeLabel>::empty()).len() == 0);
        }
        // Clearing takes no room, so it cannot fail.
        let _ = cleared;
    }

    /// `v`'s labels, given its tail.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(v): Ghost<NodeId>
        requires
            self.inv(),
            v.number() < self.nodes(),
            tail.word == word_of(&self.store, v.number() as int),
        ensures
            label_numbers(r@) == self.labels_of(v),
            rising(self.labels_of(v)),
    ))]
    fn labels_read(&self, tail: &Tail) -> Vec<NodeLabel> {
        let mut ls = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(label_numbers(ls@) + self.labels_of(v) =~= self.labels_of(v));
            assert(labels_at(&self.store, self.spills@, v.number() as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        self.read_labels(tail.word, &mut ls);
        ls
    }

    /// As [`Self::tail`], for a node that may take labels: one not deleted.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(t) ==> {
                &&& v.number() < self.nodes()
                &&& self.state(v) != NodeState::Deleted
                &&& t.at == self.store.spec_record_at(v.number() as int)
                &&& t.word == word_of(&self.store, v.number() as int)
            },
            v.number() >= self.nodes() ==> r == Err::<Tail, Error>(Error::UnknownNode),
            v.number() < self.nodes() && self.state(v) == NodeState::Deleted ==> r == Err::<Tail, Error>(Error::Deleted),
            r is Err ==> r == Err::<Tail, Error>(Error::UnknownNode) || r == Err::<Tail, Error>(Error::Deleted),
            r == Err::<Tail, Error>(Error::UnknownNode) ==> v.number() >= self.nodes(),
            r == Err::<Tail, Error>(Error::Deleted) ==> self.state(v) == NodeState::Deleted,
    ))]
    fn labelable(&self, v: NodeId) -> Result<Tail, Error> {
        let tail = self.tail(v)?;
        match NodeState::of(tail.mark) {
            NodeState::Deleted => Err(Error::Deleted),
            NodeState::Live | NodeState::Deleting => Ok(tail),
        }
    }
}
