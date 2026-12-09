//! A node's labels: a set of them, rising, kept in the seven bytes of its record past its mark
//! while they fit ([`inline`]).

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::*;
use crate::edge::NodeId;
#[cfg(verus_keep_ghost)]
use crate::edge::{Direction, Label};
use crate::error::Error;
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::node::label::inline::{fits, is_inline, lemma_fits_fewer, unpacked};
use crate::node::label::{NodeLabel, inline, seek};
#[cfg(verus_keep_ghost)]
use crate::node::label::{label_numbers, rising};
use crate::record::MARK;
#[cfg(verus_keep_ghost)]
use crate::record::{RECORD, same_front};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u64, lemma_u64_short, u64_bytes};
use alloc::vec::Vec;
use lara_graph::Memory;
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
        &&& forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l)
        &&& forall|n: NodeId| n.number() < before.nodes() ==> #[trigger] self.state(n) == before.state(n)
        &&& forall|n: NodeId| n.number() < before.nodes() && n.number() != v.number()
            ==> #[trigger] self.labels_of(n) == before.labels_of(n)
    }
}

/// Labels rising with one put in where it goes still rise.
proof fn lemma_rising_insert(ls: Seq<u16>, i: int, l: u16)
    requires
        rising(ls),
        0 <= i <= ls.len(),
        forall|j: int| 0 <= j < i ==> ls[j] < l,
        i < ls.len() ==> ls[i] > l,
    ensures
        rising(ls.insert(i, l)),
{
    let more = ls.insert(i, l);
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies more[a] < more[b] by {
        if b < i {
        } else if b == i {
        } else if a < i {
            assert(more[b] == ls[b - 1]);
            if i < ls.len() {
                assert(ls[i] <= ls[b - 1] || i == b - 1);
            }
        } else if a == i {
            assert(more[b] == ls[b - 1]);
            assert(ls[i] <= ls[b - 1] || i == b - 1);
        } else {
            assert(more[a] == ls[a - 1] && more[b] == ls[b - 1]);
        }
    }
}

/// Labels rising with one taken out still rise.
proof fn lemma_rising_remove(ls: Seq<u16>, i: int)
    requires
        rising(ls),
        0 <= i < ls.len(),
    ensures
        rising(ls.remove(i)),
{
    let fewer = ls.remove(i);
    assert forall|a: int, b: int| 0 <= a < b < fewer.len() implies fewer[a] < fewer[b] by {
        let x = if a < i { a } else { a + 1 };
        let y = if b < i { b } else { b + 1 };
        assert(fewer[a] == ls[x] && fewer[b] == ls[y]);
    }
}

/// Putting `l` in a sequence puts it in its set.
proof fn lemma_insert_set(ls: Seq<u16>, i: int, l: u16)
    requires
        0 <= i <= ls.len(),
    ensures
        ls.insert(i, l).to_set() == ls.to_set().insert(l),
{
    let more = ls.insert(i, l);
    assert forall|x: u16| more.to_set().contains(x) <==> ls.to_set().insert(l).contains(x) by {
        if more.contains(x) {
            let k = choose|k: int| 0 <= k < more.len() && more[k] == x;
            if k < i {
                assert(ls[k] == x);
            } else if k > i {
                assert(ls[k - 1] == x);
            }
        }
        if ls.contains(x) {
            let k = choose|k: int| 0 <= k < ls.len() && ls[k] == x;
            if k < i {
                assert(more[k] == x);
            } else {
                assert(more[k + 1] == x);
            }
        }
        if x == l {
            assert(more[i] == x);
        }
    }
    assert(more.to_set() =~= ls.to_set().insert(l));
}

/// Taking one out of rising labels takes it out of their set.
proof fn lemma_remove_set(ls: Seq<u16>, i: int)
    requires
        rising(ls),
        0 <= i < ls.len(),
    ensures
        ls.remove(i).to_set() == ls.to_set().remove(ls[i]),
{
    let fewer = ls.remove(i);
    assert forall|x: u16| fewer.to_set().contains(x) <==> ls.to_set().remove(ls[i]).contains(x) by {
        if fewer.contains(x) {
            let k = choose|k: int| 0 <= k < fewer.len() && fewer[k] == x;
            if k < i {
                assert(ls[k] == x && ls[k] < ls[i]);
            } else {
                assert(ls[k + 1] == x && ls[i] < ls[k + 1]);
            }
        }
        if ls.contains(x) && x != ls[i] {
            let k = choose|k: int| 0 <= k < ls.len() && ls[k] == x;
            if k < i {
                assert(fewer[k] == x);
            } else {
                assert(k != i);
                assert(fewer[k - 1] == x);
            }
        }
    }
    assert(fewer.to_set() =~= ls.to_set().remove(ls[i]));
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
    pub fn node_labels(&self, v: NodeId, out: &mut Vec<NodeLabel>) -> Result<(), Error> {
        let tail = self.tail(v)?;
        out.clear();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(label_numbers(out@) =~= Seq::<u16>::empty());
            assert(label_numbers(out@) + unpacked(tail.word) =~= unpacked(tail.word));
        }
        inline::unpack(tail.word, out);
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
    pub fn has_node_label(&self, v: NodeId, label: NodeLabel) -> Result<bool, Error> {
        let tail = self.tail(v)?;
        Ok(inline::has(tail.word, label))
    }

    /// Gives `v` `label`; `Ok(false)` when it had it.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted,
    /// [`Error::TooManyLabels`] when its labels with `label` do not fit its record. On error the
    /// graph is unchanged.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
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
        let mut ls = Vec::new();
        inline::unpack(tail.word, &mut ls);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.labels_of(v);
            assert(label_numbers(Seq::empty()) + unpacked(tail.word) =~= unpacked(tail.word));
            assert(label_numbers(ls@) == was);
        }
        let i = seek(&ls, label);
        if Self::found(&ls, i, label) {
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
        ls.insert(i, label);
        let Some(word) = inline::pack(&ls) else {
            return Err(Error::TooManyLabels);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = label_numbers(ls@);
            assert(now =~= was.insert(i as int, label.number()));
            lemma_rising_insert(was, i as int, label.number());
            lemma_insert_set(was, i as int, label.number());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        self.put_word(tail.at, word);
        Ok(true)
    }

    /// Takes `label` from `v`; `Ok(false)` when it did not have it.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::Deleted`] when it is deleted. On
    /// error the graph is unchanged.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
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
        let mut ls = Vec::new();
        inline::unpack(tail.word, &mut ls);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.labels_of(v);
            assert(label_numbers(Seq::empty()) + unpacked(tail.word) =~= unpacked(tail.word));
            assert(label_numbers(ls@) == was);
        }
        let i = seek(&ls, label);
        if !Self::found(&ls, i, label) {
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
        ls.remove(i);
        let Some(word) = inline::pack(&ls) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(label_numbers(ls@) =~= was.remove(i as int));
                inline::lemma_word_fits(tail.word);
                lemma_fits_fewer(was, i as int);
            }
            return Err(Error::TooManyLabels);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = label_numbers(ls@);
            assert(now =~= was.remove(i as int));
            lemma_rising_remove(was, i as int);
            lemma_remove_set(was, i as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        self.put_word(tail.at, word);
        Ok(true)
    }

    /// `v`'s record's offset, mark and word of labels.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(t) ==> {
                &&& v.number() < self.nodes()
                &&& t.at == self.store.spec_record_at(v.number() as int)
                &&& t.mark == mark_of(&self.store, v.number() as int)
                &&& t.word == word_of(&self.store, v.number() as int)
                &&& is_inline(t.word)
                &&& unpacked(t.word) == self.labels_of(v)
                &&& rising(self.labels_of(v))
            },
            r is Err ==> v.number() >= self.nodes() && r == Err::<Tail, Error>(Error::UnknownNode),
    ))]
    fn tail(&self, v: NodeId) -> Result<Tail, Error> {
        let id = u64::from(v.index());
        if id >= self.store.node_count() {
            return Err(Error::UnknownNode);
        }
        let at = self.store.record_at(id);
        let mut bytes = [0; 8];
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(id));
        self.store.read_record(at, MARK, &mut bytes);
        let word = le::u64_from([
            bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], 0,
        ]);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = v.number() as int;
            self.store.lemma_record_len(n);
            assert(bytes@ == tail_of(&self.store, n));
            assert([bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], 0u8]@
                =~= tail_of(&self.store, n).subrange(1, 8).push(0));
            assert(is_inline(word_of(&self.store, n)));
        }
        Ok(Tail {
            at,
            mark: bytes[0],
            word,
        })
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
                &&& is_inline(t.word)
                &&& unpacked(t.word) == self.labels_of(v)
                &&& rising(self.labels_of(v))
            },
            v.number() >= self.nodes() ==> r == Err::<Tail, Error>(Error::UnknownNode),
            v.number() < self.nodes() && self.state(v) == NodeState::Deleted ==> r == Err::<Tail, Error>(Error::Deleted),
            r is Err ==> r == Err::<Tail, Error>(Error::UnknownNode) || r == Err::<Tail, Error>(Error::Deleted),
    ))]
    fn labelable(&self, v: NodeId) -> Result<Tail, Error> {
        let tail = self.tail(v)?;
        match NodeState::of(tail.mark) {
            NodeState::Deleted => Err(Error::Deleted),
            NodeState::Live | NodeState::Deleting => Ok(tail),
        }
    }

    /// Whether `ls` has `label` at `i`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (i < ls@.len() && ls@[i as int].number() == label.number()),
    ))]
    fn found(ls: &[NodeLabel], i: usize, label: NodeLabel) -> bool {
        match ls.get(i) {
            Some(at) => at.id() == label.id(),
            None => false,
        }
    }

    /// Writes `word` as `v`'s labels.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(v): Ghost<NodeId>
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            at == old(self).store.spec_record_at(v.number() as int),
            word < 0x100_0000_0000_0000,
            is_inline(word),
            rising(unpacked(word)),
        ensures
            final(self).inv(),
            final(self).relabeled(old(self), v),
            final(self).labels_of(v) == unpacked(word),
    ))]
    fn put_word(&mut self, at: u64, word: u64) {
        let b = le::u64_to(word);
        let data = [b[0], b[1], b[2], b[3], b[4], b[5], b[6]];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost n = v.number() as int;
            let ghost heads = self.heads@;
            s0.lemma_record_len(n);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v.number() as u64));
        self.store.write_record(at, MARK + 1, &data);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.store.lemma_record_len(n);
            assert forall|i: int| 0 <= i < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(i), s0.record_bytes(i)) by {
                if i == n {
                    assert(forall|k: int| 0 <= k < RECORD ==> #[trigger] self.store.record_bytes(i)[k] == s0.record_bytes(i)[k]);
                }
            }
            lemma_store_kept(&self.store, &s0, &self.labels, heads);
            assert(mark_of(&self.store, n) == mark_of(&s0, n));
            assert(old(self).edges() == half(&s0, &self.labels, heads, Direction::Out));
            lemma_alive_marked(&self.store, &s0, &self.labels, heads, n);
            lemma_u64();
            lemma_u64_short(word);
            assert(data@ =~= b@.subrange(0, 7));
            assert(tail_of(&self.store, n).subrange(1, 8) =~= data@);
            assert(tail_of(&self.store, n).subrange(1, 8).push(0) == b@);
            assert(u64_bytes(word).len() == 8);
            assert(word_of(&self.store, n) == word);
            assert forall|m: int| 0 <= m < s0.nodes() implies is_inline(#[trigger] word_of(&self.store, m))
                && rising(node_labels(&self.store, m)) by {
                if m != n {
                    assert(tail_of(&self.store, m) == tail_of(&s0, m));
                    assert(word_of(&self.store, m) == word_of(&s0, m));
                }
            }
            assert forall|m: NodeId| m.number() < s0.nodes() && m.number() != v.number()
                implies #[trigger] self.labels_of(m) == old(self).labels_of(m) by {
                assert(tail_of(&self.store, m.number() as int) == tail_of(&s0, m.number() as int));
            }
        }
    }
}
