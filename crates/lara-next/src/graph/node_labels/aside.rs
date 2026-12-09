//! Where a node's labels are kept: read from its record's word, or from the extent held aside
//! that the word names, and a set written in their place.

use super::Tail;
use super::inline;
#[cfg(verus_keep_ghost)]
use super::inline::{is_inline, unpacked};
use super::spill::{self, MOST_SPILLED};
#[cfg(verus_keep_ghost)]
use super::spill::{class_of, listed, spilled_at, spilled_count};
#[cfg(verus_keep_ghost)]
use crate::bucket::Head;
#[cfg(verus_keep_ghost)]
use crate::edge::Direction;
use crate::edge::NodeId;
use crate::error::Error;
use crate::graph::Graph;
#[cfg(verus_keep_ghost)]
use crate::graph::model::*;
#[cfg(verus_keep_ghost)]
use crate::labels::Labels;
use crate::node::label::NodeLabel;
#[cfg(verus_keep_ghost)]
use crate::node::label::{label_numbers, rising};
use crate::record::MARK;
#[cfg(verus_keep_ghost)]
use crate::record::{RECORD, same_front};
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u64, lemma_u64_short, u64_bytes, window};
use crate::store::{Class, le};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, Span, Store, size_of};
use alloc::vec;
use alloc::vec::Vec;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where halving a node's spilled labels left off.
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Narrowed {
    /// The label is among them.
    Found,
    /// The label, if among them, is between these.
    Between(Between),
}

/// At most eight of a node's spilled labels, `lo` up to `hi`, outside which a label sought is not.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Between {
    lo: u64,
    hi: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// `between` leaves at most eight of `v`'s labels, outside which `label` is not.
    spec fn between(&self, v: NodeId, between: Between, label: NodeLabel) -> bool {
        let ls = self.labels_of(v);
        &&& between.lo <= between.hi <= ls.len()
        &&& between.hi - between.lo <= 8
        &&& forall|j: int| 0 <= j < between.lo ==> #[trigger] ls[j] < label.number()
        &&& forall|j: int| between.hi <= j < ls.len() ==> #[trigger] ls[j] > label.number()
    }

    /// The graph is right, but for maybe node `n`'s labels.
    pub(super) open spec fn inv_but(&self, n: int) -> bool {
        &&& whole(&self.store, &self.labels, self.heads@)
        &&& self.labels.at(self.store.id())
        &&& self.scratch.ready()
        &&& forall|m: int| 0 <= m < self.store.nodes() && m != n ==> #[trigger] labels_at(&self.store, self.spills@, m)
    }

    /// `kept_but` carries over a graph that kept `mid` but for `n`, where `mid` kept `before`.
    pub(super) proof fn lemma_kept_chain(&self, mid: &Self, before: &Self, n: int)
        requires
            self.kept_but(mid, n),
            mid.kept_but(before, n),
        ensures
            self.kept_but(before, n),
    {
    }

    /// The graph is `before` but for node `n`'s labels and the store's room.
    pub(super) open spec fn kept_but(&self, before: &Self, n: int) -> bool {
        &&& self.store.id() == before.store.id()
        &&& self.nodes() == before.nodes()
        &&& self.edges() == before.edges()
        &&& self.labels == before.labels
        &&& self.heads@ == before.heads@
        &&& forall|m: int| 0 <= m < before.nodes() ==> #[trigger] mark_of(&self.store, m) == mark_of(&before.store, m)
        &&& forall|i: int| #[trigger] self.store.spec_record_at(i) == before.store.spec_record_at(i)
        &&& forall|m: int| 0 <= m < before.nodes() && m != n ==> #[trigger] node_labels(&self.store, self.spills@, m)
            == node_labels(&before.store, before.spills@, m)
        &&& forall|m: int| 0 <= m < before.nodes() && m != n ==> (#[trigger] labels_at(&self.store, self.spills@, m)
            <==> labels_at(&before.store, before.spills@, m))
    }
}

/// A store with the same id, nodes, owned bytes and records holds the same graph, every node's
/// labels where they were.
proof fn lemma_room<M>(after: &Store<M>, before: &Store<M>, labels: &Labels, heads: Seq<Seq<Head>>, spills: Map<int, Span>)
    requires
        whole(before, labels, heads),
        after.wf(),
        after.id() == before.id(),
        after.owned() == before.owned(),
        after.nodes() == before.nodes(),
        forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i),
        forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i),
    ensures
        whole(after, labels, heads),
        half(after, labels, heads, Direction::Out) == half(before, labels, heads, Direction::Out),
        forall|m: int| 0 <= m < before.nodes() ==> #[trigger] mark_of(after, m) == mark_of(before, m)
            && word_of(after, m) == word_of(before, m),
        forall|m: int| #[trigger] labels_at(after, spills, m) == labels_at(before, spills, m),
        forall|m: int| #[trigger] node_labels(after, spills, m) == node_labels(before, spills, m),
{
    assert forall|i: int| 0 <= i < before.nodes() implies same_front(#[trigger] after.record_bytes(i), before.record_bytes(i)) by {
        assert(after.record_bytes(i) == before.record_bytes(i));
    }
    lemma_store_kept(after, before, labels, heads);
    assert forall|m: int| 0 <= m < before.nodes() implies #[trigger] mark_of(after, m) == mark_of(before, m)
        && tail_of(after, m) == tail_of(before, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
    }
    lemma_alive_same((after, labels, heads), (before, labels, heads));
    assert forall|m: int| #[trigger] labels_at(after, spills, m) == labels_at(before, spills, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
    }
    assert forall|m: int| #[trigger] node_labels(after, spills, m) == node_labels(before, spills, m) by {
        assert(after.record_bytes(m) == before.record_bytes(m));
    }
}

/// Spills that differ only at node `n` hold node `m` alike.
proof fn lemma_other(a: Map<int, Span>, b: Map<int, Span>, n: int, m: int)
    requires
        a.remove(n) == b.remove(n),
        m != n,
    ensures
        a.contains_key(m) <==> b.contains_key(m),
        a.contains_key(m) ==> a[m] == b[m],
{
    vstd::map::lemma_map_remove_domain(a, n);
    vstd::map::lemma_map_remove_domain(b, n);
    vstd::map::axiom_map_remove_different(a, m, n);
    vstd::map::axiom_map_remove_different(b, m, n);
    assert(a.remove(n).dom().contains(m) == a.dom().contains(m));
    assert(b.remove(n).dom().contains(m) == b.dom().contains(m));
}

/// Spills that differ only at node `n` hold every other node's labels alike.
proof fn lemma_others<M>(store: &Store<M>, a: Map<int, Span>, b: Map<int, Span>, n: int)
    requires
        a.remove(n) == b.remove(n),
    ensures
        forall|m: int| m != n ==> (#[trigger] labels_at(store, a, m) <==> labels_at(store, b, m)),
        forall|m: int| m != n && labels_at(store, b, m) ==> #[trigger] node_labels(store, a, m) == node_labels(store, b, m),
{
    assert forall|m: int| m != n implies (#[trigger] labels_at(store, a, m) <==> labels_at(store, b, m)) by {
        lemma_other(a, b, n, m);
    }
    assert forall|m: int| m != n && labels_at(store, b, m) implies #[trigger] node_labels(store, a, m) == node_labels(store, b, m) by {
        lemma_other(a, b, n, m);
    }
}

/// The first `2 * count` bytes of an extent name the labels the whole extent does.
proof fn lemma_listed_prefix(bytes: Seq<u8>, count: nat)
    requires
        2 * count <= bytes.len(),
    ensures
        listed(bytes.subrange(0, 2 * count as int), count) == listed(bytes, count),
{
    let front = bytes.subrange(0, 2 * count as int);
    assert forall|i: int| 0 <= i < count implies #[trigger] listed(front, count)[i] == listed(bytes, count)[i] by {
        assert(front.subrange(2 * i, 2 * i + 2) =~= bytes.subrange(2 * i, 2 * i + 2));
    }
    assert(listed(front, count) =~= listed(bytes, count));
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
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
                &&& labels_at(&self.store, self.spills@, v.number() as int)
                &&& self.labels_of(v) == labels_in(self.spills@, v.number() as int, t.word)
            },
            r is Err ==> v.number() >= self.nodes() && r == Err::<Tail, Error>(Error::UnknownNode),
    ))]
    pub(super) fn tail(&self, v: NodeId) -> Result<Tail, Error> {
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
            assert(labels_at(&self.store, self.spills@, n));
        }
        Ok(Tail {
            at,
            mark: bytes[0],
            word,
        })
    }

    /// Pushes `v`'s labels onto `out`, given its word.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(v): Ghost<NodeId>
        requires
            self.inv(),
            v.number() < self.nodes(),
            word == word_of(&self.store, v.number() as int),
        ensures
            label_numbers(final(out)@) == label_numbers(old(out)@) + self.labels_of(v),
    ))]
    pub(super) fn read_labels(&self, word: u64, out: &mut Vec<NodeLabel>) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            assert(labels_at(&self.store, self.spills@, n));
        }
        let Some((_, count, at)) = spill::fields(word) else {
            inline::unpack(word, out);
            return;
        };
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "at most 2 * 2047 (proved); Verus has no `usize::try_from`"
        )]
        let count = count as usize;
        let mut bytes = vec![0; 2 * count];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.spills@.contains_key(n));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.spills.borrow().tracked_borrow(n)));
        self.store.read_aside(at, &mut bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let span = self.spills@[n];
            assert(bytes@ =~= span.bytes().subrange(0, 2 * count as int));
            lemma_listed_prefix(span.bytes(), count as nat);
        }
        spill::decode(&bytes, count, out);
    }

    /// Whether `v`'s labels, as its `word` keeps them, have `label`: in the word, or by a binary
    /// search of the extent it names.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(v): Ghost<NodeId>
        requires
            self.inv(),
            v.number() < self.nodes(),
            word == word_of(&self.store, v.number() as int),
        ensures
            r == self.labels_of(v).contains(label.number()),
    ))]
    #[inline(never)]
    pub(super) fn holds_label(&self, word: u64, label: NodeLabel) -> bool {
        if spill::fields(word).is_none() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(labels_at(&self.store, self.spills@, v.number() as int));
            }
            return inline::has(word, label);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        let narrowed = self.narrow(word, label);
        match narrowed {
            Narrowed::Found => true,
            Narrowed::Between(between) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(v));
                self.scan(word, &between, label)
            }
        }
    }

    /// Halves the spilled labels `word` names, two bytes read at each step, until `label` is
    /// found or left among at most eight.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(v): Ghost<NodeId>
        requires
            self.inv(),
            v.number() < self.nodes(),
            word == word_of(&self.store, v.number() as int),
            !is_inline(word),
        ensures
            r is Found ==> self.labels_of(v).contains(label.number()),
            r matches Narrowed::Between(b) ==> self.between(v, b, label),
    ))]
    fn narrow(&self, word: u64, label: NodeLabel) -> Narrowed {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            assert(labels_at(&self.store, self.spills@, n));
            let ghost ls = self.labels_of(v);
        }
        let Some((_, count, at)) = spill::fields(word) else {
            return Narrowed::Found;
        };
        let mut lo = 0;
        let mut hi = count;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lo <= hi <= count,
                count == ls.len(),
                at == spilled_at(word),
                at < 0x10_0000_0000_0000,
                count < 2048,
                self.inv(),
                ls == self.labels_of(v),
                self.spills@.contains_key(n),
                self.spills@[n].id() == self.store.id(),
                self.spills@[n].start() == at,
                2 * count <= self.spills@[n].bytes().len(),
                16 <= self.spills@[n].bytes().len(),
                ls == listed(self.spills@[n].bytes(), count as nat),
                rising(ls),
                forall|j: int| 0 <= j < lo ==> #[trigger] ls[j] < label.number(),
                forall|j: int| hi <= j < count ==> #[trigger] ls[j] > label.number(),
            decreases hi - lo,
        ))]
        while hi - lo > 8 {
            let mid = lo + (hi - lo) / 2;
            let mut two = [0; 2];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.spills.borrow().tracked_borrow(n)));
            self.store.read_aside(at + 2 * mid, &mut two);
            let x = le::u16_at(&two, 0);
            #[cfg(verus_keep_ghost)]
            proof! {
                let bytes = self.spills@[n].bytes();
                assert(two@ =~= bytes.subrange(2 * mid as int, 2 * mid + 2));
                assert(window(two@, 0, 2) =~= two@);
                assert(x == ls[mid as int]);
            }
            if x == label.id() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ls[mid as int] == label.number());
                }
                return Narrowed::Found;
            }
            if x < label.id() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j: int| 0 <= j < mid + 1 implies #[trigger] ls[j] < label.number() by {
                        if j >= lo && j < mid {
                            assert(ls[j] < ls[mid as int]);
                        }
                    }
                }
                lo = mid + 1;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j: int| mid <= j < count implies #[trigger] ls[j] > label.number() by {
                        if mid < j && j < hi {
                            assert(ls[mid as int] < ls[j]);
                        }
                    }
                }
                hi = mid;
            }
        }
        Narrowed::Between(Between { lo, hi })
    }

    /// Whether `label` is among the at most eight spilled labels `between` leaves, read at once:
    /// eight from where they start, or from eight before the end, within the extent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(v): Ghost<NodeId>
        requires
            self.inv(),
            v.number() < self.nodes(),
            word == word_of(&self.store, v.number() as int),
            !is_inline(word),
            self.between(v, *between, label),
        ensures
            r == self.labels_of(v).contains(label.number()),
    ))]
    fn scan(&self, word: u64, between: &Between, label: NodeLabel) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            assert(labels_at(&self.store, self.spills@, n));
            let ghost ls = self.labels_of(v);
        }
        let Some((_, count, at)) = spill::fields(word) else {
            return false;
        };
        let lo = between.lo;
        let hi = between.hi;
        let from = if count <= 8 {
            0
        } else if lo < count - 8 {
            lo
        } else {
            count - 8
        };
        let mut near = [0; 16];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.spills.borrow().tracked_borrow(n)));
        self.store.read_aside(at + 2 * from, &mut near);
        let mut j = lo;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= lo <= j <= hi <= from + 8,
                hi <= count,
                count == ls.len(),
                self.inv(),
                ls == self.labels_of(v),
                self.spills@.contains_key(n),
                2 * from + 16 <= self.spills@[n].bytes().len(),
                ls == listed(self.spills@[n].bytes(), count as nat),
                near@ == self.spills@[n].bytes().subrange(2 * from as int, 2 * from + 16),
                forall|k: int| lo <= k < j ==> #[trigger] ls[k] != label.number(),
            decreases hi - j,
        ))]
        while j < hi {
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 16 (proved); Verus has no `usize::try_from`"
            )]
            let x = le::u16_at(&near, 2 * (j - from) as usize);
            #[cfg(verus_keep_ghost)]
            proof! {
                let bytes = self.spills@[n].bytes();
                let k = 2 * (j - from) as int;
                assert(window(near@, k, 2) =~= near@.subrange(k, k + 2));
                assert(window(near@, k, 2) =~= bytes.subrange(2 * j as int, 2 * j + 2));
                assert(x == ls[j as int]);
            }
            if x == label.id() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ls[j as int] == label.number());
                }
                return true;
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < ls.len() implies #[trigger] ls[k] != label.number() by {
                if k < lo {
                } else if k >= hi {
                    assert(ls[k] > label.number());
                }
            }
        }
        false
    }

    /// Writes `word` as `v`'s labels, whose extent, if the word names one, is already held.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(v): Ghost<NodeId>
        requires
            old(self).inv_but(v.number() as int),
            v.number() < old(self).nodes(),
            at == old(self).store.spec_record_at(v.number() as int),
            word < 0x100_0000_0000_0000,
            word_ok(old(self).store.id(), old(self).spills@, v.number() as int, word),
        ensures
            final(self).inv(),
            final(self).kept_but(old(self), v.number() as int),
            final(self).spills == old(self).spills,
            final(self).labels_of(v) == labels_in(old(self).spills@, v.number() as int, word),
    ))]
    pub(super) fn put_word(&mut self, at: u64, word: u64) {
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
            lemma_alive_marked(&self.store, &s0, &self.labels, heads, n);
            lemma_u64();
            lemma_u64_short(word);
            assert(data@ =~= b@.subrange(0, 7));
            assert(tail_of(&self.store, n).subrange(1, 8) =~= data@);
            assert(tail_of(&self.store, n).subrange(1, 8).push(0) == b@);
            assert(u64_bytes(word).len() == 8);
            assert(word_of(&self.store, n) == word);
            assert forall|m: int| 0 <= m < s0.nodes() && m != n implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m)
                && word_of(&self.store, m) == word_of(&s0, m) by {
                assert(tail_of(&self.store, m) == tail_of(&s0, m));
            }
            assert forall|m: int| 0 <= m < self.store.nodes() implies #[trigger] labels_at(&self.store, self.spills@, m) by {
                if m != n {
                    assert(labels_at(&s0, self.spills@, m));
                }
            }
        }
    }

    /// Lets go of the extent `v`'s spilled `word` names.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(v): Ghost<NodeId>
        requires
            old(self).inv_but(v.number() as int),
            v.number() < old(self).nodes(),
            word == word_of(&old(self).store, v.number() as int),
            !is_inline(word),
            word_ok(old(self).store.id(), old(self).spills@, v.number() as int, word),
        ensures
            final(self).inv_but(v.number() as int),
            final(self).kept_but(old(self), v.number() as int),
            final(self).spills@ == old(self).spills@.remove(v.number() as int),
            word_of(&final(self).store, v.number() as int) == word,
    ))]
    pub(super) fn drop_spill(&mut self, word: u64) {
        let Some((class, _, at)) = spill::fields(word) else {
            return;
        };
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "four bits (proved); Verus has no `u8::try_from`"
        )]
        let Some(class) = Class::of(class as u8) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            let ghost s0 = self.store;
            let tracked extent = self.spills.borrow_mut().tracked_remove(n);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(extent));
        self.store.give_aside(class, at);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room(&self.store, &s0, &self.labels, self.heads@, self.spills@);
            assert(self.spills@.remove(n) =~= old(self).spills@.remove(n));
            lemma_others(&s0, self.spills@, old(self).spills@, n);
            assert forall|m: int| 0 <= m < self.store.nodes() && m != n implies #[trigger] labels_at(&self.store, self.spills@, m) by {
                assert(labels_at(&s0, old(self).spills@, m));
                assert(labels_at(&s0, self.spills@, m));
            }
            assert forall|m: int| 0 <= m < old(self).nodes() && m != n implies #[trigger] node_labels(&self.store, self.spills@, m)
                == node_labels(&old(self).store, old(self).spills@, m) by {
                assert(labels_at(&s0, old(self).spills@, m));
            }
        }
    }

    /// Makes `ls` `v`'s labels.
    ///
    /// # Errors
    ///
    /// [`Error::TooManyLabels`] when there are more than the most kept aside,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when no extent can be had for
    /// them. Then `v`'s labels are as they were.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(v): Ghost<NodeId>
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            tail.at == old(self).store.spec_record_at(v.number() as int),
            tail.word == word_of(&old(self).store, v.number() as int),
            rising(label_numbers(ls@)),
        ensures
            final(self).inv(),
            final(self).kept_but(old(self), v.number() as int),
            r is Ok ==> final(self).labels_of(v) == label_numbers(ls@),
            r is Err ==> final(self).labels_of(v) == old(self).labels_of(v),
    ))]
    pub(super) fn write_labels(&mut self, tail: &Tail, ls: &[NodeLabel]) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            let ghost g0 = *self;
            assert(labels_at(&self.store, self.spills@, n));
        }
        if let Some(word) = inline::pack(ls) {
            if spill::fields(tail.word).is_some() {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(v));
                self.drop_spill(tail.word);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost g1 = *self;
                assert(self.spills@.remove(n) =~= g0.spills@.remove(n));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(v));
            self.put_word(tail.at, word);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_kept_chain(&g1, &g0, n);
            }
            return Ok(());
        }
        if ls.len() > MOST_SPILLED {
            return Err(Error::TooManyLabels);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        self.spill(tail, ls)?;
        Ok(())
    }

    /// Makes `ls`, too many for the record, `v`'s labels, kept aside.
    ///
    /// # Errors
    ///
    /// As [`Self::write_labels`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(v): Ghost<NodeId>
        requires
            old(self).inv(),
            v.number() < old(self).nodes(),
            tail.at == old(self).store.spec_record_at(v.number() as int),
            tail.word == word_of(&old(self).store, v.number() as int),
            rising(label_numbers(ls@)),
            ls@.len() <= MOST_SPILLED,
        ensures
            final(self).inv(),
            final(self).kept_but(old(self), v.number() as int),
            r is Ok ==> final(self).labels_of(v) == label_numbers(ls@),
            r is Err ==> final(self).labels_of(v) == old(self).labels_of(v),
    ))]
    fn spill(&mut self, tail: &Tail, ls: &[NodeLabel]) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = v.number() as int;
            let ghost g0 = *self;
            assert(labels_at(&self.store, self.spills@, n));
        }
        let mut bytes = Vec::new();
        spill::encode(ls, &mut bytes);
        #[expect(
            clippy::as_conversions,
            reason = "at most 2 * 2047; Verus has no `u64::try_from`"
        )]
        let (size, count) = (bytes.len() as u64, ls.len() as u64);
        let Some(class) = Class::fitting(size) else {
            return Err(Error::TooManyLabels);
        };
        let ensured = self.store.ensure(1);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room(&self.store, &g0.store, &self.labels, self.heads@, self.spills@);
        }
        ensured?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = self.store;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let at = self.store.take_aside(class);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room(&self.store, &s1, &self.labels, self.heads@, self.spills@);
            class.lemma_valid();
        }
        let Some(word) = spill::word(u64::from(class.index()), count, at) else {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s2 = self.store;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            self.store.give_aside(class, at);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_room(&self.store, &s2, &self.labels, self.heads@, self.spills@);
            }
            return Err(Error::AddressSpaceExhausted);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s3 = self.store;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        self.store.write_aside(at, &bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_room(&self.store, &s3, &self.labels, self.heads@, self.spills@);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g3 = *self;
        }
        if spill::fields(tail.word).is_some() {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(v));
            self.drop_spill(tail.word);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g4 = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.spills.borrow_mut().tracked_insert(n, extent);
            assert(extent.bytes().subrange(0, size as int) == bytes@);
            assert(bytes@.skip(0) =~= bytes@);
            lemma_listed_prefix(extent.bytes(), count as nat);
            assert(bytes@ =~= extent.bytes().subrange(0, 2 * count as int));
            assert(self.spills@.remove(n) =~= g4.spills@.remove(n));
            lemma_others(&self.store, self.spills@, g4.spills@, n);
            assert(self.spills@[n] == extent);
            assert(labels_in(self.spills@, n, word) == label_numbers(ls@));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost g5 = *self;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v));
        self.put_word(tail.at, word);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_kept_chain(&g5, &g4, n);
            self.lemma_kept_chain(&g4, &g3, n);
            self.lemma_kept_chain(&g3, &g0, n);
        }
        Ok(())
    }
}
