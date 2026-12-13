//! Reading a node's edges of one label and direction: visiting them, collecting their other
//! ends, their values and how many there are.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::*;
use crate::bucket::Bucket;
use crate::bucket::read;
use crate::bucket::read::ascend;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::ascend::rising_from;
#[cfg(verus_keep_ghost)]
use crate::bucket::{_VERUS_VERIFIED_peek_count, _VERUS_VERIFIED_peek_inline};
use crate::bucket::{FULL, Place, Slot, peek_count, peek_inline};
#[cfg(verus_keep_ghost)]
use crate::bucket::{numbers, ordered, targets};
use crate::edge::{Direction, Key, Label, NodeId};
use crate::neighbors::Neighbors;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{_VERUS_VERIFIED_peeked, held, lemma_ranked, places};
use crate::record::{Peek, Probe, peeked};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u32_of, window};
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod each;
mod labels;

/// What a quick look at a node's bucket of a key found.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Look {
    /// The head, an inline one in a short list: its bytes, its entry's size and its edge count.
    Inline([u8; FULL], u8, usize),
    /// The bucket, if there is one, read the slow way.
    Found(Option<Bucket>),
}

/// What a quick read of a node's head of a key found.
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Glance {
    /// The node has no edges of the key.
    Missing,
    /// The head's bytes, its entry's size and where it is.
    Head([u8; FULL], u8, Place),
    /// The quick way does not reach the head: the node's record.
    Slow(Record),
}

#[cfg(verus_keep_ghost)]
verus! {

impl<M: Memory> Graph<M> {
    /// A quick look at node `node`'s bucket of `key` found what `look` says: the bucket, if
    /// there is one, or the bytes of its head, an inline one.
    pub(super) open spec fn looked(&self, node: NodeId, key: Key, look: Look) -> bool {
        let (heads, n) = (self.heads@, node.number() as int);
        match look {
            Look::Found(found) => {
                &&& found matches Some(b) ==> has_key(heads, n, key) && b == bucket_at(&self.store, heads, n, key_at(heads, n, key))
                &&& found is None ==> !has_key(heads, n, key)
            },
            Look::Inline(bytes, size, count) => has_key(heads, n, key) && {
                let b = bucket_at(&self.store, heads, n, key_at(heads, n, key));
                &&& b.place_of().slot_of() == Slot::Fit(size)
                &&& b.head_of().written(Slot::Fit(size), bytes@)
                &&& b.head_of().is_inline()
                &&& count == b.head_of().count_spec()
            },
        }
    }

    /// A quick read of node `node`'s head of `key` found what `glance` says.
    spec fn glanced(&self, node: NodeId, key: Key, glance: Glance) -> bool {
        let (heads, n) = (self.heads@, node.number() as int);
        match glance {
            Glance::Missing => !has_key(heads, n, key),
            Glance::Head(bytes, size, place) => has_key(heads, n, key) && {
                let b = bucket_at(&self.store, heads, n, key_at(heads, n, key));
                &&& b.place_of() == place
                &&& place is Packed
                &&& place.slot_of() == Slot::Fit(size)
                &&& b.head_of().fits(Slot::Fit(size))
                &&& b.head_of().written(Slot::Fit(size), bytes@)
            },
            Glance::Slow(record) => record.read_from(&self.store) && record.node_of() == n,
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// What a quick look at `node`'s bucket of `key` finds.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            self.looked(node, key, r),
    ))]
    fn look(&self, node: NodeId, key: Key) -> Look {
        if cfg!(target_family = "wasm") {
            // On the Internet Computer, instructions count: decide where the head is read.
            self.look_probed(node, key)
        } else {
            // Natively, memory waits count: hand the head over whole, deciding once it is here.
            self.look_glanced(node, key)
        }
    }

    /// [`Self::look`], deciding where the head is read whether it is an inline one.
    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "inlined, a found head stays in registers instead of passing through memory (IC shortest paths)"
    )]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            self.looked(node, key, r),
    ))]
    fn look_probed(&self, node: NodeId, key: Key) -> Look {
        let Some(record) = Record::read(&self.store, node.index()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let n = node.number() as int;
                if has_key(self.heads@, n, key) {
                    let j = choose|j: int| is_at(self.heads@, n, j) && #[trigger] self.heads@[n][j].spec_key() == key;
                }
            }
            return Look::Found(None);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (heads, n) = (self.heads@, node.number() as int);
            record.lemma_node(&self.store);
            assert(node_ok(&self.store, &self.labels, heads, n));
            record.lemma_heads(&self.store, &self.labels, heads[n]);
            lemma_ranked(&self.store, &self.labels, n, heads[n]);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[n]));
        let probe = record.probe(&self.store, key);
        match probe {
            Probe::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let j = choose|j: int| 0 <= j < heads[n].len()
                        && #[trigger] places(&self.store, n)[j].slot_of() == Slot::Fit(size)
                        && heads[n][j].spec_key() == key && heads[n][j].fits(Slot::Fit(size)) && heads[n][j].written(Slot::Fit(size), bytes@)
                        && heads[n][j].is_inline() && count == heads[n][j].count_spec();
                    lemma_key_at(&self.store, &self.labels, heads, n, j);
                    Bucket::lemma_of(places(&self.store, n)[j], heads[n][j]);
                }
                Look::Inline(bytes, size, count)
            }
            Probe::Done(found) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    match found {
                        Some(b) => {
                            let j = choose|j: int| 0 <= j < heads[n].len() && b.place_of() == #[trigger] places(&self.store, n)[j]
                                && b.head_of() == heads[n][j] && heads[n][j].spec_key() == key;
                            lemma_key_at(&self.store, &self.labels, heads, n, j);
                            b.lemma_parts();
                        },
                        None => {
                            if has_key(heads, n, key) {
                                let j = choose|j: int| is_at(heads, n, j) && #[trigger] heads[n][j].spec_key() == key;
                            }
                        },
                    }
                }
                Look::Found(found)
            }
            Probe::Slow => Look::Found(self.find_key(&record, key)),
        }
    }

    /// [`Self::look`], handing the head over whole and deciding once it is here.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            self.looked(node, key, r),
    ))]
    fn look_glanced(&self, node: NodeId, key: Key) -> Look {
        match self.glance(node, key) {
            Glance::Missing => Look::Found(None),
            Glance::Head(bytes, size, place) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost (heads, n) = (self.heads@, node.number() as int);
                    let ghost b = bucket_at(&self.store, heads, n, key_at(heads, n, key));
                    Bucket::lemma_of(places(&self.store, n)[key_at(heads, n, key)], heads[n][key_at(heads, n, key)]);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(b.head_of()), Ghost(Slot::Fit(size)));
                let inline = peek_inline(&bytes, size);
                if let Some(count) = inline {
                    Look::Inline(bytes, size, count)
                } else {
                    #[cfg(verus_keep_ghost)]
                    proof_with!(Ghost(b.head_of()));
                    let found = peeked(&bytes, place);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if let Some(c) = found {
                            c.lemma_parts();
                        }
                    }
                    Look::Found(found)
                }
            }
            Glance::Slow(record) => Look::Found(self.find_key(&record, key)),
        }
    }

    /// A quick read of `node`'s head of `key`.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            self.glanced(node, key, r),
    ))]
    fn glance(&self, node: NodeId, key: Key) -> Glance {
        let Some(record) = Record::read(&self.store, node.index()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let n = node.number() as int;
                if has_key(self.heads@, n, key) {
                    let j = choose|j: int| is_at(self.heads@, n, j) && #[trigger] self.heads@[n][j].spec_key() == key;
                }
            }
            return Glance::Missing;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (heads, n) = (self.heads@, node.number() as int);
            record.lemma_node(&self.store);
            assert(node_ok(&self.store, &self.labels, heads, n));
            record.lemma_heads(&self.store, &self.labels, heads[n]);
            lemma_ranked(&self.store, &self.labels, n, heads[n]);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[n]));
        let peek = record.peek(&self.store, key);
        match peek {
            Peek::Head(bytes, place) => match place {
                Place::Packed { size, .. } => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let j = choose|j: int| 0 <= j < heads[n].len() && #[trigger] places(&self.store, n)[j] == place
                            && heads[n][j].spec_key() == key && heads[n][j].fits(place.slot_of()) && heads[n][j].written(place.slot_of(), bytes@);
                        lemma_key_at(&self.store, &self.labels, heads, n, j);
                        Bucket::lemma_of(places(&self.store, n)[j], heads[n][j]);
                    }
                    Glance::Head(bytes, size, place)
                }
                Place::Record { .. } | Place::Listed { .. } => Glance::Slow(record),
            },
            Peek::Slow => Glance::Slow(record),
            Peek::Missing => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if has_key(heads, n, key) {
                        let j = choose|j: int| is_at(heads, n, j) && #[trigger] heads[n][j].spec_key() == key;
                    }
                }
                Glance::Missing
            }
        }
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction`, in
    /// storage order: ascending, except within large buckets, where recent edges follow. The
    /// proofs note each node in `log`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            self.inv(),
            forall|t: NodeId| call_requires(f, (t,)),
        ensures
            final(log)@ == old(log)@ + targets(self.adjacent(node, label, direction)),
    ))]
    pub fn visit(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId),
    ) {
        let key = Key::new(label, direction);
        let found = match self.look(node, key) {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(unused_variables, reason = "the size is the proof's")
            )]
            Look::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    self.lemma_inline_look(node, label, direction, (bytes, size, count));
                    let ghost e = self.adjacent(node, label, direction);
                    let ghost log0 = log@;
                }
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= count,
                    count <= 5,
                    e.len() == count,
                    forall|i: int| 0 <= i < count ==> #[trigger] e[i].0 == u32_of(window(bytes@, 3 + 4 * i, 4))
                        && fits(bytes@, 3 + 4 * i, 4),
                    log@ == log0 + targets(e.take(k as int)),
                    forall|t: NodeId| call_requires(f, (t,)),
                decreases count - k,
                ))]
                while k < count {
                    let t = le::u32_at(&bytes, 3 + 4 * k);
                    f(NodeId::new(t));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        *log = Ghost(log@.push(t));
                        assert(targets(e.take(k + 1)) =~= targets(e.take(k as int)).push(t));
                    }
                    k += 1;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(e.take(count as int) =~= e);
                }
                return;
            }
            Look::Found(found) => found,
        };
        if let Some(bucket) = found {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
                bucket.lemma_ok(&self.store, n, width);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width), Tracked(log));
            let inline = bucket.visit_inline(&mut f);
            if inline {
                #[cfg(verus_keep_ghost)]
                proof! {
                    bucket.lemma_inline_edges(&self.store, width);
                }
                return;
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(width), Tracked(log));
            read::visit(&bucket, &self.store, &mut buffer, &mut f);
            self.buffer.put(buffer);
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(old(log)@ + targets(Seq::empty()) =~= old(log)@);
            }
        }
    }

    /// The nodes at the other end of `node`'s edges of `label` in `direction`, in storage order:
    /// ascending, except within large buckets, where recent edges follow. Iterate over them, or
    /// read them by place; [`Self::neighbors_into`] reuses a buffer instead.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r@ == targets(self.adjacent(node, label, direction)),
    ))]
    #[must_use]
    pub fn neighbors(&self, node: NodeId, label: Label, direction: Direction) -> Neighbors {
        let mut out = Neighbors::new();
        self.neighbors_into(node, label, direction, &mut out);
        out
    }

    /// [`Self::neighbors`] into `out`, cleared first, so that a loop of reads allocates once.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            final(out)@ == targets(self.adjacent(node, label, direction)),
    ))]
    pub fn neighbors_into(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Neighbors,
    ) {
        out.clear();
        let look = self.look(node, Key::new(label, direction));
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(label), Ghost(direction));
        self.append_looked(look, out);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(Seq::<u32>::empty() + targets(self.adjacent(node, label, direction))
                =~= targets(self.adjacent(node, label, direction)));
        }
    }

    /// Appends to `out` the nodes at the other end of `node`'s edges of `relation`, a label and a
    /// direction, from what a quick look at their bucket found.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(node): Ghost<NodeId>, Ghost(label): Ghost<Label>, Ghost(direction): Ghost<Direction>
        requires
            self.inv(),
            self.looked(node, Key::of(label, direction), look),
        ensures
            final(out)@ == old(out)@ + targets(self.adjacent(node, label, direction)),
    ))]
    pub(super) fn append_looked(&self, look: Look, out: &mut Neighbors) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost out0 = out@;
        }
        let found = match look {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(unused_variables, reason = "the size is the proof's")
            )]
            Look::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_inline_look(node, label, direction, (bytes, size, count));
                }
                let words = le::slice(&bytes, 3, 4 * count);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let e = self.adjacent(node, label, direction);
                    assert(crate::neighbors::words(words@) =~= targets(e)) by {
                        assert forall|k: int| 0 <= k < count implies #[trigger] crate::neighbors::words(words@)[k] == targets(e)[k] by {
                            assert(words@.subrange(4 * k, 4 * k + 4) =~= window(bytes@, 3 + 4 * k, 4));
                        }
                    }
                }
                out.append(words);
                return;
            }
            Look::Found(found) => found,
        };
        if let Some(bucket) = found {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
                bucket.lemma_count(&self.store, n, width);
                bucket.lemma_ok(&self.store, n, width);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(width));
            let inline = bucket.append_inline(out);
            if inline {
                #[cfg(verus_keep_ghost)]
                proof! {
                    bucket.lemma_inline_edges(&self.store, width);
                }
                return;
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(width));
            read::neighbors(&bucket, &self.store, &mut buffer, out);
            self.buffer.put(buffer);
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(out@ =~= out0 + targets(Seq::empty()));
            }
        }
    }

    /// The nodes at the other end of `node`'s edges of `label` in `direction`, ascending, into
    /// `out` (cleared first).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            ordered(numbers(final(out)@)),
            numbers(final(out)@).to_multiset() == targets(self.adjacent(node, label, direction)).to_multiset(),
    ))]
    pub fn sorted_neighbors(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        out.clear();
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
                bucket.lemma_count(&self.store, n, width);
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(width));
            read::sorted_neighbors(&bucket, &self.store, &mut buffer, out);
            self.buffer.put(buffer);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(numbers(out@).skip(0) =~= numbers(out@));
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(numbers(out@) =~= Seq::<u32>::empty());
                assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
            }
        }
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value, in storage order. The proofs note each in `log`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
        requires
            self.inv(),
            forall|t: NodeId, v: &[u8]| call_requires(f, (t, v)),
        ensures
            final(log)@ == old(log)@ + self.adjacent(node, label, direction),
    ))]
    pub fn visit_values(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId, &[u8]),
    ) {
        let width = self.labels.width(label).len();
        let key = Key::new(label, direction);
        let found = match self.look(node, key) {
            Look::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    self.lemma_inline_look(node, label, direction, (bytes, size, count));
                    let ghost e = self.adjacent(node, label, direction);
                    let ghost log0 = log@;
                }
                let values = 3 + Slot::Fit(size).cap_bytes(width);
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= count,
                    count <= 5,
                    width <= 16,
                    values + count * width <= 23,
                    e.len() == count,
                    forall|i: int| 0 <= i < count ==> #[trigger] e[i]
                        == (u32_of(window(bytes@, 3 + 4 * i, 4)), bytes@.subrange(values + width * i, values + width * i + width))
                        && fits(bytes@, 3 + 4 * i, 4),
                    log@ == log0 + e.take(k as int),
                    forall|t: NodeId, v: &[u8]| call_requires(f, (t, v)),
                decreases count - k,
                ))]
                while k < count {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(values + width * k + width <= values + count * width) by (nonlinear_arith)
                            requires k < count, 0 <= width;
                    }
                    let value = values + k * width;
                    let v = le::slice(&bytes, value, width);
                    let t = le::u32_at(&bytes, 3 + 4 * k);
                    f(NodeId::new(t), v);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(v@ =~= bytes@.subrange(values + width * k, values + width * k + width));
                        *log = Ghost(log@.push((t, v@)));
                        assert(e.take(k + 1) =~= e.take(k as int).push(e[k as int]));
                    }
                    k += 1;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(e.take(count as int) =~= e);
                }
                return;
            }
            Look::Found(found) => found,
        };
        if let Some(bucket) = found {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost model = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(model), Tracked(log));
            read::visit_values(&bucket, &self.store, &mut buffer, width, &mut f);
            self.buffer.put(buffer);
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(old(log)@ + Seq::<(u32, Seq<u8>)>::empty() =~= old(log)@);
            }
        }
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction`,
    /// from `from` on, and the edge's value, in ascending order of node (the edges to one node in
    /// storage order), until it breaks; returns the break value. The proofs note each in `log`:
    /// every such edge, or, once `f` broke, every one to a node below the last one's and no
    /// other edge.
    ///
    /// Slower than [`Self::visit_values`] on large buckets: each leaf sorts its recent edges and
    /// merges them in, several times the cost per edge. Use it only where the order matters,
    /// such as to start from a node or to meet parallel edges together.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(log): Tracked<&mut Ghost<Seq<(u32, Seq<u8>)>>>
        requires
            self.inv(),
            old(log)@.len() == 0,
            forall|t: NodeId, v: &[u8]| call_requires(f, (t, v)),
        ensures
            rising_from(final(log)@, self.adjacent(node, label, direction), from.number() as int, r is Some),
    ))]
    pub fn visit_ascending<B>(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        from: NodeId,
        mut f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Option<B> {
        let width = self.labels.width(label).len();
        let key = Key::new(label, direction);
        let found = match self.look(node, key) {
            Look::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost (heads, n, key) = (self.heads@, node.number() as int, Key::of(label, direction));
                    self.lemma_bucket_of(n, key);
                    let ghost b = bucket_at(&self.store, heads, n, key_at(heads, n, key));
                    let ghost model = width_at(&self.labels, heads, n, key_at(heads, n, key));
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(model), Ghost(b), Tracked(log));
                let r = ascend::visit_head(
                    &self.store,
                    &bytes,
                    (size, count),
                    (width, from.index()),
                    &mut f,
                );
                return r;
            }
            Look::Found(found) => found,
        };
        if let Some(bucket) = found {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost model = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(model), Tracked(log));
            let quick = ascend::visit_inline(&bucket, &self.store, (width, from.index()), &mut f);
            if let ascend::Quick::Read(r) = quick {
                return r;
            }
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(model), Tracked(log));
            let r = ascend::visit_ascending(
                &bucket,
                &self.store,
                &mut buffer,
                (width, from.index()),
                &mut f,
            );
            self.buffer.put(buffer);
            r
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(targets(log@) =~= Seq::<u32>::empty());
            }
            None
        }
    }

    /// How many edges of `label` `node` has in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.adjacent(node, label, direction).len(),
    ))]
    #[must_use]
    pub fn degree(&self, node: NodeId, label: Label, direction: Direction) -> u32 {
        let key = Key::new(label, direction);
        let found = match self.look(node, key) {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(unused_variables, reason = "the size is the proof's")
            )]
            Look::Inline(bytes, size, _) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost (heads, n) = (self.heads@, node.number() as int);
                    self.lemma_bucket_of(n, key);
                    let ghost b = bucket_at(&self.store, heads, n, key_at(heads, n, key));
                    let ghost width = width_at(&self.labels, heads, n, key_at(heads, n, key));
                    b.lemma_ok(&self.store, n, width);
                    b.lemma_count(&self.store, n, width);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(b.head_of()), Ghost(Slot::Fit(size)));
                let count = peek_count(&bytes);
                return count;
            }
            Look::Found(found) => found,
        };
        match found {
            Some(b) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let n = node.number() as int;
                    let key = Key::of(label, direction);
                    self.lemma_bucket_of(n, key);
                    b.lemma_count(&self.store, n, width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key)));
                }
                b.count()
            }
            None => 0,
        }
    }

    /// The nodes that both `a` and `b` reach by edges of `label` in `direction`, ascending, each
    /// once, into `out` (cleared first).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            ascending(numbers(final(out)@)),
            forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
                targets(self.adjacent(a, label, direction)).contains(t)
                && targets(self.adjacent(b, label, direction)).contains(t),
    ))]
    pub fn common_neighbors(
        &self,
        a: NodeId,
        b: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        self.sorted_neighbors(a, label, direction, &mut xs);
        self.sorted_neighbors(b, label, direction, &mut ys);
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
            assert forall|t: u32| numbers(xs@).contains(t) <==> #[trigger] targets(self.adjacent(a, label, direction)).contains(t) by {
                assert(numbers(xs@).to_multiset().count(t) == targets(self.adjacent(a, label, direction)).to_multiset().count(t));
            }
            assert forall|t: u32| numbers(ys@).contains(t) <==> #[trigger] targets(self.adjacent(b, label, direction)).contains(t) by {
                assert(numbers(ys@).to_multiset().count(t) == targets(self.adjacent(b, label, direction)).to_multiset().count(t));
            }
        }
        intersect(&xs, &ys, out);
    }

    /// Whether `node` has edges of `label` in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == (self.adjacent(node, label, direction).len() > 0),
    ))]
    #[must_use]
    pub fn has_edges(&self, node: NodeId, label: Label, direction: Direction) -> bool {
        self.degree(node, label, direction) > 0
    }
}

/// The nodes in both `xs` and `ys`, each ascending, into `out` (cleared first): ascending, each
/// once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        ordered(numbers(xs@)),
        ordered(numbers(ys@)),
    ensures
        ascending(numbers(final(out)@)),
        forall|t: u32| #[trigger] numbers(final(out)@).contains(t) <==>
            numbers(xs@).contains(t) && numbers(ys@).contains(t),
))]
fn intersect(xs: &[NodeId], ys: &[NodeId], out: &mut Vec<NodeId>) {
    out.clear();
    let mut j: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        ordered(numbers(xs@)),
        ordered(numbers(ys@)),
        i <= xs@.len(),
        j <= ys@.len(),
        ascending(numbers(out@)),
        i == 0 ==> out@.len() == 0,
        forall|k: int| 0 <= k < j && i < xs@.len() ==> #[trigger] ys@[k].number() < xs@[i as int].number(),
        forall|k: int| 0 <= k < out@.len() && i > 0 ==> #[trigger] out@[k].number() <= xs@[i - 1].number(),
        forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
            (exists|k: int| 0 <= k < i && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t),
    ensures
        ascending(numbers(out@)),
        forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
            (exists|k: int| 0 <= k < xs@.len() && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t),
    decreases xs@.len() - i,
    ))]
    while i < xs.len() {
        let Some(&x) = xs.get(i) else {
            break;
        };
        j = first_from(ys, j, x);
        let met = holds(ys, j, x);
        let fresh = !is_last(out, x);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out@;
            lemma_met(ys@, j as int, x.number());
            if i > 0 {
                assert(numbers(xs@)[i - 1] <= numbers(xs@)[i as int]);
            }
        }
        if met && fresh {
            out.push(x);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_rising_step(before, out@, x, met && fresh, i, xs@);
            assert forall|t: u32| #[trigger] numbers(out@).contains(t) <==>
                (exists|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t) by {
                if numbers(out@).contains(t) && !numbers(before).contains(t) {
                    let k = choose|k: int| 0 <= k < numbers(out@).len() && numbers(out@)[k] == t;
                    if k < before.len() {
                        assert(numbers(before)[k] == t);
                    }
                    assert(xs@[i as int].number() == t);
                }
                if (exists|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t) && numbers(ys@).contains(t)
                    && !(exists|k: int| 0 <= k < i && #[trigger] xs@[k].number() == t) {
                    let k = choose|k: int| 0 <= k < i + 1 && #[trigger] xs@[k].number() == t;
                    assert(k == i);
                    assert(t == x.number());
                    if met && fresh {
                        assert(numbers(out@)[before.len() as int] == t);
                    }
                    if !fresh {
                        assert(before[before.len() - 1].number() == t);
                        assert(numbers(before)[before.len() - 1] == t);
                    }
                }
                if numbers(before).contains(t) {
                    let k = choose|k: int| 0 <= k < numbers(before).len() && numbers(before)[k] == t;
                    assert(numbers(out@)[k] == t);
                }
            }
            if i + 1 < xs@.len() {
                assert forall|k: int| 0 <= k < j implies #[trigger] ys@[k].number() < xs@[i + 1].number() by {
                    assert(numbers(xs@)[i as int] <= numbers(xs@)[i + 1]);
                }
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_in_numbers(xs@);
    }
}

/// The first place from `j` on where `ys`, ascending, holds `x` or a node past it; its length if
/// none does.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ordered(numbers(ys@)),
        j <= ys@.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys@[k].number() < x.number(),
    ensures
        j <= r <= ys@.len(),
        forall|k: int| 0 <= k < r ==> #[trigger] ys@[k].number() < x.number(),
        r < ys@.len() ==> ys@[r as int].number() >= x.number(),
))]
fn first_from(ys: &[NodeId], mut j: usize, x: NodeId) -> usize {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost j0 = j;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        j0 <= j <= ys@.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys@[k].number() < x.number(),
    ensures
        j0 <= j <= ys@.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys@[k].number() < x.number(),
        j < ys@.len() ==> ys@[j as int].number() >= x.number(),
    decreases ys@.len() - j,
    ))]
    while j < ys.len() {
        let Some(&y) = ys.get(j) else {
            break;
        };
        if y.index() >= x.index() {
            break;
        }
        j += 1;
    }
    j
}

/// Whether `nodes` holds `x` at `j`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (j < nodes@.len() && nodes@[j as int].number() == x.number()),
))]
fn holds(nodes: &[NodeId], j: usize, x: NodeId) -> bool {
    match nodes.get(j) {
        Some(&y) => y.index() == x.index(),
        None => false,
    }
}

/// Whether `x` is the last of `nodes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (nodes@.len() > 0 && nodes@[nodes@.len() - 1].number() == x.number()),
))]
fn is_last(nodes: &[NodeId], x: NodeId) -> bool {
    match nodes.len().checked_sub(1) {
        Some(k) => holds(nodes, k, x),
        None => false,
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

/// Whether `nodes` ascend strictly: each above the one before, so each once.
pub open spec fn ascending(nodes: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a < b < nodes.len() ==> #[trigger] nodes[a] < #[trigger] nodes[b]
}

/// `x` is among `ys`, ascending, exactly when it is at `j`, the first place not below it.
proof fn lemma_met(ys: Seq<NodeId>, j: int, x: u32)
    requires
        ordered(numbers(ys)),
        0 <= j <= ys.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] ys[k].number() < x,
        j < ys.len() ==> ys[j].number() >= x,
    ensures
        numbers(ys).contains(x) <==> j < ys.len() && ys[j].number() == x,
{
    if numbers(ys).contains(x) {
        let k = choose|k: int| 0 <= k < numbers(ys).len() && numbers(ys)[k] == x;
        if k >= j {
            assert(numbers(ys)[j] <= numbers(ys)[k]);
        }
    }
    if j < ys.len() && ys[j].number() == x {
        assert(numbers(ys)[j] == x);
    }
}

/// A number is among `xs`' numbers exactly when some node of `xs` has it.
proof fn lemma_in_numbers(xs: Seq<NodeId>)
    ensures
        forall|t: u32| #[trigger] numbers(xs).contains(t) <==> exists|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t,
{
    assert forall|t: u32| #[trigger] numbers(xs).contains(t) <==> exists|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t by {
        if numbers(xs).contains(t) {
            let k = choose|k: int| 0 <= k < numbers(xs).len() && numbers(xs)[k] == t;
            assert(xs[k].number() == t);
        }
        if exists|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t {
            let k = choose|k: int| 0 <= k < xs.len() && #[trigger] xs[k].number() == t;
            assert(numbers(xs)[k] == t);
        }
    }
}

/// Pushing `x`, at least every node of `before` and not its last, onto a rising `before` keeps it
/// rising, and every node then is at most `xs[i]`, which `x` is.
proof fn lemma_rising_step(before: Seq<NodeId>, after: Seq<NodeId>, x: NodeId, pushed: bool, i: usize, xs: Seq<NodeId>)
    requires
        i < xs.len(),
        x == xs[i as int],
        ascending(numbers(before)),
        forall|k: int| 0 <= k < before.len() && i > 0 ==> #[trigger] before[k].number() <= xs[i - 1].number(),
        i > 0 ==> xs[i - 1].number() <= xs[i as int].number(),
        i == 0 ==> before.len() == 0,
        pushed ==> after == before.push(x),
        pushed ==> before.len() == 0 || before[before.len() - 1].number() != x.number(),
        !pushed ==> after == before,
    ensures
        ascending(numbers(after)),
        forall|k: int| 0 <= k < after.len() ==> #[trigger] after[k].number() <= xs[i as int].number(),
{
    if pushed {
        assert forall|a: int, b: int| 0 <= a < b < numbers(after).len() implies #[trigger] numbers(after)[a] < #[trigger] numbers(after)[b] by {
            if b == before.len() {
                let last = before.len() - 1;
                assert(before[a].number() <= before[last].number()) by {
                    if a < last {
                        assert(numbers(before)[a] < numbers(before)[last]);
                    }
                }
            } else {
                assert(numbers(before)[a] < numbers(before)[b]);
            }
        }
    } else {
        assert(numbers(after) == numbers(before));
    }
}

impl<M: Memory> Graph<M> {
    /// A quick look that found the head of node `node`'s edges of `label` in `direction`, an
    /// inline one, in `bytes`: the edges are the words after its name and the values after the
    /// room for them.
    proof fn lemma_inline_look(&self, node: NodeId, label: Label, direction: Direction, head: ([u8; FULL], u8, usize))
        requires
            self.inv(),
            self.looked(node, Key::of(label, direction), Look::Inline(head.0, head.1, head.2)),
        ensures
            ({
                let (bytes, size, count) = (head.0@, head.1 as int, head.2 as int);
                let (e, w) = (self.adjacent(node, label, direction), self.labels.width_of(label).size() as int);
                let at = 3 + Slot::Fit(head.1).values_at(w);
                &&& e.len() == count
                &&& 0 <= w <= 16
                &&& count * (4 + w) <= 20
                &&& 3 + 4 * count <= size <= 23
                &&& 3 + 4 * count <= at
                &&& at + count * w <= size
                &&& forall|k: int| 0 <= k < count ==> #[trigger] e[k]
                    == (u32_of(window(bytes, 3 + 4 * k, 4)), bytes.subrange(at + w * k, at + w * k + w))
                    && fits(bytes, 3 + 4 * k, 4)
                &&& forall|i: int, j: int| 0 <= i <= j < count ==> #[trigger] e[i].0 <= #[trigger] e[j].0
            }),
    {
        let (heads, n, key) = (self.heads@, node.number() as int, Key::of(label, direction));
        self.lemma_bucket_of(n, key);
        let j = key_at(heads, n, key);
        let b = bucket_at(&self.store, heads, n, j);
        let width = width_at(&self.labels, heads, n, j);
        b.lemma_ok(&self.store, n, width);
        crate::bucket::lemma_fitted(b.head_of(), b.place_of().slot_of());
        read::lemma_head_bytes(&self.store, n, b, width, head.0@, head.1);
        Key::lemma_both(label, direction);
        assert(width == self.labels.width_of(label));
        assert(self.adjacent(node, label, direction) == b.edges_in(&self.store, width));
    }
}

} // verus!
