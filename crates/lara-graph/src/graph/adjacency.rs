//! Reading a node's edges of one label and direction: visiting them, collecting their other
//! ends, their values and how many there are.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::*;
#[cfg(verus_keep_ghost)]
use crate::bucket::_VERUS_VERIFIED_peek_inline;
use crate::bucket::Bucket;
use crate::bucket::read;
use crate::bucket::read::ascend;
use crate::bucket::read::ascend::{Halt, Walk};
#[cfg(verus_keep_ghost)]
use crate::bucket::read::ascend::{
    lemma_handed_all, lemma_within, rising_from, rising_within, under,
};
use crate::bucket::read::descend;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::descend::falling_within;
use crate::bucket::read::lend::Adjacent;
use crate::bucket::read::lend::edges::Edges;
use crate::bucket::read::sink::{Sink, Stops, Until};
use crate::bucket::{FULL, Place, Slot, peek_count, peek_inline};
#[cfg(verus_keep_ghost)]
use crate::bucket::{numbers, ordered, targets};
#[cfg(verus_keep_ghost)]
use crate::edge::Width;
use crate::edge::{Direction, Key, Label, NodeId, Order};
use crate::neighbors::Neighbors;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{_VERUS_VERIFIED_peeked, held, lemma_ranked, places};
use crate::record::{Need, Peek, Probe, peeked};
use crate::store::ids::{Ids, Targets};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u32_of, window};
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod by_label;
pub use by_label::LabelEdges;
#[cfg(verus_keep_ghost)]
pub use by_label::labels_of;
mod common;
mod each;
mod labels;
pub(crate) use labels::FromLabel;
#[cfg(verus_keep_ghost)]
pub(crate) use labels::{LabelOf, names, triples};

/// What a quick look at a node's bucket of a key found.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Look {
    /// The head, an inline one in a short list: its bytes, its entry's size and its edge count.
    Inline([u8; FULL], u8, (usize, Ids)),
    /// The head, an array's, when only the targets are needed: where they begin and how many.
    Array((u64, Ids), u16),
    /// The bucket, if there is one, read the slow way.
    Found(Option<Bucket>),
}

/// Where a read of a node's edges of a key in order starts.
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Reach {
    /// The head, an inline one in a short list: its bytes, and its entry's size and edge count.
    Head([u8; FULL], (u8, (usize, Ids))),
    /// The bucket, read the slow way.
    Bucket(Bucket),
    /// The node has no edges of the key.
    Empty,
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
                &&& b.place_of().slot_of().size() == size
                &&& b.head_of().written(Slot::Fit(size), bytes@)
                &&& b.head_of().is_inline()
                &&& count.0 == b.head_of().count_spec()
                &&& count.1 == b.head_of().ids_spec()
            },
            Look::Array(at, count) => has_key(heads, n, key)
                && bucket_at(&self.store, heads, n, key_at(heads, n, key)).head_of().arrays(at, count),
        }
    }

    /// Node `node`'s bucket of `key`, if it has one.
    spec fn bucket_of(&self, node: NodeId, key: Key) -> Bucket {
        let (heads, n) = (self.heads@, node.number() as int);
        bucket_at(&self.store, heads, n, key_at(heads, n, key))
    }

    /// The width of node `node`'s bucket of `key`, if it has one.
    spec fn model_of(&self, node: NodeId, key: Key) -> Width {
        let (heads, n) = (self.heads@, node.number() as int);
        width_at(&self.labels, heads, n, key_at(heads, n, key))
    }

    /// A read of node `node`'s edges of `key` starts where `reach` says.
    spec fn reached(&self, node: NodeId, label: Label, direction: Direction, reach: Reach) -> bool {
        let key = Key::of(label, direction);
        let (b, n, model) = (self.bucket_of(node, key), node.number() as int, self.model_of(node, key));
        let edges = self.adjacent(node, label, direction);
        match reach {
            Reach::Head(bytes, shape) => {
                &&& b.ok(&self.store, n, model)
                &&& edges == b.edges_in(&self.store, model)
                &&& model == self.labels.width_of(label)
                &&& b.place_of().slot_of().size() == shape.0
                &&& b.head_of().written(Slot::Fit(shape.0), bytes@)
                &&& b.head_of().is_inline()
                &&& shape.1.0 == b.head_of().count_spec()
                &&& shape.1.1 == b.head_of().ids_spec()
            },
            Reach::Bucket(found) => {
                &&& found == b
                &&& b.ok(&self.store, n, model)
                &&& edges == b.edges_in(&self.store, model)
                &&& model == self.labels.width_of(label)
            },
            Reach::Empty => edges.len() == 0,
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
                &&& place.slot_of().size() == size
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
            need is Bucket ==> !(r is Array),
    ))]
    fn look(&self, node: NodeId, key: Key, need: Need) -> Look {
        if cfg!(target_family = "wasm") {
            // On the Internet Computer, instructions count: decide where the head is read.
            self.look_probed(node, key, need)
        } else {
            // Natively, memory waits count: hand the head over whole, deciding once it is here.
            self.look_glanced(node, key, need)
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
            need is Bucket ==> !(r is Array),
    ))]
    fn look_probed(&self, node: NodeId, key: Key, need: Need) -> Look {
        let Some(record) = Record::read(&self.store, node.id()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let n = node.number() as int;
                if has_key(self.heads@, n, key) {
                    let j = choose|j: int| is_at(self.heads@, n, j) && #[trigger] self.heads@[n][j].spec_key() == key;
                }
            }
            return Look::Found(None);
        };
        self.look_in(&record, node, key, need)
    }

    /// [`Self::look_probed`] once `node`'s record is read.
    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "as look_probed: a found head stays in registers"
    )]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            record.read_from(&self.store),
            record.node_of() == node.number() as int,
        ensures
            self.looked(node, key, r),
            need is Bucket ==> !(r is Array),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs name the node")
    )]
    fn look_in(&self, record: &Record, node: NodeId, key: Key, need: Need) -> Look {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (heads, n) = (self.heads@, node.number() as int);
            record.lemma_node(&self.store);
            assert(node_ok(&self.store, &self.labels, heads, n));
            record.lemma_heads(&self.store, &self.labels, heads[n]);
            lemma_ranked(&self.store, &self.labels, n, heads[n]);
        }
        let quick = if let Need::Targets = need {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads[n]));
            record.probe_quick(&self.store, key)
        } else {
            Probe::Slow
        };
        // A full probe pays on the IC, where every byte read is a copy; natively the head list
        // is in cache and the search for the key is the quicker way past it.
        let probe = if let Probe::Slow = quick {
            if cfg!(target_family = "wasm") {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(heads[n]));
                record.probe(&self.store, key, need)
            } else {
                Probe::Slow
            }
        } else {
            quick
        };
        match probe {
            Probe::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let j = choose|j: int| 0 <= j < heads[n].len()
                        && #[trigger] places(&self.store, n)[j].slot_of().size() == size
                        && heads[n][j].spec_key() == key && heads[n][j].fits(Slot::Fit(size)) && heads[n][j].written(Slot::Fit(size), bytes@)
                        && heads[n][j].is_inline() && count.0 == heads[n][j].count_spec() && count.1 == heads[n][j].ids_spec();
                    lemma_key_at(&self.store, &self.labels, heads, n, j);
                    Bucket::lemma_of(places(&self.store, n)[j], heads[n][j]);
                }
                Look::Inline(bytes, size, count)
            }
            Probe::Array(at, count) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let j = choose|j: int| 0 <= j < heads[n].len() && #[trigger] heads[n][j].arrays(at, count)
                        && heads[n][j].spec_key() == key;
                    lemma_key_at(&self.store, &self.labels, heads, n, j);
                    Bucket::lemma_of(places(&self.store, n)[j], heads[n][j]);
                }
                Look::Array(at, count)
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
            Probe::Slow => Look::Found(self.find_key(record, key)),
        }
    }

    /// [`Self::look`], handing the head over whole and deciding once it is here.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            self.looked(node, key, r),
            need is Bucket ==> !(r is Array),
    ))]
    fn look_glanced(&self, node: NodeId, key: Key, need: Need) -> Look {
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
            // A record holding one or two heads, or a listed one: probe it as the IC does.
            Glance::Slow(record) => self.look_in(&record, node, key, need),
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
        let Some(record) = Record::read(&self.store, node.id()) else {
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
    pub(crate) fn visit(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId),
    ) {
        let key = Key::new(label, direction);
        let found = match self.look(node, key, Need::Targets) {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(unused_variables, reason = "the size is the proof's")
            )]
            Look::Inline(bytes, size, (count, ids)) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    self.lemma_inline_look(node, label, direction, (bytes, size, (count, ids)));
                    let ghost e = self.adjacent(node, label, direction);
                    let ghost log0 = log@;
                }
                let mut k = 0;
                // Bound: constant: an inline bucket's count, a u8.
                #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= count,
                    count <= 10,
                    e.len() == count,
                    forall|i: int| 0 <= i < count ==> #[trigger] e[i].0 == ids.word(window(bytes@, 3 + ids.off(i), ids.size()))
                        && fits(bytes@, 3 + ids.off(i), ids.size()),
                    log@ == log0 + targets(e.take(k as int)),
                    forall|t: NodeId| call_requires(f, (t,)),
                decreases count - k,
                ))]
                while k < count {
                    let t = ids.at(&bytes, 3 + ids.span(k));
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
            Look::Array(at, count) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost n = node.number() as int;
                    let ghost (b, width) = self.lemma_array_look(node, label, direction);
                }
                let mut buffer = self.buffer.take();
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(width), Ghost(b), Tracked(log));
                read::visit_array(&self.store, at, count, &mut buffer, &mut f);
                self.buffer.put(buffer);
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
    pub(crate) fn neighbors_inner(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
    ) -> Neighbors {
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
    pub(crate) fn neighbors_into(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Neighbors,
    ) {
        out.clear();
        let look = self.look(node, Key::new(label, direction), Need::Targets);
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
            Look::Inline(bytes, size, (count, ids)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_inline_look(node, label, direction, (bytes, size, (count, ids)));
                }
                let words = Targets::within(&bytes, 3, count, ids);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(words@ == targets(self.adjacent(node, label, direction)));
                }
                out.append(words);
                return;
            }
            Look::Array(at, count) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost n = node.number() as int;
                    let ghost (b, width) = self.lemma_array_look(node, label, direction);
                }
                let mut buffer = self.buffer.take();
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(width), Ghost(b));
                read::append_array(&self.store, at, count, &mut buffer, out);
                self.buffer.put(buffer);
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
    pub(crate) fn sorted_neighbors_inner(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        out: &mut Vec<NodeId>,
    ) {
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
            self.sorted_in(node, label, direction, &bucket, out);
        } else {
            out.clear();
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(numbers(out@) =~= Seq::<u32>::empty());
                assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
            }
        }
    }

    /// [`Self::sorted_neighbors`] with `node`'s `bucket` of `label` and `direction` already
    /// found.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
            has_key(self.heads@, node.number() as int, Key::of(label, direction)),
            *bucket == bucket_at(&self.store, self.heads@, node.number() as int,
                key_at(self.heads@, node.number() as int, Key::of(label, direction))),
        ensures
            ordered(numbers(final(out)@)),
            numbers(final(out)@).to_multiset() == targets(self.adjacent(node, label, direction)).to_multiset(),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "the node, label and direction are the proof's"
        )
    )]
    fn sorted_in(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        bucket: &Bucket,
        out: &mut Vec<NodeId>,
    ) {
        out.clear();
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
        read::sorted_neighbors(bucket, &self.store, &mut buffer, out);
        self.buffer.put(buffer);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(numbers(out@).skip(0) =~= numbers(out@));
        }
    }

    /// Hands `sink` each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value, in storage order.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(sink).ok(),
            self.inv(),
        ensures
            final(sink).ok(),
        final(sink)@ == old(sink)@ + self.adjacent(node, label, direction),
    ))]
    pub(crate) fn visit_values_into(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        sink: &mut impl Sink,
    ) {
        let width = self.labels.width(label).len();
        let key = Key::new(label, direction);
        let found = match self.look(node, key, Need::Bucket) {
            Look::Inline(bytes, size, (count, ids)) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    self.lemma_inline_look(node, label, direction, (bytes, size, (count, ids)));
                    let ghost e = self.adjacent(node, label, direction);
                    let ghost log0 = sink@;
                }
                let values = 3 + Slot::Fit(size).cap_bytes(ids, width);
                let mut k = 0;
                // Bound: constant: an inline bucket's count, a u8.
                #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sink.ok(),
                    k <= count,
                    count <= 10,
                    width <= 32,
                    values + count * width <= 23,
                    e.len() == count,
                    forall|i: int| 0 <= i < count ==> #[trigger] e[i]
                        == (ids.word(window(bytes@, 3 + ids.off(i), ids.size())), bytes@.subrange(values + width * i, values + width * i + width))
                        && fits(bytes@, 3 + ids.off(i), ids.size()),
                    sink@ == log0 + e.take(k as int),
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
                    let t = ids.at(&bytes, 3 + ids.span(k));
                    sink.take(NodeId::new(t), v);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(v@ =~= bytes@.subrange(values + width * k, values + width * k + width));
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
            // A look for the bucket finds no array's head alone.
            Look::Array(..) => None,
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
            proof_with!(Ghost(n), Ghost(model));
            read::visit_values(&bucket, &self.store, &mut buffer, width, sink);
            self.buffer.put(buffer);
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(old(sink)@ + Seq::<(u32, Seq<u8>)>::empty() =~= old(sink)@);
            }
        }
    }

    /// Calls `f` with each node at the other end of `node`'s edges of `label` in `direction` and
    /// the edge's value, in storage order: the proved read of [`Self::lend_edges`], walked with
    /// each value where it lies when the memory lends it, for a caller the proofs do not cover.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(crate) fn visit_values(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        mut f: impl FnMut(NodeId, &[u8]),
    ) {
        self.lend_edges(node, label, direction)
            .fold_edges((), |(), target, value| f(NodeId::new(target), value));
    }

    /// Hands `sink` each node within `span` (its first and last, both kept) at the other end of
    /// `node`'s edges of `label` in `direction`, and the edge's value, in ascending order of
    /// node (the edges to one node in storage order), until it says to stop; returns why it
    /// stopped, if it did, and the sink, which took every such edge, or, once it stopped, every
    /// one to a node below the last one's and no other edge.
    ///
    /// Slower than [`Self::visit_values_into`] on large buckets: each leaf sorts its recent
    /// edges and merges them in, several times the cost per edge. Use it only where the order
    /// matters, such as to start from a node or to meet parallel edges together.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            sink.ok(),
            sink@.len() == 0,
        ensures
            r.1.ok(),
            rising_within(r.1@, self.adjacent(node, label, direction),
                (span.0.number() as int, span.1.number() as int), r.0 is Some),
    ))]
    pub(crate) fn visit_ascending_into<B, S: Until<B>>(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        span: (NodeId, NodeId),
        sink: S,
    ) -> (Option<B>, S) {
        if span.1.id() < span.0.id() {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            return (None, sink);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(span.1.number()));
        let mut walk = Walk::new(sink);
        let walked = self.ascend(
            node,
            (label, direction),
            (span.0.id(), span.1.id()),
            &mut walk,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            let es = self.adjacent(node, label, direction);
            let ends = (span.0.number() as int, span.1.number() as int);
            let log = walk.noted();
            lemma_within(log, es, ends, walked is Some, walked matches Some(Halt::Past));
            if walked matches Some(Halt::Past) {
                lemma_handed_all(log.drop_last(), ends.1);
            } else {
                lemma_handed_all(log, ends.1);
            }
        }
        (ascend::broke(walked), walk.sink())
    }

    /// Calls `f` with each node within `span` at the other end of `node`'s edges of `label` in
    /// `direction`, and the edge's value, in `order` of node, until it breaks; returns the break
    /// value: [`Self::visit_ascending_into`] or [`Self::visit_descending_into`] for a caller the
    /// proofs do not cover.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(crate) fn visit_ordered<B>(
        &self,
        node: NodeId,
        key: (Label, Direction),
        span: (NodeId, NodeId),
        order: Order,
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Option<B> {
        let (label, direction) = key;
        match order {
            Order::Ascending => self.visit_ascending_into(node, label, direction, span, Stops(f)),
            Order::Descending => self.visit_descending_into(node, label, direction, span, Stops(f)),
        }
        .0
    }

    /// [`Self::visit_ascending_into`] for the nodes from `span.0` to `span.1`: why it stopped, if it
    /// did. The proofs note in `log` each edge it came to, the one past `span.1` included.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            old(walk).ok(),
            old(walk).noted().len() == 0,
            old(walk).till() == span.1,
            span.0 <= span.1,
        ensures
            final(walk).ok(),
            final(walk).till() == old(walk).till(),
            rising_from(final(walk).noted(), self.adjacent(node, key.0, key.1), span.0 as int, r is Some),
            under(final(walk).noted(), span.1 as int, r matches Some(Halt::Past)),
    ))]
    fn ascend<B, S: Until<B>>(
        &self,
        node: NodeId,
        key: (Label, Direction),
        span: (u32, u32),
        walk: &mut Walk<S>,
    ) -> Option<Halt<B>> {
        let sizes = (self.labels.width(key.0).len(), span.0, span.1);
        let reach = self.start_of(node, key);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (n, k) = (node.number() as int, Key::of(key.0, key.1));
        }
        match reach {
            Reach::Head(bytes, shape) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(
                    Ghost(n),
                    Ghost(self.model_of(node, k)),
                    Ghost(self.bucket_of(node, k))
                );
                ascend::inline::visit_head(&self.store, &bytes, shape, sizes, walk)
            }
            Reach::Bucket(bucket) => {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(self.model_of(node, k)));
                ascend::visit_ascending(&bucket, &self.store, &self.buffer, sizes, walk)
            }
            Reach::Empty => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    broadcast use vstd::seq_lib::group_to_multiset_ensures;
                    assert(targets(walk.noted()) =~= Seq::<u32>::empty());
                }
                None
            }
        }
    }

    /// Where a read of `node`'s edges of `key` in order starts.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            self.reached(node, key.0, key.1, r),
    ))]
    fn start_of(&self, node: NodeId, key: (Label, Direction)) -> Reach {
        let k = Key::new(key.0, key.1);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = node.number() as int;
        }
        match self.look(node, k, Need::Bucket) {
            Look::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_bucket_of(n, k);
                }
                Reach::Head(bytes, (size, count))
            }
            Look::Found(Some(bucket)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_bucket_of(n, k);
                }
                Reach::Bucket(bucket)
            }
            // A look for the bucket finds no array's head alone.
            Look::Array(..) | Look::Found(None) => Reach::Empty,
        }
    }

    /// Hands `sink` each node within `span` (its first and last, both kept) at the other end of
    /// `node`'s edges of `label` in `direction`, and the edge's value, in descending order of
    /// node (the edges to one node together), until it says to stop; returns
    /// whether it stopped, and the sink, which took every such edge, or, once it stopped, every
    /// one to a node above the last one's and no other edge.
    ///
    /// As slow on large buckets as [`Self::visit_ascending_into`]: each leaf sorts its recent
    /// edges and merges them in.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            sink.ok(),
            sink@.len() == 0,
        ensures
            r.1.ok(),
            falling_within(r.1@, self.adjacent(node, label, direction),
                (span.0.number() as int, span.1.number() as int), r.0 is Some),
    ))]
    pub(crate) fn visit_descending_into<B, S: Until<B>>(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
        span: (NodeId, NodeId),
        sink: S,
    ) -> (Option<B>, S) {
        let mut sink = sink;
        if span.1.id() < span.0.id() {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            return (None, sink);
        }
        let walked = self.descend(
            node,
            (label, direction),
            (span.0.id(), span.1.id()),
            &mut sink,
        );
        (ascend::broke(walked), sink)
    }

    /// [`Self::visit_descending_into`] from `span.1` down to `span.0`: why it stopped, if it did.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            old(sink).ok(),
            old(sink)@.len() == 0,
            span.0 <= span.1,
        ensures
            final(sink).ok(),
            falling_within(final(sink)@, self.adjacent(node, key.0, key.1), (span.0 as int, span.1 as int),
                r matches Some(Halt::Broke(_))),
    ))]
    fn descend<B, S: Until<B>>(
        &self,
        node: NodeId,
        key: (Label, Direction),
        span: (u32, u32),
        sink: &mut S,
    ) -> Option<Halt<B>> {
        let reach = self.start_of(node, key);
        let sizes = (self.labels.width(key.0).len(), span.0, span.1);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost model = self.model_of(node, Key::of(key.0, key.1));
            let ghost bucket = self.bucket_of(node, Key::of(key.0, key.1));
        }
        if let Reach::Bucket(found) = reach {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(node.number() as int), Ghost(model));
            let r = descend::visit_descending(&found, &self.store, &self.buffer, sizes, sink);
            return r;
        }
        let Reach::Head(bytes, shape) = reach else {
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node.number() as int), Ghost(model), Ghost(bucket));
        descend::head_down(&self.store, &bytes, shape, sizes, sink)
    }

    /// How many edges of `label` `node` has in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.adjacent(node, label, direction).len(),
    ))]
    #[must_use]
    pub(crate) fn degree_inner(&self, node: NodeId, label: Label, direction: Direction) -> u32 {
        let key = Key::new(label, direction);
        let found = match self.look(node, key, Need::Targets) {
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
                    crate::bucket::lemma_fitted(b.head_of(), b.place_of().slot_of());
                    b.head_of().lemma_sized(b.place_of().slot_of(), Slot::Fit(size), bytes@);
                }
                return peek_count(&bytes);
            }
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(unused_variables, reason = "where the targets lie is the proof's")
            )]
            Look::Array(at, count) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (b, width) = self.lemma_array_look(node, label, direction);
                    read::lemma_array_count(&self.store, node.number() as int, width, b, at, count);
                }
                return u32::from(count);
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

    /// Whether `node` has edges of `label` in `direction`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == (self.adjacent(node, label, direction).len() > 0),
    ))]
    #[must_use]
    pub(crate) fn has_edges_inner(&self, node: NodeId, label: Label, direction: Direction) -> bool {
        self.degree_inner(node, label, direction) > 0
    }
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

/// Whether `nodes` ascend strictly: each above the one before, so each once.
pub open spec fn ascending(nodes: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a < b < nodes.len() ==> #[trigger] nodes[a] < #[trigger] nodes[b]
}

impl<M: Memory> Graph<M> {
    /// The bucket of node `n`'s edges of `key` and its width, which a look found an array's head
    /// of: the bucket the graph holds, whose edges are the node's.
    proof fn lemma_array_look(&self, node: NodeId, label: Label, direction: Direction) -> (r: (Bucket, Width))
        requires
            self.inv(),
            has_key(self.heads@, node.number() as int, Key::of(label, direction)),
        ensures
            ({
                let (heads, n, key) = (self.heads@, node.number() as int, Key::of(label, direction));
                &&& r.0 == bucket_at(&self.store, heads, n, key_at(heads, n, key))
                &&& r.0.ok(&self.store, n, r.1)
                &&& r.0.edges_in(&self.store, r.1) == self.adjacent(node, label, direction)
            }),
    {
        let (heads, n, key) = (self.heads@, node.number() as int, Key::of(label, direction));
        self.lemma_bucket_of(n, key);
        let j = key_at(heads, n, key);
        let b = bucket_at(&self.store, heads, n, j);
        let width = width_at(&self.labels, heads, n, j);
        b.lemma_ok(&self.store, n, width);
        Key::lemma_both(label, direction);
        assert(width == self.labels.width_of(label));
        (b, width)
    }

    /// A quick look that found the head of node `node`'s edges of `label` in `direction`, an
    /// inline one, in `bytes`: the edges are the words after its name and the values after the
    /// room for them.
    proof fn lemma_inline_look(&self, node: NodeId, label: Label, direction: Direction, head: ([u8; FULL], u8, (usize, Ids)))
        requires
            self.inv(),
            self.looked(node, Key::of(label, direction), Look::Inline(head.0, head.1, head.2)),
        ensures
            ({
                let (bytes, size, count, ids) = (head.0@, head.1 as int, head.2.0 as int, head.2.1);
                let (e, w) = (self.adjacent(node, label, direction), self.labels.width_of(label).size() as int);
                let at = 3 + Slot::Fit(head.1).values_at(w, ids);
                &&& e.len() == count
                &&& 0 <= w <= 32
                &&& count <= 10
                &&& 3 + ids.off(count) <= size <= 23
                &&& 3 + ids.off(count) <= at
                &&& at + count * w <= size
                &&& forall|k: int| 0 <= k < count ==> #[trigger] e[k]
                    == (ids.word(window(bytes, 3 + ids.off(k), ids.size())), bytes.subrange(at + w * k, at + w * k + w))
                    && fits(bytes, 3 + ids.off(k), ids.size())
                &&& ids.all(bytes.subrange(3, 3 + ids.off(count))) == targets(e)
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
        let e = b.edges_in(&self.store, width);
        assert(self.adjacent(node, label, direction) == e);
        let (bytes, (count, ids)) = (head.0@, head.2);
        let (n, w) = (count as int, width.size() as int);
        assert(n <= 10) by (nonlinear_arith)
            requires n * (ids.size() + w) <= 20, ids.size() >= 2, w >= 0;
        let words = bytes.subrange(3, 3 + ids.off(n));
        assert forall|k: int| 0 <= k < n implies #[trigger] ids.all(words)[k] == targets(e)[k] by {
            assert(words.subrange(ids.off(k), ids.off(k) + ids.size()) =~= window(bytes, 3 + ids.off(k), ids.size()));
        }
        assert(ids.all(words) =~= targets(e));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The nodes at the other end of `node`'s edges of `label` in `direction`, in storage
    /// order, handed out as they are read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r.left() == targets(self.adjacent(node, label, direction)),
    ))]
    pub(crate) fn lend(&self, node: NodeId, label: Label, direction: Direction) -> Adjacent<'_, M> {
        let look = self.look(node, Key::new(label, direction), Need::Targets);
        let at = (&self.store, &self.buffer);
        match look {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(unused_variables, reason = "the size is the proof's")
            )]
            Look::Inline(bytes, size, (count, ids)) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_inline_look(node, label, direction, (bytes, size, (count, ids)));
                }
                let r = Adjacent::head(at, bytes, (count, ids));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(r.left() =~= targets(self.adjacent(node, label, direction)));
                }
                r
            }
            Look::Array(spot, count) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost n = node.number() as int;
                    let ghost (b, width) = self.lemma_array_look(node, label, direction);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(width), Ghost(b));
                Adjacent::array(at, spot, count)
            }
            Look::Found(Some(bucket)) => {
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
                proof_with!(Ghost(n), Ghost(width));
                Adjacent::bucket(at, bucket)
            }
            Look::Found(None) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(targets(Seq::<(u32, Seq<u8>)>::empty()) =~= Seq::<u32>::empty());
                }
                Adjacent::none(at.0, at.1)
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// The numbers of the nodes at the other end of `node`'s edges of `label` in `direction`,
    /// each with its edge's value, in storage order, handed out as they are read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r.left() == self.adjacent(node, label, direction),
    ))]
    pub(crate) fn lend_edges(
        &self,
        node: NodeId,
        label: Label,
        direction: Direction,
    ) -> Edges<'_, M> {
        let width = self.labels.width(label).len();
        let look = self.look(node, Key::new(label, direction), Need::Bucket);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(node), Ghost(label), Ghost(direction));
        self.lend_looked(look, width)
    }

    /// The numbers of the nodes at the other end of a node's edges of a key, each with its edge's
    /// value of `width` bytes, in storage order, from what a look for its bucket found.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<NodeId>, Ghost(label): Ghost<Label>, Ghost(direction): Ghost<Direction>
        requires
            self.inv(),
            self.looked(node, Key::of(label, direction), look),
            !(look is Array),
            width == self.labels.width_of(label).size(),
        ensures
            r.left() == self.adjacent(node, label, direction),
    ))]
    pub(super) fn lend_looked(&self, look: Look, width: usize) -> Edges<'_, M> {
        #[cfg(verus_keep_ghost)]
        proof! {
            Key::lemma_of(label, direction);
        }
        let at = (&self.store, &self.buffer);
        let found = match look {
            Look::Inline(bytes, size, count) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost (heads, n, key) = (self.heads@, node.number() as int, Key::of(label, direction));
                    self.lemma_bucket_of(n, key);
                    let ghost b = bucket_at(&self.store, heads, n, key_at(heads, n, key));
                    let ghost model = width_at(&self.labels, heads, n, key_at(heads, n, key));
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(n), Ghost(model), Ghost(b));
                let r = Edges::head(at, bytes, (size, count), width);
                return r;
            }
            // A look for the bucket finds no array's head alone.
            Look::Array(..) => None,
            Look::Found(found) => found,
        };
        if let Some(bucket) = found {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost model = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
                bucket.lemma_ok(&self.store, n, model);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(model));
            Edges::bucket(at, bucket, width)
        } else {
            Edges::none(at.0, at.1)
        }
    }

    /// No edges, read through this graph's room.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.left().len() == 0,
    ))]
    pub(crate) fn lend_edges_none(&self) -> Edges<'_, M> {
        Edges::none(&self.store, &self.buffer)
    }
}
