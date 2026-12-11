//! Reading a node's edges of one label and direction: visiting them, collecting their other
//! ends, their values and how many there are.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::*;
#[cfg(verus_keep_ghost)]
use crate::bucket::Bucket;
use crate::bucket::read;
use crate::bucket::read::ascend;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::ascend::rising_from;
#[cfg(verus_keep_ghost)]
use crate::bucket::{numbers, ordered, targets};
use crate::edge::{Direction, Key, Label, NodeId};
use crate::neighbors::Neighbors;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{held, places};
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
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
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost n = node.number() as int;
                let ghost key = Key::of(label, direction);
                let ghost width = width_at(&self.labels, self.heads@, n, key_at(self.heads@, n, key));
                self.lemma_bucket_of(n, key);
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
            read::neighbors(&bucket, &self.store, &mut buffer, out);
            self.buffer.put(buffer);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(Seq::<u32>::empty() + targets(bucket.edges_in(&self.store, width)) =~= targets(bucket.edges_in(&self.store, width)));
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(out@ =~= targets(Seq::empty()));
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
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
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
        if let Some(bucket) = self.bucket(node, Key::new(label, direction)) {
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
        match self.bucket(node, Key::new(label, direction)) {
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

    /// The labels of `node`'s edges in `direction`, each once, in the order the node keeps its
    /// buckets.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r@.no_duplicates(),
            forall|l: Label| #[trigger] r@.contains(l) <==> self.adjacent(node, l, direction).len() > 0,
    ))]
    #[must_use]
    pub fn edge_labels(&self, node: NodeId, direction: Direction) -> Vec<Label> {
        let mut out = Vec::new();
        let Some(record) = Record::read(&self.store, node.index()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|l: Label| !#[trigger] out@.contains(l) <==> self.adjacent(node, l, direction).len() == 0 by {
                    let key = Key::of(l, direction);
                    if has_key(self.heads@, node.number() as int, key) {
                        let j = choose|j: int| is_at(self.heads@, node.number() as int, j) && #[trigger] self.heads@[node.number() as int][j].spec_key() == key;
                    }
                }
            }
            return out;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost heads = self.heads@;
            let ghost n = node.number() as int;
            record.lemma_node(&self.store);
            assert(node_ok(&self.store, &self.labels, heads, n));
            record.lemma_heads(&self.store, &self.labels, heads[n]);
            record.lemma_count(&self.store);
        }
        let len = record.len();
        let mut i: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            record.read_from(&self.store),
            record.lists_owned(&self.store),
            record.node_of() == n,
            heads == self.heads@,
            0 <= n < heads.len(),
            len == heads[n].len(),
            len == record.count(),
            i <= len,
            out@.no_duplicates(),
            forall|l: Label| #[trigger] out@.contains(l) <==> labeled_before(self, n, l, direction, i as int),
        decreases len - i,
        ))]
        while i < len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(node_ok(&self.store, &self.labels, heads, n));
                record.lemma_heads(&self.store, &self.labels, heads[n]);
                Bucket::lemma_of(places(&self.store, n)[i as int], heads[n][i as int]);
                assert(held(&self.store, n, bucket_at(&self.store, heads, n, i as int)));
            }
            let Some(b) = record.nth(&self.store, i) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return out;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost j = i as int;
                let ghost width = width_at(&self.labels, heads, n, j);
                lemma_held_at(&self.store, &self.labels, heads, n, j, b);
                lemma_key_at(&self.store, &self.labels, heads, n, j);
                self.lemma_bucket_of(n, heads[n][j].spec_key());
                b.lemma_count(&self.store, n, width);
                assert(b.head_of() == heads[n][j]);
            }
            let key = b.key();
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = out@;
                Key::lemma_both(key.label_of(), key.direction_of());
                assert(Key::of(key.label_of(), key.direction_of()) == key);
            }
            if along(key.direction(), direction) && b.count() > 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(key.direction_of() == direction);
                    assert(heads[n][j].spec_key() == key);
                    assert(filled(self, n, j));
                    if before.contains(key.label_of()) {
                        let k = choose|k: int| 0 <= k < j && #[trigger] heads[n][k].spec_key() == Key::of(key.label_of(), direction) && filled(self, n, k);
                        lemma_key_at(&self.store, &self.labels, heads, n, k);
                    }
                }
                out.push(key.label());
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_pushed_new(before, key.label_of());
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_labeled_step(n, j, direction, before, out@);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_labeled_all(node, direction, out@);
        }
        out
    }

    /// Every label and direction of `node`'s edges, each once with how many edges it has, in
    /// the order the node keeps its buckets: one read of the node's record, where
    /// [`Graph::edge_labels`] and [`Graph::degree`] read it once per call.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r@.no_duplicates(),
            forall|e: (Label, Direction, u32)| #[trigger] r@.contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len(),
            forall|l: Label, d: Direction| #[trigger] self.adjacent(node, l, d).len() > 0 ==>
                exists|c: u32| #[trigger] r@.contains((l, d, c)),
    ))]
    #[must_use]
    pub fn edge_degrees(&self, node: NodeId) -> Vec<(Label, Direction, u32)> {
        let mut out = Vec::new();
        let Some(record) = Record::read(&self.store, node.index()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|l: Label, d: Direction| self.adjacent(node, l, d).len() == 0 by {
                    let key = Key::of(l, d);
                    if has_key(self.heads@, node.number() as int, key) {
                        let j = choose|j: int| is_at(self.heads@, node.number() as int, j) && #[trigger] self.heads@[node.number() as int][j].spec_key() == key;
                    }
                }
            }
            return out;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost heads = self.heads@;
            let ghost n = node.number() as int;
            record.lemma_node(&self.store);
            assert(node_ok(&self.store, &self.labels, heads, n));
            record.lemma_heads(&self.store, &self.labels, heads[n]);
            record.lemma_count(&self.store);
        }
        let len = record.len();
        let mut i: u32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            record.read_from(&self.store),
            record.lists_owned(&self.store),
            record.node_of() == n,
            n == node.number() as int,
            heads == self.heads@,
            0 <= n < heads.len(),
            len == heads[n].len(),
            len == record.count(),
            i <= len,
            out@.no_duplicates(),
            forall|e: (Label, Direction, u32)| #[trigger] out@.contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len()
                && labeled_before(self, n, e.0, e.1, i as int),
            forall|l: Label, d: Direction| #[trigger] labeled_before(self, n, l, d, i as int) ==>
                exists|c: u32| #[trigger] out@.contains((l, d, c)),
        decreases len - i,
        ))]
        while i < len {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(node_ok(&self.store, &self.labels, heads, n));
                record.lemma_heads(&self.store, &self.labels, heads[n]);
                Bucket::lemma_of(places(&self.store, n)[i as int], heads[n][i as int]);
                assert(held(&self.store, n, bucket_at(&self.store, heads, n, i as int)));
            }
            let Some(b) = record.nth(&self.store, i) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(false);
                }
                return out;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost j = i as int;
                let ghost width = width_at(&self.labels, heads, n, j);
                lemma_held_at(&self.store, &self.labels, heads, n, j, b);
                lemma_key_at(&self.store, &self.labels, heads, n, j);
                self.lemma_bucket_of(n, heads[n][j].spec_key());
                b.lemma_count(&self.store, n, width);
                assert(b.head_of() == heads[n][j]);
            }
            let key = b.key();
            let count = b.count();
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = out@;
                Key::lemma_both(key.label_of(), key.direction_of());
                assert(Key::of(key.label_of(), key.direction_of()) == key);
                assert(heads[n][j].spec_key() == key);
                assert(count == self.adjacent(node, key.label_of(), key.direction_of()).len());
            }
            if count > 0 {
                out.push((key.label(), key.direction(), count));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_degrees_step(node, j, before, out@);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_degrees_all(node, out@);
        }
        out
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

/// Whether `a` and `b` are one direction.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (a == b),
))]
const fn along(a: Direction, b: Direction) -> bool {
    matches!(
        (a, b),
        (Direction::Out, Direction::Out)
            | (Direction::In, Direction::In)
            | (Direction::Undirected, Direction::Undirected)
    )
}

#[cfg(verus_keep_ghost)]
verus! {

/// Whether node `n`'s bucket at `k` holds an edge.
spec fn filled<M: Memory>(g: &Graph<M>, n: int, k: int) -> bool {
    bucket_at(&g.store, g.heads@, n, k).edges_in(&g.store, width_at(&g.labels, g.heads@, n, k)).len() > 0
}

/// Whether one of node `n`'s first `i` buckets is of `label` in `direction` and holds an edge.
spec fn labeled_before<M: Memory>(g: &Graph<M>, n: int, label: Label, direction: Direction, i: int) -> bool {
    exists|k: int| 0 <= k < i && #[trigger] g.heads@[n][k].spec_key() == Key::of(label, direction) && filled(g, n, k)
}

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

/// A value not in a list without duplicates leaves none when pushed.
proof fn lemma_pushed_new<T>(before: Seq<T>, x: T)
    requires
        before.no_duplicates(),
        !before.contains(x),
    ensures
        before.push(x).no_duplicates(),
{
    let after = before.push(x);
    assert forall|a: int, b: int| 0 <= a < after.len() && 0 <= b < after.len() && a != b implies after[a] != after[b] by {
        if b == before.len() as int {
            assert(before.contains(before[a]));
        } else if a == before.len() as int {
            assert(before.contains(before[b]));
        }
    }
}

impl<M: Memory> Graph<M> {
    /// The labels of node `n`'s first `j + 1` buckets, `after`: those of its first `j`,
    /// `before`, and the label of bucket `j` if it is in `direction` and holds an edge.
    proof fn lemma_labeled_step(&self, n: int, j: int, direction: Direction, before: Seq<Label>, after: Seq<Label>)
        requires
            self.inv(),
            0 <= n < self.heads@.len(),
            0 <= j < self.heads@[n].len(),
            forall|l: Label| #[trigger] before.contains(l) <==> labeled_before(self, n, l, direction, j),
            ({
                let key = self.heads@[n][j].spec_key();
                if key.direction_of() == direction && filled(self, n, j) {
                    after == before.push(key.label_of())
                } else {
                    after == before
                }
            }),
        ensures
            forall|l: Label| #[trigger] after.contains(l) <==> labeled_before(self, n, l, direction, j + 1),
    {
        let heads = self.heads@;
        let key = heads[n][j].spec_key();
        let took = key.direction_of() == direction && filled(self, n, j);
        Key::lemma_both(key.label_of(), key.direction_of());
        assert forall|l: Label| #[trigger] after.contains(l) <==> labeled_before(self, n, l, direction, j + 1) by {
            Key::lemma_both(l, direction);
            if took {
                assert(after[before.len() as int] == key.label_of());
                assert(after.contains(key.label_of()));
                if after.contains(l) && l != key.label_of() {
                    let x = choose|x: int| 0 <= x < after.len() && after[x] == l;
                    assert(before[x] == l);
                }
                if before.contains(l) {
                    let x = choose|x: int| 0 <= x < before.len() && before[x] == l;
                    assert(after[x] == l);
                }
            }
            if labeled_before(self, n, l, direction, j + 1) && !labeled_before(self, n, l, direction, j) {
                let k = choose|k: int| 0 <= k < j + 1 && #[trigger] heads[n][k].spec_key() == Key::of(l, direction) && filled(self, n, k);
                assert(k == j);
            }
            if after.contains(l) && !before.contains(l) {
                assert(heads[n][j].spec_key() == Key::of(l, direction));
            }
            if before.contains(l) {
                let k = choose|k: int| 0 <= k < j && #[trigger] heads[n][k].spec_key() == Key::of(l, direction) && filled(self, n, k);
                assert(0 <= k < j + 1);
            }
        }
    }

    /// What [`Graph::edge_degrees`] holds after node `n`'s first `j + 1` buckets, `after`:
    /// what it held after its first `j`, `before`, and bucket `j`'s label, direction and count
    /// if it holds an edge.
    proof fn lemma_degrees_step(&self, node: NodeId, j: int, before: Seq<(Label, Direction, u32)>, after: Seq<(Label, Direction, u32)>)
        requires
            self.inv(),
            0 <= node.number() < self.heads@.len(),
            0 <= j < self.heads@[node.number() as int].len(),
            forall|e: (Label, Direction, u32)| #[trigger] before.contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len()
                && labeled_before(self, node.number() as int, e.0, e.1, j),
            forall|l: Label, d: Direction| #[trigger] labeled_before(self, node.number() as int, l, d, j) ==>
                exists|c: u32| #[trigger] before.contains((l, d, c)),
            before.no_duplicates(),
            ({
                let key = self.heads@[node.number() as int][j].spec_key();
                let count = self.adjacent(node, key.label_of(), key.direction_of()).len();
                if filled(self, node.number() as int, j) {
                    0 < count <= u32::MAX
                    && after == before.push((key.label_of(), key.direction_of(), count as u32))
                } else {
                    after == before
                }
            }),
        ensures
            forall|e: (Label, Direction, u32)| #[trigger] after.contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len()
                && labeled_before(self, node.number() as int, e.0, e.1, j + 1),
            forall|l: Label, d: Direction| #[trigger] labeled_before(self, node.number() as int, l, d, j + 1) ==>
                exists|c: u32| #[trigger] after.contains((l, d, c)),
            after.no_duplicates(),
    {
        let heads = self.heads@;
        let n = node.number() as int;
        let key = heads[n][j].spec_key();
        Key::lemma_both(key.label_of(), key.direction_of());
        if filled(self, n, j) {
            let entry = (key.label_of(), key.direction_of(), self.adjacent(node, key.label_of(), key.direction_of()).len() as u32);
            if before.contains(entry) {
                let k = choose|k: int| 0 <= k < j && #[trigger] heads[n][k].spec_key() == Key::of(entry.0, entry.1) && filled(self, n, k);
                lemma_key_at(&self.store, &self.labels, heads, n, k);
                lemma_key_at(&self.store, &self.labels, heads, n, j);
            }
            lemma_pushed_new(before, entry);
        }
        assert forall|e: (Label, Direction, u32)| #[trigger] after.contains(e) implies
            e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len()
            && labeled_before(self, n, e.0, e.1, j + 1) by {
            let x = choose|x: int| 0 <= x < after.len() && after[x] == e;
            if x < before.len() {
                assert(before[x] == e);
                assert(before.contains(e));
                let k = choose|k: int| 0 <= k < j && #[trigger] heads[n][k].spec_key() == Key::of(e.0, e.1) && filled(self, n, k);
                assert(0 <= k < j + 1);
            } else {
                assert(heads[n][j].spec_key() == Key::of(e.0, e.1));
            }
        }
        assert forall|l: Label, d: Direction| #[trigger] labeled_before(self, n, l, d, j + 1) implies
            exists|c: u32| #[trigger] after.contains((l, d, c)) by {
            Key::lemma_both(l, d);
            if labeled_before(self, n, l, d, j) {
                let c = choose|c: u32| #[trigger] before.contains((l, d, c));
                let x = choose|x: int| 0 <= x < before.len() && before[x] == (l, d, c);
                assert(after[x] == (l, d, c));
                assert(after.contains((l, d, c)));
            } else {
                let k = choose|k: int| 0 <= k < j + 1 && #[trigger] heads[n][k].spec_key() == Key::of(l, d) && filled(self, n, k);
                assert(k == j);
                let c = self.adjacent(node, l, d).len() as u32;
                assert(after[before.len() as int] == (l, d, c));
                assert(after.contains((l, d, c)));
            }
        }
    }

    /// What [`Graph::edge_degrees`] holds after all of `node`'s buckets lists every label and
    /// direction of its edges.
    proof fn lemma_degrees_all(&self, node: NodeId, out: Seq<(Label, Direction, u32)>)
        requires
            self.inv(),
            0 <= node.number() < self.heads@.len(),
            forall|l: Label, d: Direction| #[trigger] labeled_before(self, node.number() as int, l, d, self.heads@[node.number() as int].len() as int) ==>
                exists|c: u32| #[trigger] out.contains((l, d, c)),
        ensures
            forall|l: Label, d: Direction| #[trigger] self.adjacent(node, l, d).len() > 0 ==>
                exists|c: u32| #[trigger] out.contains((l, d, c)),
    {
        let heads = self.heads@;
        let n = node.number() as int;
        assert forall|l: Label, d: Direction| #[trigger] self.adjacent(node, l, d).len() > 0 implies
            exists|c: u32| #[trigger] out.contains((l, d, c)) by {
            let key = Key::of(l, d);
            if has_key(heads, n, key) {
                self.lemma_bucket_of(n, key);
                let k = key_at(heads, n, key);
                assert(heads[n][k].spec_key() == key && filled(self, n, k));
                assert(labeled_before(self, n, l, d, heads[n].len() as int));
            }
        }
    }

    /// The labels of all of `node`'s buckets in `direction` that hold an edge are those of its
    /// edges in `direction`.
    proof fn lemma_labeled_all(&self, node: NodeId, direction: Direction, out: Seq<Label>)
        requires
            self.inv(),
            0 <= node.number() < self.heads@.len(),
            forall|l: Label| #[trigger] out.contains(l) <==> labeled_before(self, node.number() as int, l, direction, self.heads@[node.number() as int].len() as int),
        ensures
            forall|l: Label| #[trigger] out.contains(l) <==> self.adjacent(node, l, direction).len() > 0,
    {
        let heads = self.heads@;
        let n = node.number() as int;
        assert forall|l: Label| #[trigger] out.contains(l) <==> self.adjacent(node, l, direction).len() > 0 by {
            let key = Key::of(l, direction);
            if labeled_before(self, n, l, direction, heads[n].len() as int) {
                let k = choose|k: int| 0 <= k < heads[n].len() && #[trigger] heads[n][k].spec_key() == key && filled(self, n, k);
                lemma_key_at(&self.store, &self.labels, heads, n, k);
            }
            if has_key(heads, n, key) {
                self.lemma_bucket_of(n, key);
            }
        }
    }
}

} // verus!
