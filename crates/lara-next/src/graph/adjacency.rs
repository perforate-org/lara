//! Reading a node's edges of one label and direction: visiting them, collecting their other
//! ends, their values and how many there are.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::*;
use crate::bucket::read;
#[cfg(verus_keep_ghost)]
use crate::bucket::{Bucket, numbers, ordered, targets};
use crate::edge::{Direction, Key, Label, NodeId};
use crate::neighbors::Neighbors;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::{held, places};
use crate::store::memory::Memory;
use alloc::vec::Vec;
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
