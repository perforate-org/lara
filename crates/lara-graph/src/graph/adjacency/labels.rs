//! Reading which labels a node's edges carry and how many edges each has.

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::edge::Key;
use crate::edge::{Direction, Label, NodeId};
use crate::graph::Graph;
use crate::record::{Record, ShortHeads};
use crate::store::memory::Memory;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What a label is, as the proofs see a value that names one.
mod named {
    #[cfg(verus_keep_ghost)]
    use crate::edge::Label;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg(verus_keep_ghost)]
    verus! {

    /// A value that names a label.
    pub(crate) trait LabelOf {
        /// The label it names.
        spec fn label_of(&self) -> Label;
    }

    impl LabelOf for Label {
        open spec fn label_of(&self) -> Label {
            *self
        }
    }

    } // verus!

    /// A value that names a label, which only the proofs see.
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait LabelOf {}

    #[cfg(not(verus_keep_ghost))]
    impl<T> LabelOf for T {}
}

pub(crate) use named::LabelOf;

/// A value made from the label it names: what the label reads hand out.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait FromLabel: LabelOf + Sized {
    /// The value that names `label`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.label_of() == label,
    ))]
    fn from_label(label: Label) -> Self;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FromLabel for Label {
    fn from_label(label: Label) -> Self {
        label
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The labels `s` names, in turn.
pub(crate) open spec fn names<T: LabelOf>(s: Seq<T>) -> Seq<Label> {
    s.map_values(|t: T| t.label_of())
}

/// The labels, directions and counts `s` names, in turn.
pub(crate) open spec fn triples<T: LabelOf>(s: Seq<(T, Direction, u32)>) -> Seq<(Label, Direction, u32)> {
    s.map_values(|e: (T, Direction, u32)| (e.0.label_of(), e.1, e.2))
}

} // verus!

impl<M: Memory> Graph<M> {
    /// The labels of `node`'s edges in `direction`, each once, in the order the node keeps its
    /// buckets.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            names(r@).no_duplicates(),
            forall|l: Label| #[trigger] names(r@).contains(l) <==> self.adjacent(node, l, direction).len() > 0,
    ))]
    #[must_use]
    pub(crate) fn edge_labels_inner<T: FromLabel>(
        &self,
        node: NodeId,
        direction: Direction,
    ) -> Vec<T> {
        let mut out = Vec::new();
        let Some(record) = Record::read(&self.store, node.id()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_beyond(node);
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
        if let Some(short) = record.short_heads() {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_ranked(&self.store, &self.labels, n, heads[n]);
                record.lemma_short(&self.store, heads[n], short);
            }
            return self.labels_short(node, direction, short);
        }
        let len = record.len();
        let mut i: u32 = 0;
        let mut walk = crate::record::Walk::new();
        // Bound: constant: a list's heads are counted in a u8, and a tree's are found through its
        // leaves, a u16 of them with a byte's count each: `nth_on` finds none past them.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            record.read_from(&self.store),
            record.lists_owned(&self.store),
            walk.unstarted() || walk.on(&self.store, record.front()),
            record.node_of() == n,
            heads == self.heads@,
            0 <= n < heads.len(),
            len == heads[n].len(),
            len == record.count(),
            i <= len,
            names(out@).no_duplicates(),
            forall|l: Label| #[trigger] names(out@).contains(l) <==> labeled_before(self, n, l, direction, i as int),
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
            let Some(b) = record.nth_on(&self.store, i, &mut walk) else {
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
                let ghost before = names(out@);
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
                out.push(T::from_label(key.label()));
                #[cfg(verus_keep_ghost)]
                proof! { assert(names(out@) =~= before.push(key.label_of())); lemma_pushed_new(before, key.label_of()); }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_labeled_step(n, j, direction, before, names(out@));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_labeled_all(node, direction, names(out@));
        }
        out
    }

    /// [`Self::edge_labels`] of a node whose short list `short` names, each head read from its bytes alone.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            0 <= node.number() < self.heads@.len(),
            short.wf(&self.store, self.heads@[node.number() as int]),
            short.index_of() == 0,
            short.count_of() == self.heads@[node.number() as int].len(),
        ensures
            names(r@).no_duplicates(),
            forall|l: Label| #[trigger] names(r@).contains(l) <==> self.adjacent(node, l, direction).len() > 0,
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the node is for the proofs")
    )]
    fn labels_short<T: FromLabel>(
        &self,
        node: NodeId,
        direction: Direction,
        mut short: ShortHeads,
    ) -> Vec<T> {
        let mut out = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost heads = self.heads@;
            let ghost n = node.number() as int;
            assert(names(out@) =~= Seq::<Label>::empty());
        }
        // Bound: constant: a short list's heads are counted in a u8.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            heads == self.heads@,
            n == node.number() as int,
            0 <= n < heads.len(),
            short.wf(&self.store, heads[n]),
            short.count_of() == heads[n].len(),
            names(out@).no_duplicates(),
            forall|l: Label| #[trigger] names(out@).contains(l) <==> labeled_before(self, n, l, direction, short.index_of()),
        ensures
            short.index_of() == heads[n].len(),
            names(out@).no_duplicates(),
            forall|l: Label| #[trigger] names(out@).contains(l) <==> labeled_before(self, n, l, direction, short.index_of()),
        decreases short.count_of() - short.index_of(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost j = short.index_of();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads[n]));
            let next = short.next(&self.store);
            let Some((key, count)) = next else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = names(out@);
                self.lemma_short_step(n, j, key, count);
                Key::lemma_both(key.label_of(), key.direction_of());
                assert(Key::of(key.label_of(), key.direction_of()) == key);
            }
            if along(key.direction(), direction) && count > 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(key.direction_of() == direction);
                    assert(filled(self, n, j));
                    if before.contains(key.label_of()) {
                        let k = choose|k: int| 0 <= k < j && #[trigger] heads[n][k].spec_key() == Key::of(key.label_of(), direction) && filled(self, n, k);
                        lemma_key_at(&self.store, &self.labels, heads, n, k);
                    }
                }
                out.push(T::from_label(key.label()));
                #[cfg(verus_keep_ghost)]
                proof! { assert(names(out@) =~= before.push(key.label_of())); lemma_pushed_new(before, key.label_of()); }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_labeled_step(n, j, direction, before, names(out@));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_labeled_all(node, direction, names(out@));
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
            triples(r@).no_duplicates(),
            forall|e: (Label, Direction, u32)| #[trigger] triples(r@).contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len(),
            forall|l: Label, d: Direction| #[trigger] self.adjacent(node, l, d).len() > 0 ==>
                exists|c: u32| #[trigger] triples(r@).contains((l, d, c)),
    ))]
    #[must_use]
    pub(crate) fn edge_degrees<T: FromLabel>(&self, node: NodeId) -> Vec<(T, Direction, u32)> {
        let mut out = Vec::new();
        let Some(record) = Record::read(&self.store, node.id()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_beyond(node);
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
        if let Some(short) = record.short_heads() {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_ranked(&self.store, &self.labels, n, heads[n]);
                record.lemma_short(&self.store, heads[n], short);
            }
            return self.degrees_short(node, short);
        }
        let len = record.len();
        let mut i: u32 = 0;
        let mut walk = crate::record::Walk::new();
        // Bound: constant: as in `edge_labels_inner`, `nth_on` finds no head past a record's u16
        // leaves.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            record.read_from(&self.store),
            record.lists_owned(&self.store),
            walk.unstarted() || walk.on(&self.store, record.front()),
            record.node_of() == n,
            n == node.number() as int,
            heads == self.heads@,
            0 <= n < heads.len(),
            len == heads[n].len(),
            len == record.count(),
            i <= len,
            triples(out@).no_duplicates(),
            forall|e: (Label, Direction, u32)| #[trigger] triples(out@).contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len()
                && labeled_before(self, n, e.0, e.1, i as int),
            forall|l: Label, d: Direction| #[trigger] labeled_before(self, n, l, d, i as int) ==>
                exists|c: u32| #[trigger] triples(out@).contains((l, d, c)),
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
            let Some(b) = record.nth_on(&self.store, i, &mut walk) else {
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
                let ghost before = triples(out@);
                Key::lemma_both(key.label_of(), key.direction_of());
                assert(Key::of(key.label_of(), key.direction_of()) == key);
                assert(heads[n][j].spec_key() == key);
                assert(count == self.adjacent(node, key.label_of(), key.direction_of()).len());
            }
            if count > 0 {
                out.push((T::from_label(key.label()), key.direction(), count));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(triples(out@) =~= before.push((key.label_of(), key.direction_of(), count)));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_degrees_step(node, j, before, triples(out@));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_degrees_all(node, triples(out@));
        }
        out
    }

    /// [`Self::edge_degrees`] of a node whose short list `short` names, each head read from its bytes alone.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            0 <= node.number() < self.heads@.len(),
            short.wf(&self.store, self.heads@[node.number() as int]),
            short.index_of() == 0,
            short.count_of() == self.heads@[node.number() as int].len(),
        ensures
            triples(r@).no_duplicates(),
            forall|e: (Label, Direction, u32)| #[trigger] triples(r@).contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len(),
            forall|l: Label, d: Direction| #[trigger] self.adjacent(node, l, d).len() > 0 ==>
                exists|c: u32| #[trigger] triples(r@).contains((l, d, c)),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the node is for the proofs")
    )]
    fn degrees_short<T: FromLabel>(
        &self,
        node: NodeId,
        mut short: ShortHeads,
    ) -> Vec<(T, Direction, u32)> {
        let mut out = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost heads = self.heads@;
            let ghost n = node.number() as int;
            assert(triples(out@) =~= Seq::<(Label, Direction, u32)>::empty());
        }
        // Bound: constant: a short list's heads are counted in a u8.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            self.inv(),
            heads == self.heads@,
            n == node.number() as int,
            0 <= n < heads.len(),
            short.wf(&self.store, heads[n]),
            short.count_of() == heads[n].len(),
            triples(out@).no_duplicates(),
            forall|e: (Label, Direction, u32)| #[trigger] triples(out@).contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len()
                && labeled_before(self, n, e.0, e.1, short.index_of()),
            forall|l: Label, d: Direction| #[trigger] labeled_before(self, n, l, d, short.index_of()) ==>
                exists|c: u32| #[trigger] triples(out@).contains((l, d, c)),
        ensures
            short.index_of() == heads[n].len(),
            triples(out@).no_duplicates(),
            forall|e: (Label, Direction, u32)| #[trigger] triples(out@).contains(e) ==>
                e.2 > 0 && e.2 == self.adjacent(node, e.0, e.1).len()
                && labeled_before(self, n, e.0, e.1, short.index_of()),
            forall|l: Label, d: Direction| #[trigger] labeled_before(self, n, l, d, short.index_of()) ==>
                exists|c: u32| #[trigger] triples(out@).contains((l, d, c)),
        decreases short.count_of() - short.index_of(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost j = short.index_of();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(heads[n]));
            let next = short.next(&self.store);
            let Some((key, count)) = next else {
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = triples(out@);
                self.lemma_short_step(n, j, key, count);
                Key::lemma_both(key.label_of(), key.direction_of());
                assert(Key::of(key.label_of(), key.direction_of()) == key);
                assert(count == self.adjacent(node, key.label_of(), key.direction_of()).len());
            }
            if count > 0 {
                out.push((T::from_label(key.label()), key.direction(), count));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(triples(out@) =~= before.push((key.label_of(), key.direction_of(), count)));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_degrees_step(node, j, before, triples(out@));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_degrees_all(node, triples(out@));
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
pub(super) const fn along(a: Direction, b: Direction) -> bool {
    matches!(
        (a, b),
        (Direction::Outgoing, Direction::Outgoing)
            | (Direction::Incoming, Direction::Incoming)
            | (Direction::Undirected, Direction::Undirected)
    )
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

/// Whether node `n`'s bucket at `k` holds an edge.
pub(super) open spec fn filled<M: Memory>(g: &Graph<M>, n: int, k: int) -> bool {
    bucket_at(&g.store, g.heads@, n, k).edges_in(&g.store, width_at(&g.labels, g.heads@, n, k)).len() > 0
}

/// Whether one of node `n`'s first `i` buckets is of `label` in `direction` and holds an edge.
pub(super) open spec fn labeled_before<M: Memory>(g: &Graph<M>, n: int, label: Label, direction: Direction, i: int) -> bool {
    exists|k: int| 0 <= k < i && #[trigger] g.heads@[n][k].spec_key() == Key::of(label, direction) && filled(g, n, k)
}

/// A value not in a list without duplicates leaves none when pushed.
pub(super) proof fn lemma_pushed_new<T>(before: Seq<T>, x: T)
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
    /// Head `j` of node `n`, of `key` and counting `count`, is the node's bucket of `key`, which
    /// holds `count` edges.
    proof fn lemma_short_step(&self, n: int, j: int, key: Key, count: u32)
        requires
            self.inv(),
            0 <= n < self.heads@.len(),
            0 <= j < self.heads@[n].len(),
            key == self.heads@[n][j].spec_key(),
            count == self.heads@[n][j].count_spec(),
        ensures
            has_key(self.heads@, n, key),
            key_at(self.heads@, n, key) == j,
            count == bucket_at(&self.store, self.heads@, n, j).edges_in(&self.store, width_at(&self.labels, self.heads@, n, j)).len(),
            filled(self, n, j) == (count > 0),
    {
        let heads = self.heads@;
        lemma_key_at(&self.store, &self.labels, heads, n, j);
        self.lemma_bucket_of(n, key);
        Bucket::lemma_of(places(&self.store, n)[j], heads[n][j]);
        bucket_at(&self.store, heads, n, j).lemma_count(&self.store, n, width_at(&self.labels, heads, n, j));
    }

    /// The labels of node `n`'s first `j + 1` buckets, `after`: those of its first `j`,
    /// `before`, and the label of bucket `j` if it is in `direction` and holds an edge.
    pub(super) proof fn lemma_labeled_step(&self, n: int, j: int, direction: Direction, before: Seq<Label>, after: Seq<Label>)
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

    /// A node past the store's has no edges.
    pub(super) proof fn lemma_beyond(&self, node: NodeId)
        requires
            self.inv(),
            node.number() >= self.store.nodes(),
        ensures
            forall|l: Label, d: Direction| #[trigger] self.adjacent(node, l, d).len() == 0,
    {
        assert forall|l: Label, d: Direction| #[trigger] self.adjacent(node, l, d).len() == 0 by {
            let key = Key::of(l, d);
            if has_key(self.heads@, node.number() as int, key) {
                let j = choose|j: int| is_at(self.heads@, node.number() as int, j) && #[trigger] self.heads@[node.number() as int][j].spec_key() == key;
            }
        }
    }

    /// The labels of all of `node`'s buckets in `direction` that hold an edge are those of its
    /// edges in `direction`.
    pub(super) proof fn lemma_labeled_all(&self, node: NodeId, direction: Direction, out: Seq<Label>)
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
