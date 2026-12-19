//! Reading a node's edges under every label at once: one walk of its heads finds each label's
//! bucket, which is then read with no further lookup.

use super::labels::along;
#[cfg(verus_keep_ghost)]
use super::labels::{filled, labeled_before, lemma_pushed_new};
#[cfg(verus_keep_ghost)]
use super::*;
use crate::bucket::Bucket;
use crate::bucket::read;
use crate::bucket::read::ascend;
#[cfg(verus_keep_ghost)]
use crate::bucket::read::ascend::rising_from;
use crate::bucket::read::sink::{Stops, Until};
#[cfg(verus_keep_ghost)]
use crate::bucket::targets;
#[cfg(verus_keep_ghost)]
use crate::edge::Key;
use crate::edge::{Direction, Label, NodeId};
use crate::graph::{Buffer, Graph};
use crate::record::{Record, Walk};
use crate::store::Store;
use crate::store::memory::Memory;
use alloc::vec::Vec;
use core::fmt;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A node's edges of one label in one direction, as
/// [`crate::low_level::LowLevel::label_edges`] found them: reading them looks nothing up again.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(M))]
pub struct LabelEdges<'g, M: Memory> {
    store: &'g Store<M>,
    buffer: &'g Buffer,
    label: Label,
    /// The width of the label's values, in bytes.
    width: usize,
    bucket: Bucket,
    /// The node the edges are of.
    #[cfg(verus_keep_ghost)]
    node: Ghost<int>,
    /// The width of the label's values.
    #[cfg(verus_keep_ghost)]
    model: Ghost<Width>,
    /// The edges: their other ends and values.
    #[cfg(verus_keep_ghost)]
    edges: Ghost<Seq<(u32, Seq<u8>)>>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Clone for LabelEdges<'_, M> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<M: Memory> Copy for LabelEdges<'_, M> {}

impl<M: Memory> fmt::Debug for LabelEdges<'_, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LabelEdges")
            .field("label", &self.label)
            .finish_non_exhaustive()
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'g, M: Memory> LabelEdges<'g, M> {
    /// Whether the bucket is a sound one of the store, holding the edges.
    pub closed spec fn wf(&self) -> bool {
        &&& self.store.wf()
        &&& self.bucket.ok(self.store, self.node@, self.model@)
        &&& self.bucket.edges_in(self.store, self.model@) == self.edges@
        &&& self.width == self.model@.size()
    }

    /// The label of the edges.
    pub closed spec fn label_of(&self) -> Label {
        self.label
    }

    /// The edges: their other ends and values.
    pub closed spec fn edges(&self) -> Seq<(u32, Seq<u8>)> {
        self.edges@
    }
}

/// The labels of `found`, in order.
pub open spec fn labels_of<'g, M: Memory>(found: Seq<LabelEdges<'g, M>>) -> Seq<Label> {
    found.map_values(|e: LabelEdges<'g, M>| e.label_of())
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> LabelEdges<'_, M> {
    /// The label of the edges.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.label_of(),
    ))]
    #[must_use]
    pub(crate) const fn label_inner(&self) -> Label {
        self.label
    }

    /// How many edges there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self.edges().len(),
    ))]
    #[must_use]
    pub fn count(&self) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_ok();
        }
        self.bucket.count()
    }

    /// Calls `f` with each node at the other end of the edges, in storage order, as
    /// [`crate::low_level::LowLevel::visit`] does. The proofs note each node in `log`.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(log): Tracked<&mut Ghost<Seq<u32>>>
        requires
            self.wf(),
            forall|t: NodeId| call_requires(f, (t,)),
        ensures
            final(log)@ == old(log)@ + targets(self.edges()),
    ))]
    pub fn visit(&self, mut f: impl FnMut(NodeId)) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost width = self.lemma_ok();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(width), Tracked(log));
        let inline = self.bucket.visit_inline(&mut f);
        if inline {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.bucket.lemma_inline_edges(self.store, width);
            }
            return;
        }
        let mut buffer = self.buffer.take();
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(self.node@), Ghost(width), Tracked(log));
        read::visit(&self.bucket, self.store, &mut buffer, &mut f);
        self.buffer.put(buffer);
    }

    /// Hands `sink` each node at the other end of the edges from `from` on and the edge's value,
    /// in ascending order of node, until it says to stop; returns why it stopped, if it did,
    /// and the sink, as slow on large buckets as
    /// [`crate::low_level::LowLevel::visit_ascending`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
            sink.ok(),
            sink@.len() == 0,
        ensures
            r.1.ok(),
            rising_from(r.1@, self.edges(), from.number() as int, r.0 is Some),
    ))]
    pub(crate) fn visit_ascending_into<B, S: Until<B>>(
        &self,
        from: NodeId,
        sink: S,
    ) -> (Option<B>, S) {
        let sizes = (self.width, from.id(), u32::MAX);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost n = self.node@;
            let ghost model = self.lemma_ok();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(u32::MAX));
        let mut walk = ascend::Walk::new(sink);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n), Ghost(model));
        let quick = ascend::visit_inline(&self.bucket, self.store, sizes, &mut walk);
        let r = if let ascend::Quick::Read(r) = quick {
            r
        } else {
            let mut buffer = self.buffer.take();
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n), Ghost(model));
            let r =
                ascend::visit_ascending(&self.bucket, self.store, &mut buffer, sizes, &mut walk);
            self.buffer.put(buffer);
            r
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_handed_all(walk.noted(), u32::MAX as int);
        }
        (ascend::broke(r), walk.sink())
    }

    /// Calls `f` with each node at the other end of the edges from `from` on and the edge's
    /// value, in ascending order of node, until it breaks; returns the break value:
    /// `visit_ascending_into` for a caller the proofs do not cover.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn visit_ascending<B>(
        &self,
        from: NodeId,
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Option<B> {
        self.visit_ascending_into(from, Stops(f)).0
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<'g, M: Memory> LabelEdges<'g, M> {
    /// The bucket's head fits its place, it counts the edges, and the width of its values is
    /// the one it returns.
    proof fn lemma_ok(&self) -> (width: Width)
        requires
            self.wf(),
        ensures
            width == self.model@,
            self.bucket.ok(self.store, self.node@, width),
            self.bucket.edges_in(self.store, width) == self.edges(),
            self.bucket.head_of().count_spec() == self.edges().len(),
            width.size() == self.width,
            self.store.wf(),
            self.bucket.head_of().fits(self.bucket.place_of().slot_of()),
    {
        let width = self.model@;
        self.bucket.lemma_count(self.store, self.node@, width);
        self.bucket.lemma_ok(self.store, self.node@, width);
        width
    }
}

impl<M: Memory> Graph<M> {
    /// Bucket `i` of node `n`, whose record is `record`, is held at its place.
    proof fn lemma_head_held(&self, record: Record, n: int, i: int)
        requires
            self.inv(),
            record.read_from(&self.store),
            record.node_of() == n,
            0 <= n < self.heads@.len(),
            0 <= i < self.heads@[n].len(),
        ensures
            held(&self.store, n, bucket_at(&self.store, self.heads@, n, i)),
            bucket_at(&self.store, self.heads@, n, i).place_of() == places(&self.store, n)[i],
            bucket_at(&self.store, self.heads@, n, i).head_of() == self.heads@[n][i],
    {
        let heads = self.heads@;
        assert(node_ok(&self.store, &self.labels, heads, n));
        record.lemma_heads(&self.store, &self.labels, heads[n]);
        Bucket::lemma_of(places(&self.store, n)[i], heads[n][i]);
    }

    /// The bucket `b` a walk of node `n`'s heads found at `j` is the node's bucket of its key,
    /// counting its edges; if it is in `direction` and holds an edge, its label is not among
    /// `before`, those of the buckets before it.
    proof fn lemma_walked(&self, node: NodeId, n: int, j: int, b: Bucket, direction: Direction, before: Seq<Label>)
        requires
            self.inv(),
            n == node.number() as int,
            0 <= n < self.heads@.len(),
            0 <= j < self.heads@[n].len(),
            b.place_of() == places(&self.store, n)[j],
            held(&self.store, n, b),
            forall|l: Label| #[trigger] before.contains(l) <==> labeled_before(self, n, l, direction, j),
        ensures
            b == bucket_at(&self.store, self.heads@, n, j),
            b.head_of() == self.heads@[n][j],
            has_key(self.heads@, n, b.head_of().spec_key()),
            key_at(self.heads@, n, b.head_of().spec_key()) == j,
            filled(self, n, j) == (b.head_of().count_spec() > 0),
            Key::of(b.head_of().spec_key().label_of(), b.head_of().spec_key().direction_of()) == b.head_of().spec_key(),
            b.head_of().spec_key().direction_of() == direction && filled(self, n, j)
                ==> !before.contains(b.head_of().spec_key().label_of()),
            b.head_of().spec_key().direction_of() == direction ==> {
                let label = b.head_of().spec_key().label_of();
                let width = self.labels.width_of(label);
                &&& b.ok(&self.store, n, width)
                &&& b.edges_in(&self.store, width) == self.adjacent(node, label, direction)
            },
    {
        let heads = self.heads@;
        let width = width_at(&self.labels, heads, n, j);
        lemma_held_at(&self.store, &self.labels, heads, n, j, b);
        lemma_key_at(&self.store, &self.labels, heads, n, j);
        self.lemma_bucket_of(n, heads[n][j].spec_key());
        b.lemma_count(&self.store, n, width);
        Bucket::lemma_of(places(&self.store, n)[j], heads[n][j]);
        assert(b.head_of() == heads[n][j]);
        let key = b.head_of().spec_key();
        Key::lemma_both(key.label_of(), key.direction_of());
        if key.direction_of() == direction && filled(self, n, j) && before.contains(key.label_of()) {
            let k = choose|k: int| 0 <= k < j && #[trigger] heads[n][k].spec_key() == Key::of(key.label_of(), direction) && filled(self, n, k);
            lemma_key_at(&self.store, &self.labels, heads, n, k);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Each label of `node`'s edges in `direction`, once, with its edges, in the order the node
    /// keeps its buckets (ascending label), into `out` (cleared first): one walk of the node's
    /// heads, where [`Self::edge_labels`] and a [`Self::visit`] per label look each label up
    /// again.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.inv(),
        ensures
            labels_of(final(out)@).no_duplicates(),
            forall|l: Label| #[trigger] labels_of(final(out)@).contains(l) <==> self.adjacent(node, l, direction).len() > 0,
            forall|i: int| 0 <= i < final(out)@.len() ==> {
                let e = #[trigger] final(out)@[i];
                &&& e.wf()
                &&& e.edges() == self.adjacent(node, e.label_of(), direction)
            },
    ))]
    pub(crate) fn label_edges<'g>(
        &'g self,
        node: NodeId,
        direction: Direction,
        out: &mut Vec<LabelEdges<'g, M>>,
    ) {
        out.clear();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost seen = Seq::<Label>::empty();
        }
        let Some(record) = Record::read(&self.store, node.id()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_beyond(node);
                assert(labels_of(out@) =~= Seq::<Label>::empty());
            }
            return;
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
        let mut walk = Walk::new();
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
            seen == labels_of(out@),
            seen.no_duplicates(),
            forall|l: Label| #[trigger] seen.contains(l) <==> labeled_before(self, n, l, direction, i as int),
            forall|k: int| 0 <= k < out@.len() ==> {
                let e = #[trigger] out@[k];
                &&& e.wf()
                &&& e.edges() == self.adjacent(node, e.label_of(), direction)
            },
        decreases len - i,
        ))]
        // Bound: constant: as in `edge_labels_inner`, `nth_on` finds no head past a record's u16
        // leaves.
        while i < len {
            if self.elsewhere(&record, i, &mut walk, direction) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_labeled_step(n, i as int, direction, seen, seen);
                }
                i += 1;
                continue;
            }
            let Some(b) = record.nth_on(&self.store, i, &mut walk) else {
                return;
            };
            let key = b.key();
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost (j, before) = (i as int, seen);
                self.lemma_walked(node, n, j, b, direction, before);
            }
            if along(key.direction(), direction) && b.count() > 0 {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(node), Ghost(direction));
                let edges = self.found(key.label(), b);
                out.push(edges);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_pushed_new(before, key.label_of());
                    seen = seen.push(key.label_of());
                    assert(labels_of(out@) =~= seen);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_labeled_step(n, j, direction, before, seen);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_labeled_all(node, direction, seen);
        }
    }

    /// The reader of `node`'s edges of `label` in `direction`, whose bucket is `b`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(node): Ghost<NodeId>, Ghost(direction): Ghost<Direction>
        requires
            self.inv(),
            b.ok(&self.store, node.number() as int, self.labels.width_of(label)),
            b.edges_in(&self.store, self.labels.width_of(label)) == self.adjacent(node, label, direction),
        ensures
            r.wf(),
            r.label_of() == label,
            r.edges() == self.adjacent(node, label, direction),
    ))]
    fn found(&self, label: Label, b: Bucket) -> LabelEdges<'_, M> {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {node: Ghost(node.number() as int), model: Ghost(self.labels.width_of(label)),
        edges: Ghost(self.adjacent(node, label, direction))}
        LabelEdges {
            store: &self.store,
            buffer: &self.buffer,
            label,
            width: self.labels.width(label).len(),
            bucket: b,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            node: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            model: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            edges: erased!(Ghost),
        }
    }

    /// Whether `record`'s head `i`, read from the bytes `walk` keeps, is in another direction
    /// than `direction`, so that its bucket is passed over undecoded; false when it is in
    /// `direction` or the walk does not keep its bytes. The bucket there is held all the same.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            record.read_from(&self.store),
            record.lists_owned(&self.store),
            old(walk).unstarted() || old(walk).on(&self.store, record.front()),
            0 <= record.node_of() < self.heads@.len(),
            i < record.count(),
            record.count() == self.heads@[record.node_of()].len(),
        ensures
            final(walk).unstarted() || final(walk).on(&self.store, record.front()),
            r ==> self.heads@[record.node_of()][i as int].spec_key().direction_of() != direction,
            held(&self.store, record.node_of(), bucket_at(&self.store, self.heads@, record.node_of(), i as int)),
            bucket_at(&self.store, self.heads@, record.node_of(), i as int).place_of()
                == places(&self.store, record.node_of())[i as int],
    ))]
    #[inline]
    fn elsewhere(&self, record: &Record, i: u32, walk: &mut Walk, direction: Direction) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_head_held(*record, record.node_of(), i as int);
        }
        match record.key_on(&self.store, i, walk) {
            Some(key) => !along(key.direction(), direction),
            None => false,
        }
    }
}
