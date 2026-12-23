//! Writing values of a type: declaring the width and kind of a label's values, checking a write's
//! type against them, and writing a label's first value, which declares them and is undone when
//! it fails.

use super::Graph;
#[cfg(verus_keep_ghost)]
use super::model::*;
#[cfg(verus_keep_ghost)]
use crate::edge::Key;
use crate::edge::{Direction, Label, NodeId, ValueKind, Width};
use crate::error::Error;
#[cfg(verus_keep_ghost)]
use crate::graph::count::lemma_states_kept;
use crate::labels::Entry;
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::record::same_front;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Which write [`Graph::put_typed`] makes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Put {
    /// Adds an edge.
    Add,
    /// Adds an undirected edge.
    AddUndirected,
    /// Sets the value of an edge.
    Set,
    /// Sets the value of an undirected edge.
    SetUndirected,
}

/// Whether a label's values are of a write's type already, or the write's value is the label's
/// first and declares them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum Typed {
    /// The label's values are of the width and kind already.
    Already,
    /// The value is the label's first: the label's values are of no width, or raw bytes of the
    /// write's.
    First,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Put {
    /// What a write by `self` of `value` on the edges between `ends.0` and `ends.2` of label
    /// `ends.1` that answered `found` did to the graph's edges, from `before` to `after`: an add
    /// adds the edge, and finds it; a set finds an edge when there is one and sets its value, at
    /// both ends of an undirected one; nothing else changes.
    pub(crate) open spec fn wrote<M: Memory>(
        self,
        before: &Graph<M>,
        after: &Graph<M>,
        ends: (NodeId, Label, NodeId),
        value: Seq<u8>,
        found: bool,
    ) -> bool {
        match self {
            Put::Add => found
                && after.edges() == before.edges().insert((ends.0.number(), ends.1, ends.2.number(), value))
                && after.undirected() == before.undirected(),
            Put::AddUndirected => found
                && after.edges() == before.edges()
                && after.undirected() == if ends.0 == ends.2 {
                    before.undirected().insert((ends.0.number(), ends.1, ends.2.number(), value))
                } else {
                    before.undirected().insert((ends.0.number(), ends.1, ends.2.number(), value))
                        .insert((ends.2.number(), ends.1, ends.0.number(), value))
                },
            Put::Set => after.undirected() == before.undirected()
                && found == before.linked(ends.0, ends.1, ends.2)
                && if found {
                    exists|v: Seq<u8>| #[trigger] before.edges().count((ends.0.number(), ends.1, ends.2.number(), v)) > 0
                        && after.edges() == before.edges().remove((ends.0.number(), ends.1, ends.2.number(), v))
                            .insert((ends.0.number(), ends.1, ends.2.number(), value))
                } else {
                    after.edges() == before.edges()
                },
            Put::SetUndirected => after.edges() == before.edges()
                && found == before.joins(ends.0, ends.1, ends.2)
                && if found {
                    exists|v: Seq<u8>| #[trigger] before.undirected().count((ends.0.number(), ends.1, ends.2.number(), v)) > 0
                        && after.undirected() == if ends.0 == ends.2 {
                            before.undirected().remove((ends.0.number(), ends.1, ends.2.number(), v))
                                .insert((ends.0.number(), ends.1, ends.2.number(), value))
                        } else {
                            before.undirected().remove((ends.0.number(), ends.1, ends.2.number(), v))
                                .insert((ends.0.number(), ends.1, ends.2.number(), value))
                                .remove((ends.2.number(), ends.1, ends.0.number(), v))
                                .insert((ends.2.number(), ends.1, ends.0.number(), value))
                        }
                } else {
                    after.undirected() == before.undirected()
                },
        }
    }
}

impl<M: Memory> Graph<M> {
    /// A label no edge was added under has no edges, directed or undirected.
    pub(crate) proof fn lemma_unused(&self, label: Label)
        requires
            self.inv(),
            !self.label_used(label),
        ensures
            forall|a: NodeId, b: NodeId| !#[trigger] self.linked(a, label, b),
            forall|a: NodeId, b: NodeId| !#[trigger] self.joins(a, label, b),
    {
        let heads = self.heads@;
        assert forall|x: (u32, Label, u32, Seq<u8>), d: Direction|
            d != Direction::Incoming && x.1 == label implies #[trigger] half(&self.store, &self.labels, heads, d).count(x) == 0 by {
            lemma_edge_in(&self.store, &self.labels, heads, x, d);
            Key::lemma_of(label, d);
            if half(&self.store, &self.labels, heads, d).count(x) > 0 {
                let n = x.0 as int;
                let j = key_at(heads, n, Key::of(label, d));
                assert(is_at(heads, n, j) && heads[n][j].spec_key() == Key::of(label, d));
                assert(self.labels.used(heads[n][j].spec_key().label_of()));
            }
        }
        assert forall|a: NodeId, b: NodeId| !#[trigger] self.linked(a, label, b) by {
            assert forall|v: Seq<u8>| #[trigger] self.edges().count((a.number(), label, b.number(), v)) == 0 by {
                assert(half(&self.store, &self.labels, heads, Direction::Outgoing).count((a.number(), label, b.number(), v)) == 0);
            }
        }
        assert forall|a: NodeId, b: NodeId| !#[trigger] self.joins(a, label, b) by {
            assert forall|v: Seq<u8>| #[trigger] self.undirected().count((a.number(), label, b.number(), v)) == 0 by {
                assert(half(&self.store, &self.labels, heads, Direction::Undirected).count((a.number(), label, b.number(), v)) == 0);
            }
        }
    }

    /// There is an edge between `ends.0` and `ends.2` of label `ends.1`: an undirected one when
    /// `d` is undirected, else one from `ends.0` to `ends.2`.
    pub(crate) open spec fn has_edge(&self, ends: (NodeId, Label, NodeId), d: Direction) -> bool {
        if d == Direction::Undirected {
            self.joins(ends.0, ends.1, ends.2)
        } else {
            self.linked(ends.0, ends.1, ends.2)
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Declares that `label`'s edges carry values of `width` bytes (none until declared) and of
    /// `kind`. Raw bytes declared at the width the label has leave its kind as it is, and a
    /// label edges were added under keeps its kind.
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width,
    /// [`Error::OutOfMemory`] when the label table needs a page the memory cannot hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            r is Ok ==> final(self).width_of(label) == width,
            r is Err ==> final(self).width_of(label) == old(self).width_of(label),
            forall|l: Label| l != label ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            r is Ok ==> final(self).label_ready(label),
            r is Err || old(self).label_used(label) ==> final(self).entry_of(label) == old(self).entry_of(label),
            forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| #[trigger] final(self).label_used(l) == old(self).label_used(l),
            final(self).nodes() == old(self).nodes(),
            final(self).undirected() == old(self).undirected(),
            final(self).keeps_nodes(old(self)),
    ))]
    pub(crate) fn declare_kind(
        &mut self,
        label: Label,
        width: Width,
        kind: ValueKind,
    ) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost l0 = self.labels;
        }
        let declared = self.labels.declare(&mut self.store, label, width, kind);
        #[cfg(verus_keep_ghost)]
        proof! {
            let heads = self.heads@;
            assert forall|n: int| 0 <= n < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(n), s0.record_bytes(n)) by {
                assert(self.store.record_bytes(n) == s0.record_bytes(n));
            }
            lemma_store_kept(&self.store, &s0, &l0, heads);
            assert forall|m: int, j: int| is_at(heads, m, j)
                implies #[trigger] width_at(&self.labels, heads, m, j) == width_at(&l0, heads, m, j) by {
                assert(l0.used(heads[m][j].spec_key().label_of()));
            }
            lemma_labels_kept(&self.store, &self.labels, &l0, heads);
            assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] self.labels.used(heads[n][i].spec_key().label_of()) by {
                assert(l0.used(heads[n][i].spec_key().label_of()));
            }
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {}
            lemma_alive_same((&self.store, &self.labels, heads), (&s0, &l0, heads));
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            lemma_states_kept(&self.store, &s0);
        }
        declared
    }

    /// Puts back what `label`'s byte in the label table said when `entry` was taken of it, no
    /// edges of it having been added since: the edges stay as they are.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
            old(self).labels.ready(label),
            !old(self).label_used(label),
            entry.byte() & 0x80u8 == 0,
        ensures
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).edges() == old(self).edges(),
            final(self).undirected() == old(self).undirected(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            final(self).entry_of(label) == entry.byte(),
            forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| #[trigger] final(self).label_used(l) == old(self).label_used(l),
    ))]
    fn restore_label(&mut self, label: Label, entry: Entry) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = self.store;
            let ghost l0 = self.labels;
        }
        self.labels.restore(&mut self.store, label, entry);
        #[cfg(verus_keep_ghost)]
        proof! {
            let heads = self.heads@;
            assert forall|n: int| 0 <= n < s0.nodes() implies same_front(#[trigger] self.store.record_bytes(n), s0.record_bytes(n)) by {
                assert(self.store.record_bytes(n) == s0.record_bytes(n));
            }
            lemma_store_kept(&self.store, &s0, &l0, heads);
            assert forall|m: int, j: int| is_at(heads, m, j)
                implies #[trigger] width_at(&self.labels, heads, m, j) == width_at(&l0, heads, m, j) by {
                assert(l0.used(heads[m][j].spec_key().label_of()));
                assert(heads[m][j].spec_key().label_of() != label);
            }
            lemma_labels_kept(&self.store, &self.labels, &l0, heads);
            assert forall|n: int, i: int| is_at(heads, n, i) implies #[trigger] self.labels.used(heads[n][i].spec_key().label_of()) by {
                assert(l0.used(heads[n][i].spec_key().label_of()));
            }
            assert forall|m: int| 0 <= m < s0.nodes() implies #[trigger] mark_of(&self.store, m) == mark_of(&s0, m) && tail_of(&self.store, m) == tail_of(&s0, m) by {}
            lemma_alive_same((&self.store, &self.labels, heads), (&s0, &l0, heads));
            lemma_rise_same(&self.store, &s0, self.spills@, &self.postings);
            lemma_states_kept(&self.store, &s0);
        }
    }

    /// Writes `value` on the edges between `ends.0` and `ends.2` of label `ends.1` by `put`,
    /// through the core write `put` names: no edge is there to set under a label none were added
    /// under.
    ///
    /// # Errors
    ///
    /// The core write's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != ends.1 ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            !old(self).label_used(ends.1) ==> {
                &&& forall|l: Label| l != ends.1 ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l)
                &&& forall|l: Label| old(self).label_ready(l) ==> #[trigger] final(self).label_ready(l)
                &&& !final(self).label_used(ends.1) ==> final(self).entry_of(ends.1) == old(self).entry_of(ends.1)
            },
            r == Ok::<bool, Error>(true) ==> {
                &&& final(self).label_used(ends.1)
                &&& final(self).width_of(ends.1) == old(self).width_of(ends.1)
                &&& final(self).kind_of(ends.1) == old(self).kind_of(ends.1)
            },
            r matches Ok(found) ==> put.wrote(old(self), final(self), ends, value@, found),
    ))]
    pub(crate) fn put_core(
        &mut self,
        ends: (NodeId, Label, NodeId),
        value: &[u8],
        put: Put,
    ) -> Result<bool, Error> {
        let (a, label, b) = ends;
        let written = match put {
            Put::Add => match self.add_edge_with(a, label, b, value) {
                Ok(()) => Ok(true),
                Err(e) => Err(e),
            },
            Put::AddUndirected => match self.add_undirected_edge_with(a, label, b, value) {
                Ok(()) => Ok(true),
                Err(e) => Err(e),
            },
            // No edge of a label none were added under is there to set.
            Put::Set if self.labels.is_used(label) => self.set_edge_value_inner(a, label, b, value),
            Put::SetUndirected if self.labels.is_used(label) => {
                self.set_undirected_edge_value_inner(a, label, b, value)
            }
            Put::Set | Put::SetUndirected => Ok(false),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            old(self).labels.lemma_entry_used(label);
            self.labels.lemma_entry_used(label);
            if !old(self).label_used(label) {
                old(self).lemma_unused(label);
            }
        }
        written
    }

    /// Writes `value` on the edges between `ends.0` and `ends.2` of label `ends.1` by `put`, as the
    /// label's first value: declares the label's values of `typed.0` bytes and of kind `typed.1`
    /// first. When no value is left under the label after, as when the write fails or finds no
    /// edge, the label is put back as it was: a write that fails changes nothing.
    ///
    /// # Errors
    ///
    /// [`Error::WrongKind`] when the label keeps another kind, and the errors of declaring the
    /// label and of `put`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != ends.1 ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            old(self).label_used(ends.1) && r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            !old(self).label_used(ends.1) && (r is Err || !final(self).label_used(ends.1))
                ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            r == Ok::<bool, Error>(true) ==> final(self).width_of(ends.1) == typed.0 && final(self).kind_of(ends.1) == typed.1,
            r matches Ok(found) ==> put.wrote(old(self), final(self), ends, value@, found),
    ))]
    pub(crate) fn put_first(
        &mut self,
        ends: (NodeId, Label, NodeId),
        value: &[u8],
        typed: (Width, ValueKind),
        put: Put,
    ) -> Result<bool, Error> {
        let label = ends.1;
        let entry = self.labels.entry(label);
        let unused = !self.labels.is_used(label);
        self.declare_kind(label, typed.0, typed.1)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost typed_as = *self;
            assert(self.label_ready(label));
            assert(self.kind_of(label) == self.labels.kind_of(label));
        }
        let written = if self.labels.kind(label).is(typed.1) {
            self.put_core(ends, value, put)
        } else {
            Err(Error::WrongKind)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.labels.lemma_entry_used(label);
            typed_as.labels.lemma_entry_used(label);
            old(self).labels.lemma_entry_used(label);
            if unused && written is Err {
                assert(self.entry_of(label) == typed_as.entry_of(label));
                assert(typed_as.label_used(label) == old(self).label_used(label));
                assert(!self.label_used(label));
            }
        }
        if unused && !self.labels.is_used(label) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost mid = *self;
                assert(typed_as.label_ready(label));
                assert(self.label_ready(label));
                assert(forall|l: Label| #[trigger] mid.entry_of(l) == typed_as.entry_of(l));
            }
            self.restore_label(label, entry);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|l: Label| #[trigger] self.entry_of(l) == old(self).entry_of(l) by {
                    if l != label {
                        assert(self.entry_of(l) == mid.entry_of(l));
                        assert(typed_as.entry_of(l) == old(self).entry_of(l));
                    }
                }
                assert forall|l: Label| l != label implies #[trigger] self.width_of(l) == old(self).width_of(l) by {
                    assert(self.entry_of(l) == old(self).entry_of(l));
                    self.labels.lemma_entry_width(&old(self).labels, l);
                }
            }
        }
        written
    }

    /// Whether `label`'s values are of `want`'s width and kind already, or a value of them would
    /// be the label's first: when the label has no width, or raw bytes of `want`'s width declared
    /// without edges. Raw bytes are written under any kind of their width, which the label keeps.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] or [`Error::WrongKind`] when the label's values are of another width
    /// or kind.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Ok(Typed::Already) ==> self.width_of(label).size() == want.0.size()
                && (want.1 == ValueKind::RawBytes || self.kind_of(label) == want.1),
            r matches Ok(Typed::First) ==> self.width_of(label).size() == 0
                || (self.width_of(label).size() == want.0.size() && self.kind_of(label) == ValueKind::RawBytes),
    ))]
    pub(crate) fn typed(&self, label: Label, want: (Width, ValueKind)) -> Result<Typed, Error> {
        let (have, width) = (self.labels.width(label).bytes(), want.0.bytes());
        let kind = self.labels.kind(label);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.width_of(label) == self.labels.width_of(label));
            assert(self.kind_of(label) == self.labels.kind_of(label));
        }
        if have == width && (kind.is(want.1) || want.1.is(ValueKind::RawBytes)) {
            Ok(Typed::Already)
        } else if have == 0 || (have == width && kind.is(ValueKind::RawBytes)) {
            Ok(Typed::First)
        } else if have == width {
            Err(Error::WrongKind)
        } else {
            Err(Error::WrongWidth)
        }
    }

    /// Whether `label` takes values of `want`'s width and kind, as
    /// [`Self::declare_shape`] would find, declaring nothing.
    ///
    /// # Errors
    ///
    /// [`Self::typed`]'s, and [`Error::LabelInUse`] when edges of `label` were added without
    /// values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r is Ok ==> !self.label_used(label) || self.width_of(label).size() == want.0.size()
                && (want.1 == ValueKind::RawBytes || self.kind_of(label) == want.1),
    ))]
    pub(crate) fn check_shape(&self, label: Label, want: (Width, ValueKind)) -> Result<(), Error> {
        match self.typed(label, want)? {
            Typed::First if self.labels.is_used(label) => {
                // The edges added keep the width and the kind they were added with.
                Err(if self.labels.width(label).bytes() == want.0.bytes() {
                    Error::WrongKind
                } else {
                    Error::LabelInUse
                })
            }
            Typed::First | Typed::Already => Ok(()),
        }
    }

    /// What a write by `put` of a label's first value checks before it declares the label's
    /// width and kind. An error, or `Some` answer, is the write's own without writing: a write
    /// that cannot land then declares nothing, so takes no page for a label past the table's
    /// first. Adding an edge fails for want of ends that take edges (an end is not a node, or is
    /// deleted, or else being deleted); setting a value finds nothing without an edge to set.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(Some(found)) ==> !found && {
                ||| put == Put::Set && !self.linked(ends.0, ends.1, ends.2)
                ||| put == Put::SetUndirected && !self.joins(ends.0, ends.1, ends.2)
            },
    ))]
    fn ready(&self, ends: (NodeId, Label, NodeId), put: Put) -> Result<Option<bool>, Error> {
        let (a, label, b) = ends;
        match put {
            Put::Add | Put::AddUndirected => {
                let at = (self.node_state(a)?, self.node_state(b)?);
                match at {
                    (NodeState::Live, NodeState::Live) => Ok(None),
                    (NodeState::Deleted, _) | (_, NodeState::Deleted) => Err(Error::Deleted),
                    _ => Err(Error::Deleting),
                }
            }
            Put::Set if self.contains_edge_inner(a, label, b) => Ok(None),
            Put::SetUndirected if self.contains_undirected_edge_inner(a, label, b) => Ok(None),
            Put::Set | Put::SetUndirected => Ok(Some(false)),
        }
    }

    /// Writes `value`, of `want`'s width and kind, on the edges between `ends.0` and `ends.2` of
    /// label `ends.1` by `put`: through the core write when the label's values are of them
    /// already, else as the label's first value, asking [`Self::ready`] first when the label has
    /// no width. A write that fails changes no label, and one that writes leaves the label's
    /// values of `want`'s width and, unless `want` is raw bytes, which any kind is written as,
    /// of its kind.
    ///
    /// # Errors
    ///
    /// [`Self::typed`]'s, [`Self::ready`]'s and the write's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            forall|l: Label| l != ends.1 ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            final(self).keeps_columns(old(self)),
            final(self).inv(),
            final(self).nodes() == old(self).nodes(),
            final(self).keeps_nodes(old(self)),
            r is Err ==> final(self).edges() == old(self).edges() && final(self).undirected() == old(self).undirected(),
            r is Err ==> forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            r == Ok::<bool, Error>(true) ==> {
                &&& final(self).width_of(ends.1).size() == want.0.size()
                &&& want.1 == ValueKind::RawBytes || final(self).kind_of(ends.1) == want.1
            },
            r matches Ok(found) ==> put.wrote(old(self), final(self), ends, value@, found),
    ))]
    pub(crate) fn put_typed(
        &mut self,
        ends: (NodeId, Label, NodeId),
        value: &[u8],
        want: (Width, ValueKind),
        put: Put,
    ) -> Result<bool, Error> {
        let answered = if self.labels.width(ends.1).bytes() == 0 {
            self.ready(ends, put)?
        } else {
            None
        };
        if let Some(found) = answered {
            return Ok(found);
        }
        match self.typed(ends.1, want)? {
            Typed::Already => self.put_core(ends, value, put),
            Typed::First => self.put_first(ends, value, want, put),
        }
    }

    /// Whether a read of `ends.1`'s values as values of `want`'s width and kind finds none for
    /// want of a first value: no value was written under the label and the edge between `ends.0`
    /// and `ends.2`, undirected when `d` is, is not there. An edge there without a value cannot
    /// be read as one.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] or [`Error::WrongKind`] when the label's values are of another width
    /// or kind.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == Ok::<bool, Error>(true) ==> self.width_of(ends.1).size() == 0 && !self.has_edge(ends, d),
            r == Ok::<bool, Error>(false) && self.width_of(ends.1).size() == want.0.size()
                ==> want.1 == ValueKind::RawBytes || self.kind_of(ends.1) == want.1,
    ))]
    pub(crate) fn unwritten(
        &self,
        ends: (NodeId, Label, NodeId),
        want: (Width, ValueKind),
        d: Direction,
    ) -> Result<bool, Error> {
        let (have, width) = (self.labels.width(ends.1).bytes(), want.0.bytes());
        let kind = self.labels.kind(ends.1);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.width_of(ends.1) == self.labels.width_of(ends.1));
            assert(self.kind_of(ends.1) == self.labels.kind_of(ends.1));
        }
        if have == width && !kind.is(want.1) && !want.1.is(ValueKind::RawBytes) {
            if have == 0 && !self.edge_there(ends, d) {
                Ok(true)
            } else {
                Err(Error::WrongKind)
            }
        } else if have == width || have != 0 {
            Ok(false)
        } else if self.edge_there(ends, d) {
            Err(Error::WrongWidth)
        } else {
            Ok(true)
        }
    }

    /// Whether there is an edge between `ends.0` and `ends.2` of label `ends.1`: an undirected
    /// one when `d` is undirected, else one from `ends.0` to `ends.2`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == self.has_edge(ends, d),
    ))]
    fn edge_there(&self, ends: (NodeId, Label, NodeId), d: Direction) -> bool {
        let (a, label, b) = ends;
        if matches!(d, Direction::Undirected) {
            self.contains_undirected_edge_inner(a, label, b)
        } else {
            self.contains_edge_inner(a, label, b)
        }
    }
}
