//! Nodes' values in columns: a column holds one value of its width for each node given one, and
//! none for the others. A node keeps its values while it is being deleted, loses them all when
//! it is deleted, and takes none after.

use super::super::Graph;
#[cfg(verus_keep_ghost)]
use super::visit::lemma_visited_agree;
use crate::bucket::read::sink::{Stops, Until};
#[cfg(verus_keep_ghost)]
use crate::bucket::read::targets;
#[cfg(verus_keep_ghost)]
use crate::edge::Label;
use crate::edge::{NodeId, ValueKind};
use crate::error::Error;
#[cfg(verus_keep_ghost)]
use crate::graph::model::indexed::{has_label, lemma_index_same};
#[cfg(verus_keep_ghost)]
use crate::graph::model::mark_of;
#[cfg(verus_keep_ghost)]
use crate::node::NodeState;
#[cfg(verus_keep_ghost)]
use crate::node::columns::Columns;
use crate::node::columns::{Column, MAX_COLUMN_WIDTH, ONE_PAGE, Slot};
#[cfg(verus_keep_ghost)]
use crate::node::columns::{halved, worth};
#[cfg(verus_keep_ghost)]
use crate::node::postings::{aside_kept, lemma_none, visited};
use crate::store::memory::Memory;
use crate::store::spell::{Number, number};
#[cfg(verus_keep_ghost)]
use crate::store::spell::{be, room};
use core::ops::{Bound, ControlFlow};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Whether `range` holds `v`, both compared as big-endian numbers.
pub(crate) open spec fn holds_value(range: (Bound<&[u8]>, Bound<&[u8]>), v: Seq<u8>) -> bool {
    &&& match range.0 {
        Bound::Included(end) => be(end@) <= be(v),
        Bound::Excluded(end) => be(end@) < be(v),
        Bound::Unbounded => true,
    }
    &&& match range.1 {
        Bound::Included(end) => be(v) <= be(end@),
        Bound::Excluded(end) => be(v) < be(end@),
        Bound::Unbounded => true,
    }
}

/// Whether `end` is open or `width` bytes wide.
pub(crate) open spec fn fits(end: Bound<&[u8]>, width: int) -> bool {
    match end {
        Bound::Included(e) => e@.len() == width,
        Bound::Excluded(e) => e@.len() == width,
        Bound::Unbounded => true,
    }
}

/// The width of `column`'s values in `columns`, or 0 while it is undeclared.
pub(crate) open spec fn width_in(columns: &Columns, column: Column) -> u32 {
    columns.width_of(column.number() as int)
}

/// The kind of `column`'s values in `columns`: raw bytes until another is declared.
pub(crate) open spec fn kind_in(columns: &Columns, column: Column) -> ValueKind {
    let t = columns.kind_of(column.number() as int);
    ValueKind::tagged(if t < 6 { t as u8 } else { 0 })
}

/// Node `v`'s value in `column` of `columns`, if it has one.
pub(crate) open spec fn value_in(columns: &Columns, v: NodeId, column: Column) -> Option<Seq<u8>> {
    if v.number() < 0x1_0000_0000 { columns.value(column.number() as int, v.number() as int) } else { None }
}

impl<M: Memory> Graph<M> {
    /// The width of `column`'s values, or 0 while it is undeclared.
    pub closed spec fn column_width_of(&self, column: Column) -> u32 {
        width_in(&self.columns, column)
    }

    /// The kind of `column`'s values: raw bytes until another is declared.
    pub closed spec fn column_kind_of(&self, column: Column) -> ValueKind {
        kind_in(&self.columns, column)
    }

    /// Node `v`'s value in `column`, if it has one.
    pub closed spec fn value_of(&self, v: NodeId, column: Column) -> Option<Seq<u8>> {
        value_in(&self.columns, v, column)
    }

    /// What the graph's columns say of every column and value, as `columns` says it.
    pub(in crate::graph) proof fn lemma_columns_are(&self, columns: &Columns)
        requires
            *columns == self.columns,
        ensures
            forall|v: NodeId, c: Column| #[trigger] self.value_of(v, c) == value_in(columns, v, c),
            forall|c: Column| #[trigger] self.column_width_of(c) == width_in(columns, c),
            forall|c: Column| #[trigger] self.column_kind_of(c) == kind_in(columns, c),
    {
    }

    /// A node's value in `column`, if it has one, is as wide as the column, and spells no
    /// number past those of 32 bytes, nor past a `u128` where it is no wider than 16.
    proof fn lemma_values_narrow(&self, column: Column, n: int)
        requires
            self.inv(),
            0 <= n < 0x1_0000_0000,
        ensures
            self.value_of(NodeId::numbered(n as u32), column) matches Some(v)
                ==> v.len() == self.column_width_of(column) && be(v) < room(32)
                    && (!halved(self.column_width_of(column) as int) ==> be(v) <= u128::MAX),
    {
        self.lemma_columns_held();
        NodeId::lemma_number(n as u32);
        self.columns.lemma_wide(&self.store, column.number() as int, n);
    }

    /// A range of `column` that `marked` finds no node of, when none of its values can lie in it.
    proof fn lemma_none_held(&self, column: Column, marked: spec_fn(int) -> bool)
        requires
            self.inv(),
            forall|n: int| 0 <= n < 0x1_0000_0000 && #[trigger] marked(n)
                ==> match self.value_of(NodeId::numbered(n as u32), column) {
                    Some(v) => be(v) >= room(32)
                        || !halved(self.column_width_of(column) as int) && be(v) > u128::MAX,
                    None => false,
                },
        ensures
            visited(Seq::empty(), marked, 0, 0x1_0000_0000, false),
    {
        lemma_none(marked, 0);
        assert forall|n: int| 0 <= n < 0x1_0000_0000 implies !#[trigger] marked(n) by {
            self.lemma_values_narrow(column, n);
        }
    }

    /// A column without a width holds no node's value.
    proof fn lemma_unvalued(&self, v: NodeId, column: Column)
        requires
            self.column_width_of(column) == 0,
        ensures
            self.value_of(v, column) is None,
    {
        self.columns.lemma_undeclared(column.number() as int, v.number() as int);
    }

    /// A graph that keeps `before`'s columns has its widths, kinds and values.
    pub proof fn lemma_keeps_columns(&self, before: &Self)
        requires
            self.keeps_columns(before),
        ensures
            forall|c: Column| #[trigger] self.column_width_of(c) == before.column_width_of(c),
            forall|c: Column| #[trigger] self.column_kind_of(c) == before.column_kind_of(c),
            forall|v: NodeId, c: Column| #[trigger] self.value_of(v, c) == before.value_of(v, c),
    {
    }

    /// The graph is `before` but for its columns: the same nodes, edges and labels.
    pub open spec fn same_but_columns(&self, before: &Self) -> bool {
        &&& self.nodes() == before.nodes()
        &&& self.edges() == before.edges()
        &&& self.undirected() == before.undirected()
        &&& forall|l: Label| #[trigger] self.width_of(l) == before.width_of(l)
        &&& forall|n: NodeId| n.number() < before.nodes() ==> #[trigger] self.state(n) == before.state(n)
        &&& forall|n: NodeId| n.number() < before.nodes() ==> #[trigger] self.labels_of(n) == before.labels_of(n)
    }

    /// The graph is `before` but for `v`'s value in `column`: the same widths and every other
    /// value.
    pub open spec fn revalued(&self, before: &Self, v: NodeId, column: Column) -> bool {
        &&& self.same_but_columns(before)
        &&& forall|c: Column| #[trigger] self.column_width_of(c) == before.column_width_of(c)
        &&& forall|c: Column| #[trigger] self.column_kind_of(c) == before.column_kind_of(c)
        &&& forall|c: Column, n: NodeId| c != column || n != v ==> #[trigger] self.value_of(n, c) == before.value_of(n, c)
    }

    /// A graph whose columns hold what `before`'s do but in the block of `v`'s value in
    /// `column`, where the other nodes' values are as they were, is `before` revalued there.
    proof fn lemma_revalued(&self, before: &Self, v: NodeId, column: Column)
        requires
            self.same_but_columns(before),
            self.columns.kept_but(&before.columns, column.number() as int, v.number() as int / 256),
            forall|m: int| 0 <= m < 0x1_0000_0000 && m / 256 == v.number() / 256 && m != v.number()
                ==> #[trigger] self.columns.value(column.number() as int, m) == before.columns.value(column.number() as int, m),
        ensures
            self.revalued(before, v, column),
    {
        assert forall|c: Column| #[trigger] self.column_width_of(c) == before.column_width_of(c) by {}
        assert forall|c: Column| #[trigger] self.column_kind_of(c) == before.column_kind_of(c) by {}
        assert forall|c: Column, n: NodeId| c != column || n != v implies #[trigger] self.value_of(n, c) == before.value_of(n, c) by {
            if n.number() < 0x1_0000_0000 {
                if c == column {
                    NodeId::lemma_numbered(n, v);
                }
                if c != column {
                    Column::lemma_numbered(c, column);
                }
            }
        }
    }

    /// `slot` is where `v`'s value in `column` sits.
    closed spec fn slotted(&self, slot: &Slot, v: NodeId, column: Column) -> bool {
        self.columns.at(slot, column.number() as u16, v.number() as u64)
    }

    /// A right graph's columns are held in its store.
    proof fn lemma_columns_held(&self)
        requires
            self.inv(),
        ensures
            self.columns.held(self.store.id()),
            self.columns.copied(),
    {
    }

    /// A graph whose store changed aside, and whose columns did alone, is right and the same
    /// graph but for its columns.
    proof fn lemma_columns_moved(&self, before: &Self)
        requires
            before.inv(),
            aside_kept(&self.store, &before.store),
            self.labels == before.labels,
            self.heads@ == before.heads@,
            self.spills@ == before.spills@,
            self.scratch == before.scratch,
            self.tally == before.tally,
            self.postings == before.postings,
            self.columns == before.columns || self.columns.held(before.store.id()) && self.columns.copied(),
        ensures
            self.inv(),
            self.same_but_columns(before),
    {
        before.lemma_columns_held();
        self.lemma_aside_held(before);
        let s = has_label(&before.store, before.spills@);
        let t = has_label(&self.store, self.spills@);
        self.postings.lemma_wf_moved(&self.store, &before.store);
        lemma_index_same(&self.postings, self.nodes(), s, self.nodes(), t);
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.state(n) == before.state(n) by {
            assert(mark_of(&self.store, n.number() as int) == mark_of(&before.store, n.number() as int));
        }
        assert forall|n: NodeId| n.number() < before.nodes() implies #[trigger] self.labels_of(n) == before.labels_of(n) by {}
        self.lemma_census_same(before);
    }
}

} // verus!

/// The kind of a column's values whose number is `kind`: raw bytes for a number no kind has.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == ValueKind::tagged(if kind < 6 { kind as u8 } else { 0 }),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "below 6; Verus has no `u8::try_from`"
)]
const fn kind_numbered(kind: u32) -> ValueKind {
    ValueKind::of_tag(if kind < 6 { kind as u8 } else { 0 })
}

/// Checks that a column of values `width` bytes wide and of `kind` is read and written as
/// `shape`'s width and kind: raw bytes, which any kind is read as, or its own.
///
/// # Errors
///
/// [`Error::WrongWidth`] or [`Error::WrongKind`] when it is not.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Ok <==> width == shape.0 && (shape.1 == ValueKind::RawBytes || kind == shape.1),
))]
#[expect(
    clippy::as_conversions,
    reason = "a widening cast; Verus has no `u64::from` in a `const fn`"
)]
const fn shaped_as(width: u64, kind: ValueKind, shape: (u8, ValueKind)) -> Result<(), Error> {
    if width != shape.0 as u64 {
        Err(Error::WrongWidth)
    } else if shape.1.is(ValueKind::RawBytes) || kind.is(shape.1) {
        Ok(())
    } else {
        Err(Error::WrongKind)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<M: Memory> Graph<M> {
    /// Declares `column` with values `width` bytes wide, 1 to [`MAX_COLUMN_WIDTH`], and of
    /// `kind`. A column declared keeps its kind: declaring it again as wide changes nothing.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] for a width of 0 or past [`MAX_COLUMN_WIDTH`],
    /// [`Error::ColumnWidthConflict`] when the column has another width,
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when there is no room for its
    /// pages. Nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column, n: NodeId| #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            forall|c: Column| c != column ==> #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            r is Ok ==> final(self).column_width_of(column) == width,
            r is Err ==> final(self).column_width_of(column) == old(self).column_width_of(column),
            width == 0 || width > MAX_COLUMN_WIDTH ==> r == Err::<(), Error>(Error::WrongWidth),
            0 < width <= MAX_COLUMN_WIDTH && old(self).column_width_of(column) == width ==> r is Ok,
            0 < width <= MAX_COLUMN_WIDTH && old(self).column_width_of(column) != 0
                && old(self).column_width_of(column) != width ==> r == Err::<(), Error>(Error::ColumnWidthConflict),
            forall|c: Column| c != column ==> #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            final(self).column_kind_of(column) == if r is Ok && old(self).column_width_of(column) == 0 {
                kind
            } else {
                old(self).column_kind_of(column)
            },
    ))]
    pub(crate) fn declare_column_kind(
        &mut self,
        column: Column,
        width: u8,
        kind: ValueKind,
    ) -> Result<(), Error> {
        if width == 0 || width > MAX_COLUMN_WIDTH {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let had = self.columns.width(&self.store, column.id());
        if had == width {
            return Ok(());
        }
        if had != 0 {
            return Err(Error::ColumnWidthConflict);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            self.lemma_columns_held();
        }
        let ensured = self.store.ensure(2);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
        }
        ensured?;
        let tag = kind.tag();
        self.columns.declare(
            &mut self.store,
            column.id(),
            u32::from(width),
            u32::from(tag),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
            assert forall|c: Column| c != column implies #[trigger] self.column_width_of(c) == before.column_width_of(c) by {
                Column::lemma_numbered(c, column);
            }
            assert forall|c: Column| c != column implies #[trigger] self.column_kind_of(c) == before.column_kind_of(c) by {
                Column::lemma_numbered(c, column);
            }
        }
        Ok(())
    }

    /// `column`'s width and the kind of its values, if it is declared: in one read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Some(s) ==> s.0 as u32 == self.column_width_of(column) && s.0 != 0 && s.1 == self.column_kind_of(column),
            r is None ==> self.column_width_of(column) == 0,
    ))]
    #[must_use]
    pub(crate) fn column_shape(&self, column: Column) -> Option<(u8, ValueKind)> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let (width, tag) = self.columns.shape(&self.store, column.id());
        if width == 0 {
            return None;
        }
        Some((width, kind_numbered(tag)))
    }

    /// The number of each column declared, ascending.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(crate) fn declared_columns(&self) -> impl Iterator<Item = u16> + '_ {
        let top = self.columns.read_top(&self.store);
        // One of each directory page, and then each of the pages there are.
        (0..=u16::MAX)
            .step_by(256)
            .take_while(move |&first| u64::from(first) < top)
            .filter(|&first| !self.columns.none_beside(&self.store, first))
            .flat_map(|first| first..=first.saturating_add(255))
            .filter(|&id| self.columns.width(&self.store, id) != 0)
    }

    /// `column`'s width, if it is declared.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Some(w) ==> w as u32 == self.column_width_of(column) && w != 0,
            r is None ==> self.column_width_of(column) == 0,
    ))]
    #[must_use]
    pub(crate) fn column_width(&self, column: Column) -> Option<u8> {
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let w = self.columns.width(&self.store, column.id());
        if w == 0 {
            None
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(w <= 32);
            }
            Some(w)
        }
    }

    /// Fills `out` with `v`'s value in `column`; whether it has one. `out` is unchanged when it
    /// has none.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::UndeclaredColumn`], or [`Error::WrongWidth`] when `out`
    /// is not as wide as the column.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(has) ==> has == self.value_of(v, column) is Some
                && (has ==> Some(final(out)@) == self.value_of(v, column)),
            r matches Ok(has) ==> !has ==> final(out)@ == old(out)@,
            v.number() >= self.nodes() ==> r == Err::<bool, Error>(Error::UnknownNode),
    ))]
    pub(crate) fn node_value(
        &self,
        v: NodeId,
        column: Column,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        let n = self.known(v)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        self.columns.read(&self.store, column.id(), n, out)
    }

    /// Gives `v` the value `value` in `column`.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::Deleted`] when `v` is deleted, [`Error::UndeclaredColumn`], [`Error::WrongWidth`] when `value` is
    /// not as wide as the column, [`Error::OutOfMemory`], or [`Error::AddressSpaceExhausted`]
    /// when there is no room for it. Nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).revalued(old(self), v, column),
            r is Ok ==> final(self).value_of(v, column) == Some(value@),
            r is Err ==> final(self).value_of(v, column) == old(self).value_of(v, column),
            r is Ok ==> old(self).state(v) != NodeState::Deleted,
            v.number() >= old(self).nodes() ==> r == Err::<(), Error>(Error::UnknownNode),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "a slice's length; Verus has no `u64::try_from`"
    )]
    pub(crate) fn set_node_value(
        &mut self,
        v: NodeId,
        column: Column,
        value: &[u8],
    ) -> Result<(), Error> {
        self.labelable(v)?;
        let n = self.known(v)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let Some(slot) = self.columns.slot(&self.store, column.id(), n) else {
            return Err(Error::UndeclaredColumn);
        };
        if value.len() as u64 != slot.width() {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v), Ghost(column));
        self.fill(slot, value)
    }

    /// Gives node `v` the value `value`, as wide as the column, in `column`: `slot` is where it
    /// sits.
    ///
    /// # Errors
    ///
    /// [`Error::OutOfMemory`] or [`Error::AddressSpaceExhausted`] when there is no room for it.
    /// Nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(v): Ghost<NodeId>, Ghost(column): Ghost<Column>
        requires
            old(self).inv(),
            old(self).slotted(&slot, v, column),
            value@.len() == old(self).column_width_of(column),
        ensures
            final(self).inv(),
            final(self).revalued(old(self), v, column),
            r is Ok ==> final(self).value_of(v, column) == Some(value@),
            r is Err ==> final(self).value_of(v, column) == old(self).value_of(v, column),
    ))]
    fn fill(&mut self, slot: Slot, value: &[u8]) -> Result<(), Error> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            self.lemma_columns_held();
        }
        let ensured = self.store.ensure(6);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
        }
        ensured?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(column.number()), Ghost(v.number() as u64));
        let set = self.columns.set_slot(&mut self.store, slot, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
            self.lemma_revalued(&before, v, column);
        }
        set
    }

    /// Declares `column`, which has no width yet, as `shape`, its width and kind, and gives `v`
    /// the value `value` in it: both or neither. The pages both need are made sure of first, so
    /// that nothing after the declaration can fail.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] for a width of 0 or past [`MAX_COLUMN_WIDTH`] or a `value` not as
    /// wide, [`Error::ColumnWidthConflict`] when `column` is declared already,
    /// [`Error::UnknownNode`], [`Error::Deleted`] when `v` is deleted, [`Error::OutOfMemory`] or
    /// [`Error::AddressSpaceExhausted`] when there is no room. Nothing changes then: `column`
    /// stays undeclared.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column| c != column ==> #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            forall|c: Column, n: NodeId| c != column || n != v ==> #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            r is Ok ==> final(self).column_width_of(column) == shape.0 as u32,
            r is Ok ==> final(self).column_kind_of(column) == shape.1,
            forall|c: Column| c != column ==> #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            r is Ok ==> final(self).value_of(v, column) == Some(value@),
            r is Ok ==> old(self).state(v) != NodeState::Deleted,
            r is Err ==> final(self).revalued(old(self), v, column),
            r is Err ==> final(self).value_of(v, column) == old(self).value_of(v, column),
    ))]
    #[expect(
        clippy::as_conversions,
        reason = "a slice's length; Verus has no `u64::try_from`"
    )]
    pub(crate) fn set_first_value(
        &mut self,
        v: NodeId,
        column: Column,
        shape: (u8, ValueKind),
        value: &[u8],
    ) -> Result<(), Error> {
        let (width, kind) = shape;
        if width == 0 || width > MAX_COLUMN_WIDTH {
            return Err(Error::WrongWidth);
        }
        self.labelable(v)?;
        let n = self.known(v)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        if self.columns.width(&self.store, column.id()) != 0 {
            return Err(Error::ColumnWidthConflict);
        }
        if value.len() as u64 != u64::from(width) {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            self.lemma_columns_held();
        }
        let ensured = self.store.ensure(8);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
            if ensured is Err {
                assert forall|c: Column, m: NodeId| c != column || m != v implies #[trigger] self.value_of(m, c) == before.value_of(m, c) by {}
            }
        }
        ensured?;
        let tag = kind.tag();
        self.columns.declare(
            &mut self.store,
            column.id(),
            u32::from(width),
            u32::from(tag),
        );
        let set = self.columns.set(&mut self.store, column.id(), n, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
            assert forall|c: Column| c != column implies #[trigger] self.column_width_of(c) == before.column_width_of(c) by {
                Column::lemma_numbered(c, column);
            }
            assert forall|c: Column| c != column implies #[trigger] self.column_kind_of(c) == before.column_kind_of(c) by {
                Column::lemma_numbered(c, column);
            }
            assert(self.column_kind_of(column) == kind);
            assert forall|c: Column, m: NodeId| c != column || m != v implies #[trigger] self.value_of(m, c) == before.value_of(m, c) by {
                if m.number() < 0x1_0000_0000 {
                    if c == column {
                        NodeId::lemma_numbered(m, v);
                    } else {
                        Column::lemma_numbered(c, column);
                    }
                }
            }
        }
        set
    }

    /// Takes away `v`'s value in `column`; whether it had one.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`], [`Error::UndeclaredColumn`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).revalued(old(self), v, column),
            final(self).value_of(v, column) is None || r is Err,
            r matches Ok(had) ==> had == old(self).value_of(v, column) is Some,
            v.number() >= old(self).nodes() ==> r == Err::<bool, Error>(Error::UnknownNode),
    ))]
    pub(crate) fn clear_node_value(&mut self, v: NodeId, column: Column) -> Result<bool, Error> {
        let n = self.known(v)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let Some(slot) = self.columns.slot(&self.store, column.id(), n) else {
            return Err(Error::UndeclaredColumn);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            self.lemma_columns_held();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(column.number() as u16), Ghost(n));
        let had = self.columns.clear_at(&mut self.store, &slot);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
            self.lemma_revalued(&before, v, column);
        }
        Ok(had)
    }

    /// Takes away every value of `v`'s, in each column: what deleting it ends with.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column| #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            forall|c: Column| #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            forall|c: Column, n: NodeId| #[trigger] final(self).value_of(n, c)
                == if n == v { None } else { old(self).value_of(n, c) },
    ))]
    pub(crate) fn clear_node_values(&mut self, v: NodeId) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            self.lemma_columns_held();
        }
        self.columns.clear_node(&mut self.store, u64::from(v.id()));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_moved(&before);
            assert forall|c: Column| #[trigger] self.column_width_of(c) == before.column_width_of(c) by {}
            assert forall|c: Column| #[trigger] self.column_kind_of(c) == before.column_kind_of(c) by {}
            assert forall|c: Column, n: NodeId| #[trigger] self.value_of(n, c)
                == if n == v { None } else { before.value_of(n, c) } by {
                if n.number() < 0x1_0000_0000 {
                    NodeId::lemma_numbered(n, v);
                }
            }
        }
    }

    /// Hands `sink` each node that has a value in `column`, and the value, ascending, after
    /// `after` (from the first node for `None`), until it says to stop; returns why it stopped,
    /// if it did, and the sink.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            sink.ok(),
            sink@.len() == 0,
        ensures
            r matches Ok((stop, s)) ==> visited(targets(s@), |n: int| n < 0x1_0000_0000 && self.value_of(NodeId::numbered(n as u32), column) is Some,
                match after { Some(v) => v.number() + 1, None => 0 }, 0x1_0000_0000, stop is Some),
            r matches Ok((_, s)) ==> s.ok() && forall|i: int| 0 <= i < targets(s@).len()
                ==> #[trigger] self.value_of(NodeId::numbered(targets(s@)[i]), column) == Some(worth(s@)[i]),
            r is Err <==> self.column_width_of(column) == 0,
    ))]
    pub(crate) fn visit_node_values_into<B, S: Until<B>>(
        &self,
        column: Column,
        after: Option<NodeId>,
        sink: S,
    ) -> Result<(Option<B>, S), Error> {
        let mut sink = sink;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let width = self.columns.width(&self.store, column.id());
        if width == 0 {
            return Err(Error::UndeclaredColumn);
        }
        let from = match after {
            Some(v) => u64::from(v.id()) + 1,
            None => 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let r = if u64::from(width) > ONE_PAGE {
            let all = (Number::least(), Number::greatest());
            self.columns
                .visit_wide(&self.store, column.id(), from, &all, &mut sink)
        } else {
            self.columns
                .visit(&self.store, column.id(), from, (0, u128::MAX), &mut sink)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let c = column.number() as int;
            let most = if halved(width as int) { room(32) - 1 } else { u128::MAX as int };
            if halved(width as int) {
                self.columns.lemma_whole_wide(&self.store, c);
            } else {
                self.columns.lemma_whole(&self.store, c);
            }
            let a = |n: int| self.columns.holds_in(c, n, 0, most);
            let b = |n: int| n < 0x1_0000_0000 && self.value_of(NodeId::numbered(n as u32), column) is Some;
            assert forall|n: int| from <= n < 0x1_0000_0000 implies #[trigger] a(n) == b(n) by {
                NodeId::lemma_number(n as u32);
            }
            lemma_visited_agree(targets(sink@), a, b, from as int, 0x1_0000_0000, r is Some);
            let spec_from = match after { Some(v) => v.number() + 1, None => 0 };
            if spec_from > from {
                if targets(sink@).len() > 0 {
                    assert(from <= targets(sink@)[0] < 0x1_0000_0000);
                }
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            assert forall|i: int| 0 <= i < targets(sink@).len() implies #[trigger] self.value_of(NodeId::numbered(targets(sink@)[i]), column)
                == Some(worth(sink@)[i]) by {
                NodeId::lemma_number(targets(sink@)[i]);
                assert(from <= targets(sink@)[i] < 0x1_0000_0000);
            }
        }
        Ok((r, sink))
    }

    /// As [`Self::visit_node_values_into`], for the values from `low` to `high`, both kept, compared
    /// byte by byte (as big-endian unsigned numbers, for numbers so encoded).
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`], or [`Error::WrongWidth`] when a bound is not as wide as the
    /// column.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            sink.ok(),
            sink@.len() == 0,
        ensures
            r matches Ok((stop, s)) ==> visited(targets(s@), |n: int| n < 0x1_0000_0000
                && match self.value_of(NodeId::numbered(n as u32), column) {
                    Some(v) => be(bounds.0@) <= be(v) && be(v) <= be(bounds.1@),
                    None => false,
                },
                match after { Some(v) => v.number() + 1, None => 0 }, 0x1_0000_0000, stop is Some),
            r matches Ok((_, s)) ==> s.ok() && forall|i: int| 0 <= i < targets(s@).len()
                ==> #[trigger] self.value_of(NodeId::numbered(targets(s@)[i]), column) == Some(worth(s@)[i]),
            r == Err::<(Option<B>, S), Error>(Error::UndeclaredColumn) <==> self.column_width_of(column) == 0,
            r == Err::<(Option<B>, S), Error>(Error::WrongWidth) <==> self.column_width_of(column) != 0
                && (bounds.0@.len() != self.column_width_of(column) || bounds.1@.len() != self.column_width_of(column)),
    ))]
    pub(crate) fn visit_node_values_in_into<B, S: Until<B>>(
        &self,
        column: Column,
        after: Option<NodeId>,
        bounds: (&[u8], &[u8]),
        sink: S,
    ) -> Result<(Option<B>, S), Error> {
        let mut sink = sink;
        let (low, high) = bounds;
        let Some(width) = self.column_width(column) else {
            return Err(Error::UndeclaredColumn);
        };
        if low.len() != usize::from(width) || high.len() != usize::from(width) {
            return Err(Error::WrongWidth);
        }
        let from = match after {
            Some(v) => u64::from(v.id()) + 1,
            None => 0,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
            self.columns.lemma_narrow(&self.store, column.number() as int);
        }
        let r = if u64::from(width) > ONE_PAGE {
            let range = (Number::of(low), Number::of(high));
            self.columns
                .visit_wide(&self.store, column.id(), from, &range, &mut sink)
        } else {
            let range = (number(low), number(high));
            self.columns
                .visit(&self.store, column.id(), from, range, &mut sink)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let c = column.number() as int;
            let a = |n: int| self.columns.holds_in(c, n, be(low@) as int, be(high@) as int);
            let b = |n: int| n < 0x1_0000_0000
                && match self.value_of(NodeId::numbered(n as u32), column) {
                    Some(v) => be(low@) <= be(v) && be(v) <= be(high@),
                    None => false,
                };
            assert forall|n: int| from <= n < 0x1_0000_0000 implies #[trigger] a(n) == b(n) by {
                NodeId::lemma_number(n as u32);
            }
            lemma_visited_agree(targets(sink@), a, b, from as int, 0x1_0000_0000, r is Some);
            let spec_from = match after { Some(v) => v.number() + 1, None => 0 };
            if spec_from > from {
                if targets(sink@).len() > 0 {
                    assert(from <= targets(sink@)[0] < 0x1_0000_0000);
                }
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            assert forall|i: int| 0 <= i < targets(sink@).len() implies #[trigger] self.value_of(NodeId::numbered(targets(sink@)[i]), column)
                == Some(worth(sink@)[i]) by {
                NodeId::lemma_number(targets(sink@)[i]);
                assert(from <= targets(sink@)[i] < 0x1_0000_0000);
            }
        }
        Ok((r, sink))
    }

    /// As [`Self::visit_node_values_in_into`], from the first node, for the values `range` holds,
    /// compared as there: each end is as wide as the column, kept or passed, or open.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`], or [`Error::WrongWidth`] when an end is not as wide as the
    /// column.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            sink.ok(),
            sink@.len() == 0,
        ensures
            r matches Ok((stop, s)) ==> visited(targets(s@), |n: int| n < 0x1_0000_0000
                && match self.value_of(NodeId::numbered(n as u32), column) {
                    Some(v) => holds_value(range, v),
                    None => false,
                },
                0, 0x1_0000_0000, stop is Some),
            r matches Ok((_, s)) ==> s.ok() && forall|i: int| 0 <= i < targets(s@).len()
                ==> #[trigger] self.value_of(NodeId::numbered(targets(s@)[i]), column) == Some(worth(s@)[i]),
            r == Err::<(Option<B>, S), Error>(Error::UndeclaredColumn) <==> self.column_width_of(column) == 0,
            r == Err::<(Option<B>, S), Error>(Error::WrongWidth) <==> self.column_width_of(column) != 0
                && !(fits(range.0, self.column_width_of(column) as int) && fits(range.1, self.column_width_of(column) as int)),
    ))]
    pub(crate) fn visit_node_values_within_into<B, S: Until<B>>(
        &self,
        column: Column,
        range: (Bound<&[u8]>, Bound<&[u8]>),
        sink: S,
    ) -> Result<(Option<B>, S), Error> {
        let mut sink = sink;
        let Some(width) = self.column_width(column) else {
            return Err(Error::UndeclaredColumn);
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_columns_held();
            self.columns.lemma_narrow(&self.store, column.number() as int);
            let ghost c = column.number() as int;
            let ghost marked = |n: int| n < 0x1_0000_0000
                && match self.value_of(NodeId::numbered(n as u32), column) {
                    Some(v) => holds_value(range, v),
                    None => false,
                };
        }
        if u64::from(width) > ONE_PAGE {
            return self.visit_wide_values_within_into(column, range, sink);
        }
        let wide = usize::from(width);
        let low = match range.0 {
            Bound::Included(end) if end.len() == wide => Some(number(end)),
            Bound::Excluded(end) if end.len() == wide => number(end).checked_add(1),
            Bound::Unbounded => Some(0),
            Bound::Included(_) | Bound::Excluded(_) => return Err(Error::WrongWidth),
        };
        let high = match range.1 {
            Bound::Included(end) if end.len() == wide => Some(number(end)),
            Bound::Excluded(end) if end.len() == wide => number(end).checked_sub(1),
            Bound::Unbounded => Some(u128::MAX),
            Bound::Included(_) | Bound::Excluded(_) => return Err(Error::WrongWidth),
        };
        let (Some(low), Some(high)) = (low, high) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_none_held(column, marked);
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            return Ok((None, sink));
        };
        let bounds = (low, high);
        let r = self
            .columns
            .visit(&self.store, column.id(), 0, bounds, &mut sink);
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = |n: int| self.columns.holds_in(c, n, bounds.0 as int, bounds.1 as int);
            assert forall|n: int| 0 <= n < 0x1_0000_0000 implies #[trigger] a(n) == marked(n) by {
                NodeId::lemma_number(n as u32);
                self.lemma_values_narrow(column, n);
            }
            lemma_visited_agree(targets(sink@), a, marked, 0, 0x1_0000_0000, r is Some);
            assert forall|i: int| 0 <= i < targets(sink@).len() implies #[trigger] self.value_of(NodeId::numbered(targets(sink@)[i]), column)
                == Some(worth(sink@)[i]) by {
                NodeId::lemma_number(targets(sink@)[i]);
                assert(0 <= targets(sink@)[i] < 0x1_0000_0000);
            }
        }
        Ok((r, sink))
    }

    /// As [`Self::visit_node_values_within_into`], for a column of values wider than a number an
    /// integer holds.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when an end is not as wide as the column.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
            sink.ok(),
            sink@.len() == 0,
            halved(self.column_width_of(column) as int),
        ensures
            r matches Ok((stop, s)) ==> visited(targets(s@), |n: int| n < 0x1_0000_0000
                && match self.value_of(NodeId::numbered(n as u32), column) {
                    Some(v) => holds_value(range, v),
                    None => false,
                },
                0, 0x1_0000_0000, stop is Some),
            r matches Ok((_, s)) ==> s.ok() && forall|i: int| 0 <= i < targets(s@).len()
                ==> #[trigger] self.value_of(NodeId::numbered(targets(s@)[i]), column) == Some(worth(s@)[i]),
            r matches Err(e) ==> e == Error::WrongWidth,
            r is Err <==> !(fits(range.0, self.column_width_of(column) as int) && fits(range.1, self.column_width_of(column) as int)),
    ))]
    #[cold]
    #[inline(never)]
    fn visit_wide_values_within_into<B, S: Until<B>>(
        &self,
        column: Column,
        range: (Bound<&[u8]>, Bound<&[u8]>),
        sink: S,
    ) -> Result<(Option<B>, S), Error> {
        let mut sink = sink;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_columns_held();
            self.columns.lemma_narrow(&self.store, column.number() as int);
            let ghost c = column.number() as int;
            let ghost marked = |n: int| n < 0x1_0000_0000
                && match self.value_of(NodeId::numbered(n as u32), column) {
                    Some(v) => holds_value(range, v),
                    None => false,
                };
        }
        let wide = usize::from(self.columns.width(&self.store, column.id()));
        let low = match range.0 {
            Bound::Included(end) if end.len() == wide => Some(Number::of(end)),
            Bound::Excluded(end) if end.len() == wide => Number::of(end).next(),
            Bound::Unbounded => Some(Number::least()),
            Bound::Included(_) | Bound::Excluded(_) => return Err(Error::WrongWidth),
        };
        let high = match range.1 {
            Bound::Included(end) if end.len() == wide => Some(Number::of(end)),
            Bound::Excluded(end) if end.len() == wide => Number::of(end).before(),
            Bound::Unbounded => Some(Number::greatest()),
            Bound::Included(_) | Bound::Excluded(_) => return Err(Error::WrongWidth),
        };
        let (Some(low), Some(high)) = (low, high) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_none_held(column, marked);
                assert(targets(sink@) =~= Seq::<u32>::empty());
            }
            return Ok((None, sink));
        };
        let bounds = (low, high);
        let r = self
            .columns
            .visit_wide(&self.store, column.id(), 0, &bounds, &mut sink);
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = |n: int| self.columns.holds_in(c, n, bounds.0.value() as int, bounds.1.value() as int);
            assert forall|n: int| 0 <= n < 0x1_0000_0000 implies #[trigger] a(n) == marked(n) by {
                NodeId::lemma_number(n as u32);
                self.lemma_values_narrow(column, n);
            }
            lemma_visited_agree(targets(sink@), a, marked, 0, 0x1_0000_0000, r is Some);
            assert forall|i: int| 0 <= i < targets(sink@).len() implies #[trigger] self.value_of(NodeId::numbered(targets(sink@)[i]), column)
                == Some(worth(sink@)[i]) by {
                NodeId::lemma_number(targets(sink@)[i]);
                assert(0 <= targets(sink@)[i] < 0x1_0000_0000);
            }
        }
        Ok((r, sink))
    }

    /// Calls `f` with each node that has a value in `column`, and the value, ascending, after
    /// `after`, until it breaks; returns the break value: [`Self::visit_node_values_into`] for a
    /// caller the proofs do not cover.
    ///
    /// # Errors
    ///
    /// As [`Self::visit_node_values_into`].
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(crate) fn visit_node_values<B>(
        &self,
        column: Column,
        after: Option<NodeId>,
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        self.visit_node_values_into(column, after, Stops(f))
            .map(|(r, _)| r)
    }

    /// [`Self::visit_node_values_in_into`] for a caller the proofs do not cover.
    ///
    /// # Errors
    ///
    /// As [`Self::visit_node_values_in_into`].
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub(crate) fn visit_node_values_in<B>(
        &self,
        column: Column,
        after: Option<NodeId>,
        bounds: (&[u8], &[u8]),
        f: impl FnMut(NodeId, &[u8]) -> ControlFlow<B>,
    ) -> Result<Option<B>, Error> {
        self.visit_node_values_in_into(column, after, bounds, Stops(f))
            .map(|(r, _)| r)
    }

    /// `v`'s number, when it is a node of the graph.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r matches Ok(n) ==> n == v.number() && n < self.nodes(),
            r is Err ==> v.number() >= self.nodes() && r == Err::<u64, Error>(Error::UnknownNode),
    ))]
    fn known(&self, v: NodeId) -> Result<u64, Error> {
        let n = u64::from(v.id());
        if n < self.node_count_inner() {
            Ok(n)
        } else {
            Err(Error::UnknownNode)
        }
    }

    /// Whether `column` holds values of `shape.0` bytes and of kind `shape.1`, or `shape.1` is raw
    /// bytes, which any kind is read as: the width to declare when the column is not declared
    /// yet, and none when it is, as `shape` wants.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] or [`Error::WrongKind`] when the column's values are of another width
    /// or kind.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == Ok::<Option<u8>, Error>(None) ==> self.column_width_of(column) == shape.0 as u32
                && (shape.1 == ValueKind::RawBytes || self.column_kind_of(column) == shape.1),
            r matches Ok(Some(w)) ==> w == shape.0 && self.column_width_of(column) == 0,
    ))]
    pub(crate) fn column_typed(
        &self,
        column: Column,
        shape: (u8, ValueKind),
    ) -> Result<Option<u8>, Error> {
        let Some((have, kind)) = self.column_shape(column) else {
            return Ok(Some(shape.0));
        };
        shaped_as(u64::from(have), kind, shape)?;
        Ok(None)
    }

    /// Gives `v` the value `value` of `column`, whose values are of `shape.0` bytes and of kind
    /// `shape.1`: declares the column first when no value was written under it yet. A write that
    /// fails changes no column's width or kind; one that lands leaves the column's values of
    /// `shape`'s width and, unless raw bytes, kind.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Self::column_typed`]'s, and those of the
    /// write.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).same_but_columns(old(self)),
            forall|c: Column, n: NodeId| c != column || n != v ==> #[trigger] final(self).value_of(n, c) == old(self).value_of(n, c),
            forall|c: Column| c != column ==> #[trigger] final(self).column_width_of(c) == old(self).column_width_of(c),
            forall|c: Column| c != column ==> #[trigger] final(self).column_kind_of(c) == old(self).column_kind_of(c),
            r is Ok ==> {
                &&& final(self).value_of(v, column) == Some(value@)
                &&& final(self).column_width_of(column) == shape.0 as u32
                &&& shape.1 == ValueKind::RawBytes || final(self).column_kind_of(column) == shape.1
            },
            r is Err ==> {
                &&& final(self).value_of(v, column) == old(self).value_of(v, column)
                &&& final(self).column_width_of(column) == old(self).column_width_of(column)
                &&& final(self).column_kind_of(column) == old(self).column_kind_of(column)
            },
    ))]
    pub(crate) fn put_property(
        &mut self,
        v: NodeId,
        column: Column,
        shape: (u8, ValueKind),
        value: &[u8],
    ) -> Result<(), Error> {
        let n = self.known(v)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let Some(slot) = self.columns.slot(&self.store, column.id(), n) else {
            return self.set_first_value(v, column, shape, value);
        };
        shaped_as(slot.width(), kind_numbered(slot.kind()), shape)?;
        self.labelable(v)?;
        // The caller spells `value` from a type of its own, which no proof covers.
        if value.len() != usize::from(shape.0) {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(v), Ghost(column));
        self.fill(slot, value)
    }

    /// Reads `v`'s value of `column`, whose values are of `shape.0` bytes and of kind `shape.1`,
    /// into `out`, if it has one: none while no value was written under `column`.
    ///
    /// # Errors
    ///
    /// [`Error::UnknownNode`] when `v` is not a node, [`Error::WrongWidth`] when `out` is not
    /// `shape.0` bytes long, and [`Self::column_typed`]'s.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.inv(),
        ensures
            r == Ok::<bool, Error>(true) ==> {
                &&& Some(final(out)@) == self.value_of(v, column)
                &&& self.column_width_of(column) == shape.0 as u32
                &&& shape.1 == ValueKind::RawBytes || self.column_kind_of(column) == shape.1
            },
            r == Ok::<bool, Error>(false) ==> self.value_of(v, column) is None,
    ))]
    pub(crate) fn property_into(
        &self,
        v: NodeId,
        column: Column,
        shape: (u8, ValueKind),
        out: &mut [u8],
    ) -> Result<bool, Error> {
        let n = self.known(v)?;
        // The caller sizes `out` from a type of its own, which no proof covers.
        if out.len() != usize::from(shape.0) {
            return Err(Error::WrongWidth);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_columns_held();
        }
        let Some(slot) = self.columns.slot(&self.store, column.id(), n) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_unvalued(v, column);
            }
            return Ok(false);
        };
        shaped_as(slot.width(), kind_numbered(slot.kind()), shape)?;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(column.number()), Ghost(n));
        self.columns.read_slot(&self.store, &slot, out)
    }
}
