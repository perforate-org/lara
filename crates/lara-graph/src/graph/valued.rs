//! Labels of a type: an [`EdgeLabel`] names a label whose edges carry values of one [`Value`]
//! type, and a [`Property`] a value of one type that nodes carry; the graph reads and writes
//! them as that type.
//!
//! This is a thin layer over the byte-level methods, which the proofs cover; it adds no state and
//! nothing the proofs rely on. A label's width and kind are its type's, so a value of the wrong width,
//! or of another kind as wide, cannot be written through it.

#[cfg(verus_keep_ghost)]
use crate::bucket::read::sink::Seen;
use crate::bucket::read::sink::{Never, Sink, Until};
#[cfg(verus_keep_ghost)]
use crate::bucket::read::targets;
use crate::edge::{Label, NodeId, ValueKind, Width};
use crate::graph::adjacency::FromLabel;
#[cfg(verus_keep_ghost)]
use crate::graph::adjacency::LabelOf;
use crate::node::columns::Column;
use crate::store::spell::Spelled;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;
use core::marker::PhantomData;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{OrdSpec, OrdSpecImpl, PartialEqSpecImpl, PartialOrdSpecImpl};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vec::into_iter_elts;

/// A type edges carry as their value, kept as [`Value::Bytes`].
///
/// Implemented for the integers, `f32`, `f64`, `bool`, `()` and byte arrays; numbers are
/// kept little-endian. An edge's value takes 0 to 16 bytes, or 20, 24, 28 or 32
/// ([`MAX_WIDTH`](crate::MAX_WIDTH)); a node's, at most 16.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait Value: Sized {
    /// The value as stored: as many bytes as the label is wide.
    type Bytes: AsRef<[u8]> + AsMut<[u8]> + Default;

    /// What the values are, kept with their label or property so that it is not read as
    /// another type of the same width: [`ValueKind::Custom`] unless the type says otherwise.
    const KIND: ValueKind = ValueKind::Custom;

    /// The bytes that keep the value.
    fn to_bytes(&self) -> Self::Bytes;

    /// The value `bytes` keep.
    fn from_bytes(bytes: &Self::Bytes) -> Self;

    /// The value as a node's [`Property`] keeps it: bytes that compare, byte by byte, in the
    /// order of the values, so that [`Graph::nodes_in_range`](crate::Graph::nodes_in_range)
    /// reads a range of values. The numbers are big-endian, with the sign flipped (and, for
    /// floats, the other bits of a negative number), so that they sort as numbers; floats in
    /// the order of `total_cmp`. By default, [`Value::to_bytes`].
    fn to_sortable_bytes(&self) -> Self::Bytes {
        self.to_bytes()
    }

    /// The value that [`Value::to_sortable_bytes`] gave as `bytes`. By default,
    /// [`Value::from_bytes`].
    fn from_sortable_bytes(bytes: &Self::Bytes) -> Self {
        Self::from_bytes(bytes)
    }
}

// Not checked by Verus, by choice: Verus cannot check a trait impl that sets an associated
// constant, and `KIND` stays a constant because that is the plainer form for callers who set it
// (one line, usable in const contexts and patterns). The impls only call the proved spellings of
// `Spelled`; `scripts/unproved.txt` lists them as `unmarked`.
/// Implements [`Value`] for numbers and `bool` through their proved spellings
/// ([`Spelled`]): little-endian bytes, and sortable ones (big-endian, signed numbers shifted up by
/// half their range, floats ordered as `total_cmp` orders them).
macro_rules! spelled {
    ($($kind:ident { $($t:ty: $n:literal),* })*) => {$($(
        impl Value for $t {
            type Bytes = [u8; $n];

            const KIND: ValueKind = ValueKind::$kind;

            fn to_bytes(&self) -> Self::Bytes {
                Spelled::spelled(*self)
            }

            fn from_bytes(bytes: &Self::Bytes) -> Self {
                <Self as Spelled>::of_spelled(bytes)
            }

            fn to_sortable_bytes(&self) -> Self::Bytes {
                Spelled::sortable(*self)
            }

            fn from_sortable_bytes(bytes: &Self::Bytes) -> Self {
                <Self as Spelled>::of_sortable(bytes)
            }
        }
    )*)*};
}

spelled!(
    Unsigned { u8: 1, u16: 2, u32: 4, u64: 8, u128: 16 }
    Signed { i8: 1, i16: 2, i32: 4, i64: 8, i128: 16 }
    Float { f32: 4, f64: 8 }
    Bool { bool: 1 }
);

impl Value for () {
    type Bytes = [u8; 0];

    const KIND: ValueKind = ValueKind::RawBytes;

    fn to_bytes(&self) -> Self::Bytes {
        []
    }

    fn from_bytes(_: &Self::Bytes) -> Self {}
}

impl<const N: usize> Value for [u8; N]
where
    [u8; N]: Default,
{
    type Bytes = Self;

    const KIND: ValueKind = ValueKind::RawBytes;

    fn to_bytes(&self) -> Self::Bytes {
        *self
    }

    fn from_bytes(bytes: &Self::Bytes) -> Self {
        *bytes
    }
}

/// A mark of the type `V` that a label's or a property's values are of, holding none: it is
/// `Send`, `Sync` and `Copy` whatever `V` is, as `fn() -> V` is. The proofs see it as a
/// mark of no content, which they need not look into.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(V))]
struct Of<V>(PhantomData<fn() -> V>);

impl<V> Of<V> {
    /// The mark.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    const fn new() -> Self {
        Self(PhantomData)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> Clone for Of<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for Of<V> {}

/// An edge label: one of 65,536, numbered by a `u16`, whose edges carry values of type `V`
/// (none for the default `()`).
///
/// Labels are named as constants. A label of values has its values' width fixed by the first
/// value written under it, and keeps it in the graph; a label read before any value is written
/// under it has no values to read.
///
/// ```
/// use lara_graph::EdgeLabel;
///
/// const KNOWS: EdgeLabel = EdgeLabel::new(0);
/// const WEIGHT: EdgeLabel<f32> = EdgeLabel::new(1);
/// # let _ = (KNOWS, WEIGHT);
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(V))]
pub struct EdgeLabel<V = ()> {
    label: Label,
    _value: Of<V>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> Clone for EdgeLabel<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for EdgeLabel<V> {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> PartialEq for EdgeLabel<V> {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl<V> Eq for EdgeLabel<V> {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> PartialOrd for EdgeLabel<V> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> Ord for EdgeLabel<V> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}

impl<V> core::hash::Hash for EdgeLabel<V> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.label.hash(state);
    }
}

impl<V> fmt::Debug for EdgeLabel<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EdgeLabel").field(&self.label.id()).finish()
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl<V> EdgeLabel<V> {
    /// The label as the store names it.
    pub closed spec fn named(self) -> Label {
        self.label
    }
}

impl<V> LabelOf for EdgeLabel<V> {
    open spec fn label_of(&self) -> Label {
        self.named()
    }
}

impl<V> Property<V> {
    /// The property as the store names it.
    pub closed spec fn named(self) -> Column {
        self.column
    }
}

/// Labels compare as their numbers do.
impl<V> PartialEqSpecImpl for EdgeLabel<V> {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.named().number() == other.named().number()
    }
}

impl<V> PartialOrdSpecImpl for EdgeLabel<V> {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(OrdSpec::cmp_spec(&self.named().number(), &other.named().number()))
    }
}

impl<V> OrdSpecImpl for EdgeLabel<V> {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
        OrdSpec::cmp_spec(&self.named().number(), &other.named().number())
    }
}

/// Properties compare as their numbers do.
impl<V> PartialEqSpecImpl for Property<V> {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.named().number() == other.named().number()
    }
}

impl<V> PartialOrdSpecImpl for Property<V> {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(OrdSpec::cmp_spec(&self.named().number(), &other.named().number()))
    }
}

impl<V> OrdSpecImpl for Property<V> {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
        OrdSpec::cmp_spec(&self.named().number(), &other.named().number())
    }
}

/// `AsRef`, as the proofs see it: a call that answers a slice, which they know nothing of.
#[verifier::external_trait_specification]
#[expect(unreachable_pub, reason = "Verus takes a trait's specification only as visible as the trait")]
pub trait ExAsRef<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: AsRef<T>;

    fn as_ref(&self) -> &T;
}

/// `AsMut`, as the proofs see it: a call that answers a slice, which they know nothing of.
#[verifier::external_trait_specification]
#[expect(unreachable_pub, reason = "Verus takes a trait's specification only as visible as the trait")]
pub trait ExAsMut<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: AsMut<T>;

    fn as_mut(&mut self) -> &mut T;
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> EdgeLabel<V> {
    /// The label numbered `id`.
    #[must_use]
    pub const fn new(id: u16) -> Self {
        Self::of(Label::new(id))
    }

    /// The label's number.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.named().number(),
    ))]
    #[must_use]
    pub const fn id(self) -> u16 {
        self.label.id()
    }

    /// The label as the store names it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.named() == label,
    ))]
    pub(crate) const fn of(label: Label) -> Self {
        Self {
            label,
            _value: Of::new(),
        }
    }

    /// The label as the store names it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.named(),
    ))]
    pub(crate) const fn label(self) -> Label {
        self.label
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> FromLabel for EdgeLabel<V> {
    fn from_label(label: Label) -> Self {
        Self::of(label)
    }
}

/// The width of `V`'s bytes, if it is one that an edge's value may have.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn width_of<V: Value>() -> Option<Width> {
    u8::try_from(V::Bytes::default().as_ref().len())
        .ok()
        .and_then(Width::new)
}

/// The value of type `V` that `bytes` keep as [`Value::to_sortable_bytes`] spells it, when they
/// are as many as `V` keeps itself in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn decoded_sortable<V: Value>(bytes: &[u8]) -> Option<V> {
    let mut kept = V::Bytes::default();
    let room = kept.as_mut();
    if room.len() != bytes.len() {
        return None;
    }
    room.copy_from_slice(bytes);
    Some(V::from_sortable_bytes(&kept))
}

/// The value of type `V` that `bytes` keep, when they are as many as `V` keeps itself in.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn decoded<V: Value>(bytes: &[u8]) -> Option<V> {
    let mut kept = V::Bytes::default();
    let room = kept.as_mut();
    if room.len() != bytes.len() {
        return None;
    }
    room.copy_from_slice(bytes);
    Some(V::from_bytes(&kept))
}

/// How a value is spelled in bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(super) enum Form {
    /// As [`Value::to_bytes`] spells it, as edges keep their values.
    Plain,
    /// As [`Value::to_sortable_bytes`] spells it, as properties keep their values.
    Sortable,
}

/// The edges a read hands out, each as its other end and its value as a `V`: those whose bytes
/// are not a `V` are left out.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(V))]
pub(super) struct Decoded<V> {
    found: Vec<(NodeId, V)>,
    /// How the values were spelled.
    form: Form,
    /// Every edge taken, whether it is kept or not.
    #[cfg(verus_keep_ghost)]
    taken: Ghost<Seq<(u32, Seq<u8>)>>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<V> View for Decoded<V> {
    type V = Seq<(u32, Seq<u8>)>;

    closed spec fn view(&self) -> Seq<(u32, Seq<u8>)> {
        self.taken@
    }
}

impl<V> Seen for Decoded<V> {
    /// Each edge kept is one taken, and no more are kept than taken.
    closed spec fn ok(&self) -> bool {
        &&& self.found@.len() <= self.taken@.len()
        &&& forall|i: int| 0 <= i < self.found@.len()
            ==> #[trigger] targets(self.taken@).contains(self.found@[i].0.number())
    }
}

impl<V> Decoded<V> {
    /// The edges kept, in the order taken.
    pub(super) closed spec fn kept(&self) -> Seq<(NodeId, V)> {
        self.found@
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V: Value> Decoded<V> {
    /// A sink that took nothing, of values spelled as `form` says.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.ok(),
            r@ == Seq::<(u32, Seq<u8>)>::empty(),
    ))]
    pub(super) fn new(form: Form) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {taken: Ghost(Seq::empty())}
        Self {
            found: Vec::new(),
            form,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            taken: erased!(Ghost),
        }
    }

    /// The edges kept, in the order taken.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.ok(),
        ensures
            into_iter_elts(r).len() <= self@.len(),
            forall|i: int| 0 <= i < into_iter_elts(r).len()
                ==> #[trigger] targets(self@).contains(into_iter_elts(r)[i].0.number()),
    ))]
    pub(super) fn into_iter(self) -> vec::IntoIter<(NodeId, V)> {
        self.found.into_iter()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V: Value> Sink for Decoded<V> {
    #[inline]
    fn take(&mut self, other: NodeId, value: &[u8]) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        let kept = match self.form {
            Form::Plain => decoded(value),
            Form::Sortable => decoded_sortable(value),
        };
        if let Some(kept) = kept {
            self.found.push((other, kept));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.taken@ = before.taken@.push((other.number(), value@));
            let ends = targets(self.taken@);
            assert(targets(before.taken@) =~= ends.drop_last());
            assert forall|i: int| 0 <= i < self.found@.len() implies #[trigger] ends.contains(self.found@[i].0.number()) by {
                if i < before.found@.len() {
                    assert(self.found@[i] == before.found@[i]);
                    assert(targets(before.taken@).contains(before.found@[i].0.number()));
                    let j = choose|j: int| 0 <= j < targets(before.taken@).len() && targets(before.taken@)[j] == before.found@[i].0.number();
                    assert(ends[j] == targets(before.taken@)[j]);
                } else {
                    assert(ends[ends.len() - 1] == other.number());
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V: Value> Until<Never> for Decoded<V> {
    #[inline]
    fn meet(&mut self, other: NodeId, value: &[u8]) -> ControlFlow<Never> {
        self.take(other, value);
        ControlFlow::Continue(())
    }
}

/// A node property: one of 65,536, numbered by a `u16`, under which a node keeps at most one
/// value of type `V`, as [`Graph::property`](crate::Graph::property) reads it. A property's
/// values are at most 16 bytes wide.
///
/// Properties are named as constants. A property has its values' width fixed by the first value
/// written under it, and keeps it in the graph; a property read before any value is written
/// under it has no values to read.
///
/// ```
/// use lara_graph::{Graph, Property};
///
/// const AGE: Property<u32> = Property::new(0);
///
/// let mut graph = Graph::new();
/// let alice = graph.add_node()?;
/// graph.set_property(alice, AGE, 31)?;
/// assert_eq!(graph.property(alice, AGE)?, Some(31));
/// # Ok::<(), lara_graph::Error>(())
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(V))]
pub struct Property<V> {
    column: Column,
    _value: Of<V>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> Clone for Property<V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<V> Copy for Property<V> {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> PartialEq for Property<V> {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl<V> Eq for Property<V> {}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> PartialOrd for Property<V> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> Ord for Property<V> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}

impl<V> core::hash::Hash for Property<V> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.column.hash(state);
    }
}

impl<V> fmt::Debug for Property<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Property").field(&self.column.id()).finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<V> Property<V> {
    /// The property numbered `id`.
    #[must_use]
    pub const fn new(id: u16) -> Self {
        Self {
            column: Column::new(id),
            _value: Of::new(),
        }
    }

    /// The property's number.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.named().number(),
    ))]
    #[must_use]
    pub const fn id(self) -> u16 {
        self.column.id()
    }

    /// The property as the store names it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.named(),
    ))]
    pub(crate) const fn column(self) -> Column {
        self.column
    }
}

mod edges;
pub use edges::Edges;
mod in_range;
use in_range::InRange;
pub mod low_level;
#[cfg(feature = "petgraph")]
pub mod petgraph;
mod properties;
mod range;
mod room;
#[cfg(verus_keep_ghost)]
pub use range::within;
mod surface;
