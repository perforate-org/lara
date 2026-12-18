//! Where a read hands the edges it finds: a [`Sink`] takes each other end and value in turn, and
//! the proofs see what it took.

use crate::edge::NodeId;
use core::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What a sink took, as the proofs see it: each other end and value, in turn, and whether the
/// sink is as its kind keeps it.
mod seen {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    #[cfg(verus_keep_ghost)]
    verus! {

    /// A sink's view: the other ends and values it took.
    pub(crate) trait Seen: View<V = Seq<(u32, Seq<u8>)>> {
        /// The sink is as its kind keeps it: what it holds agrees with what it took.
        spec fn ok(&self) -> bool;
    }

    /// A node sink's view: the nodes it took, by number.
    pub(crate) trait SeenNodes: View<V = Seq<u32>> {
        /// The sink is as its kind keeps it: what it holds agrees with what it took.
        spec fn ok(&self) -> bool;
    }

    } // verus!

    /// A sink's view, which only the proofs see.
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait Seen {}

    #[cfg(not(verus_keep_ghost))]
    impl<T> Seen for T {}

    /// A node sink's view, which only the proofs see.
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait SeenNodes {}

    #[cfg(not(verus_keep_ghost))]
    impl<T> SeenNodes for T {}
}

pub(crate) use seen::{Seen, SeenNodes};

/// Takes the edges a read hands out, one at a time: the other end and the value.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Sink: Seen {
    /// Takes the edge to `other` carrying `value`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self)@ == old(self)@.push((other.number(), value@)),
    ))]
    fn take(&mut self, other: NodeId, value: &[u8]);
}

/// Takes the edges a read hands out, one at a time, until it says to stop: the other end and
/// the value, and whether the read goes on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Until<B>: Seen {
    /// Takes the edge to `other` carrying `value`, and says whether the read goes on.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self)@ == old(self)@.push((other.number(), value@)),
    ))]
    fn meet(&mut self, other: NodeId, value: &[u8]) -> ControlFlow<B>;
}

/// Takes the nodes a read hands out, one at a time, until it says to stop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait Reach<B>: SeenNodes {
    /// Takes `node`, and says whether the read goes on.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self)@ == old(self)@.push(node.number()),
    ))]
    fn reach(&mut self, node: NodeId) -> ControlFlow<B>;
}

/// A stop that no sink makes: a sink that takes every edge it is handed stops with this, so
/// the proofs know the read did not stop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Never(());

#[cfg(verus_keep_ghost)]
verus! {

impl Never {
    /// There is none.
    #[verifier::type_invariant]
    closed spec fn none(self) -> bool {
        false
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Never {
    /// Anything follows from a stop that no sink makes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            false,
    ))]
    pub(crate) fn absurd(self) {
        #[cfg(verus_keep_ghost)]
        proof! {
            use_type_invariant(&self);
        }
        let Self(()) = self;
    }
}

/// A closure as a sink: it is called with each edge. The proofs see nothing it took; a caller
/// that the proofs do not cover hands its closure to a read this way.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(F))]
pub(crate) struct Calls<F>(pub(crate) F);

#[cfg(verus_keep_ghost)]
verus! {

impl<F> View for Calls<F> {
    type V = Seq<(u32, Seq<u8>)>;

    closed spec fn view(&self) -> Seq<(u32, Seq<u8>)> {
        Seq::empty()
    }
}

impl<F> Seen for Calls<F> {
    closed spec fn ok(&self) -> bool {
        true
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<F: FnMut(NodeId, &[u8])> Sink for Calls<F> {
    #[inline]
    fn take(&mut self, other: NodeId, value: &[u8]) {
        (self.0)(other, value);
    }
}

/// A closure that may stop the read as a sink, as [`Calls`] is for one that may not.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(F))]
pub(crate) struct Stops<F>(pub(crate) F);

#[cfg(verus_keep_ghost)]
verus! {

impl<F> View for Stops<F> {
    type V = Seq<(u32, Seq<u8>)>;

    closed spec fn view(&self) -> Seq<(u32, Seq<u8>)> {
        Seq::empty()
    }
}

impl<F> Seen for Stops<F> {
    closed spec fn ok(&self) -> bool {
        true
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<B, F: FnMut(NodeId, &[u8]) -> ControlFlow<B>> Until<B> for Stops<F> {
    #[inline]
    fn meet(&mut self, other: NodeId, value: &[u8]) -> ControlFlow<B> {
        (self.0)(other, value)
    }
}

/// A closure that may stop the read as a node sink.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types(F))]
pub(crate) struct Reaches<F>(pub(crate) F);

#[cfg(verus_keep_ghost)]
verus! {

impl<F> View for Reaches<F> {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        Seq::empty()
    }
}

impl<F> SeenNodes for Reaches<F> {
    closed spec fn ok(&self) -> bool {
        true
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::external)]
impl<B, F: FnMut(NodeId) -> ControlFlow<B>> Reach<B> for Reaches<F> {
    #[inline]
    fn reach(&mut self, node: NodeId) -> ControlFlow<B> {
        (self.0)(node)
    }
}
