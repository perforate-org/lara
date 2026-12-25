//! Plain edges, which say their ends and label alone and so take little room while a load sorts
//! their halves, where whole edges have each its value and direction.

use crate::edge::{Edge, Label, NodeId};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A directed edge that carries no value of its own: from `source` to `target` by `label`.
/// Twelve bytes, where an [`Edge`] is thirty-two.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Plain {
    source: NodeId,
    target: NodeId,
    label: Label,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Plain {
    /// The edge from `source` to `target` by `label`.
    #[must_use]
    pub(crate) const fn new(source: NodeId, label: Label, target: NodeId) -> Self {
        Self {
            source,
            target,
            label,
        }
    }

    /// The source, the label and the target.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.parts_of(),
    ))]
    #[inline]
    pub(in crate::graph) const fn parts(&self) -> (u32, Label, u32) {
        (self.source.id(), self.label, self.target.id())
    }

    /// The edge, whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.edge::<'a>(),
    ))]
    pub(in crate::graph) const fn whole<'a>(&self) -> Edge<'a> {
        Edge::new_inner(self.source, self.label, self.target)
    }
}

/// How many plain edges a load makes whole at a time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const CHUNK: usize = 256;

/// Fills `out` with the edges of `plain` from the one at `from` on, whole: [`CHUNK`] of them, or
/// those there are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        from < plain@.len(),
    ensures
        0 < final(out)@.len(),
        from + final(out)@.len() <= plain@.len(),
        final(out)@ == whole_of(plain@).subrange(from as int, from + final(out)@.len()),
))]
#[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
pub(super) fn whole_into(plain: &[Plain], from: usize, out: &mut Vec<Edge<'_>>) {
    out.clear();
    let left = plain.len() - from;
    let end = if left > CHUNK {
        from + CHUNK
    } else {
        plain.len()
    };
    let mut at = from;
    // Bound: slice: a chunk of `plain`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= end <= plain@.len(),
            out@ =~= whole_of(plain@).subrange(from as int, at as int),
        decreases end - at,
    ))]
    while at < end {
        out.push(plain[at].whole());
        at += 1;
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Plain {
    /// The edge, whole.
    pub(crate) closed spec fn edge<'a>(self) -> Edge<'a> {
        Edge::plain(self.source, self.label, self.target)
    }

    /// The numbers of the source and the target, with the label between them.
    pub(crate) closed spec fn parts_of(self) -> (u32, Label, u32) {
        (self.source.number(), self.label, self.target.number())
    }

    /// A plain edge is directed, carries no value of its own and has its parts.
    pub(crate) proof fn lemma_edge<'a>(self)
        ensures
            self.edge::<'a>().source_of().number() == self.parts_of().0,
            self.edge::<'a>().label_of() == self.parts_of().1,
            self.edge::<'a>().target_of().number() == self.parts_of().2,
            self.edge::<'a>().value_of() is None,
            self.edge::<'a>().direction_of() == crate::edge::Direction::Outgoing,
    {
        Edge::lemma_plain(self.source, self.label, self.target);
    }
}

/// The edges `plain`, whole.
pub(crate) open spec fn whole_of<'a>(plain: Seq<Plain>) -> Seq<Edge<'a>> {
    Seq::new(plain.len(), |k: int| plain[k].edge())
}

} // verus!
