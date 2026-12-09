//! Node labels: each node's set of them, kept in its record while they fit (see `inline`).

pub(crate) mod inline;
pub(crate) mod spill;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

numbered!(
    /// A node label.
    NodeLabel,
    "node label"
);

/// Where `label` goes among `ls`: past every label before the first not below it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= ls@.len(),
        forall|j: int| 0 <= j < r ==> (#[trigger] ls@[j]).number() < label.number(),
        r < ls@.len() ==> ls@[r as int].number() >= label.number(),
))]
pub(crate) fn seek(ls: &[NodeLabel], label: NodeLabel) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ls@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ls@[j]).number() < label.number(),
        ensures
            i <= ls@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ls@[j]).number() < label.number(),
            i < ls@.len() ==> ls@[i as int].number() >= label.number(),
        decreases ls@.len() - i,
    ))]
    while i < ls.len() {
        let Some(at) = ls.get(i) else {
            break;
        };
        if at.id() >= label.id() {
            break;
        }
        i += 1;
    }
    i
}

#[cfg(verus_keep_ghost)]
verus! {

/// The label_numbers of `ls`.
pub open spec fn label_numbers(ls: Seq<NodeLabel>) -> Seq<u16> {
    ls.map_values(|l: NodeLabel| l.number())
}

/// Whether `ls` rise.
pub open spec fn rising(ls: Seq<u16>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ls.len() ==> ls[i] < ls[j]
}

} // verus!
