//! Sets of deleting nodes, checked once when built, that a sweep asks about at every slot it
//! reads.

use crate::id::NodeId;
use alloc::vec::Vec;

/// Nodes known not to be live, built by [`crate::Graph::deleting_set`] and asked about cheaply:
/// a bit per id when the ids are close together, else an open-addressed hash table.
/// [`crate::Graph::sweep`] asks it about every slot it reads.
///
/// A node's state only moves from live to deleting to deleted, so the check made when the set
/// was built holds for as long as the set lives, and a sweep need not repeat it. Repeating it on
/// every call made a sweep's cost grow with the set rather than with its budget.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeletingSet {
    sorted: Vec<NodeId>,
    lookup: Lookup,
}

/// How a [`DeletingSet`] answers whether it holds an id.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Lookup {
    /// One bit per id from the smallest member on, when that takes 64 bits per member or fewer.
    Bits { low: u32, words: Vec<u64> },
    /// Each member in an open-addressed table at least twice its size, a power of two, probed
    /// linearly from its Fibonacci hash; [`EMPTY`] marks a free slot. A binary search of the
    /// sorted members took about six probes a slot for 64 members.
    Hash { slots: Vec<u32>, shift: u32 },
}

/// A free hash slot: no node has this index.
const EMPTY: u32 = u32::MAX;

impl Lookup {
    fn of(sorted: &[NodeId]) -> Self {
        Self::bits(sorted).unwrap_or_else(|| Self::hash(sorted))
    }

    /// A bit per id from the smallest member on, if that takes no more words than members.
    fn bits(sorted: &[NodeId]) -> Option<Self> {
        let (low, high) = (sorted.first()?.index(), sorted.last()?.index());
        let span = u64::from(high - low) + 1;
        let words = usize::try_from(span.div_ceil(64)).ok()?;
        if words > sorted.len() {
            return None;
        }
        let mut words = alloc::vec![0u64; words];
        for at in sorted.iter().map(|v| v.index() - low) {
            if let Some(word) = words.get_mut(usize::try_from(at / 64).unwrap_or(0)) {
                *word |= 1 << (at % 64);
            }
        }
        Some(Self::Bits { low, words })
    }

    /// An open-addressed table of the members.
    fn hash(sorted: &[NodeId]) -> Self {
        let bits = (sorted.len().max(1) * 2)
            .next_power_of_two()
            .trailing_zeros();
        let shift = 32 - bits.min(31);
        let mut slots = alloc::vec![EMPTY; 1 << (32 - shift)];
        let mask = slots.len() - 1;
        for v in sorted {
            let mut i = hash(v.index(), shift);
            while slots.get(i).is_some_and(|&slot| slot != EMPTY) {
                i = (i + 1) & mask;
            }
            if let Some(slot) = slots.get_mut(i) {
                *slot = v.index();
            }
        }
        Self::Hash { slots, shift }
    }
}

/// The home slot of `index` in a table of `2^(32 - shift)` slots.
fn hash(index: u32, shift: u32) -> usize {
    usize::try_from(index.wrapping_mul(0x9E37_79B9) >> shift).unwrap_or(0)
}

impl DeletingSet {
    /// The set of `nodes`, which the caller has checked are not live.
    pub(crate) fn new(nodes: impl IntoIterator<Item = NodeId>) -> Self {
        let mut sorted: Vec<NodeId> = nodes.into_iter().collect();
        sorted.sort_unstable();
        sorted.dedup();
        let lookup = Lookup::of(&sorted);
        Self { sorted, lookup }
    }

    /// Whether `v` is in the set.
    #[must_use]
    pub fn contains(&self, v: NodeId) -> bool {
        match &self.lookup {
            Lookup::Bits { low, words } => v.index().checked_sub(*low).is_some_and(|at| {
                usize::try_from(at / 64)
                    .ok()
                    .and_then(|i| words.get(i))
                    .is_some_and(|word| word >> (at % 64) & 1 == 1)
            }),
            Lookup::Hash { slots, shift } => {
                let mut i = hash(v.index(), *shift);
                while let Some(&slot) = slots.get(i) {
                    if slot == v.index() {
                        return true;
                    }
                    if slot == EMPTY {
                        return false;
                    }
                    i = (i + 1) & (slots.len() - 1);
                }
                false
            }
        }
    }

    /// The members, in id order.
    pub fn iter(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.sorted.iter().copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_and_sparse_sets_answer_alike() {
        let dense = DeletingSet::new((100..300).step_by(3).map(NodeId::new));
        let sparse = DeletingSet::new([5, 1_000_000, 70, 5].map(NodeId::new));
        assert!(
            matches!(dense.lookup, Lookup::Bits { .. })
                && matches!(sparse.lookup, Lookup::Hash { .. })
        );
        for i in 0..400 {
            assert_eq!(
                dense.contains(NodeId::new(i)),
                (100..300).contains(&i) && (i - 100) % 3 == 0
            );
        }
        let members: Vec<u32> = sparse.iter().map(NodeId::index).collect();
        assert_eq!(members, [5, 70, 1_000_000]);
        assert!(sparse.contains(NodeId::new(70)) && !sparse.contains(NodeId::new(71)));
        assert!(!DeletingSet::new([]).contains(NodeId::new(0)));
    }

    #[test]
    fn a_sparse_set_finds_every_member_and_nothing_else() {
        // Multiples of 4096, colliding in the hash's low bits, and proxies near the top.
        let ids: Vec<u32> = (0..1000u32)
            .map(|i| i * 4096)
            .chain((0..50).map(|i| u32::MAX - 2 - i * 7))
            .collect();
        let set = DeletingSet::new(ids.iter().copied().map(NodeId::new));
        assert!(matches!(set.lookup, Lookup::Hash { .. }));
        for &id in &ids {
            assert!(set.contains(NodeId::new(id)), "{id}");
            assert!(!set.contains(NodeId::new(id + 1)), "{}", id + 1);
        }
    }
}
