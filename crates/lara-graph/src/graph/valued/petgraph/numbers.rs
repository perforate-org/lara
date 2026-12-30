//! The numbers a view gives its nodes, from 0 with no gaps: petgraph's algorithms keep what they
//! find of a node under its number, and count as many nodes as there are numbers. A node's id is
//! its number while no node is deleted. Past that, a bit for each id says whether its node is one
//! the view sees, and a count for every 64 of them how many it sees before.

use crate::edge::NodeId;
use crate::graph::Graph;
use crate::store::memory::Memory;
use alloc::vec;
use alloc::vec::Vec;

/// 64 ids in a row.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Block {
    /// A bit for each id whose node is not deleted, the lowest id's lowest.
    seen: u64,
    /// How many nodes before the block are not deleted.
    before: u32,
}

/// The number of each node that is not deleted.
#[derive(Debug)]
pub(super) enum Numbers {
    /// No node is deleted: each of this many nodes has its id for its number.
    Ids(usize),
    /// Nodes are numbered in order of id, past the deleted ones.
    Counted {
        /// The ids by 64.
        blocks: Vec<Block>,
        /// How many nodes have a number.
        count: usize,
    },
}

/// Where `node`'s bit is: its word and the bit in it.
pub(super) fn place(node: NodeId) -> (usize, u64) {
    let n = node.id();
    (
        usize::try_from(n / 64).unwrap_or(usize::MAX),
        1_u64 << (n % 64),
    )
}

/// The id of bit `bit` of word `at`: one no node has when there is no such id.
fn id_at(at: usize, bit: u32) -> NodeId {
    let id = u32::try_from(at)
        .ok()
        .and_then(|at| at.checked_mul(64)?.checked_add(bit));
    NodeId::new(id.unwrap_or(u32::MAX))
}

impl Numbers {
    /// The numbers of `graph`'s nodes. Reads every node's record when some are deleted.
    pub(super) fn of<M: Memory>(graph: &Graph<M>) -> Self {
        let nodes = graph.node_count();
        if graph.live_node_count() == nodes {
            Self::Ids(nodes)
        } else {
            Self::counted(nodes, graph.node_indices())
        }
    }

    /// The numbers of the nodes `seen`, of ids below `nodes`.
    fn counted(nodes: usize, seen: impl Iterator<Item = NodeId>) -> Self {
        let mut blocks = vec![Block::default(); nodes.div_ceil(64)];
        // Bound: nodes: each of a graph's nodes once.
        for node in seen {
            let (at, bit) = place(node);
            if let Some(block) = blocks.get_mut(at) {
                block.seen |= bit;
            }
        }
        let mut count = 0_u32;
        // Bound: slice: a block for every 64 ids.
        for block in &mut blocks {
            block.before = count;
            count = count.saturating_add(block.seen.count_ones());
        }
        Self::Counted {
            blocks,
            count: usize::try_from(count).unwrap_or(usize::MAX),
        }
    }

    /// How many nodes have a number.
    pub(super) const fn count(&self) -> usize {
        match self {
            Self::Ids(count) | Self::Counted { count, .. } => *count,
        }
    }

    /// `node`'s number: past every number when it has none.
    pub(super) fn number(&self, node: NodeId) -> usize {
        match self {
            Self::Ids(_) => node.index(),
            Self::Counted { blocks, .. } => {
                let (at, bit) = place(node);
                blocks
                    .get(at)
                    .filter(|block| block.seen & bit != 0)
                    .and_then(|block| {
                        let within = (block.seen & (bit - 1)).count_ones();
                        usize::try_from(block.before.checked_add(within)?).ok()
                    })
                    .unwrap_or(usize::MAX)
            }
        }
    }

    /// The node of number `number`: an id no node has when none has the number.
    pub(super) fn node(&self, number: usize) -> NodeId {
        let number = u32::try_from(number).unwrap_or(u32::MAX);
        match self {
            Self::Ids(_) => NodeId::new(number),
            Self::Counted { blocks, .. } => {
                // The last block with no more nodes before it than the number has.
                let past = blocks.partition_point(|block| block.before <= number);
                let found = past
                    .checked_sub(1)
                    .and_then(|at| Some((at, blocks.get(at)?)))
                    .and_then(|(at, block)| {
                        let within = usize::try_from(number.checked_sub(block.before)?).ok()?;
                        let bit = (0..64)
                            .filter(|bit| block.seen >> bit & 1 == 1)
                            .nth(within)?;
                        Some(id_at(at, bit))
                    });
                found.unwrap_or(NodeId::new(u32::MAX))
            }
        }
    }

    /// The first node with a number whose id is `from` or higher.
    pub(super) fn first_from(&self, from: NodeId) -> Option<NodeId> {
        match self {
            Self::Ids(count) => (from.index() < *count).then_some(from),
            Self::Counted { blocks, .. } => {
                let (at, bit) = place(from);
                let here = blocks.get(at)?.seen & !(bit - 1);
                if here != 0 {
                    return Some(id_at(at, here.trailing_zeros()));
                }
                let next = at.checked_add(1)?;
                let ahead = blocks.get(next..)?;
                let skipped = ahead.iter().position(|block| block.seen != 0)?;
                let bit = ahead.get(skipped)?.seen.trailing_zeros();
                Some(id_at(next.checked_add(skipped)?, bit))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        /// Nodes, numbers and what follows each id agree with a list of the nodes seen.
        #[test]
        fn numbers_are_places_in_a_list(
            nodes in proptest::collection::vec(proptest::bool::weighted(0.3), 0..400),
            gap in 0_usize..300,
        ) {
            let seen: Vec<NodeId> = (0_u32..)
                .zip(&nodes)
                .filter(|&(n, &seen)| seen && !(64..64 + gap).contains(&NodeId::new(n).index()))
                .map(|(n, _)| NodeId::new(n))
                .collect();
            let numbers = Numbers::counted(nodes.len(), seen.iter().copied());
            prop_assert_eq!(numbers.count(), seen.len());
            for n in 0..500 {
                let node = NodeId::new(n);
                let number = seen.iter().position(|&s| s == node);
                prop_assert_eq!(numbers.number(node), number.unwrap_or(usize::MAX));
                let next = seen.iter().copied().find(|s| s.id() >= n);
                prop_assert_eq!(numbers.first_from(node), next);
                let at = seen.get(node.index()).copied();
                prop_assert_eq!(numbers.node(node.index()), at.unwrap_or(NodeId::new(u32::MAX)));
            }
        }
    }

    #[test]
    fn ids_are_numbers_while_no_node_is_deleted() {
        let numbers = Numbers::Ids(3);
        assert_eq!(numbers.count(), 3);
        assert_eq!(numbers.number(NodeId::new(2)), 2);
        assert_eq!(numbers.node(2), NodeId::new(2));
        assert_eq!(numbers.first_from(NodeId::new(2)), Some(NodeId::new(2)));
        assert_eq!(numbers.first_from(NodeId::new(3)), None);
    }
}
