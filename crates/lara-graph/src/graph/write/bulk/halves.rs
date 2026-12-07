//! The halves of a bulk edge list: splitting edges into halves, and positions back into edges.

use crate::bucket::LabelBucketKey;
use crate::bucket::store::BuiltHalf;
use crate::id::Direction;
use crate::id::{EdgeRef, Halves, NodeId, Position};
use crate::input::{Edge, EdgeKind};
use crate::store::corrupt::corrupt;
use alloc::vec::Vec;

#[cfg(feature = "parallel")]
pub(super) mod parallel;

/// Marks a half's position that bulk load has not assigned yet.
const UNASSIGNED: u32 = u32::MAX;

/// Where a split writes each half's position in its bucket: a row of `[canonical, other]` per
/// input edge.
pub(super) trait Positions {
    /// Records that the half of input edge `edge` in `column` lies at `at` in its bucket.
    fn set(&mut self, edge: u32, column: usize, at: u32);
}

impl Positions for [[u32; 2]] {
    fn set(&mut self, edge: u32, column: usize, at: u32) {
        if let Some(cell) = self
            .get_mut(usize::try_from(edge).unwrap_or(usize::MAX))
            .and_then(|row| row.get_mut(column))
        {
            *cell = at;
        }
    }
}

/// Which of an edge's two halves a [`Half`] is.
#[derive(Clone, Copy)]
pub(super) enum Side {
    /// The half [`Halves`] names first.
    Canonical,
    /// The other half.
    Other,
}

impl Side {
    /// The half's column in the positions table.
    const fn column(self) -> usize {
        match self {
            Self::Canonical => 0,
            Self::Other => 1,
        }
    }
}

/// One half of an input edge before positions are assigned: 16 bytes, since bulk load sorts
/// two per edge.
#[derive(Clone, Copy)]
pub(super) struct Half {
    pub(super) node: NodeId,
    pub(super) key: LabelBucketKey,
    pub(super) target: NodeId,
    pub(super) edge: u32,
}

impl BuiltHalf for Half {
    fn target(&self) -> NodeId {
        self.target
    }
}

impl Half {
    /// The half of input edge `edge` held by `node` and pointing at `target`.
    const fn new(edge: u32, key: LabelBucketKey, (node, target): (NodeId, NodeId)) -> Self {
        Self {
            node,
            key,
            target,
            edge,
        }
    }

    /// Which half of its edge this is: a directed edge's outgoing half and an undirected
    /// edge's half at its higher end are canonical.
    fn side(&self) -> Side {
        match self.key.direction {
            Direction::Outgoing => Side::Canonical,
            Direction::Undirected if self.node >= self.target => Side::Canonical,
            Direction::Incoming | Direction::Undirected => Side::Other,
        }
    }

    /// The column of the half's position in the positions table.
    fn column(&self) -> usize {
        self.side().column()
    }

    /// The dense index of the half's node.
    fn node_index(&self) -> u32 {
        self.node.index()
    }

    /// Whether two halves belong to the same node.
    fn same_node(&self, other: &Self) -> bool {
        self.node == other.node
    }

    /// Whether two halves belong to the same label bucket of the same node.
    pub(super) fn same_bucket(&self, other: &Self) -> bool {
        self.node == other.node && self.key == other.key
    }
}

/// Splits `edges` into halves sorted by node and label bucket key, keeping input order within a
/// bucket, with each half's position in its bucket as a table of `[canonical, other]` per edge.
/// Every edge's ends are nodes below `node_count`.
///
/// Node ids are dense, so this is a counting sort by node, label and direction: one pass counts
/// each group's halves, a second writes each half straight to its place and its position to its
/// edge's row. A group is then a bucket. Past [`DENSE_LABELS`] distinct labels, groups are by
/// node and direction only, and a node with several labels is sorted by key afterwards.
pub(super) fn split(edges: &[Edge<'_>], node_count: u32) -> (Vec<Half>, Vec<[u32; 2]>) {
    let Some(first) = edges.first() else {
        return (Vec::new(), Vec::new());
    };
    let grouping = Grouping::of(edges);
    let (mut groups, total) = grouping.counted(edges, node_count);
    let mut placeholder = None;
    each_half(first, 0, |half| placeholder = placeholder.or(Some(half)));
    let placeholder = placeholder.unwrap_or_else(|| corrupt("an edge without halves"));
    // Scattered writes rather than gathered reads: a write that misses the cache does not
    // stall the next one.
    let mut halves = alloc::vec![placeholder; total];
    let mut positions = alloc::vec![[UNASSIGNED; 2]; edges.len()];
    for ((edge_index, edge), row) in edges.iter().enumerate().zip(&mut positions) {
        let index = u32::try_from(edge_index).unwrap_or(u32::MAX);
        each_half(edge, index, |half| {
            let group = grouping.group(&mut groups, &half);
            let [start, placed] = *group;
            group[1] = placed.saturating_add(1);
            let at = usize::try_from(start.saturating_add(placed)).unwrap_or(usize::MAX);
            if let Some(dst) = halves.get_mut(at) {
                *dst = half;
            }
            if let Some(cell) = row.get_mut(half.column()) {
                *cell = placed;
            }
        });
    }
    grouping.settle(&mut halves, positions.as_mut_slice());
    (halves, positions)
}

/// Sorts by key each node whose groups mix labels, giving its halves their positions again.
fn sort_mixed_nodes<P: Positions + ?Sized>(halves: &mut [Half], positions: &mut P) {
    for node in halves.chunk_by_mut(Half::same_node) {
        if !node.is_sorted_by_key(|half| half.key) {
            node.sort_by_key(|half| half.key);
            give_positions(node, positions);
        }
    }
}

/// Distinct labels up to which bulk load groups halves by label as well.
const DENSE_LABELS: usize = 16;

/// The directions the input's halves take, which are all a node's halves are grouped by: a
/// group for a direction no edge takes would be counters that stay zero.
#[derive(Clone, Copy)]
enum Directions {
    /// Directed edges only: outgoing, then incoming.
    Directed,
    /// Undirected edges only.
    Undirected,
    /// Both kinds: outgoing, incoming, then undirected.
    Mixed,
}

impl Directions {
    /// Groups per label.
    const fn count(self) -> usize {
        match self {
            Self::Directed => 2,
            Self::Undirected => 1,
            Self::Mixed => 3,
        }
    }

    /// `direction`'s group among a label's, in key order; `direction` is one the input takes.
    const fn index(self, direction: Direction) -> usize {
        match (self, direction) {
            (Self::Mixed, Direction::Undirected) => 2,
            (_, Direction::Incoming) => 1,
            (_, Direction::Outgoing | Direction::Undirected) => 0,
        }
    }

    /// The directions `edges` take.
    fn of(edges: &[Edge<'_>]) -> Self {
        edges
            .iter()
            .fold(None, |seen, edge| Some(Self::with(seen, edge.kind())))
            .unwrap_or(Self::Mixed)
    }

    /// The directions after also seeing an edge of `kind`.
    const fn with(this: Option<Self>, kind: EdgeKind) -> Self {
        match (this, kind) {
            (None | Some(Self::Directed), EdgeKind::Directed) => Self::Directed,
            (None | Some(Self::Undirected), EdgeKind::Undirected) => Self::Undirected,
            _ => Self::Mixed,
        }
    }
}

/// The distinct labels of `edges`, when there are at most [`DENSE_LABELS`].
fn dense_labels(edges: &[Edge<'_>]) -> Option<Vec<u16>> {
    let mut seen: Vec<u16> = Vec::new();
    for label in edges.iter().map(|edge| edge.label().get()) {
        if seen.last() != Some(&label) && !seen.contains(&label) {
            if seen.len() == DENSE_LABELS {
                return None;
            }
            seen.push(label);
        }
    }
    Some(seen)
}

/// How [`split`] numbers a half's group.
struct Grouping {
    /// Each label's rank among the input's labels, when there are few enough to group by.
    ranks: Option<Vec<u8>>,
    directions: Directions,
    /// Groups per node.
    per_node: usize,
}

impl Grouping {
    /// The grouping for `edges`: by label as well when they have few distinct labels, and by
    /// the directions they take.
    fn of(edges: &[Edge<'_>]) -> Self {
        let directions = Directions::of(edges);
        let Some(mut seen) = dense_labels(edges) else {
            return Self {
                ranks: None,
                directions,
                per_node: directions.count(),
            };
        };
        seen.sort_unstable();
        // A cell for every label, not only up to the highest: sized to the labels, the table left
        // a hole in the heap that raised `bulk_hub_65536`'s peak from 118 pages to 135.
        let mut ranks = alloc::vec![0u8; usize::from(u16::MAX) + 1];
        for (rank, &label) in seen.iter().enumerate() {
            if let Some(cell) = ranks.get_mut(usize::from(label)) {
                *cell = u8::try_from(rank).unwrap_or(u8::MAX);
            }
        }
        Self {
            ranks: Some(ranks),
            directions,
            per_node: seen.len().saturating_mul(directions.count()),
        }
    }

    /// Puts placed halves in key order: groups by label already are, while without them a
    /// node whose labels mix is sorted by key and its halves given their positions again.
    fn settle<P: Positions + ?Sized>(&self, halves: &mut [Half], positions: &mut P) {
        if self.ranks.is_none() {
            sort_mixed_nodes(halves, positions);
        }
    }

    /// Each group's counters for `edges` over `node_count` nodes, `[start, 0]` with groups laid
    /// end to end, and the number of halves.
    fn counted(&self, edges: &[Edge<'_>], node_count: u32) -> (Vec<[u32; 2]>, usize) {
        let groups = usize::try_from(node_count)
            .unwrap_or(0)
            .saturating_mul(self.per_node);
        // Per group: where its halves start, then how many are placed.
        let mut groups: Vec<[u32; 2]> = alloc::vec![[0; 2]; groups];
        let mut total = 0usize;
        for edge in edges {
            each_half(edge, 0, |half| {
                let group = self.group(&mut groups, &half);
                group[0] = group[0].saturating_add(1);
                total += 1;
            });
        }
        starts(&mut groups);
        (groups, total)
    }

    /// The counters of `half`'s group: its node, then its label's rank, then its direction, so
    /// that groups run in key order.
    fn group<'g>(&self, groups: &'g mut [[u32; 2]], half: &Half) -> &'g mut [u32; 2] {
        self.slot(half, 0)
            .and_then(|at| groups.get_mut(at))
            .unwrap_or_else(|| corrupt("a bulk half beyond the node count"))
    }

    /// The index of `half`'s group among those of the nodes from index `first` on.
    fn slot(&self, half: &Half, first: u32) -> Option<usize> {
        let direction = self.directions.index(half.key.direction);
        let rank = self.ranks.as_ref().map_or(0, |ranks| {
            ranks
                .get(usize::from(half.key.label.get()))
                .map_or(0, |&rank| usize::from(rank))
        });
        let node = half.node_index().checked_sub(first)?;
        usize::try_from(node)
            .ok()?
            .checked_mul(self.per_node)
            .map(|base| base + rank * self.directions.count() + direction)
    }
}

/// Turns each group's count of halves, `[count, _]`, into `[start, 0]`: where its halves start,
/// none placed yet, with groups laid end to end.
fn starts(groups: &mut [[u32; 2]]) {
    let mut start = 0u32;
    for group in groups {
        let count = group[0];
        *group = [start, 0];
        start = start.saturating_add(count);
    }
}

/// Gives each of a node's halves, sorted by key, its position within its bucket in `positions`.
fn give_positions<P: Positions + ?Sized>(node: &[Half], positions: &mut P) {
    for bucket in node.chunk_by(Half::same_bucket) {
        for (offset, half) in bucket.iter().enumerate() {
            positions.set(
                half.edge,
                half.column(),
                u32::try_from(offset).unwrap_or(u32::MAX),
            );
        }
    }
}

/// Calls `f` with each half of `edge`, input edge `index`; an undirected self-loop has one.
fn each_half(edge: &Edge<'_>, index: u32, mut f: impl FnMut(Half)) {
    let key = |direction| LabelBucketKey {
        label: edge.label(),
        direction,
    };
    match edge.kind() {
        EdgeKind::Directed => {
            f(Half::new(
                index,
                key(Direction::Outgoing),
                (edge.from(), edge.to()),
            ));
            f(Half::new(
                index,
                key(Direction::Incoming),
                (edge.to(), edge.from()),
            ));
        }
        EdgeKind::Undirected => {
            let (low, high) = (edge.from().min(edge.to()), edge.from().max(edge.to()));
            f(Half::new(index, key(Direction::Undirected), (high, low)));
            if low != high {
                f(Half::new(index, key(Direction::Undirected), (low, high)));
            }
        }
    }
}

/// The [`Halves`] of every edge, from the positions table.
pub(super) fn edge_halves(edges: &[Edge<'_>], positions: &[[u32; 2]]) -> Vec<Halves> {
    let mut out = Vec::with_capacity(edges.len());
    for (edge, &[first, second]) in edges.iter().zip(positions) {
        out.push(edge_refs(edge, first, second));
    }
    out
}

/// The [`Halves`] of one edge; an undirected self-loop's two halves share one position.
fn edge_refs(edge: &Edge<'_>, first: u32, second: u32) -> Halves {
    let label = edge.label();
    match edge.kind() {
        EdgeKind::Directed => Halves::new(
            EdgeRef::of(edge.from(), label, Direction::Outgoing, canonical(first)),
            EdgeRef::of(edge.to(), label, Direction::Incoming, other(second)),
        ),
        EdgeKind::Undirected => {
            let (low, high) = (edge.from().min(edge.to()), edge.from().max(edge.to()));
            let second = if low == high { first } else { second };
            Halves::new(
                EdgeRef::of(high, label, Direction::Undirected, canonical(first)),
                EdgeRef::of(low, label, Direction::Undirected, other(second)),
            )
        }
    }
}

fn canonical(at: u32) -> Position {
    assigned(at, "a bulk edge without its canonical half")
}

fn other(at: u32) -> Position {
    assigned(at, "a bulk edge without its other half")
}

fn assigned(at: u32, missing: &str) -> Position {
    if at == UNASSIGNED {
        corrupt(missing);
    }
    Position::new(at)
}
