//! Where the half of an edge that the short path cannot place goes, beside the one it can: the
//! general path, or a hub bucket a batch holds. A batch reads each hub's header once, and writes
//! it once, when the batch is done with it, however many of the batch's halves go into it.
//!
//! On a power-law graph about a quarter of a batch's halves go into buckets with a header (an
//! index's), a thousand-edge batch putting about five into each. One by one, each half read and
//! wrote the header (about 150 instructions each), and an edge between two hubs took the
//! general path whole.

use super::Half;
use super::Place;
use super::apply::Also;
use crate::bucket::LabelBucket;
use crate::bucket::LabelBucketKey;
use crate::bucket::slots::Spot;
use crate::bucket::store::BucketStore;
use crate::bucket::store::{Batch, Between, HoleCursor};
use crate::bucket::stored::Stored;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{Direction, EdgeRef, NodeId, NodeState};
use crate::node::layout::Layout;
use crate::store::corrupt::corrupt;
use crate::store::page_store::Extent;
use alloc::vec::Vec;

/// The hub buckets a batch holds, found by node and key.
#[derive(Default)]
pub(super) struct Held {
    /// Open addressing: one more than a hub's index in `hubs`, or 0 for an empty slot. A power of
    /// two long, at least twice as long as `hubs`.
    table: Vec<u32>,
    hubs: Vec<Hub>,
    /// The holes of the buckets the general path takes, for a batch that refills one.
    holes: HoleCursor,
}

/// A bucket with a header that a batch put halves into.
struct Hub {
    node: NodeId,
    key: LabelBucketKey,
    /// The bucket as the batch left it, its header not yet written: `None` once written.
    bucket: Option<LabelBucket>,
    /// Its holes, which a run of fresh targets fills in order.
    holes: HoleCursor,
}

/// A half going into a held hub: the hub's index, the half and its place, and the header its
/// bucket has.
type Into<L> = (usize, Half, Place<L>, Extent);

/// Where the half of an edge that the short path cannot place goes in, beside the one it can:
/// the general path, finding holes with a cursor if there is one, or a hub a batch holds.
pub(super) trait Beside {
    /// The hub buckets a batch holds, if any.
    fn held(&mut self) -> Option<&mut Held>;

    /// The cursor that finds holes for a batch that refills one bucket, if any.
    fn holes(&mut self) -> Option<&mut HoleCursor>;
}

/// A `Beside` lent out.
impl<B: Beside> Beside for &mut B {
    #[inline]
    fn held(&mut self) -> Option<&mut Held> {
        (**self).held()
    }

    #[inline]
    fn holes(&mut self) -> Option<&mut HoleCursor> {
        (**self).holes()
    }
}

/// The general path, with the cursor of a batch that refills one bucket's holes, if any.
pub(super) struct GeneralPath<'a>(Option<&'a mut HoleCursor>);

impl<'a> GeneralPath<'a> {
    /// The general path, finding holes with `cursor`, if any.
    pub(super) const fn new(cursor: Option<&'a mut HoleCursor>) -> Self {
        Self(cursor)
    }
}

impl Beside for GeneralPath<'_> {
    #[inline]
    fn held(&mut self) -> Option<&mut Held> {
        None
    }

    #[inline]
    fn holes(&mut self) -> Option<&mut HoleCursor> {
        self.0.as_deref_mut()
    }
}

impl Held {
    /// The index of the hub for the bucket `key` of `node`, added when the batch has none.
    fn hub(&mut self, node: NodeId, key: LabelBucketKey) -> Option<usize> {
        let wanted = self.hubs.len().saturating_add(1).saturating_mul(2);
        if self.table.len() < wanted {
            self.grow(wanted);
        }
        let mask = self.table.len().wrapping_sub(1);
        let mut at = slot_of(node, key) & mask;
        loop {
            match self.table.get(at).copied()? {
                0 => {
                    let index = self.hubs.len();
                    *self.table.get_mut(at)? = u32::try_from(index).ok()?.checked_add(1)?;
                    self.hubs.push(Hub {
                        node,
                        key,
                        bucket: None,
                        holes: HoleCursor::default(),
                    });
                    return Some(index);
                }
                held => {
                    let index = usize::try_from(held).ok()?.wrapping_sub(1);
                    let hub = self.hubs.get(index)?;
                    if hub.node == node && hub.key == key {
                        return Some(index);
                    }
                }
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    /// The held hub for the bucket `key` of `node`, if any.
    fn find(&mut self, node: NodeId, key: LabelBucketKey) -> Option<&mut Hub> {
        let mask = self.table.len().checked_sub(1)?;
        let mut at = slot_of(node, key) & mask;
        loop {
            let index = usize::try_from(self.table.get(at).copied()?)
                .ok()?
                .checked_sub(1)?;
            if self
                .hubs
                .get(index)
                .is_some_and(|hub| hub.node == node && hub.key == key)
            {
                return self.hubs.get_mut(index);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    /// A table of at least `wanted` slots, every hub in it.
    #[cold]
    fn grow(&mut self, wanted: usize) {
        let size = wanted.max(64).next_power_of_two();
        self.table.clear();
        self.table.resize(size, 0);
        let mask = size.wrapping_sub(1);
        for (index, hub) in self.hubs.iter().enumerate() {
            let mut at = slot_of(hub.node, hub.key) & mask;
            while self.table.get(at).is_some_and(|&held| held != 0) {
                at = at.wrapping_add(1) & mask;
            }
            if let (Some(slot), Ok(held)) = (self.table.get_mut(at), u32::try_from(index + 1)) {
                *slot = held;
            }
        }
    }

    /// The hubs at `indices`, each a different one.
    fn hubs<const N: usize>(&mut self, indices: [usize; N]) -> Option<[&mut Hub; N]> {
        self.hubs.get_disjoint_mut(indices).ok()
    }

    /// Every bucket held, which the hubs hold no more.
    fn take_all(&mut self) -> impl Iterator<Item = LabelBucket> + '_ {
        self.hubs.iter_mut().filter_map(|hub| hub.bucket.take())
    }

    /// The hub `half` goes into, when its bucket has a header and its node is live.
    fn into<L: Layout>(&mut self, half: &Half, there: Place<L>) -> Option<Into<L>> {
        let Place::Present(NodeState::Live, _, listed) = there else {
            return None;
        };
        let Stored::Extended(header) = listed.stored() else {
            return None;
        };
        Some((self.hub(half.node, half.key)?, *half, there, header))
    }
}

/// Where the hub for the bucket `key` of `node` starts its search.
fn slot_of(node: NodeId, key: LabelBucketKey) -> usize {
    let mixed = node
        .index()
        .wrapping_mul(0x9E37_79B1)
        .wrapping_add(u32::from(key.label.get()).wrapping_mul(0x85EB_CA6B))
        ^ match key.direction {
            Direction::Outgoing => 0,
            Direction::Incoming => 1,
            Direction::Undirected => 2,
        };
    usize::try_from(mixed.rotate_left(16)).unwrap_or(0)
}

impl Beside for Held {
    #[inline]
    fn held(&mut self) -> Option<&mut Held> {
        Some(self)
    }

    #[inline]
    fn holes(&mut self) -> Option<&mut HoleCursor> {
        Some(&mut self.holes)
    }
}

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Inserts `general` at `there`, into its hub when its bucket has a header and `held` holds
    /// it, else the general way, reserving besides it what `also` takes; fails, changing nothing,
    /// on any error.
    pub(super) fn insert_held_general(
        &mut self,
        held: &mut Held,
        (general, there): (&Half, Place<L>),
        also: Also,
    ) -> Option<EdgeRef> {
        match held.into(general, there) {
            Some(into) => {
                let [edge] = self.insert_held(held, [into], (also.between(), also))?;
                Some(edge)
            }
            None => self.insert_general((general, there), held.holes(), also),
        }
    }

    /// Inserts both `halves`, at `places`, into their hubs when each bucket has a header; fails,
    /// changing nothing, when one has none or on any error.
    pub(super) fn insert_held_both(
        &mut self,
        held: &mut Held,
        [first, second]: &[Half; 2],
        [p0, p1]: [Place<L>; 2],
    ) -> Option<[EdgeRef; 2]> {
        let into = [held.into(first, p0)?, held.into(second, p1)?];
        // Each bucket has a header, which tells nothing of the edges between the two ends.
        self.insert_held(held, into, (Between::Unknown, Also::NOTHING))
    }

    /// Writes the headers of the buckets `held` holds for `halves`, for the general path to
    /// read them.
    pub(super) fn release_halves(&mut self, held: &mut Held, halves: &[Half; 2]) {
        for half in halves {
            if let Some(hub) = held.find(half.node, half.key) {
                self.release(hub);
            }
        }
    }

    /// Writes every header `held` holds: the batch is done with them.
    pub(super) fn release_all(&mut self, held: &mut Held) {
        for bucket in held.take_all() {
            BucketStore::new(&mut self.pages).seal(bucket);
        }
    }
}

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Inserts each half `into` its held hub, each hub a different one, reserving besides them
    /// what `also` takes, with what is `between` each half's two ends; fails, changing nothing,
    /// on any error. A hub's header is written when the batch is done with it, unless an insert
    /// changes the header.
    fn insert_held<const N: usize>(
        &mut self,
        held: &mut Held,
        into: [Into<L>; N],
        (between, also): (Between, Also),
    ) -> Option<[EdgeRef; N]> {
        let mut held = held.hubs(into.map(|(index, ..)| index))?;
        let mut planned: [Option<(Spot, Option<Batch>)>; N] = [const { None }; N];
        for ((hub, (_, half, _, header)), plan) in held.iter_mut().zip(&into).zip(&mut planned) {
            self.hold(hub, *header);
            let Some(bucket) = hub.bucket.as_ref() else {
                corrupt("a held hub");
            };
            *plan = Some(
                self.bucket_view()
                    .plan_in(
                        bucket,
                        (half.node, half.key),
                        (half.target, half.placement),
                        between,
                        Some(&mut hub.holes),
                    )
                    .ok()?,
            );
        }
        let spots = planned.map(|plan| plan.unwrap_or_else(|| corrupt("a planned half")));
        self.reserve_halves(None, u32::try_from(N).ok()?, &spots, also)
            .ok()?;
        let mut spots = spots.into_iter();
        let mut held = held.iter_mut();
        Some(into.map(|(_, half, there, header)| {
            let (Some(hub), Some(spot)) = (held.next(), spots.next()) else {
                corrupt("a planned half");
            };
            self.put_held(hub, (half, there, header), spot)
        }))
    }

    /// Writes the header of the bucket `hub` holds, if any, which it holds no more.
    fn release(&mut self, hub: &mut Hub) {
        if let Some(bucket) = hub.bucket.take() {
            BucketStore::new(&mut self.pages).seal(bucket);
        }
    }

    /// Makes `hub` hold its bucket, which has the header `header`: held from here on, so that a
    /// failure before the insert leaves it to be written.
    #[inline]
    fn hold(&mut self, hub: &mut Hub, header: Extent) {
        if hub
            .bucket
            .as_ref()
            .is_none_or(|bucket| bucket.header != Some(header))
        {
            self.read_held(hub, header);
        }
    }

    /// [`Self::hold`] for a hub that does not hold the bucket yet (or, stale, holds another).
    #[cold]
    fn read_held(&mut self, hub: &mut Hub, header: Extent) {
        self.release(hub);
        hub.holes = HoleCursor::default();
        hub.bucket = Some(LabelBucket::resolve(
            &self.pages.pages(),
            Stored::Extended(header),
        ));
    }

    /// Puts `half` at its planned `spot` in the bucket `hub` holds, within reserved memory.
    fn put_held(
        &mut self,
        hub: &mut Hub,
        (half, there, header): (Half, Place<L>, Extent),
        spot: (Spot, Option<Batch>),
    ) -> EdgeRef {
        let (at, bucket) = BucketStore::new(&mut self.pages).insert(
            (Some(Stored::Extended(header)), hub.bucket.as_ref()),
            half.target,
            spot,
            None,
        );
        if bucket.extended() && bucket.header == Some(header) {
            hub.bucket = Some(bucket);
        } else if let Place::Present(_, entry, before) = there {
            hub.bucket = None;
            self.publish_known(entry, bucket, Some(before.stored()));
        }
        EdgeRef::of(half.node, half.key.label, half.key.direction, at)
    }
}
