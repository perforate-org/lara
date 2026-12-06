//! Applying an admitted insert: plan each half's spot, reserve once, then write every half.

use super::{Half, Place};
use crate::bucket::LabelBucket;
use crate::bucket::Schema;
use crate::bucket::descriptor::Descriptor;
use crate::bucket::reserved;
use crate::bucket::slots::Spot;
use crate::bucket::stored::Stored;
use crate::edge::EdgeView;
use crate::edge::Writes;
use crate::edge::{Batch, Between, HoleCursor};
use crate::error::Error;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{EdgeRef, NodeId, Position, ValueVersion, Width};
use crate::node::label_bucket_list;
use crate::node::label_bucket_list::Listed;
use crate::node::layout::Layout;
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;

/// Each half's spot, and the block batch of an append that completes a block of a hub's bucket.
type Spots<const N: usize> = [(Spot, Option<Batch>); N];

/// What an insert reserves besides its own halves: the extents and list pages of a half the
/// short path places beside it.
#[derive(Clone, Copy)]
pub(super) struct Also {
    extents: u32,
    lists: u32,
    /// Whether the edge's two ends have edges between them already, as the other half's bucket
    /// tells: unknown without one.
    between: Between,
}

impl Also {
    const NOTHING: Self = Self {
        extents: 0,
        lists: 0,
        between: Between::Unknown,
    };

    /// `extents` extents and `lists` list pages, of the other half of an edge, whose bucket tells
    /// `between`.
    pub(super) const fn new((extents, lists): (u32, u32), between: Between) -> Self {
        Self {
            extents,
            lists,
            between,
        }
    }
}

/// An insert's edges and the places its halves leave, for the batch to remember.
type Inserted<L, const N: usize> = ([EdgeRef; N], [Option<Place<L>>; N]);

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// The one insert path: a cache supplies any half already admitted, then the batch plans
    /// spots, reserves once and applies each half.
    pub(super) fn insert_halves_with<const N: usize>(
        &mut self,
        halves: [Half; N],
        value: &[u8],
        cached: &[Option<Place<L>>; N],
        cursor: Option<(usize, &mut HoleCursor)>,
    ) -> Result<Inserted<L, N>, Error> {
        self.insert_halves_reserving(halves, (value, cached), cursor, Also::NOTHING)
    }

    /// Moves `halves`' keys out of their nodes' mixed buckets, which hold no values, and admits
    /// them again.
    #[cold]
    #[inline(never)]
    fn admit_unmixed<const N: usize>(
        &mut self,
        halves: &[Half; N],
    ) -> Result<[Place<L>; N], Error> {
        for half in halves {
            self.unmix(half.node, half.key)?;
        }
        self.admit_with(halves, &[None; N])
    }

    /// [`Self::insert_halves_with`], reserving besides what `also` takes: the other half of an
    /// edge, which the short path places once this returns.
    pub(super) fn insert_halves_reserving<const N: usize>(
        &mut self,
        halves: [Half; N],
        (value, cached): (&[u8], &[Option<Place<L>>; N]),
        mut cursor: Option<(usize, &mut HoleCursor)>,
        also: Also,
    ) -> Result<Inserted<L, N>, Error> {
        let label = halves
            .first()
            .map_or_else(|| corrupt("an edge without halves"), |h| h.key.label);
        let schema = self.value_schema(label, value)?;
        let width = schema.map(|s| s.width);
        let mut places = self.admit_with(&halves, cached)?;
        if schema.is_some() && places.iter().any(Place::is_mixed) {
            places = self.admit_unmixed(&halves)?;
        }
        if let Some(schema) = schema
            && schema.version != ValueVersion::FIRST
        {
            self.ensure_places_current(&halves, &places, schema)?;
        }
        let n = u32::try_from(N).map_err(|_| Error::AddressSpaceExhausted)?;
        // Each half's spot, and the block batch of an append that completes a block of a hub's
        // bucket: planned now, so that its pages are reserved with the rest.
        let planned: [Result<(Spot, Option<Batch>), Error>; N] = core::array::from_fn(|i| {
            plan(
                &self.edge_view(),
                (&halves, &places, i),
                also.between,
                &mut cursor,
            )
        });
        if let Some(Err(error)) = planned.iter().find(|p| p.is_err()) {
            return Err(*error);
        }
        let spots: Spots<N> = planned.map(|p| p.unwrap_or_else(|_| corrupt("a planned half")));
        self.reserve_halves(width, n, &spots, also)?;
        let mut places = places.into_iter();
        let mut spots = spots.into_iter();
        let mut touched: Option<NodeId> = None;
        let mut updated: [Option<Place<L>>; N] = [None; N];
        let out = core::array::from_fn(|i| {
            let half = halves
                .get(i)
                .copied()
                .unwrap_or_else(|| corrupt("an admitted half"));
            let planned = places.next().unwrap_or_else(|| corrupt("an admitted half"));
            // An earlier half at the same node may have changed its list: look again.
            let place = if touched == Some(half.node) {
                self.place(half)
                    .unwrap_or_else(|_| corrupt("an admitted node"))
            } else {
                planned
            };
            touched = Some(half.node);
            let (spot, batch) = spots.next().unwrap_or_else(|| corrupt("an admitted half"));
            let (edge, place) =
                self.insert_half_place(half, place, (spot, batch), schema.map(|s| (s, value)));
            if let Some(slot) = updated.get_mut(i) {
                *slot = place;
            }
            edge
        });
        Ok((out, updated))
    }

    /// Fails with [`Error::StaleValues`] when a half's bucket holds values in an older version
    /// than `schema`'s: a label never changed has none, so only changed labels pay the header read.
    /// Kept out of line, so that the insert path it sits on compiles as before.
    #[cold]
    #[inline(never)]
    fn ensure_places_current<const N: usize>(
        &self,
        halves: &[Half; N],
        places: &[Place<L>; N],
        schema: Schema,
    ) -> Result<(), Error> {
        let view = self.edge_view().pages();
        for (half, place) in halves.iter().zip(places) {
            if let Some(stored) = place.stored() {
                let bucket = LabelBucket::resolve(&view, stored);
                let at = EdgeRef::of(
                    half.node,
                    half.key.label,
                    half.key.direction,
                    Position::new(0),
                );
                Self::ensure_current(at, &bucket, schema)?;
            }
        }
        Ok(())
    }

    /// Reserves the pages every half and its planned block batches can take.
    #[inline]
    fn reserve_halves<const N: usize>(
        &mut self,
        width: Option<Width>,
        n: u32,
        spots: &Spots<N>,
        also: Also,
    ) -> Result<(), Error> {
        let batch_pages: u32 = spots
            .iter()
            .filter_map(|(_, b)| b.as_ref())
            .map(Batch::pages)
            .sum();
        self.edges.reserve(Writes::Halves {
            width,
            count: n + also.extents,
            batches: batch_pages,
            lists: label_bucket_list::PAGES_PER_ADD * n + also.lists,
        })?;
        Ok(())
    }

    /// Applies one admitted half within reserved memory. Cannot fail.
    pub(super) fn insert_half_place(
        &mut self,
        half: Half,
        place: Place<L>,
        spot: (Spot, Option<Batch>),
        value: Option<(Schema, &[u8])>,
    ) -> (EdgeRef, Option<Place<L>>) {
        let stored = place.stored();
        let (at, bucket) = self.edges.insert(stored, half.target, spot, value);
        let updated = self.finish_place(half, place, bucket);
        (
            EdgeRef::of(half.node, half.key.label, half.key.direction, at),
            updated,
        )
    }

    /// Publishes a half's bucket: in place when it existed, else as a new list entry.
    fn finish_place(
        &mut self,
        half: Half,
        place: Place<L>,
        bucket: LabelBucket,
    ) -> Option<Place<L>> {
        match place {
            Place::Present(state, entry, before) => {
                let bucket = self.publish_known(entry, bucket, Some(before.stored()));
                if let Descriptor::Mixed(view) = bucket.slots {
                    let was = match before.stored() {
                        Stored::Plain(Descriptor::Mixed(before)) => before.stored,
                        Stored::Plain(_)
                        | Stored::Extended(_)
                        | Stored::MixedEntry(_)
                        | Stored::Mixed(..) => 0,
                    };
                    self.settle_mixed(half.node, view, was);
                    // The list entry and the extent can move: the place is not kept.
                    return None;
                }
                Some(Place::Present(state, entry, Listed::held(bucket.stored())))
            }
            Place::Absent(gap, record) => {
                let bucket = self.edges.seal(bucket);
                if self.mix_fresh((half.node, half.key), record, bucket) {
                    return None;
                }
                let labels = self
                    .mixed_labels(half.node, record.list)
                    .with(half.key.label);
                let list = reserved(label_bucket_list::add(
                    &mut self.edges.lists_mut(),
                    record.list,
                    gap,
                    (half.key, &bucket.stored()),
                ));
                self.set_label_bucket_list(half.node, record, (Some(list), labels));
                None
            }
        }
    }
}

/// Half `i`'s spot and the block batch its append completes, if any; the cursor, when it is
/// half `i`'s, finds holes for a run of fresh targets.
#[inline]
fn plan<M: Memory, L: Layout, const N: usize>(
    edges: &EdgeView<'_, M>,
    (halves, places, i): (&[Half; N], &[Place<L>; N], usize),
    beside: Between,
    cursor: &mut Option<(usize, &mut HoleCursor)>,
) -> Result<(Spot, Option<Batch>), Error> {
    let (Some(half), Some(place)) = (halves.get(i), places.get(i)) else {
        corrupt("an admitted half");
    };
    let Some(stored) = place.stored() else {
        return Ok((Spot::End, None));
    };
    // The other half's bucket, as it stands, tells whether the two ends have edges between them
    // already; `beside` tells it for an edge whose other half the short path places.
    let partner = (N == 2)
        .then(|| halves.get(1 - i).zip(places.get(1 - i)))
        .flatten();
    let between = partner.map_or(beside, |(h, p)| Between::of(p.stored(), h.target));
    let cursor = match cursor.as_mut() {
        Some((at, cursor)) if *at == i => Some(&mut **cursor),
        _ => None,
    };
    edges.plan(
        stored,
        (half.node, half.key),
        (half.target, half.placement),
        between,
        cursor,
    )
}
