//! The short path of a directed insert without values: each half appended to the end of a bucket
//! that already exists, or the first of a new bucket, with no hole to look for and no index to
//! update.

use super::apply::Also;
use super::{Half, Place};
use crate::bucket::LabelBucket;
use crate::bucket::descriptor::{
    Descriptor, KIND_HEADER, LISTED_BYTES, ListedAppend, ListedGrowth, Slot, append_listed,
    grow_listed, listed_kind,
};
use crate::bucket::reserved;
use crate::bucket::slots::{self, Spot};
use crate::bucket::stored::Stored;
use crate::edge::HoleCursor;
use crate::edge::{Between, Writes};
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{EdgeRef, NodeId, NodeState};
use crate::node::label_bucket_list::{self, EntryAt, Listed, ListedAt};
use crate::node::layout::Layout;

/// How the short path places a half.
#[derive(Clone, Copy)]
enum Way {
    /// At the end of its bucket, by the bytes of its listed descriptor alone: written back with
    /// the new slot, nothing decoded.
    Listed(EntryAt, ListedAppend),
    /// At the end of its bucket, moved to a larger extent, by the bytes of its listed descriptor
    /// alone.
    Grown(EntryAt, ListedGrowth),
    /// At the end of its bucket.
    Append(Room),
    /// As the first edge of a new bucket, whose list entry it adds.
    Fresh,
}

impl Way {
    /// Extents placing the half can take: one for a new bucket or one that grows.
    const fn extents(self) -> u32 {
        match self {
            Self::Fresh
            | Self::Grown(..)
            | Self::Append(Room {
                grows: Grows::Yes, ..
            }) => 1,
            Self::Listed(..) | Self::Append(_) => 0,
        }
    }

    /// List pages placing the half can take: those of a new bucket's list entry.
    const fn lists(self) -> u32 {
        match self {
            Self::Fresh => label_bucket_list::PAGES_PER_ADD,
            Self::Listed(..) | Self::Grown(..) | Self::Append(_) => 0,
        }
    }
}

/// A bucket the short path appends to: its list entry, and its slots.
#[derive(Clone, Copy)]
struct Room {
    entry: EntryAt,
    slots: Descriptor,
    /// Whether the append moves the slots to a larger extent, which takes memory.
    grows: Grows,
}

/// Whether an append moves a bucket's slots to a larger extent.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Grows {
    No,
    Yes,
}

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Appends both `halves` of a directed edge of a label without values when each bucket
    /// is new, or exists as a tiny bucket or a run below a page, without holes. Otherwise
    /// changes nothing and declines, and the general path decides and reports any error.
    ///
    /// Such an insert needs no hole search and no index update, which the general path pays
    /// for in planning (most of an insert's instructions); memory only when a bucket grows or
    /// is new.
    ///
    /// Declining, it leaves in `places` each half's place where it found one, so that admitting
    /// the insert reads no record or list again (on the IC, the second read cost inserts off the
    /// short path up to a fifth more). Filled in place: returned in an enum, the two places were
    /// a `memory.copy` on wasm.
    pub(super) fn append_short(
        &mut self,
        halves: &[Half; 2],
        places: &mut [Option<Place<L>>; 2],
        holes: Option<&mut HoleCursor>,
    ) -> Option<[EdgeRef; 2]> {
        let [first, second] = halves;
        if first.node == second.node || first.node.is_proxy() || second.node.is_proxy() {
            return None;
        }
        *places = [self.place(*first).ok(), self.place(*second).ok()];
        let [Some(p0), Some(p1)] = *places else {
            return None;
        };
        match (self.way(first.target, p0), self.way(second.target, p1)) {
            (Some(w0), Some(w1)) => self.append_both(halves, [&p0, &p1], [w0, w1]),
            (Some(w0), None) => self.append_beside((first, p0, w0), (second, p1), holes),
            (None, Some(w1)) => self
                .append_beside((second, p1, w1), (first, p0), holes)
                .map(|[e1, e0]| [e0, e1]),
            (None, None) => None,
        }
    }

    /// Places both halves the short way, once memory for both is reserved.
    fn append_both(
        &mut self,
        [first, second]: &[Half; 2],
        [p0, p1]: [&Place<L>; 2],
        [w0, w1]: [Way; 2],
    ) -> Option<[EdgeRef; 2]> {
        let count = w0.extents() + w1.extents();
        if count > 0
            && self
                .edges
                .reserve(Writes::Halves {
                    width: None,
                    count,
                    batches: 0,
                    lists: w0.lists() + w1.lists(),
                })
                .is_err()
        {
            return None;
        }
        Some([self.place_at(first, p0, w0), self.place_at(second, p1, w1)])
    }

    /// Places one half the short way and the other, which the short path cannot place (a hub's,
    /// say), the general way: the general half admitted and planned first, with memory reserved
    /// for both, so that a failure changes nothing. Returns the short half's edge, then the
    /// general one's; declines on any error, which the general path then reports. `holes` finds
    /// the general half's holes for a batch that refills one bucket.
    ///
    /// Without it, an edge to a hub took the general path for both halves: on a power-law graph,
    /// nearly half of all halves.
    fn append_beside(
        &mut self,
        (short, at, way): (&Half, Place<L>, Way),
        (general, there): (&Half, Place<L>),
        holes: Option<&mut HoleCursor>,
    ) -> Option<[EdgeRef; 2]> {
        let ([edge], _) = self
            .insert_halves_reserving(
                [*general],
                (&[], &[Some(there)]),
                holes.map(|cursor| (0, cursor)),
                Also::new(
                    (way.extents(), way.lists()),
                    Between::of(at.stored(), short.target),
                ),
            )
            .ok()?;
        Some([self.place_at(short, &at, way), edge])
    }

    /// How the short path places a half to `target` at `place`, if it can.
    fn way(&self, target: NodeId, place: Place<L>) -> Option<Way> {
        match place {
            Place::Present(NodeState::Live, entry, listed) => present_way(entry, listed, target),
            Place::Present(..) => None,
            Place::Absent(_, record) => (record.state == NodeState::Live
                && label_bucket_list::has_room(&self.edges.store().pages(), record.list, 1))
            .then_some(Way::Fresh),
        }
    }

    /// Places `half` the short way.
    fn place_at(&mut self, half: &Half, place: &Place<L>, way: Way) -> EdgeRef {
        match way {
            Way::Listed(entry, append) => {
                self.write_listed(entry, half.target, append);
                EdgeRef::of(
                    half.node,
                    half.key.label,
                    half.key.direction,
                    append.position,
                )
            }
            Way::Grown(entry, growth) => {
                let listed = reserved(slots::move_listed(
                    growth,
                    half.target,
                    self.edges.store_mut(),
                ));
                self.write_listed_bytes(entry, &listed);
                EdgeRef::of(
                    half.node,
                    half.key.label,
                    half.key.direction,
                    growth.position(),
                )
            }
            Way::Append(room) => self.append_at(half, room),
            Way::Fresh => {
                let (edge, _) =
                    self.insert_half_place((*half, *place, None), (Spot::End, None), None);
                edge
            }
        }
    }

    /// Appends `half` at the end of its bucket, which has room, and publishes the bucket.
    fn append_at(&mut self, half: &Half, room: Room) -> EdgeRef {
        let (next, at) = reserved(slots::insert(
            room.slots,
            half.target,
            Spot::End,
            self.edges.store_mut(),
        ));
        self.publish_known(
            room.entry,
            LabelBucket::plain(next),
            Some(Stored::Plain(room.slots)),
        );
        EdgeRef::of(half.node, half.key.label, half.key.direction, at)
    }
}

impl<S: GraphMemories, L: Layout> Graph<S, L> {
    /// Writes `append`, of an edge to `target`, to the bucket at `entry`: the new slot where
    /// the page store holds it, and the listed descriptor in place.
    fn write_listed(&mut self, entry: EntryAt, target: NodeId, append: ListedAppend) {
        let store = self.edges.store_mut();
        if let Some(slot) = append.slot() {
            store.write(slot, &Slot::Live(target).encode());
        }
        self.write_listed_bytes(entry, &append.listed);
    }

    /// Writes `listed`, the bucket at `entry`'s listed descriptor, in place.
    #[inline]
    fn write_listed_bytes(&mut self, entry: EntryAt, listed: &[u8; LISTED_BYTES]) {
        match ListedAt::of(entry) {
            ListedAt::Pages(at) => self.edges.store_mut().write(at, listed),
            ListedAt::Record(v, at) => self.nodes.write_part(v, at, listed),
        }
    }
}

/// How the short path places a half to `target` in the bucket at `entry`, if it can: by the
/// bytes of its listed descriptor where they suffice, else decoded.
#[inline]
fn present_way(entry: EntryAt, listed: Listed, target: NodeId) -> Option<Way> {
    let Some(bytes) = listed.listed_bytes() else {
        return room(entry, listed).map(Way::Append);
    };
    if let Some(append) = append_listed(bytes, target) {
        return Some(Way::Listed(entry, append));
    }
    if let Some(growth) = grow_listed(bytes) {
        return Some(Way::Grown(entry, growth));
    }
    // An extended bucket's header is never the short path's: not decoded here.
    if listed_kind(&bytes) == KIND_HEADER {
        return None;
    }
    room(entry, listed).map(Way::Append)
}

/// Where a half goes on the short path in the bucket at `entry`, if it can.
fn room(entry: EntryAt, listed: Listed) -> Option<Room> {
    let Stored::Plain(slots) = listed.stored() else {
        return None;
    };
    let grows = match slots {
        Descriptor::Tiny(tiny) if tiny.is_full() => Grows::Yes,
        Descriptor::Tiny(_) => Grows::No,
        Descriptor::Run(run) if run.values.is_some() => return None,
        Descriptor::Run(run) if u32::from(run.stored) < run.capacity() => Grows::No,
        // A full page-sized run would become paged.
        Descriptor::Run(run) if run.can_grow() => Grows::Yes,
        Descriptor::Run(_) | Descriptor::Paged(_) => return None,
    };
    (slots.live() == slots.stored()).then_some(Room {
        entry,
        slots,
        grows,
    })
}
