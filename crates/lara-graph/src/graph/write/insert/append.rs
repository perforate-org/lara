//! The short path of a directed insert without values: each half appended to the end of a bucket
//! that already exists, or the first of a new bucket, with no hole to look for and no index to
//! update.

use super::{Half, Place};
use crate::bucket::LabelBucket;
use crate::bucket::descriptor::Descriptor;
use crate::bucket::reserved;
use crate::bucket::slots::{self, Spot};
use crate::bucket::stored::Stored;
use crate::edge::Writes;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{EdgeRef, NodeState};
use crate::node::label_bucket_list::{self, EntryAt};
use crate::node::layout::Layout;

/// How the short path places a half.
#[derive(Clone, Copy)]
enum Way {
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
            | Self::Append(Room {
                grows: Grows::Yes, ..
            }) => 1,
            Self::Append(_) => 0,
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
    ) -> Option<[EdgeRef; 2]> {
        let [first, second] = halves;
        if first.node == second.node || first.node.is_proxy() || second.node.is_proxy() {
            return None;
        }
        *places = [self.place(*first).ok(), self.place(*second).ok()];
        let [Some(w0), Some(w1)] = places.map(|p| p.and_then(|p| self.way(p))) else {
            return None;
        };
        let fresh = u32::from(matches!(w0, Way::Fresh)) + u32::from(matches!(w1, Way::Fresh));
        let count = w0.extents() + w1.extents();
        if count > 0
            && self
                .edges
                .reserve(Writes::Halves {
                    width: None,
                    count,
                    batches: 0,
                    lists: label_bucket_list::PAGES_PER_ADD * fresh,
                })
                .is_err()
        {
            return None;
        }
        let [Some(p0), Some(p1)] = *places else {
            return None;
        };
        Some([self.place_at(first, p0, w0), self.place_at(second, p1, w1)])
    }

    /// How the short path places a half at `place`, if it can.
    fn way(&self, place: Place<L>) -> Option<Way> {
        match place {
            Place::Present(..) => room(place).map(Way::Append),
            Place::Absent(_, record) => (record.state == NodeState::Live
                && label_bucket_list::has_room(&self.edges.store().pages(), record.list, 1))
            .then_some(Way::Fresh),
        }
    }

    /// Places `half` the short way.
    fn place_at(&mut self, half: &Half, place: Place<L>, way: Way) -> EdgeRef {
        match way {
            Way::Append(room) => self.append_at(half, room),
            Way::Fresh => {
                let (edge, _) = self.insert_half_place(*half, place, (Spot::End, None), None);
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

/// Where a half placed at `place` goes on the short path, if it can.
fn room<L: Layout>(place: Place<L>) -> Option<Room> {
    let Place::Present(NodeState::Live, entry, Stored::Plain(slots)) = place else {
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
