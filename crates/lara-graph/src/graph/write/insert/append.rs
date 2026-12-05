//! The short path of a directed insert without values: both halves appended to the ends of
//! buckets that already exist, with no hole to look for, no list entry to add and no index to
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
use crate::node::label_bucket_list::EntryAt;
use crate::node::layout::Layout;

/// A half the short path can take: its bucket's list entry, and its slots.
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
    /// already exists as a tiny bucket or a run below a page, without holes. Otherwise changes
    /// nothing and declines, and the general path decides and reports any error.
    ///
    /// Such an insert needs no new list entry, no hole search and no index update, and memory
    /// only when a bucket grows, which the general path pays for in planning (most of an
    /// insert's instructions).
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
        let [Some(r0), Some(r1)] = places.map(|p| p.and_then(room)) else {
            return None;
        };
        let grows = u32::from(r0.grows == Grows::Yes) + u32::from(r1.grows == Grows::Yes);
        if grows > 0
            && self
                .edges
                .reserve(Writes::Halves {
                    width: None,
                    count: grows,
                    batches: 0,
                    lists: 0,
                })
                .is_err()
        {
            return None;
        }
        Some([self.append_at(first, r0), self.append_at(second, r1)])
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
