//! Room a read of a graph borrows: pages it moves leaves through, and lists of nodes it gathers on the way.

use super::BUFFER;
use crate::edge::NodeId;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::Cell;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Two lists of nodes a read fills and empties again, such as the two sides it intersects.
pub(crate) type Lists = (Vec<NodeId>, Vec<NodeId>);

/// Room a read takes while it runs: pages it moves leaves through, and [`Lists`].
///
/// Opaque to the proofs, which nothing they check reads: a read only borrows it as room. With
/// `std` each thread keeps its own room, so that threads share a graph to read it; without, the
/// graph keeps it. A read in a thread whose room is already gone, as when a thread-local value
/// reads a graph as the thread ends, takes fresh room instead of panicking.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(crate) struct Buffer(
    #[cfg(not(feature = "std"))] Cell<Vec<u8>>,
    #[cfg(not(feature = "std"))] Cell<Lists>,
);

#[cfg(feature = "std")]
std::thread_local! {
    /// The thread's room for reads.
    static ROOM: Cell<Vec<u8>> = Cell::new(vec![0; BUFFER]);
    /// The thread's lists for reads.
    static LISTS: Cell<Lists> = const { Cell::new((Vec::new(), Vec::new())) };
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Buffer {
    /// A buffer with room for a read, made up front so that no read allocates it.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    pub(crate) fn new() -> Self {
        #[cfg(feature = "std")]
        {
            // Touches the room so that it is made now; once the thread is ending there is none.
            ROOM.try_with(|_| ()).ok();
            Self()
        }
        #[cfg(not(feature = "std"))]
        Self(
            Cell::new(vec![0; BUFFER]),
            Cell::new((Vec::new(), Vec::new())),
        )
    }

    /// The buffer's room, leaving it empty until [`Self::put`] returns it.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[cfg_attr(
        feature = "std",
        expect(clippy::unused_self, reason = "the room is the thread's")
    )]
    pub(crate) fn take(&self) -> Vec<u8> {
        #[cfg(feature = "std")]
        return ROOM.try_with(Cell::take).unwrap_or_default();
        #[cfg(not(feature = "std"))]
        self.0.take()
    }

    /// Returns the room [`Self::take`] took.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[cfg_attr(
        feature = "std",
        expect(clippy::unused_self, reason = "the room is the thread's")
    )]
    pub(crate) fn put(&self, buffer: Vec<u8>) {
        #[cfg(feature = "std")]
        ROOM.try_with(|room| room.set(buffer)).ok();
        #[cfg(not(feature = "std"))]
        self.0.set(buffer);
    }

    /// The buffer's lists, holding anything, leaving it none until [`Self::put_lists`] returns
    /// them: kept from read to read, they keep their room.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[cfg_attr(
        feature = "std",
        expect(clippy::unused_self, reason = "the lists are the thread's")
    )]
    pub(crate) fn take_lists(&self) -> Lists {
        #[cfg(feature = "std")]
        return LISTS.try_with(Cell::take).unwrap_or_default();
        #[cfg(not(feature = "std"))]
        self.1.take()
    }

    /// Returns the lists [`Self::take_lists`] took.
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[cfg_attr(
        feature = "std",
        expect(clippy::unused_self, reason = "the lists are the thread's")
    )]
    pub(crate) fn put_lists(&self, lists: Lists) {
        #[cfg(feature = "std")]
        LISTS.try_with(|room| room.set(lists)).ok();
        #[cfg(not(feature = "std"))]
        self.1.set(lists);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A read takes back the very room the last one put, so that no read allocates it again.
    #[test]
    fn the_room_put_back_is_the_room_taken_next() {
        let buffer = Buffer::new();
        let room = buffer.take();
        assert_eq!(room.len(), BUFFER);
        let mut kept = Vec::with_capacity(3 * BUFFER);
        kept.extend_from_slice(&[7; 5]);
        buffer.put(kept);
        let again = buffer.take();
        assert_eq!(again, [7; 5]);
        assert!(again.capacity() >= 3 * BUFFER);
        buffer.put(again);

        let (mut left, right) = buffer.take_lists();
        left.push(NodeId::new(4));
        buffer.put_lists((left, right));
        assert_eq!(buffer.take_lists().0, [NodeId::new(4)]);
    }
}
