//! Searches of a bucket by its stored words alone, without decoding a slot.

use super::{Span, Window, scan};
use crate::bucket::descriptor::{Descriptor, Slot};
use crate::id::{NodeId, Position};
use crate::input::Order;
use crate::store::memory::Memory;
use crate::store::page_store::Pages;
use core::ops::ControlFlow;

/// Live edges to `target` among positions `low..high`, counted by their stored words alone.
pub(crate) fn count_to<M: Memory>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    (low, high): (u32, u32),
    target: NodeId,
) -> u32 {
    let word = Slot::Live(target).word();
    let mut count = 0;
    let span = Span::new(low, high.min(d.stored()), Order::Ascending);
    scan(d, view, span, Window::Page.slots(), |_, bytes| {
        count += words(bytes).fold(0, |n, w| n + usize::from(w == word));
        ControlFlow::<()>::Continue(())
    });
    u32::try_from(count).unwrap_or(u32::MAX)
}

/// The position of the live edge to `target` that `skip` others to it precede among positions
/// `low..high`, found by the stored words alone.
pub(crate) fn nth_to<M: Memory>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    (low, high): (u32, u32),
    target: NodeId,
    mut skip: u32,
) -> Option<Position> {
    let word = Slot::Live(target).word();
    let span = Span::new(low, high.min(d.stored()), Order::Ascending);
    scan(d, view, span, Window::Page.slots(), |first, bytes| {
        for (at, w) in (first..).zip(words(bytes)) {
            if w == word {
                match skip.checked_sub(1) {
                    Some(left) => skip = left,
                    None => return ControlFlow::Break(Position::new(at)),
                }
            }
        }
        ControlFlow::Continue(())
    })
}

/// The stored words of consecutive slots.
fn words(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&w| u32::from_le_bytes(w))
}
