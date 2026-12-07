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
    let needle = word.to_le_bytes();
    scan(d, view, span, Window::Page.slots(), |first, bytes| {
        // Four slots at a time, matched by one vector compare: a quad whose edges to `target`
        // are all skipped is passed whole, and the edge is found in its quad by the match bits
        // (parallel edges' counterparts 20-38 % cheaper on the IC).
        let (quads, rest) = bytes.as_chunks::<16>();
        let mut at = first;
        for quad in quads {
            let mut hits = hits(quad, word);
            if let Some(left) = skip.checked_sub(hits.count_ones()) {
                skip = left;
                at = at.wrapping_add(4);
                continue;
            }
            // The hits it skips are the lowest.
            for _ in 0..skip {
                hits &= hits.wrapping_sub(1);
            }
            return ControlFlow::Break(Position::new(at.wrapping_add(hits.trailing_zeros())));
        }
        nth_in(rest, needle, &mut skip, at).map_or(ControlFlow::Continue(()), ControlFlow::Break)
    })
}

/// The position of the slot in `bytes`, the first at `first`, that holds `needle` after `skip`
/// others that do, or `None` with `skip` lowered by those it holds.
fn nth_in(bytes: &[u8], needle: [u8; 4], skip: &mut u32, first: u32) -> Option<Position> {
    for (at, slot) in (first..).zip(bytes.as_chunks::<4>().0) {
        if *slot == needle {
            match skip.checked_sub(1) {
                Some(left) => *skip = left,
                None => return Some(Position::new(at)),
            }
        }
    }
    None
}

/// Which of the four slots in `quad` hold `word`, a bit each, lowest first: one vector compare.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
fn hits(quad: &[u8; 16], word: u32) -> u32 {
    use core::arch::wasm32::{i32x4_bitmask, u8x16, u32x4_eq, u32x4_splat};
    let [
        b0,
        b1,
        b2,
        b3,
        b4,
        b5,
        b6,
        b7,
        b8,
        b9,
        b10,
        b11,
        b12,
        b13,
        b14,
        b15,
    ] = *quad;
    let slots = u8x16(
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    );
    u32::from(i32x4_bitmask(u32x4_eq(slots, u32x4_splat(word))))
}

/// Which of the four slots in `quad` hold `word`, a bit each, lowest first.
#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
#[inline]
fn hits(quad: &[u8; 16], word: u32) -> u32 {
    let needle = word.to_le_bytes();
    (0..)
        .zip(quad.as_chunks::<4>().0)
        .fold(0, |bits, (i, s)| bits | (u32::from(*s == needle) << i))
}

/// The stored words of consecutive slots.
fn words(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&w| u32::from_le_bytes(w))
}
