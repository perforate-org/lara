//! How a scan reads a bucket's slots: the tiny slots, or reads of its run or data pages, a
//! window at a time.

use super::Span;
use crate::bucket::descriptor::{Descriptor, PACKED_SLOTS, PAGE_SLOTS, Paged, Tiny};
use crate::bucket::paged::{self, Leaf};
use crate::bucket::slots::{byte_len, slot_offset};
use crate::input::Order;
use crate::store::memory::{Lend, Memory};
use crate::store::page_store::Pages;
use crate::store::read_buf::ReadBuf;
use crate::store::units::ByteOffset;
use core::ops::ControlFlow;

/// Feeds the bucket's stored slots in `span`, as bytes with the position of the first, to
/// `visit` until it breaks: the tiny slots, or reads of the run and of each data page that is
/// not all tombstones, in the span's order, `window` slots at a time (the first read, then each
/// one after it).
pub(in crate::bucket::slots) fn scan<M: Memory, T>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    span: Span,
    window: (u32, u32),
    mut visit: impl FnMut(u32, &[u8]) -> ControlFlow<T>,
) -> Option<T> {
    let reads = Reads {
        view,
        span,
        window: core::cell::Cell::new(window.0),
        then: window.1,
    };
    let flow = match d {
        Descriptor::Tiny(tiny) => scan_tiny(tiny, span, &mut visit),
        Descriptor::Run(run) => reads.span(
            &mut ReadBuf::new(),
            &mut visit,
            run.extent.offset(),
            0,
            u32::from(run.stored),
        ),
        Descriptor::Paged(paged) => reads.paged(paged, &mut ReadBuf::new(), &mut visit),
    };
    match flow {
        ControlFlow::Break(found) => Some(found),
        ControlFlow::Continue(()) => None,
    }
}

fn scan_tiny<T>(
    tiny: &Tiny,
    span: Span,
    visit: &mut impl FnMut(u32, &[u8]) -> ControlFlow<T>,
) -> ControlFlow<T> {
    // Slot by slot into fixed chunks, not through an iterator chain over bytes (slow on the IC).
    let mut bytes = [0u8; PACKED_SLOTS * 4];
    let slots = tiny.slots();
    for (dst, slot) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(slots) {
        *dst = slot.encode();
    }
    let len = slots.len() * 4;
    let low = byte_len(span.low).min(len);
    let high = byte_len(span.high).clamp(low, len);
    visit(span.low, bytes.get(low..high).unwrap_or(&[]))
}

/// Where one [`scan`] reads from.
struct Reads<'v, 'm, M: Memory> {
    view: &'v Pages<'m, M>,
    span: Span,
    /// Slots of the next read.
    window: core::cell::Cell<u32>,
    /// Slots of each read after the first.
    then: u32,
}

impl<M: Memory> Reads<'_, '_, M> {
    /// The span's part of a paged bucket: its data pages in the span's order, each read only
    /// where the span covers it.
    fn paged<T>(
        &self,
        paged: &Paged,
        buf: &mut ReadBuf,
        visit: &mut impl FnMut(u32, &[u8]) -> ControlFlow<T>,
    ) -> ControlFlow<T> {
        let page = |number: u32, leaf: Leaf| {
            let first = number * PAGE_SLOTS;
            let count = (paged.stored - first).min(PAGE_SLOTS);
            match leaf.page.filter(|_| u32::from(leaf.tombstones) < count) {
                Some(page) => self.span(buf, visit, page.offset(), first, count),
                None => ControlFlow::Continue(()),
            }
        };
        let pages_in = self.span.low / PAGE_SLOTS..self.span.high.div_ceil(PAGE_SLOTS);
        paged::visit_leaves(self.view, paged, (pages_in, self.span.order), page)
    }

    /// Feeds the part of the span among `count` slots at `at` (the first of them at position
    /// `first`), a window at a time in the span's order.
    fn span<T>(
        &self,
        buf: &mut ReadBuf,
        visit: &mut impl FnMut(u32, &[u8]) -> ControlFlow<T>,
        at: ByteOffset,
        first: u32,
        count: u32,
    ) -> ControlFlow<T> {
        let mut lo = self.span.low.saturating_sub(first).min(count);
        let mut hi = self.span.high.saturating_sub(first).min(count);
        while lo < hi {
            let n = (hi - lo).min(self.window.replace(self.then));
            let start = match self.span.order {
                Order::Ascending => {
                    lo += n;
                    lo - n
                }
                Order::Descending => {
                    hi -= n;
                    hi
                }
            };
            let (from, len) = (slot_offset(at, start), byte_len(n));
            if M::LEND == Lend::Borrowed {
                self.view
                    .lend(from, len, |bytes| visit(first + start, bytes))?;
            } else {
                visit(first + start, buf.fill(self.view, from, len))?;
            }
        }
        ControlFlow::Continue(())
    }
}
