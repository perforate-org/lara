//! How a scan reads a bucket's slots: the tiny slots, or reads of its run or data pages, a
//! window at a time.

use super::Span;
use crate::bucket::descriptor::{Descriptor, PACKED_SLOTS, PAGE_SLOTS, Paged, Tiny};
use crate::bucket::mixed;
use crate::bucket::paged;
use crate::bucket::slots::{byte_len, slot_offset};
use crate::input::Order;
use crate::store::memory::{Lend, Memory};
use crate::store::page_store::Pages;
use crate::store::read_buf::ReadBuf;
use crate::store::units::ByteOffset;
use core::ops::{ControlFlow, Range};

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
        // A mixed key's slots are one run of words, read as a run's.
        Descriptor::Mixed(mixed) => reads.span(
            &mut ReadBuf::new(),
            &mut visit,
            mixed::slots_at(mixed),
            0,
            u32::from(mixed.stored),
        ),
        Descriptor::Paged(paged) => reads.pages(paged, &mut ReadBuf::new(), &mut visit),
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

/// One read of a scan: `count` slots at `at`, the first at position `first`.
#[derive(Clone, Copy)]
struct Part {
    at: ByteOffset,
    first: u32,
    count: u32,
}

/// Data pages whose leaves one index walk of a paged scan collects.
const LEAVES_PER_WALK: usize = 16;

/// Data page numbers in runs, taken in an order: one index walk each. The first run is one
/// page and each next one twice as long, up to [`LEAVES_PER_WALK`], so that a scan that stops
/// early looks up few leaves it does not read.
struct Walks {
    pages: Range<u32>,
    order: Order,
    step: u32,
}

impl Walks {
    fn new(pages: Range<u32>, order: Order) -> Self {
        Self {
            pages,
            order,
            step: 1,
        }
    }

    fn next(&mut self) -> Option<Range<u32>> {
        let Range { start, end } = self.pages;
        if start >= end {
            return None;
        }
        let step = self.step;
        self.step = (step * 2).min(u32::try_from(LEAVES_PER_WALK).unwrap_or(1));
        let numbers = match self.order {
            Order::Ascending => start..start.saturating_add(step).min(end),
            Order::Descending => end.saturating_sub(step).max(start)..end,
        };
        self.pages = match self.order {
            Order::Ascending => numbers.end..end,
            Order::Descending => start..numbers.start,
        };
        Some(numbers)
    }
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
    /// where the span covers it, a few pages' leaves looked up per index walk.
    ///
    /// Fed from inside the recursive walk, `visit`'s state went through memory on every slot
    /// (a hub's scan cost about four times a plain loop's).
    fn pages<T>(
        &self,
        paged: &Paged,
        buf: &mut ReadBuf,
        visit: &mut impl FnMut(u32, &[u8]) -> ControlFlow<T>,
    ) -> ControlFlow<T> {
        let mut walks = Walks::new(
            self.span.low / PAGE_SLOTS..self.span.high.div_ceil(PAGE_SLOTS),
            self.span.order,
        );
        let mut found = [None; LEAVES_PER_WALK];
        while let Some(numbers) = walks.next() {
            self.leaves(paged, numbers, &mut found);
            for part in found.iter_mut().map_while(Option::take) {
                self.span(buf, visit, part.at, part.first, part.count)?;
            }
        }
        ControlFlow::Continue(())
    }

    /// The reads of data pages `numbers` into `found`, in the span's order, leaving out pages
    /// that are all tombstones.
    fn leaves(&self, paged: &Paged, numbers: Range<u32>, found: &mut [Option<Part>]) {
        let mut slots = found.iter_mut();
        let _ = paged::visit_leaves(
            self.view,
            paged,
            (numbers, self.span.order),
            |number, leaf| {
                let first = number * PAGE_SLOTS;
                let count = (paged.stored - first).min(PAGE_SLOTS);
                let page = leaf.page.filter(|_| u32::from(leaf.tombstones) < count);
                if let Some(page) = page
                    && let Some(slot) = slots.next()
                {
                    *slot = Some(Part {
                        at: page.offset(),
                        first,
                        count,
                    });
                }
                ControlFlow::<()>::Continue(())
            },
        );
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
