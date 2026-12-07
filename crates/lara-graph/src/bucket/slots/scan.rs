//! Reading a bucket: ranges of positions in either order, searches and chosen positions.

use super::stored_u32;
use crate::bucket::descriptor::{Descriptor, PAGE_SLOTS, Paged, Run, SLOT_BYTES, Slot, Tiny};
use crate::bucket::paged;
use crate::id::{Neighbor, NodeId, Position, Width};
use crate::input::Order;
use crate::store::memory::Memory;
use crate::store::page_store::Pages;
use crate::store::read_buf::ReadBuf;
use alloc::vec::Vec;
use core::num::NonZeroU32;
use core::ops::ControlFlow;

mod reads;

pub(super) use reads::scan;

/// How much one read of a bucket covers.
#[derive(Clone, Copy)]
pub(crate) enum Window {
    /// A whole run or data page: for scans that read everything.
    Page,
    /// 32 slots, then 128 at a time: for searches that usually stop early, often at once. A first
    /// read of 16 made a block scan take two reads.
    Short,
}

impl Window {
    /// Slots of the first read, and of each one after it.
    const fn slots(self) -> (u32, u32) {
        match self {
            Self::Page => (PAGE_SLOTS, PAGE_SLOTS),
            Self::Short => (32, 128),
        }
    }
}

/// Positions `low..high` of a bucket, read in `order`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Span {
    low: u32,
    high: u32,
    order: Order,
}

impl Span {
    /// Positions `low..high` (empty when `high <= low`).
    pub(crate) const fn new(low: u32, high: u32, order: Order) -> Self {
        Self { low, high, order }
    }

    /// Every stored position of `d`.
    pub(crate) fn all(d: &Descriptor, order: Order) -> Self {
        Self::new(0, d.stored(), order)
    }
}

/// The position of the live edge `skip` live edges precede in `d`, counted in `order`: where a
/// read that skips the first `skip` edges starts; `None` when `d` has no more. A paged bucket skips
/// whole pages by the live counts its page index keeps, reading only the page it lands in.
pub(crate) fn nth_live<M: Memory>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    order: Order,
    skip: u32,
) -> Option<Position> {
    let span = match d {
        Descriptor::Paged(paged) => page_of_nth(view, paged, order, skip)?,
        Descriptor::Tiny(_) | Descriptor::Run(_) => (Span::all(d, order), skip),
    };
    let (span, mut left) = span;
    visit(d, view, span, Window::Page, |e| {
        if left == 0 {
            ControlFlow::Break(e.position())
        } else {
            left -= 1;
            ControlFlow::Continue(())
        }
    })
}

/// The data page holding the live edge `skip` live edges precede, in `order`, as the span of its
/// positions and how many of its live edges come first.
fn page_of_nth<M: Memory>(
    view: &Pages<'_, M>,
    paged: &Paged,
    order: Order,
    mut skip: u32,
) -> Option<(Span, u32)> {
    let numbers = 0..paged::data_pages(paged.stored);
    let found = paged::visit_leaves(view, paged, (numbers, order), |number, leaf| {
        let low = number * PAGE_SLOTS;
        let high = (low + PAGE_SLOTS).min(paged.stored);
        let live = match leaf.page {
            Some(_) => (high - low).saturating_sub(u32::from(leaf.tombstones)),
            None => 0,
        };
        if skip < live {
            ControlFlow::Break((Span::new(low, high, order), skip))
        } else {
            skip -= live;
            ControlFlow::Continue(())
        }
    });
    match found {
        ControlFlow::Break(found) => Some(found),
        ControlFlow::Continue(()) => None,
    }
}

/// Calls `f` with each live edge in `span`, in its order, until it breaks. Reads the descriptor
/// and page data only, skipping pages that are all tombstones.
pub(crate) fn visit<M: Memory, B>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    span: Span,
    window: Window,
    mut f: impl FnMut(Neighbor) -> ControlFlow<B>,
) -> Option<B> {
    // A tiny bucket's slots go to `f` as they are, not through bytes as `scan` gives them: the
    // round trip cost about a fifth of visiting a one-edge bucket on the IC.
    if let Descriptor::Tiny(tiny) = d {
        return visit_tiny(tiny, span, &mut f).break_value();
    }
    scan(d, view, span, window.slots(), |first, bytes| {
        match span.order {
            Order::Ascending => emit_ascending(first, bytes, &mut f),
            Order::Descending => emit_descending(first, bytes, &mut f),
        }
    })
}

/// Calls `f` with each live edge of `run`, which keeps values of `width` beside its slots, and
/// its value, in `order`, until it breaks: one read covers the slots and the cells.
pub(crate) fn visit_beside<M: Memory, B>(
    run: &Run,
    width: Width,
    view: &Pages<'_, M>,
    order: Order,
    mut f: impl FnMut(Neighbor, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    let stored = usize::from(run.stored);
    let w = usize::from(width.get());
    let cells_at = usize::try_from(run.capacity() * SLOT_BYTES).unwrap_or(usize::MAX);
    let mut buf = ReadBuf::new();
    let bytes = buf.fill(view, run.extent.offset(), cells_at + stored * w);
    let (slots, rest) = bytes.split_at(cells_at.min(bytes.len()));
    let slots = slots.as_chunks::<4>().0.iter().take(stored);
    let mut emit = |(i, &raw): (usize, &[u8; 4])| match Slot::decode(raw) {
        Slot::Live(target) => {
            let at = i * w;
            f(
                Neighbor::new(Position::new(stored_u32(i)), target),
                rest.get(at..at + w).unwrap_or(&[]),
            )
        }
        Slot::Tombstone => ControlFlow::Continue(()),
    };
    match order {
        Order::Ascending => slots.enumerate().try_for_each(&mut emit),
        Order::Descending => slots.enumerate().rev().try_for_each(&mut emit),
    }
    .break_value()
}

/// Calls `f` with the live edges of a tiny bucket in `span`, in its order.
fn visit_tiny<B>(
    tiny: &Tiny,
    span: Span,
    f: &mut impl FnMut(Neighbor) -> ControlFlow<B>,
) -> ControlFlow<B> {
    let slots = tiny.slots();
    let high = usize::try_from(span.high).map_or(slots.len(), |h| h.min(slots.len()));
    let low = usize::try_from(span.low).map_or(high, |l| l.min(high));
    let slots = slots.get(low..high).unwrap_or(&[]);
    let first = stored_u32(low);
    let mut edges = slots
        .iter()
        .zip(first..first + stored_u32(slots.len()))
        .filter_map(|(slot, at)| match *slot {
            Slot::Live(target) => Some(Neighbor::new(Position::new(at), target)),
            Slot::Tombstone => None,
        });
    match span.order {
        Order::Ascending => edges.try_for_each(f),
        Order::Descending => edges.rev().try_for_each(f),
    }
}

/// Calls `f` with the live edges among `bytes`, slots from position `first` on, lowest first.
fn emit_ascending<B>(
    first: u32,
    bytes: &[u8],
    f: &mut impl FnMut(Neighbor) -> ControlFlow<B>,
) -> ControlFlow<B> {
    // Positions count alongside the slots: converting each slot's index, a checked conversion
    // a slot, cost a one-hop read of ten slots about 37 instructions of 440.
    let slots = bytes.as_chunks::<4>().0;
    slots
        .iter()
        .zip(first..)
        .try_for_each(|(&raw, at)| match Slot::decode(raw) {
            Slot::Live(target) => f(Neighbor::new(Position::new(at), target)),
            Slot::Tombstone => ControlFlow::Continue(()),
        })
}

/// [`emit_ascending`], highest first.
fn emit_descending<B>(
    first: u32,
    bytes: &[u8],
    f: &mut impl FnMut(Neighbor) -> ControlFlow<B>,
) -> ControlFlow<B> {
    let slots = bytes.as_chunks::<4>().0;
    for (i, &raw) in slots.iter().enumerate().rev() {
        if let Slot::Live(target) = Slot::decode(raw) {
            f(Neighbor::new(Position::new(first + stored_u32(i)), target))?;
        }
    }
    ControlFlow::Continue(())
}

/// What [`read`] appends for a live edge.
pub(crate) trait LiveEdge {
    fn of(at: u32, target: NodeId) -> Self;
}

/// The edge: its position and target.
impl LiveEdge for Neighbor {
    #[inline]
    fn of(at: u32, target: NodeId) -> Self {
        Self::new(Position::new(at), target)
    }
}

/// The target's index alone.
impl LiveEdge for u32 {
    #[inline]
    fn of(_: u32, target: NodeId) -> Self {
        target.index()
    }
}

/// Appends the bucket's live edges to `out`, in position order: one read for a run; for a
/// paged bucket, the index and each page that is not all tombstones.
pub(crate) fn read<M: Memory, T: LiveEdge>(d: &Descriptor, view: &Pages<'_, M>, out: &mut Vec<T>) {
    out.reserve(usize::try_from(d.live()).unwrap_or(0));
    // Its own loop, like `find`: it compiles to faster code here than going through `visit`.
    scan(
        d,
        view,
        Span::all(d, Order::Ascending),
        Window::Page.slots(),
        |first, bytes| {
            let slots = bytes.as_chunks::<4>().0;
            // A window without tombstones, the usual one, is extended in one go: an iterator of
            // known length writes without a capacity check or a branch per slot (`hub_scan_*`
            // a third cheaper).
            if slots.iter().all(|&w| w != [0; 4]) {
                out.extend(slots.iter().enumerate().map(|(i, &w)| {
                    T::of(
                        first.wrapping_add(stored_u32(i)),
                        NodeId::from_complement(
                            NonZeroU32::new(u32::from_le_bytes(w)).unwrap_or(NonZeroU32::MIN),
                        ),
                    )
                }));
                return ControlFlow::<()>::Continue(());
            }
            for (at, slot) in (first..).zip(Slot::decode_all(bytes)) {
                if let Slot::Live(target) = slot {
                    out.push(T::of(at, target));
                }
            }
            ControlFlow::<()>::Continue(())
        },
    );
}

/// The first live edge at `from` or later that `wanted` accepts; `wanted` sees each live edge
/// in position order until then. Reads from `from` up to it, a short window at a time.
pub(crate) fn find<M: Memory>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    from: Position,
    wanted: impl FnMut(Neighbor) -> bool,
) -> Option<Neighbor> {
    find_in(d, view, (from.index(), d.stored()), wanted)
}

/// [`find`] among positions `low..high`.
pub(crate) fn find_in<M: Memory>(
    d: &Descriptor,
    view: &Pages<'_, M>,
    (low, high): (u32, u32),
    mut wanted: impl FnMut(Neighbor) -> bool,
) -> Option<Neighbor> {
    // Its own loop rather than `visit`: the two compile to different code, and each is the
    // faster one for its use on the IC (measured with canbench).
    let span = Span::new(low, high.min(d.stored()), Order::Ascending);
    scan(d, view, span, Window::Short.slots(), |first, bytes| {
        for (at, slot) in (first..).zip(Slot::decode_all(bytes)) {
            if let Slot::Live(target) = slot {
                let e = Neighbor::new(Position::new(at), target);
                if wanted(e) {
                    return ControlFlow::Break(e);
                }
            }
        }
        ControlFlow::Continue(())
    })
}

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
        count += words(bytes).filter(|&w| w == word).count();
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
