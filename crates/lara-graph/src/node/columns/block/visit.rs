//! Reading a block's values in order, without a copy per value.

use super::{BLOCK_LEN, CELL, Cell, Coding, Presence, bit_cell, marks_of};
use crate::bucket::values;
use crate::id::Width;
use crate::input::Order;
use crate::store::memory::Memory;
use crate::store::page_store::Pages;
use core::ops::ControlFlow;

use super::bits::Bits;

/// Calls `f` with each present value's offset and bytes, ascending, until it breaks; returns
/// the break value. Reads the block's bitmap and its values once.
pub(crate) fn visit<M: Memory, B>(
    view: &Pages<'_, M>,
    cell: Cell,
    width: Width,
    f: &mut impl FnMut(u16, &[u8]) -> ControlFlow<B>,
) -> Option<B> {
    let mut offsets = [0u16; BLOCK_LEN];
    let count = match cell.presence {
        Presence::Every => fill(&mut offsets, cell.first..=cell.last),
        Presence::Marked(extent) => fill(&mut offsets, marks_of(view, extent).ones()),
    };
    let offsets = offsets.get(..count).unwrap_or(&[]);
    let w = usize::from(width.get());
    let skip = 8usize.saturating_sub(w);
    let mut k = 0;
    // Each value as an integer, given to `f` as its big-endian bytes: no copy per value.
    let mut each_int = |n: u64| {
        let be = n.to_be_bytes();
        let offset = offsets.get(k).copied().unwrap_or(0);
        k += 1;
        f(offset, be.get(skip..).unwrap_or(&[]))
    };
    let count = u32::try_from(count).unwrap_or(0);
    let flow = match cell.coding {
        Coding::Same => (0..count).try_for_each(|_| each_int(cell.low)),
        Coding::Bit => {
            let stored = values::read_cells(view, cell.values, bit_cell(), (0, count.div_ceil(8)));
            let bits = Bits::from_bytes(&stored);
            (0..count).try_for_each(|i| {
                let bit = bits.get(u16::try_from(i).unwrap_or(u16::MAX));
                each_int(cell.low + u64::from(bit))
            })
        }
        Coding::Bytes(n) => {
            let cw = Width::new(u16::from(n)).unwrap_or(CELL);
            let low = cell.low;
            let found = values::visit(
                view,
                cell.values,
                cw,
                (0, count, Order::Ascending),
                |_, bytes| {
                    let mut add = |delta: u64| each_int(low + delta);
                    match n {
                        1 => deltas::<1, B>(bytes, &mut add),
                        2 => deltas::<2, B>(bytes, &mut add),
                        3 => deltas::<3, B>(bytes, &mut add),
                        4 => deltas::<4, B>(bytes, &mut add),
                        5 => deltas::<5, B>(bytes, &mut add),
                        6 => deltas::<6, B>(bytes, &mut add),
                        7 => deltas::<7, B>(bytes, &mut add),
                        _ => deltas::<8, B>(bytes, &mut add),
                    }
                },
            );
            found.map_or(ControlFlow::Continue(()), ControlFlow::Break)
        }
        Coding::Whole => {
            let found = values::visit(
                view,
                cell.values,
                width,
                (0, count, Order::Ascending),
                |at, bytes| {
                    let base = usize::try_from(at).unwrap_or(0);
                    for (i, value) in bytes.chunks_exact(w).enumerate() {
                        f(offsets.get(base + i).copied().unwrap_or(0), value)?;
                    }
                    ControlFlow::Continue(())
                },
            );
            found.map_or(ControlFlow::Continue(()), ControlFlow::Break)
        }
    };
    match flow {
        ControlFlow::Break(done) => Some(done),
        ControlFlow::Continue(()) => None,
    }
}

/// Copies `items` into `out`; how many.
fn fill(out: &mut [u16], items: impl Iterator<Item = u16>) -> usize {
    out.iter_mut()
        .zip(items)
        .map(|(slot, item)| *slot = item)
        .count()
}

/// Calls `add` with each little-endian `N`-byte delta of `bytes`.
fn deltas<const N: usize, B>(
    bytes: &[u8],
    add: &mut impl FnMut(u64) -> ControlFlow<B>,
) -> ControlFlow<B> {
    for chunk in bytes.as_chunks::<N>().0 {
        let mut le = [0u8; 8];
        for (dst, src) in le.iter_mut().zip(chunk) {
            *dst = *src;
        }
        add(u64::from_le_bytes(le))?;
    }
    ControlFlow::Continue(())
}
