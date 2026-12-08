//! Inline buckets: the edges in the head itself.

use super::{Bucket, Slot, Spot, Tier, array, index};
use crate::edge::Width;
use crate::le;
use crate::store::{Class, Store};
use lara_graph::Memory;

impl Bucket {
    /// Inserts in order, or moves the edges to an array when the head is full.
    pub(super) fn insert_inline<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        target: u32,
        value: &[u8],
    ) {
        let Tier::Inline { count, mut data } = self.head.tier else {
            return;
        };
        let width = value.len();
        if count < self.slot().cap(width) {
            let values = self.slot().cap_bytes(width);
            let n = usize::from(count);
            let at = le::words(le::slice(&data, 0, n * 4))
                .position(|t| t > target)
                .unwrap_or(n);
            data.copy_within(at * 4..n * 4, at * 4 + 4);
            le::put_u32(&mut data, at * 4, target);
            if width > 0 {
                let from = values + at * width;
                data.copy_within(from..values + n * width, from + width);
                le::put(&mut data, from, value);
            }
            self.head.tier = Tier::Inline {
                count: count + 1,
                data,
            };
            self.save(store);
            return;
        }
        self.spill(store, count, &data, target, value);
    }

    /// Moves the `count` inline edges and the new one to an array.
    fn spill<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        count: u8,
        data: &[u8; 20],
        target: u32,
        value: &[u8],
    ) {
        let width = value.len();
        let n = usize::from(count) + 1;
        let Some(class) = Class::fitting(u64::try_from(n * (4 + width)).unwrap_or(u64::MAX)) else {
            return;
        };
        let values = self.slot().cap_bytes(width);
        let mut targets = [0; 4 * 6];
        let mut vals = [0; 16 * 6];
        let mut placed = false;
        let mut j = 0;
        for i in 0..usize::from(count) {
            let t = le::u32_at(data, i * 4);
            if !placed && target < t {
                le::put_u32(&mut targets, j * 4, target);
                le::put(&mut vals, j * width, value);
                j += 1;
                placed = true;
            }
            le::put_u32(&mut targets, j * 4, t);
            le::put(
                &mut vals,
                j * width,
                le::slice(data, values + i * width, width),
            );
            j += 1;
        }
        if !placed {
            le::put_u32(&mut targets, j * 4, target);
            le::put(&mut vals, j * width, value);
        }
        let at = store.take(class);
        store.write(at, le::slice(&targets, 0, n * 4));
        if width > 0 {
            store.write(
                array::values_of(class, at, width),
                le::slice(&vals, 0, n * width),
            );
        }
        self.head.tier = Tier::Array {
            count: u16::try_from(n).unwrap_or(0),
            class,
            at,
        };
        self.save(store);
    }

    /// Removes the edge at `spot`.
    pub(super) fn remove_inline<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        spot: Spot,
        width: Width,
    ) {
        let (Tier::Inline { count, mut data }, Spot::Index(i)) = (self.head.tier, spot) else {
            return;
        };
        let (n, i, w) = (usize::from(count), index(i), width.len());
        data.copy_within((i + 1) * 4..n * 4, i * 4);
        if w > 0 {
            let values = self.slot().cap_bytes(w);
            data.copy_within(values + (i + 1) * w..values + n * w, values + i * w);
        }
        self.head.tier = Tier::Inline {
            count: count - 1,
            data,
        };
        self.save(store);
    }
}

/// Inline `data` holding `count` edges laid out for slot `from`, laid out for slot `to`: the
/// targets stay, the values move to the end of the targets' new room.
pub(super) fn relaid(data: &[u8; 20], count: u8, from: Slot, to: Slot, width: usize) -> [u8; 20] {
    let n = usize::from(count);
    let mut out = [0; 20];
    le::put(&mut out, 0, le::slice(data, 0, n * 4));
    let (old, new) = (from.cap_bytes(width), to.cap_bytes(width));
    le::put(&mut out, new, le::slice(data, old, n * width));
    out
}
