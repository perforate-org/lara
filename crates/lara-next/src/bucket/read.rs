//! Reading a bucket's edges.

use super::hub;
use super::{Bucket, TAIL_ROOM, Tier, array, index};
use crate::edge::NodeId;
use crate::le;
use crate::store::Store;
use alloc::vec::Vec;
use lara_graph::Memory;

/// Bytes a read moves through at a time from an array.
const CHUNK: usize = 256;

/// The order a read lists edges in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Visit {
    /// As stored: ascending, except that each hub leaf's tail follows its sorted part.
    Stored,
    /// Ascending.
    Sorted,
}

impl Bucket {
    /// Calls `f` with each target, in storage order.
    pub(crate) fn visit<M: Memory>(
        &self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        mut f: impl FnMut(u32),
    ) {
        match self.head.tier {
            Tier::Inline { count, data } => {
                le::words(le::slice(&data, 0, usize::from(count) * 4)).for_each(f);
            }
            Tier::Array { count, at, .. } => {
                let mut chunk = [0; CHUNK];
                let mut left = index(u32::from(count)) * 4;
                let mut from = at;
                while left > 0 {
                    let len = left.min(CHUNK);
                    let bytes = chunk.get_mut(..len).unwrap_or_default();
                    store.read(from, bytes);
                    le::words(bytes).for_each(&mut f);
                    left -= len;
                    from += u64::try_from(len).unwrap_or(0);
                }
            }
            Tier::Hub { directory, .. } => {
                hub::each_leaf(store, directory, buffer, |entry, bytes| {
                    store.read(entry.leaf(), sized(bytes, index(entry.len()) * 4));
                    le::words(sized(bytes, index(entry.len()) * 4)).for_each(&mut f);
                });
            }
        }
    }

    /// Appends each target to `out`, in `order`.
    pub(crate) fn neighbors<M: Memory>(
        &self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        order: Visit,
        out: &mut Vec<NodeId>,
    ) {
        out.reserve(index(self.head.count()));
        let Tier::Hub { directory, .. } = self.head.tier else {
            return self.visit(store, buffer, |t| out.push(NodeId::new(t)));
        };
        hub::each_leaf(store, directory, buffer, |entry, bytes| {
            let targets = sized(bytes, index(entry.len()) * 4);
            store.read(entry.leaf(), targets);
            let (sorted, tail) = targets.split_at_mut(index(entry.sorted()) * 4);
            if order == Visit::Stored || tail.is_empty() {
                out.extend(le::words(sorted).map(NodeId::new));
                out.extend(le::words(tail).map(NodeId::new));
                return;
            }
            let mut room = [0; TAIL_ROOM];
            let tail = room.get_mut(..tail.len() / 4).map_or(&mut [][..], |room| {
                room.iter_mut()
                    .zip(le::words(tail))
                    .for_each(|(slot, t)| *slot = t);
                room
            });
            tail.sort_unstable();
            merge_into(out, le::words(sorted), tail);
        });
    }

    /// Calls `f` with each target and its value (of `width` bytes), in storage order.
    pub(crate) fn visit_values<M: Memory>(
        &self,
        store: &Store<M>,
        buffer: &mut Vec<u8>,
        width: usize,
        mut f: impl FnMut(u32, &[u8]),
    ) {
        match self.head.tier {
            Tier::Inline { count, data } => {
                let values = self.slot().cap_bytes(width);
                for i in 0..usize::from(count) {
                    f(
                        le::u32_at(&data, i * 4),
                        le::slice(&data, values + i * width, width),
                    );
                }
            }
            Tier::Array { count, class, at } => {
                let n = index(u32::from(count));
                let (targets, values) = halves(buffer, n * 4, n * width);
                store.read(at, targets);
                store.read(array::values_of(class, at, width), values);
                pairs(targets, values, width, &mut f);
            }
            Tier::Hub { directory, .. } => {
                hub::each_leaf(store, directory, buffer, |entry, bytes| {
                    let n = index(entry.len());
                    let (targets, values) = bytes.split_at_mut(4096);
                    let (targets, values) = (sized(targets, n * 4), sized(values, n * width));
                    store.read(entry.leaf(), targets);
                    store.read(hub::value_at(entry.leaf(), 0, width), values);
                    pairs(targets, values, width, &mut f);
                });
            }
        }
    }
}

/// The first `len` bytes of `bytes`, or all of them.
fn sized(bytes: &mut [u8], len: usize) -> &mut [u8] {
    let all = bytes.len();
    bytes.get_mut(..len.min(all)).unwrap_or_default()
}

/// The first `a` bytes of `buffer` and the `b` after them, growing it if it is short.
fn halves(buffer: &mut Vec<u8>, a: usize, b: usize) -> (&mut [u8], &mut [u8]) {
    if buffer.len() < a + b {
        buffer.resize(a + b, 0);
    }
    let (one, two) = buffer.split_at_mut(a);
    (one, sized(two, b))
}

/// Calls `f` with each target in `targets` and its value in `values`.
fn pairs(targets: &[u8], values: &[u8], width: usize, f: &mut impl FnMut(u32, &[u8])) {
    match width {
        0 => le::words(targets).for_each(|t| f(t, &[])),
        4 => fixed::<4>(targets, values, f),
        8 => fixed::<8>(targets, values, f),
        16 => fixed::<16>(targets, values, f),
        _ => le::words(targets)
            .zip(values.chunks_exact(width))
            .for_each(|(t, v)| f(t, v)),
    }
}

/// [`pairs`] for values of `N` bytes, which the compiler lays out without length checks.
fn fixed<const N: usize>(targets: &[u8], values: &[u8], f: &mut impl FnMut(u32, &[u8])) {
    targets
        .as_chunks::<4>()
        .0
        .iter()
        .zip(values.as_chunks::<N>().0)
        .for_each(|(t, v)| f(u32::from_le_bytes(*t), v));
}

/// Appends `sorted` and the sorted `tail` to `out`, merged in ascending order.
fn merge_into(out: &mut Vec<NodeId>, sorted: impl Iterator<Item = u32>, tail: &[u32]) {
    let mut rest = tail.iter().copied().peekable();
    for a in sorted {
        while let Some(t) = rest.next_if(|&t| t < a) {
            out.push(NodeId::new(t));
        }
        out.push(NodeId::new(a));
    }
    out.extend(rest.map(NodeId::new));
}
