//! The nodes and proxies memories: the node and proxy counts, and each one's record, read one at
//! a time or, for local nodes, a line of eight at a time for batches. A proxy's record sits at its
//! ordinal in the proxies memory (see `crate::NodeId::proxy`), laid out as local nodes' are.
//!
//! # Nodes memory
//!
//! ```text
//! ---------------------------------------- <- Address 0
//! Magic "LGN"                     ↕ 3 bytes
//! ----------------------------------------
//! Layout version                  ↕ 1 byte
//! ----------------------------------------
//! Node count = N                  ↕ 4 bytes
//! ---------------------------------------- <- Address 8 (AT_WIDTHS)
//! Width table root                ↕ 7 bytes   (a value plane root, see `edge::widths`)
//! ---------------------------------------- <- Address 15 (AT_LAYOUT)
//! Record layout code              ↕ 1 byte    (0 `Compact`, 1 `Inline`; see `crate::Layout`)
//! ---------------------------------------- <- Address 16 (RECORDS_START)
//! Record of node 0                ↕ the layout's record bytes (see `record`)
//! ----------------------------------------
//! ...
//! ----------------------------------------
//! Record of node N - 1            ↕ the layout's record bytes
//! ----------------------------------------
//! Unallocated space
//! ```
//!
//! # Proxies memory
//!
//! Left empty, with no header, until the first proxy is added: a graph without proxies takes no
//! space for them.
//!
//! ```text
//! ---------------------------------------- <- Address 0
//! Magic "LGP"                     ↕ 3 bytes
//! ----------------------------------------
//! Layout version                  ↕ 1 byte
//! ----------------------------------------
//! Proxy count = P                 ↕ 4 bytes
//! ----------------------------------------
//! Reserved space                  ↕ 8 bytes
//! ---------------------------------------- <- Address 16 (RECORDS_START)
//! Record of proxy 0               ↕ the nodes memory's layout's record bytes
//! ----------------------------------------
//! ...
//! ----------------------------------------
//! Record of proxy P - 1           ↕ the nodes memory's layout's record bytes
//! ----------------------------------------
//! Unallocated space
//! ```

use crate::bucket::values::{Plane, ROOT_BYTES};
use crate::id::NodeId;
use crate::node::layout::{Layout, RecordLayout};
use crate::node::record::{COMPACT_BYTES, RECORD_BYTES, Record, record_bytes};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, Region, WriteError};
use crate::store::units::ByteOffset;
use core::marker::PhantomData;

/// The nodes memory's magic: "lara graph nodes".
pub(crate) const MAGIC: [u8; 3] = *b"LGN";
/// The proxies memory's magic: "lara graph proxies".
pub(crate) const PROXIES_MAGIC: [u8; 3] = *b"LGP";
const AT_COUNT: u64 = 4;
const AT_WIDTHS: u64 = 8;
const AT_LAYOUT: u64 = 15;
const RECORDS_START: u64 = 16;
// The width table root (seven bytes) ends where the layout byte starts, which ends where the
// records start.
const _: () =
    assert!(ROOT_BYTES == 7 && AT_WIDTHS + 7 == AT_LAYOUT && AT_LAYOUT + 1 == RECORDS_START);

/// Eight node records, read at once: 64 bytes in the compact layout.
const RECORDS_PER_LINE: u32 = 8;
/// A line of the widest records, which a narrower line fills the front of.
const LINE_BYTES: usize = RECORD_BYTES * 8;
/// A line of compact records.
const COMPACT_LINE_BYTES: usize = COMPACT_BYTES * 8;

/// The nodes and proxies memories, with both counts mirrored.
pub(crate) struct NodeStore<M: Memory, P: Memory, L: Layout> {
    memory: M,
    count: u32,
    /// `None` for a graph given no proxies memory: it holds no proxy.
    proxies: Option<P>,
    proxy_count: u32,
    /// The layout version a first proxy's header is written with.
    version: u8,
    /// How the records hold their nodes' label buckets.
    layout: PhantomData<L>,
}

impl<M: Memory, P: Memory, L: Layout> NodeStore<M, P, L> {
    /// Formats `memory` as a store of `L`'s records with no nodes and no width table, and
    /// `proxies` as holding no proxy, overwriting whatever they held. An empty proxies memory
    /// stays empty.
    pub(crate) fn format(memory: M, proxies: Option<P>, version: u8) -> Result<Self, WriteError> {
        let region = Region::new(&memory);
        let [m0, m1, m2] = MAGIC;
        region.write(ByteOffset::new(0), &[m0, m1, m2, version])?;
        region.overwrite(ByteOffset::new(AT_COUNT), &0u32.to_le_bytes());
        region.overwrite(ByteOffset::new(AT_WIDTHS), &Plane::Empty.encode());
        region.overwrite(ByteOffset::new(AT_LAYOUT), &[L::LAYOUT.code()]);
        if let Some(proxies) = proxies.as_ref().filter(|p| p.size() > 0) {
            write_proxies_header(proxies, version)?;
        }
        Ok(Self::open(memory, proxies, version))
    }

    /// Checks that `memory`, its header checked, holds `L`'s records; else the layout code it
    /// holds.
    pub(crate) fn check_layout(memory: &M) -> Result<(), u8> {
        let [code] = Region::new(memory).read_array(ByteOffset::new(AT_LAYOUT));
        if code == L::LAYOUT.code() {
            Ok(())
        } else {
            Err(code)
        }
    }

    /// The store `memory` and `proxies` hold, `L`'s records; their headers were checked (an
    /// empty proxies memory holds no proxy).
    pub(crate) fn open(memory: M, proxies: Option<P>, version: u8) -> Self {
        Self {
            count: count_in(&memory),
            proxy_count: proxies.as_ref().map_or(0, count_in),
            memory,
            proxies,
            version,
            layout: PhantomData,
        }
    }

    /// The nodes memory and the proxies memory back.
    pub(crate) fn into_memories(self) -> (M, Option<P>) {
        (self.memory, self.proxies)
    }

    /// Number of local nodes; ids are `0..count`.
    pub(crate) const fn count(&self) -> u32 {
        self.count
    }

    /// Number of proxies; ids are `NodeId::proxy(0..proxy_count)`.
    pub(crate) const fn proxy_count(&self) -> u32 {
        self.proxy_count
    }

    /// Whether `v` was added, as a local node or a proxy.
    pub(crate) const fn contains(&self, v: NodeId) -> bool {
        let index = v.index();
        if index < NodeId::FIRST_PROXY {
            index < self.count
        } else {
            index - NodeId::FIRST_PROXY < self.proxy_count
        }
    }

    /// Reads the line of eight local records from `base` into the front of `line`, when the
    /// store holds all eight.
    ///
    /// Into the batch's buffer, a fixed width per layout: returning a zeroed line of the widest
    /// records cost a batch of node states on the IC more than twice the instructions.
    fn read_line(&self, base: u32, line: &mut [u8; LINE_BYTES]) -> Option<()> {
        (self.count.saturating_sub(base) >= RECORDS_PER_LINE).then(|| {
            let region = Region::new(&self.memory);
            let at = record_at(L::LAYOUT, base);
            match L::LAYOUT {
                RecordLayout::Compact => {
                    if let Some(front) = line.first_chunk_mut::<COMPACT_LINE_BYTES>() {
                        region.read(at, front);
                    }
                }
                RecordLayout::Inline => region.read(at, line),
            }
        })
    }

    /// The record at `index` of `memory`, at the front of the widest record's bytes.
    #[inline]
    ///
    /// Each layout reads a fixed width, so the copy compiles inline: a read of the layout's width
    /// as a length called `memcpy` and cost the compact layout's lookups about 13 % more
    /// instructions.
    fn read_record<R: Memory>(memory: &R, index: u32) -> [u8; RECORD_BYTES] {
        let region = Region::new(memory);
        let at = record_at(L::LAYOUT, index);
        match L::LAYOUT {
            RecordLayout::Compact => {
                let mut bytes = [0; RECORD_BYTES];
                if let Some(front) = bytes.first_chunk_mut::<COMPACT_BYTES>() {
                    *front = region.read_array(at);
                }
                bytes
            }
            RecordLayout::Inline => region.read_array(at),
        }
    }

    /// The proxies memory, given since `v`, a known proxy, was added.
    fn proxies(&self) -> &P {
        self.proxies
            .as_ref()
            .unwrap_or_else(|| corrupt("a proxy without a proxies memory"))
    }

    /// Hints that `v`'s record will be read soon; nothing for a proxy, whose record is rare.
    pub(crate) fn prefetch_record(&self, v: NodeId) {
        let index = v.index();
        if index < NodeId::FIRST_PROXY {
            Region::new(&self.memory).prefetch(record_at(L::LAYOUT, index));
        }
    }

    /// A known node's record, undecoded. A proxy's is read out of line, so that a local node's
    /// read stays small enough to inline: with both reads here, finding a bucket cost about 20
    /// instructions more (`degree_1024`).
    pub(crate) fn record_bytes(&self, v: NodeId) -> [u8; RECORD_BYTES] {
        let index = v.index();
        if index < NodeId::FIRST_PROXY {
            Self::read_record(&self.memory, index)
        } else {
            self.proxy_record_bytes(index - NodeId::FIRST_PROXY)
        }
    }

    /// The record of the proxy `ordinal`; a zero record without a proxies memory, which has no
    /// proxy to ask for.
    #[cold]
    #[inline(never)]
    fn proxy_record_bytes(&self, ordinal: u32) -> [u8; RECORD_BYTES] {
        self.proxies.as_ref().map_or([0; RECORD_BYTES], |proxies| {
            Self::read_record(proxies, ordinal)
        })
    }

    /// Rewrites an existing node's record. Cannot fail.
    pub(crate) fn write(&self, v: NodeId, record: Record<L>) {
        let index = v.index();
        let encoded = record.encode();
        let bytes = encoded
            .get(..record_bytes(L::LAYOUT))
            .unwrap_or_else(|| corrupt("record layout"));
        match &self.proxies {
            _ if index < NodeId::FIRST_PROXY => {
                Region::new(&self.memory).overwrite(record_at(L::LAYOUT, index), bytes);
            }
            Some(proxies) => {
                Region::new(proxies)
                    .overwrite(record_at(L::LAYOUT, index - NodeId::FIRST_PROXY), bytes);
            }
            // No proxy is known without a proxies memory.
            None => {}
        }
    }

    /// The first byte of an existing node's record: its list's shape and its state.
    pub(crate) fn first_byte(&self, v: NodeId) -> u8 {
        let index = v.index();
        let [byte] = if index < NodeId::FIRST_PROXY {
            Region::new(&self.memory).read_array(record_at(L::LAYOUT, index))
        } else {
            Region::new(self.proxies())
                .read_array(record_at(L::LAYOUT, index - NodeId::FIRST_PROXY))
        };
        byte
    }

    /// Rewrites `bytes` of an existing node's record, `at` bytes into it: a listed descriptor the
    /// record holds ([`crate::node::label_bucket_list::listed_in_record`]). Cannot fail.
    pub(crate) fn write_part(&self, v: NodeId, at: usize, bytes: &[u8]) {
        if at + bytes.len() > record_bytes(L::LAYOUT) {
            corrupt("a write past a record");
        }
        let index = v.index();
        let step = u64::try_from(at).unwrap_or_else(|_| corrupt("a record's part"));
        let within = |index| ByteOffset::new(record_at(L::LAYOUT, index).get() + step);
        match &self.proxies {
            _ if index < NodeId::FIRST_PROXY => {
                Region::new(&self.memory).overwrite(within(index), bytes);
            }
            Some(proxies) => {
                Region::new(proxies).overwrite(within(index - NodeId::FIRST_PROXY), bytes);
            }
            // No proxy is known without a proxies memory.
            None => {}
        }
    }

    /// Whether the store was given a proxies memory, so that proxies can be added.
    pub(crate) const fn has_proxies_memory(&self) -> bool {
        self.proxies.is_some()
    }

    /// Rewrites the records of nodes `0..records.len()`, all known, a line at a time: a bulk
    /// load's. Cannot fail.
    pub(crate) fn write_all(&self, records: &[[u8; RECORD_BYTES]]) {
        let region = Region::new(&self.memory);
        let width = record_bytes(L::LAYOUT);
        for (line, at) in records.chunks(8).zip((0u32..).step_by(8)) {
            let mut bytes = [0u8; LINE_BYTES];
            for (to, record) in bytes.chunks_mut(width).zip(line) {
                to.copy_from_slice(record.get(..width).unwrap_or(&[]));
            }
            region.overwrite(
                record_at(L::LAYOUT, at),
                bytes.get(..line.len() * width).unwrap_or(&[]),
            );
        }
    }

    /// Adds new nodes until there are `next`, each with [`Record::new`]. On error none is visible.
    #[inline]
    pub(crate) fn extend(&mut self, next: u32) -> Result<(), WriteError> {
        extend_records::<M, L>(&self.memory, self.count, next)?;
        self.set_count(next);
        Ok(())
    }

    /// Adds new proxies until there are `next`, each with [`Record::new`], writing the proxies
    /// memory's header first if this is the first. On error none is visible.
    /// The store has a proxies memory ([`Self::has_proxies_memory`]).
    pub(crate) fn extend_proxies(&mut self, next: u32) -> Result<(), WriteError> {
        let proxies = self.proxies();
        if proxies.size() == 0 {
            write_proxies_header(proxies, self.version)?;
        }
        extend_records::<P, L>(proxies, self.proxy_count, next)?;
        Region::new(proxies).overwrite(ByteOffset::new(AT_COUNT), &next.to_le_bytes());
        self.proxy_count = next;
        Ok(())
    }

    /// The root of the label width table's value plane.
    pub(crate) fn widths_root(&self) -> Plane {
        Plane::decode(Region::new(&self.memory).read_array(ByteOffset::new(AT_WIDTHS)))
    }

    /// Points the header at the label width table's new root.
    pub(crate) fn set_widths_root(&self, root: Plane) {
        Region::new(&self.memory).overwrite(ByteOffset::new(AT_WIDTHS), &root.encode());
    }

    fn set_count(&mut self, count: u32) {
        Region::new(&self.memory).overwrite(ByteOffset::new(AT_COUNT), &count.to_le_bytes());
        self.count = count;
    }
}

/// The count a nodes or proxies memory holds; none in an empty one.
fn count_in<M: Memory>(memory: &M) -> u32 {
    if memory.size() == 0 {
        return 0;
    }
    u32::from_le_bytes(Region::new(memory).read_array(ByteOffset::new(AT_COUNT)))
}

/// Writes an empty proxies memory's header: no proxy yet.
fn write_proxies_header<M: Memory>(proxies: &M, version: u8) -> Result<(), WriteError> {
    let region = Region::new(proxies);
    let [m0, m1, m2] = PROXIES_MAGIC;
    region.write(ByteOffset::new(0), &[m0, m1, m2, version])?;
    region.write(ByteOffset::new(AT_COUNT), &0u32.to_le_bytes())
}

/// Writes [`Record::new`] for records `first..next` of `memory`, records of layout `L`, a line
/// of eight at a time.
#[inline]
fn extend_records<M: Memory, L: Layout>(
    memory: &M,
    first: u32,
    next: u32,
) -> Result<(), WriteError> {
    let region = Region::new(memory);
    let layout = L::LAYOUT;
    let width = record_bytes(layout);
    let new = Record::<L>::new().encode();
    if next == first + 1 {
        return region.write(record_at(layout, first), new.get(..width).unwrap_or(&[]));
    }
    region.reserve(record_at(layout, next))?;
    // A line of this layout's width only: filling the widest layout's line cost a batch of new
    // `Compact` nodes about 8 % of its instructions on the IC.
    let mut line = [0u8; LINE_BYTES];
    let record = new.get(..width).unwrap_or(&[]);
    for slot in line
        .chunks_exact_mut(width.max(1))
        .take(LINE_BYTES / RECORD_BYTES)
    {
        slot.copy_from_slice(record);
    }
    let mut index = first;
    while index < next {
        let count = (next - index).min(RECORDS_PER_LINE);
        let len = usize::try_from(count).unwrap_or(0) * width;
        region.overwrite(record_at(layout, index), line.get(..len).unwrap_or(&[]));
        index += count;
    }
    Ok(())
}

/// Where record `index` of `layout` starts, and so where the records before it end.
fn record_at(layout: RecordLayout, index: u32) -> ByteOffset {
    let width = u64::try_from(record_bytes(layout)).unwrap_or_else(|_| corrupt("record width"));
    ByteOffset::new(RECORDS_START + u64::from(index) * width)
}

/// A batch read's line of node records. Local to one call, so no invalidation is needed.
pub(crate) struct RecordLines {
    base: u32,
    bytes: [u8; LINE_BYTES],
}

impl Default for RecordLines {
    fn default() -> Self {
        Self {
            base: u32::MAX,
            bytes: [0; LINE_BYTES],
        }
    }
}

impl RecordLines {
    /// `v`'s record's bytes, reading one line per eight dense ids: a whole record or the
    /// state alone decodes from them. `v` is known. Always inlined: a batch's per-node loop is
    /// little more than this, and left a call it cost those loops 8-13 %.
    #[expect(clippy::inline_always, reason = "measured: see the doc")]
    #[inline(always)]
    pub(crate) fn bytes_of<M: Memory, P: Memory, L: Layout>(
        &mut self,
        nodes: &NodeStore<M, P, L>,
        v: NodeId,
    ) -> [u8; RECORD_BYTES] {
        let base = v.index() / RECORDS_PER_LINE * RECORDS_PER_LINE;
        if base != self.base {
            // A line past the local records (the last partial one, or a proxy's) takes the
            // single-record path: a line read would run past the records the memory holds.
            if nodes.read_line(base, &mut self.bytes).is_none() {
                return nodes.record_bytes(v);
            }
            self.base = base;
        }
        let index = usize::try_from(v.index() - base).unwrap_or_else(|_| corrupt("record offset"));
        line_record(&self.bytes, index, L::LAYOUT)
    }
}

/// Record `index` of a line of `layout`'s records, at the front of the widest record's bytes; a
/// fixed width per layout, so the copy compiles inline.
#[inline]
fn line_record(bytes: &[u8; LINE_BYTES], index: usize, layout: RecordLayout) -> [u8; RECORD_BYTES] {
    let width = record_bytes(layout);
    let rest = bytes.get(index * width..).unwrap_or(&[]);
    match layout {
        RecordLayout::Compact => {
            let mut record = [0; RECORD_BYTES];
            if let (Some(to), Some(from)) = (
                record.first_chunk_mut::<COMPACT_BYTES>(),
                rest.first_chunk::<COMPACT_BYTES>(),
            ) {
                *to = *from;
            }
            record
        }
        RecordLayout::Inline => rest
            .first_chunk::<RECORD_BYTES>()
            .copied()
            .unwrap_or([0; RECORD_BYTES]),
    }
}
