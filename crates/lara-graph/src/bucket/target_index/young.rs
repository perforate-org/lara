//! The young part of a target index: the entries of a paged bucket's latest complete blocks,
//! kept apart from the coded tree until there are enough of them to fold in at once.
//!
//! Each block a hub completes brings its live entries to the index. Coding them into the tree's
//! bit-packed segments one by one cost an insert into a hub most of its instructions (each scans
//! and re-codes a segment), so they go here instead: one plain sorted key per live entry, a
//! block's keys merged in with one pass over the leaves they reach. When the young part grows past
//! half the tree's blocks (or past half its directory), a sweep moves its keys into the tree, one
//! leaf's worth with each block that completes after: in key order, from a cursor in the head.
//! Folding them all at once re-coded the whole tree within one insert, a pause in proportion to
//! the hub's degree (15 ms at 300k edges); a step re-codes only the segments one leaf's keys reach.
//! Should the directory fill all the same, the young part is folded at once.
//!
//! A young part covers the blocks from its `from` block to the bucket's indexed end; the tree
//! covers the blocks below `from`. A sweep moves the keys of the blocks below its `until`, the
//! blocks there when it began: the tree also holds those of them below its cursor. For each
//! target, the tree's blocks thus stay below the young part's, which lookups that go through the
//! tree first and then the young part rely on ([`Side`]). A finished sweep leaves `from` at its
//! `until`.
//!
//! On the IC a read costs far more than searching what it read, so a lookup reads the head with
//! the first leaf entries at once, and searches a long run by probing until a window of it is
//! left, read whole.
//!
//! # Directory
//!
//! Half a page: a young part rarely lists more than a few dozen leaves before a sweep takes them.
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! First block covered (`from`)    ↕ 4 bytes
//! ----------------------------------------
//! Leaf count                      ↕ 2 bytes
//! ----------------------------------------
//! Sweeping (0 or 1)               ↕ 1 byte
//! ----------------------------------------
//! Reserved space                  ↕ 1 byte
//! ----------------------------------------
//! Lowest target held              ↕ 4 bytes
//! ----------------------------------------
//! Highest target held             ↕ 4 bytes
//! ----------------------------------------
//! Sweep: blocks it moves (`until`) ↕ 4 bytes
//! ----------------------------------------
//! Sweep: cursor key               ↕ 8 bytes
//! ----------------------------------------
//! Reserved space                  ↕ 4 bytes
//! ---------------------------------------- <- Offset 32
//! Leaf entry 0: first key (8 bytes), page (4), key count (2), reserved (2)
//! ...
//! Leaf entry 125
//! ----------------------------------------
//! ```
//!
//! The target bounds only widen (a removal leaves them), so a target outside them has no key here:
//! a lookup for one reads the head alone.
//!
//! A leaf's first key in the directory is a lower bound of its keys and above every key of the
//! leaf before it: routing sends a key to the last leaf whose first key is at or below it.
//!
//! # Leaf page
//!
//! Sorted keys, eight bytes each (target in the high half, block in the low), as many as its
//! directory entry counts; a live entry to a target in a block is one key, so parallel edges in a
//! block repeat theirs.

mod lookup;
mod write;

pub(crate) use lookup::{last_block, nth, rank, visit_blocks};
pub(crate) use write::{add, pages_to_add, remove, swept};

use super::Change;
#[cfg(test)]
use super::Posting;
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{ByteClass, Extent, PageId, PageStore, Pages};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
use core::mem::MaybeUninit;
use core::num::NonZeroU32;

const HEAD_BYTES: usize = 32;
const ENTRY_BYTES: usize = 16;
const KEY_BYTES: usize = 8;
/// Bytes of a directory.
const DIRECTORY_BYTES: usize = PAGE_BYTES / 2;
/// The class directories are allocated in.
const DIRECTORY_CLASS: ByteClass = ByteClass::HALF_PAGE;
/// Leaves a directory lists.
const MOST_LEAVES: usize = (DIRECTORY_BYTES - HEAD_BYTES) / ENTRY_BYTES;
/// A page: the size of an index leaf.
const PAGE_BYTES: usize = super::leaf::LEAF_BYTES;
/// Keys a leaf page holds.
const LEAF_KEYS: usize = crate::store::scale::Scale::pick(16, PAGE_BYTES / KEY_BYTES);
/// Keys a leaf is cut to when it overflows, leaving room for the blocks that follow.
const SPLIT_KEYS: usize = LEAF_KEYS * 3 / 4;

/// A young part: its directory, the half of a page it is in, as `page × 2 + half`, kept one above
/// so that `Option<Young>` takes four bytes and a header's zero means none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Young(NonZeroU32);

impl Young {
    /// The young part whose directory is `directory`, an extent of [`DIRECTORY_CLASS`].
    fn of(directory: Extent) -> Self {
        let half = u32::from(directory.index_in_page());
        let above = directory
            .page()
            .get()
            .checked_mul(2)
            .and_then(|halves| halves.checked_add(half + 1))
            .and_then(NonZeroU32::new);
        Self(above.unwrap_or_else(|| corrupt("a young index directory past the address space")))
    }

    /// The directory's extent.
    fn directory(self) -> Extent {
        let halves = self.0.get() - 1;
        let half = u16::try_from(halves % 2).unwrap_or(0);
        Extent::new(PageId::new(halves / 2), half, DIRECTORY_CLASS)
    }

    /// Where the directory starts.
    fn start(self) -> ByteOffset {
        self.directory().offset()
    }

    /// The young part a header records as `raw` ([`Self::raw`]), zero for none.
    pub(crate) fn from_raw(raw: u32) -> Option<Self> {
        NonZeroU32::new(raw).map(Self)
    }

    /// What a header records for this young part: never zero.
    pub(crate) const fn raw(self) -> u32 {
        self.0.get()
    }
}

/// What [`remove`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Removed {
    /// The entry was taken out.
    Taken,
    /// The entry's block is below the young part's: the tree holds it.
    Below,
    /// The young part covers the block but holds no such entry.
    Missing,
}

/// A key as a leaf holds it.
fn key_of(target: u32, block: u32) -> u64 {
    (u64::from(target) << 32) | u64::from(block)
}

/// A key's target and block.
fn parts(key: u64) -> (u32, u32) {
    let [b0, b1, b2, b3, t0, t1, t2, t3] = key.to_le_bytes();
    (
        u32::from_le_bytes([t0, t1, t2, t3]),
        u32::from_le_bytes([b0, b1, b2, b3]),
    )
}

/// One leaf as the directory lists it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Leaf {
    first: u64,
    page: PageId,
    keys: usize,
}

impl Leaf {
    fn decode(bytes: [u8; ENTRY_BYTES]) -> Self {
        let [k0, k1, k2, k3, k4, k5, k6, k7, p0, p1, p2, p3, c0, c1, ..] = bytes;
        Self {
            first: u64::from_le_bytes([k0, k1, k2, k3, k4, k5, k6, k7]),
            page: PageId::new(u32::from_le_bytes([p0, p1, p2, p3])),
            keys: usize::from(u16::from_le_bytes([c0, c1])),
        }
    }

    fn encode(self) -> [u8; ENTRY_BYTES] {
        let [k0, k1, k2, k3, k4, k5, k6, k7] = self.first.to_le_bytes();
        let [p0, p1, p2, p3] = self.page.get().to_le_bytes();
        let [c0, c1] = u16::try_from(self.keys)
            .unwrap_or_else(|_| corrupt("young leaf keys"))
            .to_le_bytes();
        [k0, k1, k2, k3, k4, k5, k6, k7, p0, p1, p2, p3, c0, c1, 0, 0]
    }
}

fn offset(base: ByteOffset, within: usize) -> ByteOffset {
    base.advance(u64::try_from(within).unwrap_or(u64::MAX))
        .unwrap_or_else(|_| corrupt("a young index offset"))
}

/// A directory as read: its head and its leaves' entries.
struct Directory<'b> {
    head: Head,
    entries: &'b [[u8; ENTRY_BYTES]],
}

impl Directory<'_> {
    fn leaves(&self) -> usize {
        self.entries.len()
    }

    fn leaf(&self, i: usize) -> Leaf {
        Leaf::decode(
            self.entries
                .get(i)
                .copied()
                .unwrap_or_else(|| corrupt("a young leaf")),
        )
    }

    fn first(&self, i: usize) -> u64 {
        self.leaf(i).first
    }

    /// The first leaf that can hold a key: the last whose first key is below it, or the first.
    fn route_before(&self, key: u64) -> usize {
        self.entries
            .partition_point(|&e| Leaf::decode(e).first < key)
            .saturating_sub(1)
    }

    /// The leaf a key is routed to: the last whose first key is at or below it, or the first.
    fn route(&self, key: u64) -> usize {
        self.entries
            .partition_point(|&e| Leaf::decode(e).first <= key)
            .saturating_sub(1)
    }
}

/// A directory's head.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Head {
    /// The first block covered.
    from: u32,
    /// Leaves listed.
    leaves: usize,
    /// The lowest and highest targets ever added: `low > high` while none were.
    low: u32,
    high: u32,
    /// The sweep under way, if any.
    sweep: Option<Sweep>,
}

/// A sweep moving a young part's keys into the tree a leaf at a time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Sweep {
    /// The keys of the blocks below this, there when the sweep began, are the ones it moves.
    until: u32,
    /// Those of them below this key have moved.
    at: u64,
}

/// Which part of an index holds an entry's key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Side {
    Tree,
    Young,
}

impl Head {
    const fn empty(from: u32, leaves: usize) -> Self {
        Self {
            from,
            leaves,
            low: u32::MAX,
            high: 0,
            sweep: None,
        }
    }

    fn decode(bytes: [u8; HEAD_BYTES]) -> Self {
        let words = bytes.as_chunks::<4>().0;
        let word = |i: usize| words.get(i).copied().map_or(0, u32::from_le_bytes);
        let [from, count, low, high, until, at_low, at_high] = core::array::from_fn(word);
        let [n0, n1, sweeping, _] = count.to_le_bytes();
        Self {
            from,
            leaves: usize::from(u16::from_le_bytes([n0, n1])),
            low,
            high,
            sweep: (sweeping != 0).then(|| Sweep {
                until,
                at: (u64::from(at_high) << 32) | u64::from(at_low),
            }),
        }
    }

    fn encode(self) -> [u8; HEAD_BYTES] {
        let [n0, n1] = u16::try_from(self.leaves)
            .unwrap_or_else(|_| corrupt("young leaves"))
            .to_le_bytes();
        let (sweeping, Sweep { until, at }) = match self.sweep {
            Some(sweep) => (1, sweep),
            None => (0, Sweep { until: 0, at: 0 }),
        };
        let [a0, a1, a2, a3, a4, a5, a6, a7] = at.to_le_bytes();
        let words = [
            self.from,
            u32::from_le_bytes([n0, n1, sweeping, 0]),
            self.low,
            self.high,
            until,
            u32::from_le_bytes([a0, a1, a2, a3]),
            u32::from_le_bytes([a4, a5, a6, a7]),
        ];
        let mut out = [0; HEAD_BYTES];
        for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(words) {
            *chunk = word.to_le_bytes();
        }
        out
    }

    /// The sweep under way, as its `until` and cursor (test checks).
    #[cfg(test)]
    fn sweep_bounds(self) -> Option<(u32, u64)> {
        self.sweep.map(|s| (s.until, s.at))
    }

    /// The sweep an append while the bucket fills `block` steps: the one under way, or at a
    /// block's completion one the young part is due for.
    fn sweep_for(self, block: u32, moment: Moment) -> Option<Sweep> {
        match (self.sweep, moment) {
            (Some(sweep), _) => Some(sweep),
            (None, Moment::Completes)
                if due(self.from, block.saturating_add(1)) || self.leaves > MOST_LEAVES / 2 =>
            {
                Some(Sweep {
                    until: block,
                    at: 0,
                })
            }
            (None, Moment::Completes | Moment::Within) => None,
        }
    }

    /// Which part holds `key`: the tree its blocks below `from`, and a sweep's moved keys.
    fn side(self, key: u64) -> Side {
        let block = parts(key).1;
        match self.sweep {
            _ if block < self.from => Side::Tree,
            Some(s) if block < s.until && key < s.at => Side::Tree,
            Some(_) | None => Side::Young,
        }
    }

    /// Whether keys to `target` can be here.
    const fn may_hold(self, target: u32) -> bool {
        self.low <= target && target <= self.high
    }

    /// The head once sorted `keys` are added.
    fn widened(self, keys: &[u64]) -> Self {
        match (keys.first(), keys.last()) {
            (Some(&first), Some(&last)) => Self {
                low: self.low.min(parts(first).0),
                high: self.high.max(parts(last).0),
                ..self
            },
            (None, _) | (_, None) => self,
        }
    }
}

fn head<M: Memory>(view: &Pages<'_, M>, young: Young) -> Head {
    Head::decode(view.read_array(young.start()))
}

fn write_head<M: Memory>(store: &mut PageStore<M>, young: Young, head: Head) {
    store.write(young.start(), &head.encode());
}

fn entry_at(i: usize) -> usize {
    HEAD_BYTES + i * ENTRY_BYTES
}

/// Calls `f` with the directory, read with two reads into a stack buffer that is never zeroed.
fn with_directory<M: Memory, R>(
    view: &Pages<'_, M>,
    young: Young,
    f: impl FnOnce(&Directory<'_>) -> R,
) -> R {
    let head = head(view, young);
    let mut buf = [MaybeUninit::<u8>::uninit(); MOST_LEAVES * ENTRY_BYTES];
    let Some(buf) = buf.get_mut(..head.leaves * ENTRY_BYTES) else {
        corrupt("a young directory past its end");
    };
    let bytes = view.read_uninit(offset(young.start(), entry_at(0)), buf);
    f(&Directory {
        head,
        entries: bytes.as_chunks::<ENTRY_BYTES>().0,
    })
}

/// Calls `f` with the keys of a leaf, read with one read into a stack buffer that is never zeroed.
fn with_keys<M: Memory, R>(
    view: &Pages<'_, M>,
    l: Leaf,
    f: impl FnOnce(&[[u8; KEY_BYTES]]) -> R,
) -> R {
    let mut buf = [MaybeUninit::<u8>::uninit(); LEAF_KEYS * KEY_BYTES];
    let Some(buf) = buf.get_mut(..l.keys * KEY_BYTES) else {
        corrupt("a young leaf past its page");
    };
    let bytes = view.read_uninit(l.page.offset(), buf);
    f(bytes.as_chunks::<KEY_BYTES>().0)
}

/// The keys of a leaf in `range`.
fn keys_in<M: Memory>(view: &Pages<'_, M>, l: Leaf, range: core::ops::Range<usize>) -> Vec<u64> {
    let bytes = view.read(
        offset(l.page.offset(), range.start * KEY_BYTES),
        range.len() * KEY_BYTES,
    );
    bytes
        .as_chunks::<KEY_BYTES>()
        .0
        .iter()
        .map(|&k| u64::from_le_bytes(k))
        .collect()
}

fn write_keys<M: Memory>(store: &mut PageStore<M>, page: PageId, from: usize, keys: &[u64]) {
    let bytes: Vec<u8> = keys.iter().flat_map(|k| k.to_le_bytes()).collect();
    store.write(offset(page.offset(), from * KEY_BYTES), &bytes);
}

/// The first block a young part covers (test checks).
#[cfg(test)]
pub(crate) fn from<M: Memory>(view: &Pages<'_, M>, young: Young) -> u32 {
    head(view, young).from
}

/// Whether a young part covering blocks `from..end` is due to fold into a tree covering the
/// blocks below `from`: past half of them. Against a quarter, power-law inserts cost 7 % fewer
/// instructions and no IC benchmark moved by more than 2 %.
pub(crate) const fn due(from: u32, end: u32) -> bool {
    end.saturating_sub(from).saturating_mul(2) > from
}

/// Which part of an index with this young part holds the entry to `target` in `block`.
pub(crate) fn side<M: Memory>(
    view: &Pages<'_, M>,
    young: Young,
    (target, block): (u32, u32),
) -> Side {
    head(view, young).side(key_of(target, block))
}

/// One step of a sweep: its keys from the cursor up to `stop` (the end when `None`), as changes
/// for the tree.
pub(crate) struct Step {
    sweep: Sweep,
    stop: Option<u64>,
    changes: Vec<Change>,
}

impl Step {
    /// What the step brings into the tree, sorted.
    pub(crate) fn changes(&self) -> &[Change] {
        &self.changes
    }

    /// Whether a key moves in this step.
    fn moves(&self, key: u64) -> bool {
        key >= self.sweep.at
            && self.stop.is_none_or(|stop| key < stop)
            && parts(key).1 < self.sweep.until
    }
}

/// When a sweep step is asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Moment {
    /// An append completes the block: a sweep may begin.
    Completes,
    /// An append within the block: only a sweep under way goes on.
    Within,
}

/// The next step of a sweep for an append into the bucket while it fills `block`: at most
/// `limit` keys (and any further copies of the last), in key order from the cursor; `None` when
/// no sweep is under way, nor begins at a block's completion.
pub(crate) fn step<M: Memory>(
    view: &Pages<'_, M>,
    young: Young,
    (block, moment): (u32, Moment),
    limit: usize,
) -> Option<Step> {
    let sweep = head(view, young).sweep_for(block, moment)?;
    let (changes, stop) = with_directory(view, young, |dir| take(view, dir, sweep, limit));
    Some(Step {
        sweep,
        stop,
        changes,
    })
}

/// The sweep's next keys from its cursor, at most `limit` and any further copies of the last, as
/// changes for the tree, and the first key it leaves (`None` when it leaves none): an entry's
/// key is moved whole, never split between the tree and the young part.
fn take<M: Memory>(
    view: &Pages<'_, M>,
    dir: &Directory<'_>,
    sweep: Sweep,
    limit: usize,
) -> (Vec<Change>, Option<u64>) {
    let mut taken = Taken {
        changes: Vec::new(),
        last: None,
    };
    // From the first leaf that can hold the cursor's key: copies of a key can run over leaves.
    for j in dir.route_before(sweep.at)..dir.leaves() {
        let left = with_keys(view, dir.leaf(j), |keys| {
            keys.iter()
                .map(|&k| u64::from_le_bytes(k))
                .filter(|&k| k >= sweep.at && parts(k).1 < sweep.until)
                .find(|&k| !taken.take(k, limit))
        });
        if left.is_some() {
            return (taken.changes, left);
        }
    }
    (taken.changes, None)
}

/// The keys a sweep step has taken so far.
struct Taken {
    changes: Vec<Change>,
    last: Option<u64>,
}

impl Taken {
    /// Takes `k` while fewer than `limit` keys are taken, or it repeats the last; false, taking
    /// nothing, when the step is full.
    fn take(&mut self, k: u64, limit: usize) -> bool {
        if self.changes.len() >= limit && self.last != Some(k) {
            return false;
        }
        self.changes.push(Change {
            key: parts(k),
            delta: 1,
        });
        self.last = Some(k);
        true
    }
}

/// The sweep under way, as its `until` and cursor (test checks).
#[cfg(test)]
pub(crate) fn sweep<M: Memory>(view: &Pages<'_, M>, young: Young) -> Option<(u32, u64)> {
    head(view, young).sweep_bounds()
}

/// Every key as a change of one, for folding into the tree.
pub(crate) fn changes<M: Memory>(view: &Pages<'_, M>, young: Young) -> Vec<Change> {
    with_directory(view, young, |dir| {
        let mut out = Vec::new();
        for i in 0..dir.leaves() {
            with_keys(view, dir.leaf(i), |keys| {
                out.extend(keys.iter().map(|&k| Change {
                    key: parts(u64::from_le_bytes(k)),
                    delta: 1,
                }));
            });
        }
        out
    })
}

/// The young part's entries as postings, in key order (test checks).
#[cfg(test)]
pub(crate) fn postings<M: Memory>(view: &Pages<'_, M>, young: Young) -> Vec<Posting> {
    let mut out: Vec<Posting> = Vec::new();
    for c in changes(view, young) {
        match out.last_mut() {
            Some(p) if p.key() == c.key => p.count += 1,
            Some(_) | None => out.push(Posting {
                target: c.key.0,
                block: c.key.1,
                count: 1,
            }),
        }
    }
    out
}

/// The pages a young part takes.
pub(crate) fn extents<M: Memory>(view: &Pages<'_, M>, young: Young) -> Vec<Extent> {
    let mut out: Vec<Extent> = with_directory(view, young, |dir| {
        (0..dir.leaves())
            .map(|i| Extent::whole(dir.leaf(i).page))
            .collect()
    });
    out.push(young.directory());
    out
}

/// Releases a young part's pages.
pub(crate) fn release<M: Memory>(store: &mut PageStore<M>, young: Young) {
    for extent in extents(&store.pages(), young) {
        store.release(extent);
    }
}

/// The key of `target`'s entry in `block`, as [`add`] takes keys.
pub(crate) fn key(target: u32, block: u32) -> u64 {
    key_of(target, block)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::memory::VecMemory;
    use alloc::collections::BTreeMap;

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % n
        }
    }

    fn check(store: &PageStore<VecMemory>, young: Young, model: &BTreeMap<(u32, u32), u32>) {
        let view = store.pages();
        let want: Vec<Posting> = model
            .iter()
            .filter(|&(_, &c)| c > 0)
            .map(|(&(target, block), &count)| Posting {
                target,
                block,
                count,
            })
            .collect();
        assert_eq!(postings(&view, young), want);
        for t in 0..40 {
            let blocks: Vec<u32> = want
                .iter()
                .filter(|p| p.target == t)
                .map(|p| p.block)
                .collect();
            let mut seen = Vec::new();
            visit_blocks(&view, young, t, |b| seen.push(b));
            assert_eq!(seen, blocks, "blocks of {t}");
            assert_eq!(last_block(&view, young, t), blocks.last().copied());
            let entries: Vec<u32> = want
                .iter()
                .filter(|p| p.target == t)
                .flat_map(|p| core::iter::repeat_n(p.block, usize::try_from(p.count).unwrap()))
                .collect();
            for (k, &block) in entries.iter().enumerate() {
                let k = u32::try_from(k).unwrap();
                let within = entries[..usize::try_from(k).unwrap()]
                    .iter()
                    .filter(|&&b| b == block)
                    .count();
                assert_eq!(
                    nth(&view, young, t, k),
                    Ok((block, u32::try_from(within).unwrap()))
                );
                let below = entries.iter().filter(|&&b| b < block).count();
                assert_eq!(rank(&view, young, t, block), u32::try_from(below).unwrap());
            }
            let all = u32::try_from(entries.len()).unwrap();
            assert_eq!(nth(&view, young, t, all), Err(all));
        }
    }

    /// Blocks of keys added and single keys removed or added, against a map of counts.
    #[test]
    fn young_parts_follow_a_model() {
        let mut store = PageStore::format(VecMemory::new()).unwrap();
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut model: BTreeMap<(u32, u32), u32> = BTreeMap::new();
        let mut young = None;
        for block in 10..60u32 {
            let mut keys: Vec<u64> = (0..12)
                // Every other block crowds a few targets, repeating keys across windows.
                .map(|_| {
                    let spread = if block % 2 == 0 { 40 } else { 3 };
                    key(u32::try_from(rng.below(spread)).unwrap(), block)
                })
                .collect();
            keys.sort_unstable();
            for &k in &keys {
                *model.entry(parts(k)).or_default() += 1;
            }
            store
                .reserve(pages_to_add(&store.pages(), young, &keys).unwrap())
                .unwrap();
            young = Some(add(&mut store, young, 10, &keys).unwrap());
            let y = young.unwrap();
            for _ in 0..4 {
                let live: Vec<(u32, u32)> = model
                    .iter()
                    .filter(|&(_, &c)| c > 0)
                    .map(|(&k, _)| k)
                    .collect();
                let pick =
                    live[usize::try_from(rng.below(u64::try_from(live.len()).unwrap())).unwrap()];
                assert_eq!(
                    remove(&mut store, y, pick),
                    Removed::Taken,
                    "remove {pick:?}"
                );
                *model.get_mut(&pick).unwrap() -= 1;
            }
            let t = u32::try_from(rng.below(40)).unwrap();
            let b = 10 + u32::try_from(rng.below(u64::from(block - 9))).unwrap();
            young = Some(add(&mut store, young, 10, &[key(t, b)]).unwrap());
            *model.entry((t, b)).or_default() += 1;
            check(&store, young.unwrap(), &model);
        }
    }
}
