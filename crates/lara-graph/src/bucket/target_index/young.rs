//! The young part of a target index: the entries of a paged bucket's latest complete blocks,
//! kept apart from the coded tree until there are enough of them to fold in at once.
//!
//! Each block a hub completes brings its live entries to the index. Coding them into the tree's
//! bit-packed segments one by one cost an insert into a hub most of its instructions (each scans
//! and re-codes a segment), so they go here instead: one plain sorted key per live entry, a
//! block's keys merged in with one pass over the leaves they reach. When the young part grows past
//! a quarter of the tree's blocks (or its directory fills), it is folded into the tree in one
//! batch, which re-codes each segment once for all the keys it takes.
//!
//! A young part covers the blocks from its `from` block to the bucket's indexed end; the tree
//! covers the blocks below `from`.
//!
//! On the IC a read costs far more than searching what it read, so a lookup reads the head with
//! the first leaf entries at once, and searches a long run by probing until a window of it is
//! left, read whole.
//!
//! # Directory page
//!
//! ```text
//! ---------------------------------------- <- Offset 0
//! First block covered (`from`)    ↕ 4 bytes
//! ----------------------------------------
//! Leaf count                      ↕ 2 bytes
//! ----------------------------------------
//! Reserved space                  ↕ 2 bytes
//! ----------------------------------------
//! Lowest target held              ↕ 4 bytes
//! ----------------------------------------
//! Highest target held             ↕ 4 bytes
//! ---------------------------------------- <- Offset 16
//! Leaf entry 0: first key (8 bytes), page (4), key count (2), reserved (2)
//! ...
//! Leaf entry 254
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

use super::Change;
#[cfg(test)]
use super::Posting;
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Extent, PageId, PageStore, Pages};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
use core::mem::MaybeUninit;
use core::num::NonZeroU32;

const HEAD_BYTES: usize = 16;
const ENTRY_BYTES: usize = 16;
const KEY_BYTES: usize = 8;
/// Leaves a directory page lists.
const MOST_LEAVES: usize = (PAGE_BYTES - HEAD_BYTES) / ENTRY_BYTES;
/// A page: the size of an index leaf.
const PAGE_BYTES: usize = super::leaf::LEAF_BYTES;
/// Keys a leaf page holds.
const LEAF_KEYS: usize = crate::store::scale::Scale::pick(16, PAGE_BYTES / KEY_BYTES);
/// Keys a leaf is cut to when it overflows, leaving room for the blocks that follow.
const SPLIT_KEYS: usize = LEAF_KEYS * 3 / 4;

/// A young part: its directory page, kept one above its number so that `Option<Young>` takes
/// four bytes and a header's zero means none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Young(NonZeroU32);

impl Young {
    /// The young part whose directory is `page`.
    pub(crate) fn at(page: PageId) -> Self {
        let above = page.get().checked_add(1).and_then(NonZeroU32::new);
        Self(above.unwrap_or_else(|| corrupt("a young index page past the address space")))
    }

    pub(crate) const fn page(self) -> PageId {
        PageId::new(self.0.get() - 1)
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

fn offset(page: PageId, within: usize) -> ByteOffset {
    page.offset()
        .advance(u64::try_from(within).unwrap_or(u64::MAX))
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
}

impl Head {
    const fn empty(from: u32, leaves: usize) -> Self {
        Self {
            from,
            leaves,
            low: u32::MAX,
            high: 0,
        }
    }

    fn decode(bytes: [u8; HEAD_BYTES]) -> Self {
        let [f0, f1, f2, f3, n0, n1, _, _, l0, l1, l2, l3, h0, h1, h2, h3] = bytes;
        Self {
            from: u32::from_le_bytes([f0, f1, f2, f3]),
            leaves: usize::from(u16::from_le_bytes([n0, n1])),
            low: u32::from_le_bytes([l0, l1, l2, l3]),
            high: u32::from_le_bytes([h0, h1, h2, h3]),
        }
    }

    fn encode(self) -> [u8; HEAD_BYTES] {
        let [f0, f1, f2, f3] = self.from.to_le_bytes();
        let [n0, n1] = u16::try_from(self.leaves)
            .unwrap_or_else(|_| corrupt("young leaves"))
            .to_le_bytes();
        let [l0, l1, l2, l3] = self.low.to_le_bytes();
        let [h0, h1, h2, h3] = self.high.to_le_bytes();
        [f0, f1, f2, f3, n0, n1, 0, 0, l0, l1, l2, l3, h0, h1, h2, h3]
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
    Head::decode(view.read_array(young.page().offset()))
}

fn write_head<M: Memory>(store: &mut PageStore<M>, young: Young, head: Head) {
    store.write(young.page().offset(), &head.encode());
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
        corrupt("a young directory past its page");
    };
    let bytes = view.read_uninit(offset(young.page(), entry_at(0)), buf);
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
        offset(l.page, range.start * KEY_BYTES),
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
    store.write(offset(page, from * KEY_BYTES), &bytes);
}

/// The first block a young part covers.
pub(crate) fn from<M: Memory>(view: &Pages<'_, M>, young: Young) -> u32 {
    head(view, young).from
}

/// Whether a young part covering blocks `from..end` is due to fold into a tree covering the
/// blocks below `from`: past a quarter of them.
pub(crate) const fn due(from: u32, end: u32) -> bool {
    end.saturating_sub(from).saturating_mul(4) > from
}

/// What adding sorted `keys` takes: the pages for it, or `None` when the directory has no room
/// and the young part must fold instead.
pub(crate) fn pages_to_add<M: Memory>(
    view: &Pages<'_, M>,
    young: Option<Young>,
    keys: &[u64],
) -> Option<u32> {
    let Some(young) = young else {
        let leaves = keys.len().div_ceil(SPLIT_KEYS).max(1);
        return u32::try_from(1 + leaves).ok();
    };
    with_directory(view, young, |dir| {
        let mut extra = 0usize;
        for (i, mine) in groups(dir, keys) {
            let total = dir.leaf(i).keys + mine.len();
            if total > LEAF_KEYS {
                extra += total.div_ceil(SPLIT_KEYS) - 1;
            }
        }
        if dir.leaves() + extra > MOST_LEAVES {
            return None;
        }
        u32::try_from(extra).ok()
    })
}

/// Sorted `keys` split by the leaf each is routed to.
fn groups<'k>(dir: &Directory<'_>, keys: &'k [u64]) -> Vec<(usize, &'k [u64])> {
    let mut out = Vec::new();
    let mut rest = keys;
    while let Some(&k) = rest.first() {
        let i = dir.route(k);
        let split = if i + 1 < dir.leaves() {
            let bound = dir.first(i + 1);
            rest.partition_point(|&x| x < bound)
        } else {
            rest.len()
        };
        let (mine, later) = rest.split_at(split.max(1));
        out.push((i, mine));
        rest = later;
    }
    out
}

/// Adds sorted `keys`, the entries of blocks from `from` on, to `young` (a new young part covering
/// from `from` when none). Within the pages [`pages_to_add`] counted.
pub(crate) fn add<M: Memory>(
    store: &mut PageStore<M>,
    young: Option<Young>,
    from: u32,
    keys: &[u64],
) -> Result<Young, WriteError> {
    if let (Some(young), &[key]) = (young, keys)
        && add_one(store, young, key)
    {
        return Ok(young);
    }
    let young = if let Some(young) = young {
        young
    } else {
        let young = Young::at(store.allocate(ByteClass::PAGE)?.page());
        let first = store.allocate(ByteClass::PAGE)?.page();
        let entry = Leaf {
            first: keys.first().copied().unwrap_or(0),
            page: first,
            keys: 0,
        };
        store.write(offset(young.page(), entry_at(0)), &entry.encode());
        write_head(store, young, Head::empty(from, 1));
        young
    };
    let (head, mut directory, groups) = with_directory(&store.pages(), young, |dir| {
        let directory: Vec<Leaf> = (0..dir.leaves()).map(|i| dir.leaf(i)).collect();
        let groups: Vec<(usize, Vec<u64>)> = groups(dir, keys)
            .into_iter()
            .map(|(i, mine)| (i, mine.to_vec()))
            .collect();
        (dir.head, directory, groups)
    });
    // The first directory entry changed: those from it on are rewritten.
    let mut changed = directory.len();
    // From the last leaf back, so that a split's new leaves do not shift the ones still to come.
    for (i, mine) in groups.into_iter().rev() {
        let Some(&l) = directory.get(i) else {
            corrupt("a young leaf");
        };
        changed = changed.min(i);
        let first_new = mine.first().copied().unwrap_or(u64::MAX);
        let first = first_new.min(l.first);
        // Keys up to the first new one stay where they are: only the rest is read and rewritten.
        let unchanged = Run::keys(l).partition(&store.pages(), |k| k <= first_new);
        let tail = keys_in(&store.pages(), l, unchanged..l.keys);
        let merged = merge(&tail, &mine);
        if unchanged + merged.len() <= LEAF_KEYS {
            write_keys(store, l.page, unchanged, &merged);
            if let Some(slot) = directory.get_mut(i) {
                *slot = Leaf {
                    first,
                    keys: unchanged + merged.len(),
                    ..l
                };
            }
            continue;
        }
        let mut whole = keys_in(&store.pages(), l, 0..unchanged);
        whole.extend(merged);
        let parts = whole.len().div_ceil(SPLIT_KEYS);
        let per = whole.len().div_ceil(parts);
        let mut fresh = Vec::with_capacity(parts);
        for (n, chunk) in whole.chunks(per).enumerate() {
            let page = if n == 0 {
                l.page
            } else {
                store.allocate(ByteClass::PAGE)?.page()
            };
            write_keys(store, page, 0, chunk);
            fresh.push(Leaf {
                first: if n == 0 {
                    first
                } else {
                    chunk.first().copied().unwrap_or(0)
                },
                page,
                keys: chunk.len(),
            });
        }
        directory.splice(i..=i, fresh);
    }
    if directory.len() > MOST_LEAVES {
        corrupt("a young directory past its page");
    }
    let bytes: Vec<u8> = directory
        .get(changed..)
        .unwrap_or(&[])
        .iter()
        .flat_map(|&l| l.encode())
        .collect();
    store.write(offset(young.page(), entry_at(changed)), &bytes);
    let widened = Head {
        leaves: directory.len(),
        ..head.widened(keys)
    };
    if widened != head {
        write_head(store, young, widened);
    }
    Ok(young)
}

/// Adds one key in place, moving up the keys after it in its leaf; false, changing nothing, when
/// the leaf is full.
fn add_one<M: Memory>(store: &mut PageStore<M>, young: Young, key: u64) -> bool {
    let found = {
        let view = store.pages();
        with_top(
            &view,
            young,
            |_| None,
            |leaves| {
                let i = leaves.route_below(&view, key);
                let l = leaves.get(&view, i);
                (l.keys < LEAF_KEYS).then(|| {
                    let at = Run::keys(l).partition(&view, |k| k <= key);
                    (leaves.head, i, l, at)
                })
            },
        )
    };
    let Some((head, i, l, at)) = found else {
        return false;
    };
    let mut buf = [MaybeUninit::<u8>::uninit(); LEAF_KEYS * KEY_BYTES];
    let Some(buf) = buf.get_mut(..(l.keys - at) * KEY_BYTES) else {
        corrupt("a young leaf past its page");
    };
    let later = store
        .pages()
        .read_uninit(offset(l.page, at * KEY_BYTES), buf);
    store.write(offset(l.page, (at + 1) * KEY_BYTES), later);
    store.write(offset(l.page, at * KEY_BYTES), &key.to_le_bytes());
    let grown = Leaf {
        first: l.first.min(key),
        keys: l.keys + 1,
        ..l
    };
    store.write(offset(young.page(), entry_at(i)), &grown.encode());
    let widened = head.widened(&[key]);
    if widened != head {
        write_head(store, young, widened);
    }
    true
}

fn merge(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut a, mut b) = (a.iter().peekable(), b.iter().peekable());
    while let (Some(&&x), Some(&&y)) = (a.peek(), b.peek()) {
        if x <= y {
            out.push(x);
            a.next();
        } else {
            out.push(y);
            b.next();
        }
    }
    out.extend(a);
    out.extend(b);
    out
}

/// Keys a lookup reads in one read: a sorted run is probed one key at a time until no more than
/// this many are left.
const WINDOW: usize = crate::store::scale::Scale::pick(4, 32);

/// A sorted run of keys on a page: `len` of them, `stride` bytes apart from `at` (a key is the
/// first eight bytes of each).
#[derive(Clone, Copy)]
struct Run {
    page: PageId,
    at: usize,
    len: usize,
    stride: usize,
}

impl Run {
    /// A leaf's keys.
    const fn keys(l: Leaf) -> Self {
        Self {
            page: l.page,
            at: 0,
            len: l.keys,
            stride: KEY_BYTES,
        }
    }

    fn key<M: Memory>(self, view: &Pages<'_, M>, i: usize) -> u64 {
        u64::from_le_bytes(view.read_array(offset(self.page, self.at + i * self.stride)))
    }

    /// An index at or below the first key failing `before`, at most a window below it: probed one
    /// key at a time.
    fn narrow<M: Memory>(self, view: &Pages<'_, M>, before: impl Fn(u64) -> bool) -> usize {
        let (mut low, mut high) = (0, self.len);
        while high - low > WINDOW {
            let mid = low + (high - low) / 2;
            if before(self.key(view, mid)) {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        low
    }

    /// Calls `f` with each index from `from` on and its key, a window per read, until it returns
    /// true; the index it stopped at, or the run's length.
    fn scan<M: Memory>(
        self,
        view: &Pages<'_, M>,
        from: usize,
        mut f: impl FnMut(u64) -> bool,
    ) -> usize {
        let mut buf = [MaybeUninit::<u8>::uninit(); WINDOW * ENTRY_BYTES];
        let mut at = from;
        while at < self.len {
            let n = (self.len - at).min(WINDOW);
            let Some(buf) = buf.get_mut(..n * self.stride) else {
                corrupt("a young index stride");
            };
            let bytes = view.read_uninit(offset(self.page, self.at + at * self.stride), buf);
            for (j, chunk) in bytes.chunks_exact(self.stride).enumerate() {
                let key = chunk.first_chunk().copied().map_or(0, u64::from_le_bytes);
                if f(key) {
                    return at + j;
                }
            }
            at += n;
        }
        self.len
    }

    /// Calls `f` with the keys from `from` on, a window per read, until it returns true;
    /// whether it did. A leaf's keys only.
    fn scan_windows<M: Memory>(
        self,
        view: &Pages<'_, M>,
        from: usize,
        mut f: impl FnMut(&[[u8; KEY_BYTES]]) -> bool,
    ) -> bool {
        let mut buf = [MaybeUninit::<u8>::uninit(); WINDOW * KEY_BYTES];
        let mut at = from;
        while at < self.len {
            let n = (self.len - at).min(WINDOW);
            let Some(buf) = buf.get_mut(..n * KEY_BYTES) else {
                corrupt("a young index window");
            };
            let bytes = view.read_uninit(offset(self.page, self.at + at * KEY_BYTES), buf);
            if f(bytes.as_chunks::<KEY_BYTES>().0) {
                return true;
            }
            at += n;
        }
        false
    }

    /// The first index whose key fails `before`.
    fn partition<M: Memory>(self, view: &Pages<'_, M>, before: impl Fn(u64) -> bool) -> usize {
        let from = self.narrow(view, &before);
        self.scan(view, from, |k| !before(k))
    }
}

/// Calls `f` with the head and, unless `skip` holds for it, the first leaf entries, at most a
/// window of them, read at once; `None` when skipped.
fn with_top<M: Memory, R>(
    view: &Pages<'_, M>,
    young: Young,
    skip: impl FnOnce(Head) -> Option<R>,
    f: impl FnOnce(Leaves<'_>) -> R,
) -> R {
    let head = head(view, young);
    if let Some(skipped) = skip(head) {
        return skipped;
    }
    let mut buf = [MaybeUninit::<u8>::uninit(); WINDOW * ENTRY_BYTES];
    let Some(buf) = buf.get_mut(..head.leaves.min(WINDOW) * ENTRY_BYTES) else {
        corrupt("a young directory window");
    };
    let bytes = view.read_uninit(offset(young.page(), entry_at(0)), buf);
    f(Leaves {
        young,
        head,
        listed: bytes.as_chunks::<ENTRY_BYTES>().0,
    })
}

/// The directory's leaves: those `listed` as [`with_top`] read them, the rest read as needed.
#[derive(Clone, Copy)]
struct Leaves<'b> {
    young: Young,
    head: Head,
    listed: &'b [[u8; ENTRY_BYTES]],
}

impl Leaves<'_> {
    fn get<M: Memory>(self, view: &Pages<'_, M>, i: usize) -> Leaf {
        self.listed.get(i).map_or_else(
            || Leaf::decode(view.read_array(offset(self.young.page(), entry_at(i)))),
            |&e| Leaf::decode(e),
        )
    }

    /// The first leaf that can hold `key`: the last whose first key is below it, or the first. A
    /// split can leave copies of a key at the end of one leaf and the start of the next.
    fn route_below<M: Memory>(self, view: &Pages<'_, M>, key: u64) -> usize {
        let within = self
            .listed
            .partition_point(|&e| Leaf::decode(e).first < key);
        if within < self.listed.len() || self.head.leaves <= self.listed.len() {
            return within.saturating_sub(1);
        }
        // Past the listed leaves: search the rest.
        let rest = Run {
            page: self.young.page(),
            at: entry_at(self.listed.len()),
            len: self.head.leaves - self.listed.len(),
            stride: ENTRY_BYTES,
        };
        (self.listed.len() + rest.partition(view, |first| first < key)).saturating_sub(1)
    }
}

/// Takes one entry to `target` in `block` out, in place.
pub(crate) fn remove<M: Memory>(
    store: &mut PageStore<M>,
    young: Young,
    (target, block): (u32, u32),
) -> Removed {
    let key = key_of(target, block);
    let found = {
        let view = store.pages();
        with_top(
            &view,
            young,
            |head| (block < head.from).then_some(Err(Removed::Below)),
            |leaves| find(&view, leaves, key).ok_or(Removed::Missing),
        )
    };
    let (i, l, at) = match found {
        Ok(found) => found,
        Err(removed) => return removed,
    };
    // The keys after it move down one, read into a stack buffer that is never zeroed.
    let mut buf = [MaybeUninit::<u8>::uninit(); LEAF_KEYS * KEY_BYTES];
    let Some(buf) = buf.get_mut(..(l.keys - at - 1) * KEY_BYTES) else {
        corrupt("a young leaf past its page");
    };
    let later = store
        .pages()
        .read_uninit(offset(l.page, (at + 1) * KEY_BYTES), buf);
    store.write(offset(l.page, at * KEY_BYTES), later);
    let kept = Leaf {
        keys: l.keys - 1,
        ..l
    };
    store.write(offset(young.page(), entry_at(i)), &kept.encode());
    Removed::Taken
}

/// The leaf and index holding `key`, if any.
fn find<M: Memory>(
    view: &Pages<'_, M>,
    leaves: Leaves<'_>,
    key: u64,
) -> Option<(usize, Leaf, usize)> {
    if !leaves.head.may_hold(parts(key).0) {
        return None;
    }
    let mut i = leaves.route_below(view, key);
    loop {
        let l = leaves.get(view, i);
        let keys = Run::keys(l);
        let from = keys.narrow(view, |k| k < key);
        let mut hit = false;
        let at = keys.scan(view, from, |k| {
            hit = k == key;
            k >= key
        });
        if at < l.keys {
            return hit.then_some((i, l, at));
        }
        // Past the leaf's keys: the key can only be in a later leaf that starts at or below it.
        i += 1;
        if i >= leaves.head.leaves || leaves.get(view, i).first > key {
            return None;
        }
    }
}

/// Calls `f` with the keys of `target`, ascending, a window's worth at a time (each slice maybe
/// empty), until it returns true.
fn walk_target<M: Memory>(
    view: &Pages<'_, M>,
    leaves: Leaves<'_>,
    target: u32,
    mut f: impl FnMut(&[[u8; KEY_BYTES]]) -> bool,
) {
    let start = key_of(target, 0);
    let end = target
        .checked_add(1)
        .map_or(u64::MAX, |next| key_of(next, 0));
    let mut i = leaves.route_below(view, start);
    let mut first = true;
    while i < leaves.head.leaves {
        let keys = Run::keys(leaves.get(view, i));
        let from = if first {
            keys.narrow(view, |k| k < start)
        } else {
            0
        };
        let stopped = keys.scan_windows(view, from, |window| {
            let low = partition(window, start);
            let mine = window.get(low..).unwrap_or(&[]);
            let high = partition(mine, end);
            f(mine.get(..high).unwrap_or(&[])) || high < mine.len()
        });
        if stopped {
            return;
        }
        first = false;
        i += 1;
    }
}

/// The first index of sorted `keys` whose key is at or above `key`.
fn partition(keys: &[[u8; KEY_BYTES]], key: u64) -> usize {
    keys.partition_point(|&k| u64::from_le_bytes(k) < key)
}

/// The block of a key.
fn block_of(key: [u8; KEY_BYTES]) -> u32 {
    parts(u64::from_le_bytes(key)).1
}

/// Calls `f` with the keys of `target` as [`walk_target`] does, the young part's head read
/// first: not at all when `skip` holds for it or the head rules the target out.
fn walk<M: Memory>(
    view: &Pages<'_, M>,
    young: Young,
    target: u32,
    skip: impl FnOnce(Head) -> bool,
    f: impl FnMut(&[[u8; KEY_BYTES]]) -> bool,
) {
    with_top(
        view,
        young,
        |head| (skip(head) || !head.may_hold(target)).then_some(()),
        |leaves| walk_target(view, leaves, target, f),
    );
}

/// The last block holding an entry to `target`.
pub(crate) fn last_block<M: Memory>(view: &Pages<'_, M>, young: Young, target: u32) -> Option<u32> {
    let mut last = None;
    walk(
        view,
        young,
        target,
        |_| false,
        |mine| {
            if let Some(&k) = mine.last() {
                last = Some(block_of(k));
            }
            false
        },
    );
    last
}

/// Entries to `target` in blocks below `block`.
pub(crate) fn rank<M: Memory>(view: &Pages<'_, M>, young: Young, target: u32, block: u32) -> u32 {
    let bound = key_of(target, block);
    let mut count = 0usize;
    walk(
        view,
        young,
        target,
        |head| block <= head.from,
        |mine| {
            let below = partition(mine, bound);
            count += below;
            below < mine.len()
        },
    );
    u32::try_from(count).unwrap_or_else(|_| corrupt("young entries"))
}

/// The block of the `k`-th (0-based) entry to `target` and its rank within that block; or how
/// many entries to `target` there are, when fewer.
pub(crate) fn nth<M: Memory>(
    view: &Pages<'_, M>,
    young: Young,
    target: u32,
    k: u32,
) -> Result<(u32, u32), u32> {
    let k = usize::try_from(k).unwrap_or(usize::MAX);
    let mut seen = 0usize;
    let mut found = None;
    // The block of the last key seen and how many keys in a row had it.
    let mut run: Option<(u32, usize)> = None;
    walk(
        view,
        young,
        target,
        |_| false,
        |mine| {
            if let Some(&key) = mine.get(k - seen) {
                let block = block_of(key);
                let first = partition(mine, key_of(target, block));
                let earlier = match run {
                    Some((b, n)) if b == block && first == 0 => n,
                    Some(_) | None => 0,
                };
                found = Some((block, k - seen - first + earlier));
                return true;
            }
            if let Some(&last) = mine.last() {
                let block = block_of(last);
                let first = partition(mine, key_of(target, block));
                let same = mine.len() - first;
                run = Some(match run {
                    Some((b, n)) if b == block && first == 0 => (b, n + same),
                    Some(_) | None => (block, same),
                });
            }
            seen += mine.len();
            false
        },
    );
    let within = |n: usize| u32::try_from(n).unwrap_or_else(|_| corrupt("young entries"));
    found
        .map(|(block, n)| (block, within(n)))
        .ok_or_else(|| within(seen))
}

/// Calls `f` with each block holding an entry to `target`, ascending, once each.
pub(crate) fn visit_blocks<M: Memory>(
    view: &Pages<'_, M>,
    young: Young,
    target: u32,
    mut f: impl FnMut(u32),
) {
    let mut last = None;
    walk(
        view,
        young,
        target,
        |_| false,
        |mut mine| {
            while let Some(&key) = mine.first() {
                let block = block_of(key);
                if last != Some(block) {
                    f(block);
                    last = Some(block);
                }
                let next = block.checked_add(1).map_or(u64::MAX, |b| key_of(target, b));
                mine = mine.get(partition(mine, next)..).unwrap_or(&[]);
            }
            false
        },
    );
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
    out.push(Extent::whole(young.page()));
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
