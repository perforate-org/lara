//! Looking a young part up: reads kept few, since on the IC a read costs far more than searching
//! what it read.

use super::{ENTRY_BYTES, Head, KEY_BYTES, Leaf, Young, entry_at, head, key_of, offset, parts};
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::Pages;
use crate::store::units::ByteOffset;
use core::mem::MaybeUninit;

/// Keys a lookup reads in one read: a sorted run is probed one key at a time until no more than
/// this many are left.
const WINDOW: usize = crate::store::scale::Scale::pick(4, 32);

/// A sorted run of keys on a page: `len` of them, `stride` bytes apart from `at` (a key is the
/// first eight bytes of each).
#[derive(Clone, Copy)]
pub(super) struct Run {
    base: ByteOffset,
    at: usize,
    len: usize,
    stride: usize,
}

impl Run {
    /// A leaf's keys.
    pub(super) fn keys(l: Leaf) -> Self {
        Self {
            base: l.page.offset(),
            at: 0,
            len: l.keys,
            stride: KEY_BYTES,
        }
    }

    fn key<M: Memory>(self, view: &Pages<'_, M>, i: usize) -> u64 {
        u64::from_le_bytes(view.read_array(offset(self.base, self.at + i * self.stride)))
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
            let bytes = view.read_uninit(offset(self.base, self.at + at * self.stride), buf);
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
            let bytes = view.read_uninit(offset(self.base, self.at + at * KEY_BYTES), buf);
            if f(bytes.as_chunks::<KEY_BYTES>().0) {
                return true;
            }
            at += n;
        }
        false
    }

    /// The first index whose key fails `before`.
    pub(super) fn partition<M: Memory>(
        self,
        view: &Pages<'_, M>,
        before: impl Fn(u64) -> bool,
    ) -> usize {
        let from = self.narrow(view, &before);
        self.scan(view, from, |k| !before(k))
    }
}

/// Calls `f` with the head and, unless `skip` holds for it, the first leaf entries, at most a
/// window of them, read at once; `None` when skipped.
pub(super) fn with_top<M: Memory, R>(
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
    let bytes = view.read_uninit(offset(young.start(), entry_at(0)), buf);
    f(Leaves {
        young,
        head,
        listed: bytes.as_chunks::<ENTRY_BYTES>().0,
    })
}

/// The directory's leaves: those `listed` as [`with_top`] read them, the rest read as needed.
#[derive(Clone, Copy)]
pub(super) struct Leaves<'b> {
    young: Young,
    pub(super) head: Head,
    listed: &'b [[u8; ENTRY_BYTES]],
}

impl Leaves<'_> {
    pub(super) fn get<M: Memory>(self, view: &Pages<'_, M>, i: usize) -> Leaf {
        self.listed.get(i).map_or_else(
            || Leaf::decode(view.read_array(offset(self.young.start(), entry_at(i)))),
            |&e| Leaf::decode(e),
        )
    }

    /// The first leaf that can hold `key`: the last whose first key is below it, or the first. A
    /// split can leave copies of a key at the end of one leaf and the start of the next.
    pub(super) fn route_below<M: Memory>(self, view: &Pages<'_, M>, key: u64) -> usize {
        let within = self
            .listed
            .partition_point(|&e| Leaf::decode(e).first < key);
        if within < self.listed.len() || self.head.leaves <= self.listed.len() {
            return within.saturating_sub(1);
        }
        // Past the listed leaves: search the rest.
        let rest = Run {
            base: self.young.start(),
            at: entry_at(self.listed.len()),
            len: self.head.leaves - self.listed.len(),
            stride: ENTRY_BYTES,
        };
        (self.listed.len() + rest.partition(view, |first| first < key)).saturating_sub(1)
    }
}

/// The leaf and index holding `key`, if any.
pub(super) fn find<M: Memory>(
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
