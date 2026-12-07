//! Changing a young part: adding sorted keys a block at a time or one at a time, and removing one.

use super::lookup::{Run, find, with_top};
use super::{
    DIRECTORY_CLASS, Directory, Head, KEY_BYTES, LEAF_KEYS, Leaf, MOST_LEAVES, Removed, SPLIT_KEYS,
    Side, Step, Young, entry_at, key_of, keys_in, offset, with_directory, write_head, write_keys,
};
use crate::store::corrupt::corrupt;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Extent, PageStore, Pages};
use alloc::vec::Vec;
use core::mem::MaybeUninit;

/// New keys for a leaf up to which [`merge_in_place`] writes each run where it lands.
const FEW_WRITES: usize = 4;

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
    let young = match young {
        Some(young) => young,
        None => create(store, from, keys)?,
    };
    let (head, mut directory, groups) = with_directory(&store.pages(), young, |dir| {
        let directory: Vec<Leaf> = (0..dir.leaves()).map(|i| dir.leaf(i)).collect();
        (dir.head, directory, groups(dir, keys))
    });
    // The first directory entry changed: those from it on are rewritten.
    let mut changed = directory.len();
    // From the last leaf back, so that a split's new leaves do not shift the ones still to come.
    for (i, mine) in groups.into_iter().rev() {
        let Some(&l) = directory.get(i) else {
            corrupt("a young leaf");
        };
        changed = changed.min(i);
        if let Some(grown) = merge_in_place(store, l, mine) {
            if let Some(entry) = directory.get_mut(i) {
                *entry = grown;
            }
            continue;
        }
        let fresh = split_into(store, l, mine)?;
        directory.splice(i..=i, fresh);
    }
    write_directory(store, young, &directory, changed);
    let widened = Head {
        leaves: directory.len(),
        ..head.widened(keys)
    };
    if widened != head {
        write_head(store, young, widened);
    }
    Ok(young)
}

/// A new young part covering from `from`, with one empty leaf.
fn create<M: Memory>(
    store: &mut PageStore<M>,
    from: u32,
    keys: &[u64],
) -> Result<Young, WriteError> {
    let young = Young::of(store.allocate(DIRECTORY_CLASS)?);
    let first = store.allocate(ByteClass::PAGE)?.page();
    let entry = Leaf {
        first: keys.first().copied().unwrap_or(0),
        page: first,
        keys: 0,
    };
    store.write(offset(young.start(), entry_at(0)), &entry.encode());
    write_head(store, young, Head::empty(from, 1));
    Ok(young)
}

/// Merges sorted `mine` into leaf `l` when they still fit there: the leaf as it then stands;
/// `None`, changing nothing, when they would overflow it. The keys from the first new one on are
/// read once into a stack buffer; nothing on the heap is allocated or zeroed unless many keys
/// come at once (against reading the tail into a `Vec` and merging it into another, power-law
/// inserts cost 15 % fewer instructions).
fn merge_in_place<M: Memory>(store: &mut PageStore<M>, l: Leaf, mine: &[u64]) -> Option<Leaf> {
    if l.keys + mine.len() > LEAF_KEYS {
        return None;
    }
    let first_new = mine.first().copied().unwrap_or(u64::MAX);
    let unchanged = Run::keys(l).partition(&store.pages(), |k| k <= first_new);
    let mut tail = [MaybeUninit::<u8>::uninit(); LEAF_KEYS * KEY_BYTES];
    let Some(tail) = tail.get_mut(..(l.keys - unchanged) * KEY_BYTES) else {
        corrupt("a young leaf past its page");
    };
    let tail = store
        .pages()
        .read_uninit(offset(l.page.offset(), unchanged * KEY_BYTES), tail);
    // New keys are few beside a leaf's, so the old ones between them move as whole runs: each
    // run and key written where it lands when there are a few, else gathered and written once.
    let old = tail.as_chunks::<KEY_BYTES>().0;
    let mut gathered =
        (mine.len() > FEW_WRITES).then(|| Vec::with_capacity(old.len() + mine.len()));
    let mut at = unchanged;
    let mut put = |store: &mut PageStore<M>, bytes: &[u8]| match gathered.as_mut() {
        Some(out) => out.extend_from_slice(bytes),
        None if bytes.is_empty() => {}
        None => {
            store.write(offset(l.page.offset(), at * KEY_BYTES), bytes);
            at += bytes.len() / KEY_BYTES;
        }
    };
    let mut a = 0;
    for &key in mine {
        let rest = old.get(a..).unwrap_or(&[]);
        let run = rest.partition_point(|&k| u64::from_le_bytes(k) <= key);
        put(store, rest.get(..run).unwrap_or(&[]).as_flattened());
        put(store, &key.to_le_bytes());
        a += run;
    }
    put(store, old.get(a..).unwrap_or(&[]).as_flattened());
    if let Some(out) = gathered {
        store.write(offset(l.page.offset(), unchanged * KEY_BYTES), &out);
    }
    Some(Leaf {
        first: first_new.min(l.first),
        keys: l.keys + mine.len(),
        ..l
    })
}

/// Merges sorted `mine` into leaf `l`, which they overflow: the leaves it splits into, the first
/// on `l`'s page.
fn split_into<M: Memory>(
    store: &mut PageStore<M>,
    l: Leaf,
    mine: &[u64],
) -> Result<Vec<Leaf>, WriteError> {
    let first_new = mine.first().copied().unwrap_or(u64::MAX);
    let first = first_new.min(l.first);
    // Keys up to the first new one keep their order: only the rest is merged.
    let unchanged = Run::keys(l).partition(&store.pages(), |k| k <= first_new);
    let mut whole = keys_in(&store.pages(), l, 0..unchanged);
    whole.extend(merge(&keys_in(&store.pages(), l, unchanged..l.keys), mine));
    let parts = whole.len().div_ceil(SPLIT_KEYS);
    let per = whole.len().div_ceil(parts);
    let mut fresh = Vec::with_capacity(parts);
    for (n, chunk) in whole.chunks(per).enumerate() {
        let (page, first) = if n == 0 {
            (l.page, first)
        } else {
            let page = store.allocate(ByteClass::PAGE)?.page();
            (page, chunk.first().copied().unwrap_or(0))
        };
        write_keys(store, page, 0, chunk);
        fresh.push(Leaf {
            first,
            page,
            keys: chunk.len(),
        });
    }
    Ok(fresh)
}

/// Writes the directory's entries from `changed` on.
fn write_directory<M: Memory>(
    store: &mut PageStore<M>,
    young: Young,
    directory: &[Leaf],
    changed: usize,
) {
    if directory.len() > MOST_LEAVES {
        corrupt("a young directory past its end");
    }
    let bytes: Vec<u8> = directory
        .get(changed..)
        .unwrap_or(&[])
        .iter()
        .flat_map(|&l| l.encode())
        .collect();
    store.write(offset(young.start(), entry_at(changed)), &bytes);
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
        .read_uninit(offset(l.page.offset(), at * KEY_BYTES), buf);
    store.write(offset(l.page.offset(), (at + 1) * KEY_BYTES), later);
    store.write(offset(l.page.offset(), at * KEY_BYTES), &key.to_le_bytes());
    let grown = Leaf {
        first: l.first.min(key),
        keys: l.keys + 1,
        ..l
    };
    store.write(offset(young.start(), entry_at(i)), &grown.encode());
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
            |head| (head.side(key) == Side::Tree).then_some(Err(Removed::Below)),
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
        .read_uninit(offset(l.page.offset(), (at + 1) * KEY_BYTES), buf);
    store.write(offset(l.page.offset(), at * KEY_BYTES), later);
    let kept = Leaf {
        keys: l.keys - 1,
        ..l
    };
    store.write(offset(young.start(), entry_at(i)), &kept.encode());
    Removed::Taken
}

/// Takes a sweep step's keys out, after the block it came with was added: the sweep then moves
/// on to the step's stop, or ends there, leaving `from` at its `until`. A leaf left empty goes,
/// unless it is the last; one left small joins the leaf before it when they fit one, so that the
/// leaves behind the cursor, holding the blocks added since the sweep began, stay few.
pub(crate) fn swept<M: Memory>(store: &mut PageStore<M>, young: Young, step: &Step) {
    let (head, mut directory) = with_directory(&store.pages(), young, |dir| {
        let directory: Vec<Leaf> = (0..dir.leaves()).map(|i| dir.leaf(i)).collect();
        (dir.head, directory)
    });
    // The leaves holding the step's keys: the block added since it was planned may have split one.
    let low = directory
        .partition_point(|l| l.first < step.sweep.at)
        .saturating_sub(1);
    let high = step.stop.map_or(directory.len(), |stop| {
        directory.partition_point(|l| l.first < stop)
    });
    let mut i = low;
    for _ in low..high {
        i = sweep_leaf(store, &mut directory, i, step);
    }
    let changed = low.saturating_sub(1);
    write_directory(store, young, &directory, changed);
    let sweep = step.stop.map(|at| super::Sweep { at, ..step.sweep });
    let from = if sweep.is_some() {
        head.from
    } else {
        step.sweep.until
    };
    write_head(
        store,
        young,
        Head {
            from,
            leaves: directory.len(),
            sweep,
            ..head
        },
    );
}

/// Takes `step`'s keys out of leaf `i`: the rest stay, join the leaf before when they fit it, or
/// go with the leaf when there are none and it is not the last. Returns the next leaf's index.
fn sweep_leaf<M: Memory>(
    store: &mut PageStore<M>,
    directory: &mut Vec<Leaf>,
    i: usize,
    step: &Step,
) -> usize {
    let Some(&l) = directory.get(i) else {
        corrupt("a young leaf");
    };
    let mut kept = keys_in(&store.pages(), l, 0..l.keys);
    kept.retain(|&k| !step.moves(k));
    let alone = kept.is_empty() && directory.len() > 1;
    let before = i.checked_sub(1).and_then(|j| directory.get_mut(j));
    match before {
        Some(prev) if prev.keys + kept.len() <= SPLIT_KEYS => {
            write_keys(store, prev.page, prev.keys, &kept);
            prev.keys += kept.len();
        }
        _ if alone => {}
        _ => {
            write_keys(store, l.page, 0, &kept);
            if let Some(entry) = directory.get_mut(i) {
                entry.keys = kept.len();
            }
            return i + 1;
        }
    }
    directory.remove(i);
    store.release(Extent::whole(l.page));
    i
}
