//! Internal nodes' layout: the child count, then the children's first keys, pages and counts in
//! three arrays, so that a lookup reads only the keys it probes and the counts it sums.

use super::leaf::LEAF_BYTES;
#[cfg(verus_keep_ghost)]
use super::model::{count_of, falls_in, first_of, kid_of, len_of, ordered, sums};
#[cfg(verus_keep_ghost)]
use crate::bucket::target_index::counted::precedes;
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use crate::store::page_store::{PageId, PageStore, Pages};
use crate::store::units::ByteOffset;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const NODE_HEADER: usize = 4;
/// Bytes a child takes across the three arrays.
const CHILD_BYTES: usize = 16;
/// Children per internal node: a page of them; tests use a few so that trees grow deep early.
pub(super) const FANOUT: usize =
    crate::store::scale::Scale::pick(8, (LEAF_BYTES - NODE_HEADER) / CHILD_BYTES);
const KEYS: usize = NODE_HEADER;
const PAGES: usize = KEYS + 8 * FANOUT;
const COUNTS: usize = PAGES + 4 * FANOUT;

/// A child as its parent lists it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Child {
    pub(super) first: (u32, u32),
    pub(super) page: PageId,
    pub(super) count: u32,
}

pub(super) fn at(page: PageId, offset: usize) -> ByteOffset {
    page.offset()
        .advance(u64::try_from(offset).unwrap_or(u64::MAX))
        .unwrap_or_else(|_| corrupt("index page offset"))
}

/// Fills `buf` from `offset` into `page`.
pub(super) fn read_into<M: Memory>(
    view: &Pages<'_, M>,
    page: PageId,
    offset: usize,
    buf: &mut [u8],
) {
    view.read_into(at(page, offset), buf);
}

fn u32_at<M: Memory>(view: &Pages<'_, M>, page: PageId, offset: usize) -> u32 {
    u32::from_le_bytes(view.read_array(at(page, offset)))
}

/// How many children an internal node lists. Trusted: defines `len_of`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as nat == len_of(view.spec_bytes(), page.spec_get()),
        r < 0x1_0000,
))]
pub(super) fn node_len<M: Memory>(view: &Pages<'_, M>, page: PageId) -> usize {
    usize::from(u16::from_le_bytes(view.read_array(page.offset())))
}

/// Child `i`'s first key. Trusted: defines `first_of`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == first_of(view.spec_bytes(), page.spec_get(), i as int),
))]
pub(super) fn key_at<M: Memory>(view: &Pages<'_, M>, page: PageId, i: usize) -> (u32, u32) {
    let [t0, t1, t2, t3, b0, b1, b2, b3] = view.read_array(at(page, KEYS + 8 * i));
    (
        u32::from_le_bytes([t0, t1, t2, t3]),
        u32::from_le_bytes([b0, b1, b2, b3]),
    )
}

/// Child `i`'s page. Trusted: defines `kid_of`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.spec_get() == kid_of(view.spec_bytes(), page.spec_get(), i as int),
))]
pub(super) fn page_at<M: Memory>(view: &Pages<'_, M>, page: PageId, i: usize) -> PageId {
    PageId::new(u32_at(view, page, PAGES + 4 * i))
}

/// Child `i`'s count. Trusted: defines `count_of`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == count_of(view.spec_bytes(), page.spec_get(), i as int),
))]
pub(super) fn count_at<M: Memory>(view: &Pages<'_, M>, page: PageId, i: usize) -> u32 {
    u32_at(view, page, COUNTS + 4 * i)
}

/// The counts of the first `n` children, with one read.
pub(super) fn counts<M: Memory>(view: &Pages<'_, M>, page: PageId, n: usize) -> Vec<u32> {
    let mut bytes = alloc::vec![0u8; 4 * n];
    read_into(view, page, COUNTS, &mut bytes);
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&c| u32::from_le_bytes(c))
        .collect()
}

/// Counts [`read_counts`] reads at once: 256 bytes on the stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const COUNTS_WINDOW: usize = 64;

/// The counts of children `start..start + len` (at most [`COUNTS_WINDOW`]) into the front of
/// `out`, as stored, with one read. Trusted: reads as `count_at` does.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        len <= COUNTS_WINDOW,
    ensures
        forall|j: int| 0 <= j < len ==> stored(final(out)@[j]) == count_of(view.spec_bytes(), page.spec_get(), start + j),
))]
fn read_counts<M: Memory>(
    view: &Pages<'_, M>,
    page: PageId,
    start: usize,
    len: usize,
    out: &mut [[u8; 4]; COUNTS_WINDOW],
) {
    let bytes = out.get_mut(..len).unwrap_or(&mut []).as_flattened_mut();
    read_into(view, page, COUNTS + 4 * start, bytes);
}

/// A count as stored. Trusted: `from_le_bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == stored(bytes),
))]
#[inline]
const fn count_in(bytes: [u8; 4]) -> u32 {
    u32::from_le_bytes(bytes)
}

#[cfg(verus_keep_ghost)]
verus! {

/// The count `bytes` store. Trusted: what [`count_in`] decodes.
pub(super) uninterp spec fn stored(bytes: [u8; 4]) -> u32;

} // verus!

/// The counts of the children before `i`, and child `i`'s, read a window at a time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sums(view.spec_bytes(), page.spec_get(), (i + 1) as nat) <= u32::MAX,
        i < 0x1_0000,
    ensures
        r.0 as nat == sums(view.spec_bytes(), page.spec_get(), i as nat),
        r.1 == count_of(view.spec_bytes(), page.spec_get(), i as int),
))]
pub(super) fn sum_to<M: Memory>(view: &Pages<'_, M>, page: PageId, i: usize) -> (u32, u32) {
    let mut window = [[0u8; 4]; COUNTS_WINDOW];
    let mut sum = 0u32;
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i,
            sum as nat == sums(view.spec_bytes(), page.spec_get(), start as nat),
            sums(view.spec_bytes(), page.spec_get(), (i + 1) as nat) <= u32::MAX,
            i < 0x1_0000,
        decreases
            i - start,
    ))]
    while start + COUNTS_WINDOW <= i {
        read_counts(view, page, start, COUNTS_WINDOW, &mut window);
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= COUNTS_WINDOW,
                start + COUNTS_WINDOW <= i,
                sum as nat == sums(view.spec_bytes(), page.spec_get(), (start + j) as nat),
                sums(view.spec_bytes(), page.spec_get(), (i + 1) as nat) <= u32::MAX,
                forall|m: int| 0 <= m < COUNTS_WINDOW ==> stored(window@[m]) == count_of(view.spec_bytes(), page.spec_get(), start + m),
            decreases
                COUNTS_WINDOW - j,
        ))]
        while j < COUNTS_WINDOW {
            #[cfg(verus_keep_ghost)]
            proof! {
                super::model::lemma_sums_grow(view.spec_bytes(), page.spec_get(), (start + j + 1) as nat, (i + 1) as nat);
            }
            #[expect(
                clippy::indexing_slicing,
                reason = "Verus proves the index within the window"
            )]
            {
                sum += count_in(window[j]);
            }
            j += 1;
        }
        start += COUNTS_WINDOW;
    }
    let len = i + 1 - start;
    read_counts(view, page, start, len, &mut window);
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= len - 1,
            len <= COUNTS_WINDOW,
            start + len == i + 1,
            sum as nat == sums(view.spec_bytes(), page.spec_get(), (start + j) as nat),
            sums(view.spec_bytes(), page.spec_get(), (i + 1) as nat) <= u32::MAX,
            forall|m: int| 0 <= m < len ==> stored(window@[m]) == count_of(view.spec_bytes(), page.spec_get(), start + m),
        decreases
            len - j,
    ))]
    while j + 1 < len {
        #[cfg(verus_keep_ghost)]
        proof! {
            super::model::lemma_sums_grow(view.spec_bytes(), page.spec_get(), (start + j + 1) as nat, (i + 1) as nat);
        }
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves the index within the window"
        )]
        {
            sum += count_in(window[j]);
        }
        j += 1;
    }
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves the index within the window"
    )]
    (sum, count_in(window[len - 1]))
}

/// The child holding unit `left` of the first `n` children's counts: its index, the unit within
/// it and its count; `None` past them all. Read a window at a time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        n < 0x1_0000,
    ensures
        r matches Some((i, within, count)) ==> i < n
            && sums(view.spec_bytes(), page.spec_get(), i as nat) + within == left
            && within < count
            && count == count_of(view.spec_bytes(), page.spec_get(), i as int),
        r is None ==> sums(view.spec_bytes(), page.spec_get(), n as nat) <= left,
))]
pub(super) fn pick_child<M: Memory>(
    view: &Pages<'_, M>,
    page: PageId,
    n: usize,
    left: u32,
) -> Option<(usize, u32, u32)> {
    let mut window = [[0u8; 4]; COUNTS_WINDOW];
    let mut rest = left;
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= n,
            n < 0x1_0000,
            sums(view.spec_bytes(), page.spec_get(), start as nat) + rest == left,
        decreases
            n - start,
    ))]
    while start < n {
        let len = if n - start < COUNTS_WINDOW {
            n - start
        } else {
            COUNTS_WINDOW
        };
        read_counts(view, page, start, len, &mut window);
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= len,
                len <= COUNTS_WINDOW,
                start + len <= n,
                n < 0x1_0000,
                sums(view.spec_bytes(), page.spec_get(), (start + j) as nat) + rest == left,
                forall|m: int| 0 <= m < len ==> stored(window@[m]) == count_of(view.spec_bytes(), page.spec_get(), start + m),
            decreases
                len - j,
        ))]
        while j < len {
            #[expect(
                clippy::indexing_slicing,
                reason = "Verus proves the index within the window"
            )]
            let count = count_in(window[j]);
            if rest < count {
                return Some((start + j, rest, count));
            }
            rest -= count;
            j += 1;
        }
        start += len;
    }
    None
}

/// The child a key falls in: the last whose first key is at or below it (or the first).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ordered(view.spec_bytes(), page.spec_get()),
        n as nat == len_of(view.spec_bytes(), page.spec_get()),
    ensures
        falls_in(view.spec_bytes(), page.spec_get(), key, r as int),
))]
pub(super) fn child_of<M: Memory>(
    view: &Pages<'_, M>,
    page: PageId,
    n: usize,
    key: (u32, u32),
) -> usize {
    let (mut low, mut high) = (0, n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= n,
            ordered(view.spec_bytes(), page.spec_get()),
            n as nat == len_of(view.spec_bytes(), page.spec_get()),
            forall|j: int| 0 <= j < low ==> !precedes(key, #[trigger] first_of(view.spec_bytes(), page.spec_get(), j)),
            forall|j: int| high <= j < n ==> precedes(key, #[trigger] first_of(view.spec_bytes(), page.spec_get(), j)),
        decreases
            high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if at_or_below(key_at(view, page, mid), key) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| 0 <= j <= mid implies !precedes(key, #[trigger] first_of(view.spec_bytes(), page.spec_get(), j)) by {
                    if j < mid {
                        assert(precedes(first_of(view.spec_bytes(), page.spec_get(), j), first_of(view.spec_bytes(), page.spec_get(), mid as int)));
                    }
                }
            }
            low = mid + 1;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| mid <= j < n implies precedes(key, #[trigger] first_of(view.spec_bytes(), page.spec_get(), j)) by {
                    if j > mid {
                        assert(precedes(first_of(view.spec_bytes(), page.spec_get(), mid as int), first_of(view.spec_bytes(), page.spec_get(), j)));
                    }
                }
            }
            high = mid;
        }
    }
    low.saturating_sub(1)
}

/// Whether key `a` is at or below key `b`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == !precedes(b, a),
))]
#[inline]
const fn at_or_below(a: (u32, u32), b: (u32, u32)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
}

/// Every child of an internal node.
pub(super) fn children<M: Memory>(view: &Pages<'_, M>, page: PageId) -> Vec<Child> {
    let n = node_len(view, page);
    let mut keys = alloc::vec![0u8; 8 * n];
    let mut pages = alloc::vec![0u8; 4 * n];
    read_into(view, page, KEYS, &mut keys);
    read_into(view, page, PAGES, &mut pages);
    keys.as_chunks::<8>()
        .0
        .iter()
        .zip(pages.as_chunks::<4>().0)
        .zip(counts(view, page, n))
        .map(|(([t0, t1, t2, t3, b0, b1, b2, b3], p), count)| Child {
            first: (
                u32::from_le_bytes([*t0, *t1, *t2, *t3]),
                u32::from_le_bytes([*b0, *b1, *b2, *b3]),
            ),
            page: PageId::new(u32::from_le_bytes(*p)),
            count,
        })
        .collect()
}

/// Writes an internal node listing `children`.
pub(super) fn write_node<M: Memory>(store: &mut PageStore<M>, page: PageId, children: &[Child]) {
    let n = u16::try_from(children.len()).unwrap_or_else(|_| corrupt("index node size"));
    let [n0, n1] = n.to_le_bytes();
    store.write(page.offset(), &[n0, n1, 0, 0]);
    let keys: Vec<u8> = children
        .iter()
        .flat_map(|c| {
            c.first
                .0
                .to_le_bytes()
                .into_iter()
                .chain(c.first.1.to_le_bytes())
        })
        .collect();
    let pages: Vec<u8> = children
        .iter()
        .flat_map(|c| c.page.get().to_le_bytes())
        .collect();
    let counts: Vec<u8> = children
        .iter()
        .flat_map(|c| c.count.to_le_bytes())
        .collect();
    store.write(at(page, KEYS), &keys);
    store.write(at(page, PAGES), &pages);
    store.write(at(page, COUNTS), &counts);
}

/// Writes child `i`'s count.
pub(super) fn write_child<M: Memory>(store: &mut PageStore<M>, page: PageId, i: usize, count: u32) {
    store.write(at(page, COUNTS + 4 * i), &count.to_le_bytes());
}
