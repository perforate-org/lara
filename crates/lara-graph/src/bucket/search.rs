//! Searching a sorted run of targets in the store.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`search`] returns the first index of an ascending run
//! whose target is above the one sought, so the last edge to that target, if the run has one,
//! is just before. [`word`] reads the target the store holds at an offset of the graph's.

use super::index;
use crate::store::Store;
#[cfg(verus_keep_ghost)]
use crate::store::bytes_of;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::u32_of;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The `u32` stored at `at`.
pub(super) open spec fn word_of<M: Memory>(store: &Store<M>, at: int) -> u32 {
    u32_of(bytes_of(store.owned(), at as nat, 4))
}

/// The `count` targets at `at` are ascending.
pub(super) open spec fn run_ascending<M: Memory>(store: &Store<M>, at: int, count: int) -> bool {
    forall|a: int, b: int|
        0 <= a <= b < count ==> #[trigger] word_of(store, at + 4 * a) <= #[trigger] word_of(
            store,
            at + 4 * b,
        )
}

/// Target `k` of bytes read whole.
spec fn word_at(bytes: Seq<u8>, k: int) -> u32 {
    u32_of(seq![bytes[4 * k], bytes[4 * k + 1], bytes[4 * k + 2], bytes[4 * k + 3]])
}

/// Target `k` of bytes read whole from `at` is the one the store holds there.
proof fn lemma_window<M: Memory>(store: &Store<M>, bytes: Seq<u8>, at: int, len: int, k: int)
    requires
        0 <= at,
        0 <= k,
        4 * k + 4 <= len <= bytes.len(),
        bytes.subrange(0, len) == bytes_of(store.owned(), at as nat, len as nat),
    ensures
        word_at(bytes, k) == word_of(store, at + 4 * k),
{
    let read = bytes.subrange(0, len);
    assert(read[4 * k] == bytes[4 * k] && read[4 * k + 1] == bytes[4 * k + 1]);
    assert(read[4 * k + 2] == bytes[4 * k + 2] && read[4 * k + 3] == bytes[4 * k + 3]);
    assert(bytes_of(store.owned(), (at + 4 * k) as nat, 4)
        =~= seq![bytes[4 * k], bytes[4 * k + 1], bytes[4 * k + 2], bytes[4 * k + 3]]);
}

} // verus!

/// How many targets a search narrows to by single reads before it reads them whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WINDOW: u32 = 16;

/// The bytes of [`WINDOW`] targets.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WINDOW_BYTES: usize = 64;

/// The `n` targets at `at`, read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        n <= WINDOW,
        store.owns(at as int, 4 * n),
    ensures
        forall|k: int| 0 <= k < n ==> #[trigger] word_at(r@, k) == word_of(store, at + 4 * k),
))]
#[inline]
fn window<M: Memory>(store: &Store<M>, at: u64, n: u32) -> [u8; WINDOW_BYTES] {
    let mut bytes = [0; WINDOW_BYTES];
    let len = index(n) * 4;
    if let Some(part) = bytes.get_mut(..len) {
        store.read(at, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < n implies #[trigger] word_at(bytes@, k) == word_of(store, at + 4 * k) by {
            lemma_window(store, bytes@, at as int, len as int, k);
        }
    }
    bytes
}

/// Target `k` of a window.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        k < WINDOW,
    ensures
        r == word_at(bytes@, k as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline]
fn window_word(bytes: &[u8; WINDOW_BYTES], k: u32) -> u32 {
    let at = index(k) * 4;
    let word = [bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(word@ =~= seq![bytes@[4 * k], bytes@[4 * k + 1], bytes@[4 * k + 2], bytes@[4 * k + 3]]);
    }
    le::u32_from(word)
}

/// The `u32` at `at`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4),
    ensures
        r == word_of(store, at as int),
))]
pub(super) fn word<M: Memory>(store: &Store<M>, at: u64) -> u32 {
    let mut bytes = [0; 4];
    store.read(at, &mut bytes);
    le::u32_from(bytes)
}

/// The first index of the ascending run of `count` targets at `at` whose target is above
/// `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4 * count),
        at + 4 * count <= u64::MAX,
        run_ascending(store, at as int, count as int),
    ensures
        r <= count,
        forall|k: int| 0 <= k < r ==> #[trigger] word_of(store, at + 4 * k) <= target,
        r < count ==> word_of(store, at + 4 * r) > target,
))]
#[inline]
pub(super) fn search<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    search_before(store, at, count, target).0
}

/// The first index of the ascending run of `count` targets at `at` whose target is above
/// `target`, and the target before it, if it is not the first: the search read that one on its
/// way, so a caller after an edge to `target` need not read it again.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4 * count),
        at + 4 * count <= u64::MAX,
        run_ascending(store, at as int, count as int),
    ensures
        r.0 <= count,
        r.0 > 0 ==> r.1 == word_of(store, at + 4 * (r.0 - 1)),
        forall|k: int| 0 <= k < r.0 ==> #[trigger] word_of(store, at + 4 * k) <= target,
        r.0 < count ==> word_of(store, at + 4 * r.0) > target,
))]
#[inline]
pub(super) fn search_before<M: Memory>(
    store: &Store<M>,
    at: u64,
    count: u32,
    target: u32,
) -> (u32, u32) {
    let (mut low, mut high) = (0, count);
    let mut before = 0;
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(at as int, 4 * count),
            low <= high <= count,
            at + 4 * count <= u64::MAX,
            run_ascending(store, at as int, count as int),
            forall|k: int| 0 <= k < low ==> #[trigger] word_of(store, at + 4 * k) <= target,
            high < count ==> word_of(store, at + 4 * high) > target,
            low > 0 ==> before == word_of(store, at + 4 * (low - 1)),
        decreases high - low,
    ))]
    while high - low > WINDOW {
        let mid = low + (high - low) / 2;
        // Either half's middle is read next: hinted, it is fetched while this one is waited for,
        // whichever half it is.
        let _left = store.prefetch(at + u64::from(low + (mid - low) / 2) * 4);
        let _right = store.prefetch(at + u64::from(mid + (high - mid) / 2) * 4);
        let here = word(store, at + u64::from(mid) * 4);
        if here <= target {
            before = here;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k <= mid implies #[trigger] word_of(store, at + 4 * k) <= target by {
                    assert(word_of(store, at + 4 * k) <= word_of(store, at + 4 * mid));
                }
            }
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    let n = high - low;
    let from = at + u64::from(low) * 4;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int| from <= a < from + 4 * n implies #[trigger] store.owned().dom().contains(a as nat) by {
            assert(at <= a < at + 4 * count);
        }
    }
    let bytes = window(store, from, n);
    let mut k = 0;
    // Bound: constant: at most `WINDOW` words.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == high - low,
            n <= WINDOW,
            low <= high <= count,
            from == at + 4 * low,
            forall|j: int| 0 <= j < n ==> #[trigger] word_at(bytes@, j) == word_of(store, from + 4 * j),
            forall|j: int| 0 <= j < low + k ==> #[trigger] word_of(store, at + 4 * j) <= target,
            high < count ==> word_of(store, at + 4 * high) > target,
            low + k > 0 ==> before == word_of(store, at + 4 * (low + k - 1)),
        decreases n - k,
    ))]
    while k < n {
        let here = window_word(&bytes, k);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(word_at(bytes@, k as int) == word_of(store, from + 4 * k));
            assert(from + 4 * k == at + 4 * (low + k));
        }
        if here > target {
            return (low + k, before);
        }
        before = here;
        k += 1;
    }
    (high, before)
}

/// Where `target` goes among the `count` targets of a tail at `at`: after every one not above it
/// when they ascend, as a tail does unless a removal moved its last edge. Any index up to `count`
/// keeps the leaf right; this one only keeps the tail in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4 * count),
        at + 4 * count <= u64::MAX,
    ensures
        r <= count,
))]
pub(super) fn tail_slot<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    // At the end when no target is above, as when edges come in ascending order: one read.
    if count == 0 || word(store, at + u64::from(count - 1) * 4) <= target {
        return count;
    }
    let (mut low, mut high) = (0, count - 1);
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(at as int, 4 * count),
            at + 4 * count <= u64::MAX,
            low <= high <= count,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if word(store, at + u64::from(mid) * 4) <= target {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    low
}

/// Whether the `count` targets at `at`, which the graph owns, ascend.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 4 * count),
        at + 4 * count <= u64::MAX,
    ensures
        r == run_ascending(store, at as int, count as int),
))]
pub(in crate::bucket) fn ascends<M: Memory>(store: &Store<M>, at: u64, count: u32) -> bool {
    if count == 0 {
        return true;
    }
    let mut prev = word(store, at);
    let mut k: u32 = 1;
    // Bound: constant: an array's count is a u16, and a hub leaf's sorted part a u16 of its entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(at as int, 4 * count),
            at + 4 * count <= u64::MAX,
            1 <= k <= count,
            prev == word_of(store, at + 4 * (k - 1)),
            forall|a: int, b: int| 0 <= a <= b < k ==> #[trigger] word_of(store, at + 4 * a) <= #[trigger] word_of(store, at + 4 * b),
        decreases count - k,
    ))]
    while k < count {
        let w = word(store, at + 4 * u64::from(k));
        if w < prev {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (a, b) = (k - 1, k as int);
                assert(!(word_of(store, at + 4 * a) <= word_of(store, at + 4 * b)));
            }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < k + 1 implies #[trigger] word_of(store, at + 4 * a) <= #[trigger] word_of(store, at + 4 * b) by {
                if b == k as int && a < k {
                    assert(word_of(store, at + 4 * a) <= word_of(store, at + 4 * (k - 1)));
                }
            }
        }
        prev = w;
        k += 1;
    }
    true
}
