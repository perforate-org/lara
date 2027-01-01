//! Searching a sorted run of targets in the store.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`search`] returns the first index of an ascending run
//! whose target is above the one sought, so the last edge to that target, if the run has one,
//! is just before. [`among`] says so exactly when a short run has the target. [`word`] reads the
//! target the store holds at an offset of the graph's.

use super::index;
#[cfg(verus_keep_ghost)]
use super::run::run_of;
use crate::store::Store;
#[cfg(verus_keep_ghost)]
use crate::store::bytes_of;
use crate::store::ids::{self, Ids};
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

/// Target `k` of the run at `at`, each `ids` wide.
pub(super) open spec fn nth_of<M: Memory>(store: &Store<M>, at: int, k: int, ids: Ids) -> u32 {
    nth_in(store.owned(), at, k, ids)
}

/// Target `k` of the run `map` holds at `at`, each `ids` wide.
pub(super) open spec fn nth_in(map: Map<nat, u8>, at: int, k: int, ids: Ids) -> u32 {
    ids.word(bytes_of(map, (at + ids.off(k)) as nat, ids.size() as nat))
}

/// The `count` targets at `at` are ascending.
pub(super) open spec fn run_ascending<M: Memory>(store: &Store<M>, at: int, count: int, ids: Ids) -> bool {
    forall|a: int, b: int|
        0 <= a <= b < count ==> #[trigger] nth_of(store, at, a, ids) <= #[trigger] nth_of(store, at, b, ids)
}

/// The first `n` targets of `bytes`, whose first bytes were read from `map` at `at`, are those
/// `map` holds there.
pub(super) proof fn lemma_read_keys(bytes: Seq<u8>, map: Map<nat, u8>, at: int, n: int, ids: Ids)
    requires
        0 <= at,
        0 <= n,
        ids.off(n) <= bytes.len(),
        bytes.subrange(0, ids.off(n)) == bytes_of(map, at as nat, ids.off(n) as nat),
    ensures
        n <= ids.all(bytes).len(),
        forall|k: int| 0 <= k < n ==> #[trigger] ids.all(bytes)[k] == nth_in(map, at, k, ids),
{
    let read = bytes.subrange(0, ids.off(n));
    assert forall|k: int| 0 <= k < n implies #[trigger] ids.all(bytes)[k] == nth_in(map, at, k, ids) by {
        let (o, z) = (ids.off(k), ids.size());
        assert(bytes.subrange(o, o + z) =~= read.subrange(o, o + z));
        assert(read.subrange(o, o + z) =~= bytes_of(map, (at + o) as nat, z as nat));
    }
}

/// The targets from target `low` of a run on are a run, `low` targets further.
pub(super) proof fn lemma_nth_on(map: Map<nat, u8>, at: int, low: int, k: int, ids: Ids)
    ensures
        nth_in(map, at + ids.off(low), k, ids) == nth_in(map, at, low + k, ids),
{
    assert(at + ids.off(low) + ids.off(k) == at + ids.off(low + k));
}

/// The bytes a store holds at `at` spell its run there.
pub(super) proof fn lemma_run_bytes(map: Map<nat, u8>, at: int, n: int, ids: Ids)
    requires
        0 <= at,
        0 <= n,
    ensures
        ids.all(bytes_of(map, at as nat, ids.off(n) as nat)) == Seq::new(n as nat, |k: int| nth_in(map, at, k, ids)),
{
    let bytes = bytes_of(map, at as nat, ids.off(n) as nat);
    assert(bytes.subrange(0, ids.off(n)) =~= bytes);
    lemma_read_keys(bytes, map, at, n, ids);
    assert(ids.all(bytes) =~= Seq::new(n as nat, |k: int| nth_in(map, at, k, ids)));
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
        store.owns(at as int, ids.off(n as int)),
    ensures
        forall|k: int| 0 <= k < n ==> #[trigger] ids.all(r@)[k as int] == nth_of(store, at as int, k as int, ids),
))]
#[inline]
fn window<M: Memory>(store: &Store<M>, at: u64, n: u32, ids: Ids) -> [u8; WINDOW_BYTES] {
    let mut bytes = [0; WINDOW_BYTES];
    let len = ids.span(index(n));
    if let Some(part) = bytes.get_mut(..len) {
        store.read(at, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_read_keys(bytes@, store.owned(), at as int, n as int, ids);
    }
    bytes
}

/// Target `k` of a window.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        k < WINDOW,
    ensures
        r == ids.all(bytes@)[k as int],
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline]
fn window_word(bytes: &[u8; WINDOW_BYTES], k: u32, ids: Ids) -> u32 {
    if matches!(ids, Ids::Short) {
        let at = index(k) * 2;
        let word = [bytes[at], bytes[at + 1]];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(word@ =~= bytes@.subrange(2 * k, 2 * k + 2));
        }
        return le::short_from(word);
    }
    let at = index(k) * 4;
    let word = [bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(word@ =~= bytes@.subrange(4 * k, 4 * k + 4));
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

/// Target `k` of the run at `at`, each `ids` wide.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int + ids.off(k as int), ids.size()),
        at + ids.off(k as int) <= u64::MAX,
    ensures
        r == nth_of(store, at as int, k as int, ids),
        ids.holds(r),
))]
#[inline]
pub(super) fn nth<M: Memory>(store: &Store<M>, at: u64, k: u32, ids: Ids) -> u32 {
    match ids {
        Ids::Short => {
            let mut bytes = [0; 2];
            store.read(at + u64::from(k) * 2, &mut bytes);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(le::window(bytes@, 0, 2) =~= bytes@);
            }
            u32::from(le::u16_at(bytes.as_slice(), 0))
        }
        Ids::Long => word(store, at + u64::from(k) * 4),
    }
}

/// The first index of the ascending run of `count` targets at `at` whose target is above
/// `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
        run_ascending(store, run.0 as int, count as int, run.1),
    ensures
        r <= count,
        forall|k: int| 0 <= k < r ==> #[trigger] nth_of(store, run.0 as int, k as int, run.1) <= target,
        r < count ==> nth_of(store, run.0 as int, r as int, run.1) > target,
))]
#[inline]
pub(super) fn search<M: Memory>(store: &Store<M>, run: (u64, Ids), count: u32, target: u32) -> u32 {
    search_before(store, run, count, target).0
}

/// The first index of the ascending run of `count` targets at `at` whose target is above
/// `target`, and the target before it, if it is not the first: the search read that one on its
/// way, so a caller after an edge to `target` need not read it again.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
        run_ascending(store, run.0 as int, count as int, run.1),
    ensures
        r.0 <= count,
        r.0 > 0 ==> r.1 == nth_of(store, run.0 as int, r.0 - 1, run.1),
        forall|k: int| 0 <= k < r.0 ==> #[trigger] nth_of(store, run.0 as int, k as int, run.1) <= target,
        r.0 < count ==> nth_of(store, run.0 as int, r.0 as int, run.1) > target,
))]
#[inline]
pub(super) fn search_before<M: Memory>(
    store: &Store<M>,
    run: (u64, Ids),
    count: u32,
    target: u32,
) -> (u32, u32) {
    // The width is chosen once, out of the loop: each arm is compiled for its own.
    match run.1 {
        Ids::Short => halve(store, (run.0, Ids::Short), count, target),
        Ids::Long => halve(store, (run.0, Ids::Long), count, target),
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// `r` is what [`search_before`] finds: how many of the run's targets are not above `target`, and
/// the last of them.
spec fn parted<M: Memory>(store: &Store<M>, run: (u64, Ids), count: u32, target: u32, r: (u32, u32)) -> bool {
    &&& r.0 <= count
    &&& r.0 > 0 ==> r.1 == nth_of(store, run.0 as int, r.0 - 1, run.1)
    &&& forall|k: int| 0 <= k < r.0 ==> #[trigger] nth_of(store, run.0 as int, k as int, run.1) <= target
    &&& r.0 < count ==> nth_of(store, run.0 as int, r.0 as int, run.1) > target
}

} // verus!

/// [`search_before`], compiled anew where the width is known.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
        run_ascending(store, run.0 as int, count as int, run.1),
    ensures
        parted(store, run, count, target, r),
))]
#[expect(
    clippy::inline_always,
    reason = "compiled for the width each caller names"
)]
#[inline(always)]
fn halve<M: Memory>(store: &Store<M>, run: (u64, Ids), count: u32, target: u32) -> (u32, u32) {
    let (at, ids) = run;
    let (mut low, mut high) = (0, count);
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(at as int, ids.off(count as int)),
            low <= high <= count,
            run == (at, ids),
            at + ids.off(count as int) <= u64::MAX,
            run_ascending(store, at as int, count as int, ids),
            forall|k: int| 0 <= k < low ==> #[trigger] nth_of(store, at as int, k as int, ids) <= target,
            high < count ==> nth_of(store, at as int, high as int, ids) > target,
        decreases high - low,
    ))]
    while high - low > WINDOW {
        let mid = low + (high - low) / 2;
        // Either half's middle is read next: hinted, it is fetched while this one is waited for,
        // whichever half it is.
        let _left = store.prefetch(at + ids.offset(low + (mid - low) / 2));
        let _right = store.prefetch(at + ids.offset(mid + (high - mid) / 2));
        let here = nth(store, at, mid, ids);
        if here <= target {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k <= mid implies #[trigger] nth_of(store, at as int, k as int, ids) <= target by {
                    assert(nth_of(store, at as int, k as int, ids) <= nth_of(store, at as int, mid as int, ids));
                }
            }
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    let n = high - low;
    let from = at + ids.offset(low);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: int| from <= a < from + ids.off(n as int) implies #[trigger] store.owned().dom().contains(a as nat) by {
            assert(at <= a < at + ids.off(count as int));
        }
    }
    let bytes = window(store, from, n, ids);
    let mut before = 0;
    let mut k = 0;
    // Bound: constant: at most `WINDOW` words.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == high - low,
            n <= WINDOW,
            low <= high <= count,
            run == (at, ids),
            from == at + ids.off(low as int),
            forall|j: int| 0 <= j < n ==> #[trigger] ids.all(bytes@)[j as int] == nth_of(store, from as int, j as int, ids),
            forall|j: int| 0 <= j < low + k ==> #[trigger] nth_of(store, at as int, j as int, ids) <= target,
            high < count ==> nth_of(store, at as int, high as int, ids) > target,
            k > 0 ==> before == nth_of(store, at as int, low + k - 1, ids),
        ensures
            low + k < count ==> nth_of(store, at as int, low + k, ids) > target,
        decreases n - k,
    ))]
    while k < n {
        let here = window_word(&bytes, k, ids);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ids.all(bytes@)[k as int] == nth_of(store, from as int, k as int, ids));
            lemma_nth_on(store.owned(), at as int, low as int, k as int, ids);
        }
        if here > target {
            break;
        }
        before = here;
        k += 1;
    }
    // The target before the window is read only when needed, rather than carried through the search
    // above, whose steps the compiler would then make wait for each target instead of guessing the
    // half: slower where targets come from main memory.
    if k == 0 && low > 0 {
        before = nth(store, at, low - 1, ids);
    }
    (low + k, before)
}

/// Where `target` goes among the `count` targets of a tail at `at`: after every one not above it
/// when they ascend, as a tail does unless a removal moved its last edge. Any index up to `count`
/// keeps the leaf right; this one only keeps the tail in order.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
    ensures
        r <= count,
))]
pub(super) fn tail_slot<M: Memory>(
    store: &Store<M>,
    run: (u64, Ids),
    count: u32,
    target: u32,
) -> u32 {
    let (at, ids) = run;
    // At the end when no target is above, as when edges come in ascending order: one read.
    if count == 0 || nth(store, at, count - 1, ids) <= target {
        return count;
    }
    let (mut low, mut high) = (0, count - 1);
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(at as int, ids.off(count as int)),
            at + ids.off(count as int) <= u64::MAX,
            low <= high <= count,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if nth(store, at, mid, ids) <= target {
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
        store.owns(at as int, ids.off(count as int)),
        at + ids.off(count as int) <= u64::MAX,
    ensures
        r == run_ascending(store, at as int, count as int, ids),
))]
pub(in crate::bucket) fn ascends<M: Memory>(
    store: &Store<M>,
    at: u64,
    count: u32,
    ids: Ids,
) -> bool {
    if count == 0 {
        return true;
    }
    let mut prev = nth(store, at, 0, ids);
    let mut k: u32 = 1;
    // Bound: constant: an array's count is a u16, and a hub leaf's sorted part a u16 of its entry.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.owns(at as int, ids.off(count as int)),
            at + ids.off(count as int) <= u64::MAX,
            1 <= k <= count,
            prev == nth_of(store, at as int, k - 1, ids),
            forall|a: int, b: int| 0 <= a <= b < k ==> #[trigger] nth_of(store, at as int, a as int, ids) <= #[trigger] nth_of(store, at as int, b as int, ids),
        decreases count - k,
    ))]
    while k < count {
        let w = nth(store, at, k, ids);
        if w < prev {
            #[cfg(verus_keep_ghost)]
            proof! {
                let (a, b) = (k - 1, k as int);
                assert(!(nth_of(store, at as int, a as int, ids) <= nth_of(store, at as int, b as int, ids)));
            }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: int, b: int| 0 <= a <= b < k + 1 implies #[trigger] nth_of(store, at as int, a as int, ids) <= #[trigger] nth_of(store, at as int, b as int, ids) by {
                if b == k as int && a < k {
                    assert(nth_of(store, at as int, a as int, ids) <= nth_of(store, at as int, k - 1, ids));
                }
            }
        }
        prev = w;
        k += 1;
    }
    true
}

/// Reads the run of targets at `at`, each `ids.0` wide, into `room`, which is their size at
/// `ids.1` each: no narrower.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        ids.0 is Short || ids.1 is Long,
        old(room)@.len() == ids.1.off(ids.1.all(old(room)@).len() as int),
        store.owns(at as int, ids.0.off(ids.1.all(old(room)@).len() as int)),
    ensures
        final(room)@.len() == old(room)@.len(),
        ids.1.all(final(room)@) == run_of(store, at as int, ids.1.all(old(room)@).len() as int, ids.0),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[inline]
pub(super) fn read_as<M: Memory>(store: &Store<M>, at: u64, ids: (Ids, Ids), room: &mut [u8]) {
    let _len = room.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = ids.1.all(room@).len() as int;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_run_bytes(store.owned(), at as int, n, ids.0);
    }
    match ids {
        (Ids::Short, Ids::Long) => {
            let half = room.len() / 2;
            if let Some(narrow) = room.get_mut(half..) {
                store.read(at, narrow);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(room@.skip(half as int) =~= bytes_of(store.owned(), at as nat, (2 * n) as nat));
            }
            ids::widen(room);
        }
        _ => store.read(at, room),
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ids.1.all(room@) =~= run_of(store, at as int, n, ids.0));
    }
}

/// Whether a run this long or shorter holds a target is told by comparing every entry, where the
/// memory lends its bytes: 64 comparisons without a branch take less time than the one or two
/// that a scan or a search foretells wrong.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WHOLE: u32 = 64;

/// Whether `target` is among the first `count` of `words`, each of which `read` gives of its `N`
/// bytes. Every one is compared, and nothing branches on the outcome.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(want): Ghost<Seq<u32>>,
    requires
        count <= want.len(),
        want.len() == words@.len(),
        forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
        forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
    ensures
        r == exists|j: int| 0 <= j < count && #[trigger] want[j] == target,
))]
#[expect(
    clippy::inline_always,
    reason = "compiled for the width each caller names"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
#[inline(always)]
fn any_each<const N: usize>(
    words: &[[u8; N]],
    read: impl Fn([u8; N]) -> u32,
    count: u32,
    target: u32,
) -> bool {
    let len = words.len();
    // Always `count`: said so that the compiler sees each index in bounds.
    let n = if index(count) < len {
        index(count)
    } else {
        len
    };
    let mut met = false;
    let mut k = 0;
    // Bound: constant: at most `WHOLE` entries.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == count,
            n <= len,
            len == words@.len(),
            len == want.len(),
            forall|k: int| 0 <= k < want.len() ==> call_requires(read, (#[trigger] words@[k],)),
            forall|k: int, t: u32| 0 <= k < want.len() && #[trigger] call_ensures(read, (words@[k],), t) ==> t == want[k],
            met == exists|j: int| 0 <= j < k && #[trigger] want[j] == target,
        decreases n - k,
    ))]
    while k < n {
        met |= read(words[k]) == target;
        k += 1;
    }
    met
}

/// Whether `target` is among the first `count` targets of `words`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= words.1.all(words.0@).len(),
    ensures
        r == exists|j: int| 0 <= j < count && #[trigger] words.1.all(words.0@)[j] == target,
))]
#[inline]
fn any_of(words: (&[u8], Ids), count: u32, target: u32) -> bool {
    let (bytes, ids) = words;
    // The width is chosen once, out of the loop: each arm is compiled for its own.
    match ids {
        Ids::Short => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(ids.all(bytes@)));
            any_each(le::words::<2>(bytes), le::short_from, count, target)
        }
        Ids::Long => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(ids.all(bytes@)));
            any_each(le::words::<4>(bytes), le::u32_from, count, target)
        }
    }
}

/// Whether the run has `target`, told from every one of its targets at once: `None` when the run
/// is longer than [`WHOLE`] or the memory does not lend its bytes, and it has to be searched.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
    ensures
        r is Some ==> r->Some_0 == exists|k: int| 0 <= k < count && #[trigger] nth_of(store, run.0 as int, k, run.1) == target,
))]
pub(super) fn among<M: Memory>(
    store: &Store<M>,
    run: (u64, Ids),
    count: u32,
    target: u32,
) -> Option<bool> {
    let (at, ids) = run;
    if count > WHOLE {
        return None;
    }
    let words = store.slice(at, ids.span(index(count)))?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(words@.subrange(0, words@.len() as int) =~= words@);
        lemma_read_keys(words@, store.owned(), at as int, count as int, ids);
    }
    let held = (words, ids);
    let met = any_of(held, count, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        let all = held.1.all(held.0@);
        assert(all == ids.all(words@));
        if met {
            let j = choose|j: int| 0 <= j < count && #[trigger] all[j] == target;
            assert(nth_of(store, run.0 as int, j, run.1) == target);
        }
        assert forall|j: int| 0 <= j < count && #[trigger] nth_of(store, run.0 as int, j, run.1) == target implies met by {
            assert(all[j] == target);
        }
    }
    Some(met)
}
