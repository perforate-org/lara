//! Telling whether a sorted run of targets has one: a short run is compared whole, without a
//! branch on the outcome, and a longer one is searched.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`): [`holds`] says so exactly when the run has the target.

use super::index;
use super::run::find;
#[cfg(verus_keep_ghost)]
use super::search::{lemma_read_keys, nth_of, run_ascending};
use crate::store::Store;
use crate::store::ids::Ids;
use crate::store::le;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

/// Whether the run has an edge to `target`. Cheaper than [`find`], which tells where.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(run.0 as int, run.1.off(count as int)),
        run.0 + run.1.off(count as int) <= u64::MAX,
        run_ascending(store, run.0 as int, count as int, run.1),
    ensures
        r == exists|k: int| 0 <= k < count && #[trigger] nth_of(store, run.0 as int, k, run.1) == target,
))]
pub(super) fn holds<M: Memory>(store: &Store<M>, run: (u64, Ids), count: u32, target: u32) -> bool {
    let (at, ids) = run;
    let lent = if count <= WHOLE {
        store.slice(at, ids.span(index(count)))
    } else {
        None
    };
    let Some(words) = lent else {
        return find(store, run, count, target).is_some();
    };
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
    met
}
