//! Searching a sorted run of targets in the store.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`): [`lower_bound`] returns the first index of an ascending
//! run whose target is not below the one sought, so an edge to that target, if the run has one,
//! is at that index. Trusted: [`word`], which reads the target at an offset.

use crate::store::Store;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The `u32` stored at `at`.
pub(super) uninterp spec fn word_of<M>(store: &Store<M>, at: int) -> u32;

/// The `count` targets at `at` are ascending.
pub(super) open spec fn run_ascending<M>(store: &Store<M>, at: int, count: int) -> bool {
    forall|a: int, b: int|
        0 <= a <= b < count ==> #[trigger] word_of(store, at + 4 * a) <= #[trigger] word_of(
            store,
            at + 4 * b,
        )
}

} // verus!

/// The `u32` at `at`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == word_of(store, at as int),
))]
pub(super) fn word<M: Memory>(store: &Store<M>, at: u64) -> u32 {
    let mut bytes = [0; 4];
    store.read(at, &mut bytes);
    u32::from_le_bytes(bytes)
}

/// The first index of the ascending run of `count` targets at `at` whose target is not below
/// `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at + 4 * count <= u64::MAX,
        run_ascending(store, at as int, count as int),
    ensures
        r <= count,
        forall|k: int| 0 <= k < r ==> #[trigger] word_of(store, at + 4 * k) < target,
        r < count ==> word_of(store, at + 4 * r) >= target,
))]
pub(super) fn lower_bound<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    let (mut low, mut high) = (0, count);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= count,
            at + 4 * count <= u64::MAX,
            run_ascending(store, at as int, count as int),
            forall|k: int| 0 <= k < low ==> #[trigger] word_of(store, at + 4 * k) < target,
            high < count ==> word_of(store, at + 4 * high) >= target,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        if word(store, at + u64::from(mid) * 4) < target {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k <= mid implies #[trigger] word_of(store, at + 4 * k) < target by {
                    assert(word_of(store, at + 4 * k) <= word_of(store, at + 4 * mid));
                }
            }
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    low
}
