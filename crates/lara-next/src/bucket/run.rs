//! Inserting into and removing from a sorted run of targets in the store: a sorted array, or a
//! hub leaf's sorted part.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`): [`insert_sorted`] keeps the run ascending and adds the
//! target to its multiset; [`remove_index`] keeps it ascending and takes the edge out of its
//! multiset. Trusted: [`read_run`], the scans [`index_of`] and [`not_above`] of what it read, [`insert_at`] and
//! [`remove_at`], whose byte moves are
//! specified as the matching changes to the run's sequence of targets.

#[cfg(verus_keep_ghost)]
use super::merge::key_of;
use super::search::{lower_bound, word};
#[cfg(verus_keep_ghost)]
use super::search::{run_ascending, word_of};
use super::{Scratch, index, shift};
use crate::le;
use crate::store::Store;
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Runs this long or shorter are read whole rather than searched.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SCAN: u32 = 32;

/// Bytes of a run read whole.
const SCAN_BYTES: usize = 128;

#[cfg(verus_keep_ghost)]
verus! {

/// The `count` targets at `at`.
pub(super) open spec fn run_of<M>(store: &Store<M>, at: int, count: int) -> Seq<u32> {
    Seq::new(count as nat, |k: int| word_of(store, at + 4 * k))
}

/// `s` is ascending.
pub(super) open spec fn ascending_seq(s: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < s.len() ==> #[trigger] s[a] <= #[trigger] s[b]
}

/// The run at `at` is ascending exactly when its sequence is.
proof fn lemma_run_ascending<M>(store: &Store<M>, at: int, count: int)
    requires
        0 <= count,
    ensures
        run_ascending(store, at, count) <==> ascending_seq(run_of(store, at, count)),
{
    let s = run_of(store, at, count);
    if ascending_seq(s) {
        assert forall|a: int, b: int| 0 <= a <= b < count implies #[trigger] word_of(store, at + 4 * a)
            <= #[trigger] word_of(store, at + 4 * b) by {
            assert(s[a] <= s[b]);
        }
    }
    if run_ascending(store, at, count) {
        assert forall|a: int, b: int| 0 <= a <= b < s.len() implies #[trigger] s[a] <= #[trigger] s[b] by {
            assert(word_of(store, at + 4 * a) <= word_of(store, at + 4 * b));
        }
    }
}

/// Inserting `t` at `i`, after every element not above it and before every one above it, keeps
/// an ascending sequence ascending.
proof fn lemma_insert_ascending(s: Seq<u32>, i: int, t: u32)
    requires
        ascending_seq(s),
        0 <= i <= s.len(),
        forall|k: int| 0 <= k < i ==> #[trigger] s[k] <= t,
        forall|k: int| i <= k < s.len() ==> t <= #[trigger] s[k],
    ensures
        ascending_seq(s.insert(i, t)),
{
    let r = s.insert(i, t);
    assert forall|a: int, b: int| 0 <= a <= b < r.len() implies #[trigger] r[a] <= #[trigger] r[b] by {
        if a < i && b > i {
            assert(s[a] <= s[b - 1]);
        } else if a > i {
            assert(s[a - 1] <= s[b - 1]);
        } else if b < i {
            assert(s[a] <= s[b]);
        }
    }
}

/// Removing an element keeps an ascending sequence ascending.
proof fn lemma_remove_ascending(s: Seq<u32>, i: int)
    requires
        ascending_seq(s),
        0 <= i < s.len(),
    ensures
        ascending_seq(s.remove(i)),
{
    let r = s.remove(i);
    assert forall|a: int, b: int| 0 <= a <= b < r.len() implies #[trigger] r[a] <= #[trigger] r[b] by {
        let (x, y) = (if a < i { a } else { a + 1 }, if b < i { b } else { b + 1 });
        assert(s[x] <= s[y]);
    }
}

} // verus!

/// Reads the `count` targets at `at` (at most [`SCAN`]) into `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        count <= SCAN,
    ensures
        forall|k: int| 0 <= k < count ==> #[trigger] key_of(final(bytes)@, k) == word_of(store, at + 4 * k),
))]
fn read_run<M: Memory>(store: &Store<M>, at: u64, count: u32, bytes: &mut [u8; SCAN_BYTES]) {
    if let Some(bytes) = bytes.get_mut(..index(count) * 4) {
        store.read(at, bytes);
    }
}

/// How many of the first `count` targets of `bytes` come before the first one equal to
/// `target`: `count` if none is.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> #[trigger] key_of(bytes@, j) != target,
        r < count ==> key_of(bytes@, r as int) == target,
))]
fn index_of(bytes: &[u8; SCAN_BYTES], count: u32, target: u32) -> u32 {
    le::words(le::slice(bytes, 0, index(count) * 4))
        .position(|t| t == target)
        .and_then(|k| u32::try_from(k).ok())
        .unwrap_or(count)
}

/// How many of the first `count` targets of `bytes` come before the first one above `target`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> #[trigger] key_of(bytes@, j) <= target,
        r < count ==> key_of(bytes@, r as int) > target,
))]
fn not_above(bytes: &[u8; SCAN_BYTES], count: u32, target: u32) -> u32 {
    let words = le::words(le::slice(bytes, 0, index(count) * 4));
    u32::try_from(words.take_while(|&t| t <= target).count()).unwrap_or(count)
}

/// Where `target` goes in the ascending run of `count` targets at `at`: after every one below
/// it, and before every one above it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at + 4 * count <= u64::MAX,
        run_ascending(store, at as int, count as int),
    ensures
        r <= count,
        forall|k: int| 0 <= k < r ==> #[trigger] word_of(store, at + 4 * k) <= target,
        forall|k: int| r <= k < count ==> target <= #[trigger] word_of(store, at + 4 * k),
))]
pub(super) fn position_for<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    if count <= SCAN {
        let mut bytes = [0; SCAN_BYTES];
        read_run(store, at, count, &mut bytes);
        let k = not_above(&bytes, count, target);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < k implies #[trigger] word_of(store, at + 4 * j) <= target by {
                assert(key_of(bytes@, j) == word_of(store, at + 4 * j));
            }
            assert forall|j: int| k <= j < count implies target <= #[trigger] word_of(store, at + 4 * j) by {
                assert(key_of(bytes@, k as int) == word_of(store, at + 4 * k));
                assert(word_of(store, at + 4 * k) <= word_of(store, at + 4 * j));
            }
        }
        return k;
    }
    let r = lower_bound(store, at, count, target);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < r implies #[trigger] word_of(store, at + 4 * j) <= target by {
            assert(word_of(store, at + 4 * j) < target);
        }
        assert forall|j: int| r <= j < count implies target <= #[trigger] word_of(store, at + 4 * j) by {
            assert(word_of(store, at + 4 * r) <= word_of(store, at + 4 * j));
        }
    }
    r
}

/// Inserts `target` and `value` at index `i` of the `count` edges of the arrays at `targets` and
/// `values`, moving the later ones up.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        place.1 <= place.0,
    ensures
        run_of(final(store), arrays.0 as int, place.0 + 1)
            == run_of(old(store), arrays.0 as int, place.0 as int).insert(place.1 as int, edge.0),
))]
pub(super) fn insert_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    place: (u32, u32),
    edge: (u32, &[u8]),
) {
    let ((targets, values), (count, i), (target, value)) = (arrays, place, edge);
    let (from, rest) = (u64::from(i), index(count - i));
    let width = value.len();
    shift(
        store,
        &mut scratch.one,
        targets + from * 4,
        targets + from * 4 + 4,
        rest * 4,
    );
    store.write(targets + from * 4, &target.to_le_bytes());
    if width > 0 {
        let w = u64::try_from(width).unwrap_or(0);
        shift(
            store,
            &mut scratch.one,
            values + from * w,
            values + (from + 1) * w,
            rest * width,
        );
        store.write(values + from * w, value);
    }
}

/// Removes edge `i` of the `count` edges of the arrays at `targets` and `values`, moving the later
/// ones down.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        place.1 < place.0,
    ensures
        run_of(final(store), arrays.0 as int, place.0 - 1)
            == run_of(old(store), arrays.0 as int, place.0 as int).remove(place.1 as int),
))]
pub(super) fn remove_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    place: (u32, u32),
    width: usize,
) {
    let ((targets, values), (count, i)) = (arrays, place);
    let (from, rest) = (u64::from(i), index(count - i - 1));
    shift(
        store,
        &mut scratch.one,
        targets + (from + 1) * 4,
        targets + from * 4,
        rest * 4,
    );
    if width > 0 {
        let w = u64::try_from(width).unwrap_or(0);
        shift(
            store,
            &mut scratch.one,
            values + (from + 1) * w,
            values + from * w,
            rest * width,
        );
    }
}

/// Inserts `target` (and `value`) into the ascending run of `count` edges at `targets`, which
/// has room for one more: the run stays ascending and gains `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        arrays.0 + 4 * count <= u64::MAX,
        count < u32::MAX,
        run_ascending(old(store), arrays.0 as int, count as int),
    ensures
        run_ascending(final(store), arrays.0 as int, count + 1),
        run_of(final(store), arrays.0 as int, count + 1).to_multiset()
            == run_of(old(store), arrays.0 as int, count as int).to_multiset().insert(edge.0),
))]
pub(super) fn insert_sorted<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    count: u32,
    edge: (u32, &[u8]),
) {
    let target = edge.0;
    let i = position_for(store, arrays.0, count, target);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = run_of(store, arrays.0 as int, count as int);
    }
    insert_at(store, scratch, arrays, (count, i), edge);
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        lemma_run_ascending(old(store), arrays.0 as int, count as int);
        lemma_insert_ascending(before, i as int, target);
        lemma_run_ascending(store, arrays.0 as int, count + 1);
    }
}

/// Removes edge `i` of the ascending run of `count` edges at `targets`: the run stays ascending
/// and loses that edge.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        place.1 < place.0,
        run_ascending(old(store), arrays.0 as int, place.0 as int),
    ensures
        run_ascending(final(store), arrays.0 as int, place.0 - 1),
        run_of(final(store), arrays.0 as int, place.0 - 1).to_multiset()
            == run_of(old(store), arrays.0 as int, place.0 as int).to_multiset().remove(
                word_of(old(store), arrays.0 + 4 * place.1),
            ),
))]
pub(super) fn remove_index<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    place: (u32, u32),
    width: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = run_of(store, arrays.0 as int, place.0 as int);
    }
    remove_at(store, scratch, arrays, place, width);
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        lemma_run_ascending(old(store), arrays.0 as int, place.0 as int);
        lemma_remove_ascending(before, place.1 as int);
        lemma_run_ascending(store, arrays.0 as int, place.0 - 1);
        assert(before[place.1 as int] == word_of(old(store), arrays.0 + 4 * place.1));
    }
}

/// The index of an edge to `target` among the `count` ascending targets at `at`, if there is
/// one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        at + 4 * count <= u64::MAX,
        run_ascending(store, at as int, count as int),
    ensures
        match r {
            Some(k) => k < count && word_of(store, at + 4 * k) == target,
            None => forall|k: int| 0 <= k < count ==> #[trigger] word_of(store, at + 4 * k) != target,
        },
))]
pub(super) fn find<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> Option<u32> {
    if count <= SCAN {
        let mut bytes = [0; SCAN_BYTES];
        read_run(store, at, count, &mut bytes);
        let k = index_of(&bytes, count, target);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < k implies #[trigger] word_of(store, at + 4 * j) != target by {
                assert(key_of(bytes@, j) == word_of(store, at + 4 * j));
            }
            if k < count {
                assert(key_of(bytes@, k as int) == word_of(store, at + 4 * k));
            }
        }
        return if k < count { Some(k) } else { None };
    }
    let i = lower_bound(store, at, count, target);
    if i < count && word(store, at + u64::from(i) * 4) == target {
        Some(i)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < count implies #[trigger] word_of(store, at + 4 * k) != target by {
                if k >= i {
                    assert(word_of(store, at + 4 * i) <= word_of(store, at + 4 * k));
                }
            }
        }
        None
    }
}
