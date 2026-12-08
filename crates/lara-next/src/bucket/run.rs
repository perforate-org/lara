//! Inserting into and removing from a sorted run of targets in the store: a sorted array, or a
//! hub leaf's sorted part.
//!
//! # Proof
//!
//! Checked by Verus (`just verus-next`): [`insert_sorted`] keeps the run ascending and adds the
//! target to its multiset; [`remove_index`] keeps it ascending and takes the edge out of its
//! multiset. Every read and move of the run's bytes, [`read_run`], [`scan`], [`insert_at`] and
//! [`remove_at`], is proved against the bytes the store owns for the graph.

#[cfg(verus_keep_ghost)]
use super::SCRATCH;
#[cfg(verus_keep_ghost)]
use super::merge::{key_of, lemma_key};
use super::search::{lower_bound, word};
#[cfg(verus_keep_ghost)]
use super::search::{run_ascending, word_of};
use super::{Scratch, index, shift};
use crate::le;
#[cfg(verus_keep_ghost)]
use crate::le::{lemma_u32, u32_bytes, u32_of};
use crate::store::Store;
#[cfg(verus_keep_ghost)]
use crate::store::{bytes_of, owned, placed_map};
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

/// A write of `data` at `at` leaves the `len` owned bytes at `from`, outside it, as they were.
proof fn lemma_outside(map: Map<nat, u8>, at: int, data: Seq<u8>, from: int, len: int)
    requires
        0 <= from,
        0 <= len,
        owned(map, from, len),
        from + len <= at || at + data.len() <= from,
    ensures
        bytes_of(placed_map(map, at, data), from as nat, len as nat) == bytes_of(map, from as nat, len as nat),
{
    assert forall|k: int| 0 <= k < len implies #[trigger] bytes_of(placed_map(map, at, data), from as nat, len as nat)[k]
        == bytes_of(map, from as nat, len as nat)[k] by {
        assert(map.dom().contains((from + k) as nat));
    }
    assert(bytes_of(placed_map(map, at, data), from as nat, len as nat) =~= bytes_of(map, from as nat, len as nat));
}

/// After a write of `data` at `at`, the `len` bytes from byte `j` of it are `data`'s.
proof fn lemma_inside(map: Map<nat, u8>, at: int, data: Seq<u8>, j: int, len: int)
    requires
        0 <= at,
        0 <= j,
        0 <= len,
        j + len <= data.len(),
        owned(map, at, data.len() as int),
    ensures
        bytes_of(placed_map(map, at, data), (at + j) as nat, len as nat) == data.subrange(j, j + len),
{
    assert forall|k: int| 0 <= k < len implies #[trigger] bytes_of(placed_map(map, at, data), (at + j) as nat, len as nat)[k]
        == data.subrange(j, j + len)[k] by {
        assert(map.dom().contains((at + j + k) as nat));
    }
    assert(bytes_of(placed_map(map, at, data), (at + j) as nat, len as nat) =~= data.subrange(j, j + len));
}

/// Four of the `len` bytes `map` holds at `at`, from byte `j`, are the four it holds there.
proof fn lemma_within(map: Map<nat, u8>, at: int, len: int, j: int)
    requires
        0 <= at,
        0 <= j,
        j + 4 <= len,
    ensures
        bytes_of(map, at as nat, len as nat).subrange(j, j + 4) == bytes_of(map, (at + j) as nat, 4),
{
    assert(bytes_of(map, at as nat, len as nat).subrange(j, j + 4) =~= bytes_of(map, (at + j) as nat, 4));
}

/// Whether the `count + room` edges of the arrays at `arrays`, values `width` bytes wide, are the
/// graph's, apart from each other, and fit a scratch buffer.
pub(super) open spec fn arrays_wf<M>(store: &Store<M>, arrays: (u64, u64), count: int, width: int) -> bool {
    let (targets, values) = arrays;
    &&& store.owns(targets as int, 4 * count)
    &&& targets + 4 * count <= u64::MAX
    &&& 4 * count <= SCRATCH
    &&& width * count <= SCRATCH
    &&& width > 0 ==> {
        &&& store.owns(values as int, width * count)
        &&& values + width * count <= u64::MAX
        &&& (targets + 4 * count <= values || values + width * count <= targets)
    }
}

/// Target `k` of `bytes`, whose first `len` bytes were read from `map` at `at`, is the `u32`
/// `map` holds at `at + 4 * k`.
proof fn lemma_read_key(bytes: Seq<u8>, map: Map<nat, u8>, at: int, len: int, k: int)
    requires
        0 <= at,
        0 <= k,
        4 * k + 4 <= len <= bytes.len(),
        bytes.subrange(0, len) == bytes_of(map, at as nat, len as nat),
    ensures
        key_of(bytes, k) == u32_of(bytes_of(map, (at + 4 * k) as nat, 4)),
{
    let word = seq![bytes[4 * k], bytes[4 * k + 1], bytes[4 * k + 2], bytes[4 * k + 3]];
    lemma_key(bytes, k, word);
    let read = bytes.subrange(0, len);
    assert(read[4 * k] == bytes[4 * k] && read[4 * k + 1] == bytes[4 * k + 1]);
    assert(read[4 * k + 2] == bytes[4 * k + 2] && read[4 * k + 3] == bytes[4 * k + 3]);
    assert(bytes_of(map, (at + 4 * k) as nat, 4) =~= word);
}

} // verus!

/// Reads the `count` targets at `at` (at most [`SCAN`]) into `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        store.owns(at as int, 4 * count),
        count <= SCAN,
    ensures
        forall|k: int| 0 <= k < count ==> #[trigger] key_of(final(bytes)@, k) == word_of(store, at + 4 * k),
))]
fn read_run<M: Memory>(store: &Store<M>, at: u64, count: u32, bytes: &mut [u8; SCAN_BYTES]) {
    let len = index(count) * 4;
    if let Some(part) = bytes.get_mut(..len) {
        store.read(at, part);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bytes@.subrange(0, len as int) == part@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < count implies #[trigger] key_of(bytes@, k) == word_of(store, at + 4 * k) by {
            lemma_read_key(bytes@, store.owned(), at as int, len as int, k);
        }
    }
}

/// Where a scan of a run read whole stops.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum Stop {
    /// At the first target equal to the one sought.
    Equal,
    /// At the first target above the one sought.
    Above,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Stop {
    /// Whether the scan stops at `key` when it seeks `target`.
    closed spec fn spec_at(self, key: u32, target: u32) -> bool {
        match self {
            Stop::Equal => key == target,
            Stop::Above => key > target,
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Stop {
    /// Whether the scan stops at `key` when it seeks `target`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.spec_at(key, target),
    ))]
    #[inline]
    const fn at(self, key: u32, target: u32) -> bool {
        match self {
            Self::Equal => key == target,
            Self::Above => key > target,
        }
    }
}

/// How many of the first `count` targets of `bytes` come before the first one `stop` stops at
/// when seeking `target`: `count` if none.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= SCAN,
    ensures
        r <= count,
        forall|j: int| 0 <= j < r ==> !stop.spec_at(#[trigger] key_of(bytes@, j), target),
        r < count ==> stop.spec_at(key_of(bytes@, r as int), target),
))]
#[inline]
fn scan(bytes: &[u8; SCAN_BYTES], count: u32, target: u32, stop: Stop) -> u32 {
    let n = if count < SCAN { count } else { SCAN };
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == count,
            n <= SCAN,
            forall|j: int| 0 <= j < k ==> !stop.spec_at(#[trigger] key_of(bytes@, j), target),
        decreases n - k,
    ))]
    while k < n {
        if stop.at(scanned(bytes, k), target) {
            return k;
        }
        k += 1;
    }
    n
}

/// Target `k` of a run read whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        k < SCAN,
    ensures
        r == key_of(bytes@, k as int),
))]
#[expect(
    clippy::indexing_slicing,
    reason = "in bounds, as Verus proves; the compiler drops the checks"
)]
fn scanned(bytes: &[u8; SCAN_BYTES], k: u32) -> u32 {
    let at = index(k) * 4;
    let word = [bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_key(bytes@, k as int, word@);
    }
    le::u32_from(word)
}

/// Where `target` goes in the ascending run of `count` targets at `at`: after every one below
/// it, and before every one above it.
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
        forall|k: int| r <= k < count ==> target <= #[trigger] word_of(store, at + 4 * k),
))]
pub(super) fn position_for<M: Memory>(store: &Store<M>, at: u64, count: u32, target: u32) -> u32 {
    if count <= SCAN {
        let mut bytes = [0; SCAN_BYTES];
        read_run(store, at, count, &mut bytes);
        let k = scan(&bytes, count, target, Stop::Above);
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        place.1 <= place.0,
        arrays_wf(old(store), arrays, place.0 + 1, edge.1@.len() as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        final(scratch).ready(),
        run_of(final(store), arrays.0 as int, place.0 + 1)
            == run_of(old(store), arrays.0 as int, place.0 as int).insert(place.1 as int, edge.0),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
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
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
        let ghost t = targets as int;
        let ghost moved = bytes_of(o0, (t + 4 * i) as nat, (4 * rest) as nat);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        targets + from * 4,
        targets + from * 4 + 4,
        rest * 4,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o1 = store.owned();
    }
    let word = le::u32_to(target);
    store.write(targets + from * 4, word.as_slice());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o2 = store.owned();
    }
    if width > 0 {
        let w = width as u64;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((from + 1) * w + rest * width <= width * (count + 1)) by (nonlinear_arith)
                requires from + rest == count, w == width;
            assert(from * w + w == (from + 1) * w) by (nonlinear_arith);
        }
        shift(
            store,
            scratch.one.as_mut_slice(),
            values + from * w,
            values + (from + 1) * w,
            rest * width,
        );
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost o3 = store.owned();
        }
        store.write(values + from * w, value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = values as int;
            assert forall|k: int| 0 <= k <= count implies #[trigger] bytes_of(store.owned(), (t + 4 * k) as nat, 4)
                == bytes_of(o2, (t + 4 * k) as nat, 4) by {
                lemma_outside(o2, v + (i + 1) * width, bytes_of(o2, (v + i * width) as nat, (rest * width) as nat), t + 4 * k, 4);
                lemma_outside(o3, v + i * width, value@, t + 4 * k, 4);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u32();
        let before = run_of(old(store), t, count as int);
        let after = run_of(store, t, count + 1);
        assert forall|k: int| 0 <= k <= count implies #[trigger] after[k] == before.insert(i as int, target)[k] by {
            if k < i {
                lemma_outside(o1, t + 4 * i, word@, t + 4 * k, 4);
                lemma_outside(o0, t + 4 * i + 4, moved, t + 4 * k, 4);
            } else if k == i {
                lemma_inside(o1, t + 4 * i, word@, 0, 4);
                assert(word@.subrange(0, 4) =~= u32_bytes(target));
            } else {
                lemma_outside(o1, t + 4 * i, word@, t + 4 * k, 4);
                lemma_inside(o0, t + 4 * i + 4, moved, 4 * (k - i - 1), 4);
                lemma_within(o0, t + 4 * i, 4 * rest, 4 * (k - i - 1));
            }
        }
        assert(after =~= before.insert(i as int, target));
    }
}

/// Removes edge `i` of the `count` edges of the arrays at `targets` and `values`, moving the later
/// ones down.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        place.1 < place.0,
        arrays_wf(old(store), arrays, place.0 as int, width as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        final(scratch).ready(),
        run_of(final(store), arrays.0 as int, place.0 - 1)
            == run_of(old(store), arrays.0 as int, place.0 as int).remove(place.1 as int),
))]
#[expect(clippy::as_conversions, reason = "Verus has no `u64::from(usize)`")]
pub(super) fn remove_at<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    arrays: (u64, u64),
    place: (u32, u32),
    width: usize,
) {
    let ((targets, values), (count, i)) = (arrays, place);
    let (from, rest) = (u64::from(i), index(count - i - 1));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o0 = store.owned();
        let ghost t = targets as int;
        let ghost moved = bytes_of(o0, (t + 4 * i + 4) as nat, (4 * rest) as nat);
    }
    shift(
        store,
        scratch.one.as_mut_slice(),
        targets + (from + 1) * 4,
        targets + from * 4,
        rest * 4,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost o1 = store.owned();
    }
    if width > 0 {
        let w = width as u64;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((from + 1) * w + rest * width <= width * count) by (nonlinear_arith)
                requires from + rest + 1 == count, w == width;
            assert(from * w + w == (from + 1) * w) by (nonlinear_arith);
        }
        shift(
            store,
            scratch.one.as_mut_slice(),
            values + (from + 1) * w,
            values + from * w,
            rest * width,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            let v = values as int;
            assert forall|k: int| 0 <= k < count - 1 implies #[trigger] bytes_of(store.owned(), (t + 4 * k) as nat, 4)
                == bytes_of(o1, (t + 4 * k) as nat, 4) by {
                lemma_outside(o1, v + i * width, bytes_of(o1, (v + (i + 1) * width) as nat, (rest * width) as nat), t + 4 * k, 4);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let before = run_of(old(store), t, count as int);
        let after = run_of(store, t, count - 1);
        assert forall|k: int| 0 <= k < count - 1 implies #[trigger] after[k] == before.remove(i as int)[k] by {
            if k < i {
                lemma_outside(o0, t + 4 * i, moved, t + 4 * k, 4);
            } else {
                lemma_inside(o0, t + 4 * i, moved, 4 * (k - i), 4);
                lemma_within(o0, t + 4 * i + 4, 4 * rest, 4 * (k - i));
            }
        }
        assert(after =~= before.remove(i as int));
    }
}

/// Inserts `target` (and `value`) into the ascending run of `count` edges at `targets`, which
/// has room for one more: the run stays ascending and gains `target`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), arrays, count + 1, edge.1@.len() as int),
        count < u32::MAX,
        run_ascending(old(store), arrays.0 as int, count as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        final(scratch).ready(),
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
        old(store).wf(),
        old(scratch).ready(),
        arrays_wf(old(store), arrays, place.0 as int, width as int),
        place.1 < place.0,
        run_ascending(old(store), arrays.0 as int, place.0 as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).owned().dom() == old(store).owned().dom(),
        final(scratch).ready(),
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
        store.wf(),
        store.owns(at as int, 4 * count),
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
        let k = scan(&bytes, count, target, Stop::Equal);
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
