//! The entries of a tree's leaves, each a full head [`STRIDE`] bytes apart: finding where a key
//! goes, and putting, shifting and closing entries there.

#[cfg(verus_keep_ghost)]
use super::MOST;
#[cfg(verus_keep_ghost)]
use super::RECORD;
use super::STRIDE;
#[cfg(verus_keep_ghost)]
use super::{base_of, entries, lemma_kept, lemma_rank_at, listed, ordered, rank_in, rank_of};
use crate::bucket::{FULL, Head, Slot};
use crate::edge::Key;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u64_bytes, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_window, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Puts `fresh` at entry `p` of the `list.1` entries of the list at `list.0`, moving those from
/// there one entry on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        list.1 < MOST,
        p <= list.1,
        old(store).owns(list.0 as int, STRIDE * list.1 + STRIDE),
        list.0 + STRIDE * list.1 + STRIDE <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|i: int| 0 <= i < p ==> #[trigger] bytes_of(final(store).owned(), (list.0 + STRIDE * i) as nat, FULL as nat)
            == bytes_of(old(store).owned(), (list.0 + STRIDE * i) as nat, FULL as nat),
        forall|i: int| p < i <= list.1 ==> #[trigger] bytes_of(final(store).owned(), (list.0 + STRIDE * i) as nat, FULL as nat)
            == bytes_of(old(store).owned(), (list.0 + STRIDE * (i - 1)) as nat, FULL as nat),
        fresh.written(Slot::Full, bytes_of(final(store).owned(), (list.0 + STRIDE * p) as nat, FULL as nat)),
        forall|a: nat| old(store).owned().contains_key(a) && !(list.0 <= a < list.0 + STRIDE * list.1 + STRIDE)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
        r == list.0 + STRIDE * p,
))]
pub(super) fn put_entry<M: Memory>(
    store: &mut Store<M>,
    list: (u64, u8),
    p: u8,
    fresh: &Head,
) -> u64 {
    let base = list.0;
    let len = list.1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(STRIDE * p <= STRIDE * len) by (nonlinear_arith)
            requires p <= len;
        assert(STRIDE * (len - p) + STRIDE * p == STRIDE * len) by (nonlinear_arith);
    }
    let at = base + u64::from(p) * STRIDE;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start = *store;
        let ghost n = STRIDE * len;
        let ghost tail = (STRIDE * (len - p)) as nat;
    }
    shift(store, at, len - p);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost shifted = *store;
    }
    write_full(store, at, fresh);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < p implies #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat)
            == bytes_of(start.owned(), (base + STRIDE * i) as nat, FULL as nat) by {
            assert(STRIDE * i + STRIDE <= STRIDE * p) by (nonlinear_arith)
                requires 0 <= i < p;
            assert forall|a: nat| (base + STRIDE * i) as nat <= a < (base + STRIDE * i) as nat + (FULL as nat)
                implies #[trigger] start.owned().contains_key(a) && store.owned()[a] == start.owned()[a] by {
                assert(start.owned().dom().contains(a));
                assert(shifted.owned().dom().contains(a));
            }
            lemma_kept(store.owned(), start.owned(), (base + STRIDE * i) as nat, FULL as nat);
        }
        assert forall|i: int| p < i <= len implies #[trigger] bytes_of(store.owned(), (base + STRIDE * i) as nat, FULL as nat)
            == bytes_of(start.owned(), (base + STRIDE * (i - 1)) as nat, FULL as nat) by {
            assert(STRIDE * (i - 1) == STRIDE * i - STRIDE) by (nonlinear_arith);
            assert(STRIDE * p + STRIDE <= STRIDE * i) by (nonlinear_arith)
                requires p < i;
            assert(STRIDE * i <= STRIDE * len) by (nonlinear_arith)
                requires i <= len;
            let j = (STRIDE * (i - 1) - STRIDE * p) as nat;
            lemma_window(shifted.owned(), (at + STRIDE) as nat, tail, j, FULL as nat);
            lemma_window(start.owned(), at as nat, tail, j, FULL as nat);
            assert forall|a: nat| (base + STRIDE * i) as nat <= a < (base + STRIDE * i) as nat + (FULL as nat)
                implies #[trigger] shifted.owned().contains_key(a) && store.owned()[a] == shifted.owned()[a] by {
                assert(shifted.owned().dom().contains(a));
            }
            lemma_kept(store.owned(), shifted.owned(), (base + STRIDE * i) as nat, FULL as nat);
        }
    }
    at
}

/// Moves the `count` entries at `at` one entry on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        count <= MOST,
        old(store).owns(at as int, STRIDE * count + STRIDE),
        at + STRIDE * count + STRIDE <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        bytes_of(final(store).owned(), (at + STRIDE) as nat, (STRIDE * count) as nat)
            == bytes_of(old(store).owned(), at as nat, (STRIDE * count) as nat),
        forall|a: nat| old(store).owned().contains_key(a) && !(at + STRIDE <= a < at + STRIDE + STRIDE * count)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
))]
pub(super) fn shift<M: Memory>(store: &mut Store<M>, at: u64, count: u8) {
    let mut bytes = [0; 4096];
    let Some(used) = bytes.get_mut(..usize::from(count) * 24) else {
        return;
    };
    store.read(at, used);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        let ghost n = STRIDE * count;
    }
    store.write(at + STRIDE, used);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_inside(before, (at + STRIDE) as int, used@, 0, n as int);
        assert(used@.subrange(0, n as int) =~= used@);
    }
}

/// Moves the `count` entries after the one at `at` one entry back, over it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        count <= MOST,
        old(store).owns(at as int, STRIDE * count + STRIDE),
        at + STRIDE * count + STRIDE <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        bytes_of(final(store).owned(), at as nat, (STRIDE * count) as nat)
            == bytes_of(old(store).owned(), (at + STRIDE) as nat, (STRIDE * count) as nat),
        forall|a: nat| old(store).owned().contains_key(a) && !(at <= a < at + STRIDE * count)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
))]
pub(super) fn close<M: Memory>(store: &mut Store<M>, at: u64, count: u8) {
    let mut bytes = [0; 4096];
    let Some(used) = bytes.get_mut(..usize::from(count) * 24) else {
        return;
    };
    store.read(at + STRIDE, used);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        let ghost n = STRIDE * count;
    }
    store.write(at, used);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_inside(before, at as int, used@, 0, n as int);
        assert(used@.subrange(0, n as int) =~= used@);
    }
}

/// Writes `head` as a full head at `at`, which the graph owns.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(at as int, FULL as int),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        head.written(Slot::Full, bytes_of(final(store).owned(), at as nat, FULL as nat)),
        forall|a: nat| old(store).owned().contains_key(a) && !(at <= a < at + FULL)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
))]
pub(in crate::record) fn write_full<M: Memory>(store: &mut Store<M>, at: u64, head: &Head) {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::bucket::lemma_least_small(*head);
    }
    let mut out = [0; FULL];
    let len = head.encode(Slot::Full, &mut out);
    let data = le::slice(&out, 0, len);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        assert(data@ =~= out@.subrange(0, FULL as int));
    }
    store.write(at, data);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_inside(before, at as int, data@, 0, FULL as int);
        assert(data@.subrange(0, FULL as int) =~= data@);
        head.lemma_prefix(Slot::Full, out@, data@);
    }
}

/// The rank of `key` (`rank_of`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == rank_of(key),
))]
pub(crate) fn rank(key: Key) -> u32 {
    u32::from(key.label().id()) * 4 + u32::from(key.direction().bit())
}

/// The rank of the key of the full head at `at`, which the graph owns.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        store.owns(at as int, 3),
    ensures
        r == rank_in(bytes_of(store.owned(), at as nat, 3)),
))]
pub(super) fn rank_at<M: Memory>(store: &Store<M>, at: u64) -> u32 {
    let mut bytes = [0; 3];
    store.read(at, &mut bytes);
    let flags = bytes[2];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(fits(bytes@, 0, 2));
    }
    u32::from(le::u16_at(&bytes, 0)) * 4 + u32::from(flags & 3)
}

/// The first of the `len` heads of the list at `base`, `heads` in rising order, whose key ranks
/// at least `rank`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        heads.len() == len,
        base + STRIDE * len <= u64::MAX,
        entries(store, base as int, heads),
        ordered(heads),
    ensures
        r <= len,
        forall|i: int| 0 <= i < r ==> #[trigger] rank_of(heads[i].spec_key()) < rank,
        forall|i: int| r <= i < len ==> #[trigger] rank_of(heads[i].spec_key()) >= rank,
))]
pub(super) fn seek<M: Memory>(store: &Store<M>, base: u64, len: u8, rank: u32) -> u8 {
    let mut lo: u8 = 0;
    let mut hi: u8 = len;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            heads.len() == len,
            base + STRIDE * len <= u64::MAX,
            entries(store, base as int, heads),
            ordered(heads),
            lo <= hi <= len,
            forall|i: int| 0 <= i < lo ==> #[trigger] rank_of(heads[i].spec_key()) < rank,
            forall|i: int| hi <= i < len ==> #[trigger] rank_of(heads[i].spec_key()) >= rank,
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(STRIDE * mid <= STRIDE * len) by (nonlinear_arith)
                requires mid <= len;
            assert(heads[mid as int].fits(Slot::Full));
            lemma_rank_at(heads[mid as int], store.owned(), (base + STRIDE * mid) as nat);
        }
        if rank_at(store, base + u64::from(mid) * STRIDE) < rank {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < mid + 1 implies #[trigger] rank_of(heads[i].spec_key()) < rank by {
                    if i < mid {
                        assert(rank_of(heads[i].spec_key()) < rank_of(heads[mid as int].spec_key()));
                    }
                }
            }
            lo = mid + 1;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| mid <= i < len implies #[trigger] rank_of(heads[i].spec_key()) >= rank by {
                    if i > mid {
                        assert(rank_of(heads[mid as int].spec_key()) < rank_of(heads[i].spec_key()));
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}
