//! The extents that list a record's heads: finding where a key goes, and moving, laying and
//! putting heads there.

#[cfg(verus_keep_ghost)]
use super::MOST;
use super::{LIST, RECORD, STRIDE};
#[cfg(verus_keep_ghost)]
use super::{base_of, entries, lemma_kept, lemma_rank_at, listed, ordered, rank_in, rank_of};
use crate::bucket::{FULL, Head, Slot};
use crate::edge::Key;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, u64_bytes, window};
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, bytes_of, lemma_inside, lemma_window, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Moves the `len` heads of the list at `list` (its offset and class) to a new extent of the
/// smallest class with room for one more, giving the old one back; returns the new offset and
/// class.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        list.1.valid(),
        old(store).owns(list.0 as int, size_of(list.1.id()) as int),
        list.0 + size_of(list.1.id()) <= u64::MAX,
        list.1.id() == SLAB_CLASSES ==> list.0 % PAGE == 0,
        list.0 % 16 == 0,
        STRIDE * len <= size_of(list.1.id()),
        len < MOST,
        size_of(list.1.id()) < STRIDE * len + STRIDE,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        r matches Some((to, larger)) && {
            &&& larger.valid()
            &&& larger.id() <= SLAB_CLASSES
            &&& STRIDE * (len + 1) <= size_of(larger.id())
            &&& final(store).owns(to as int, size_of(larger.id()) as int)
            &&& to + size_of(larger.id()) <= u64::MAX
            &&& larger.id() == SLAB_CLASSES ==> to % PAGE == 0
            &&& to % 16 == 0
            &&& bytes_of(final(store).owned(), to as nat, (STRIDE * len) as nat)
                == bytes_of(old(store).owned(), list.0 as nat, (STRIDE * len) as nat)
            &&& forall|a: nat| to <= a < to + size_of(larger.id()) ==> !#[trigger] old(store).owned().contains_key(a)
        },
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(list.0 <= a < list.0 + size_of(list.1.id()))
            ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
))]
pub(super) fn relocate<M: Memory>(
    store: &mut Store<M>,
    list: (u64, Class),
    len: u8,
) -> Option<(u64, Class)> {
    let larger = Class::fitting(STRIDE * (u64::from(len) + 1))?;
    #[cfg(verus_keep_ghost)]
    proof! {
        larger.lemma_valid();
    }
    let moved = move_list(store, list, len, larger)?;
    Some((moved, larger))
}

/// Moves the `len` heads of the list at `list` (its offset and class) to a new extent of class
/// `to`, giving the old one back; returns the new offset.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        list.1.valid(),
        to.valid(),
        old(store).owns(list.0 as int, size_of(list.1.id()) as int),
        list.0 + size_of(list.1.id()) <= u64::MAX,
        list.1.id() == SLAB_CLASSES ==> list.0 % PAGE == 0,
        list.0 % 16 == 0,
        STRIDE * len <= size_of(list.1.id()),
        STRIDE * len <= size_of(to.id()),
        len <= MOST,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() + 1 >= old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        r is None ==> *final(store) == *old(store),
        r matches Some(moved) && {
            &&& final(store).owns(moved as int, size_of(to.id()) as int)
            &&& moved + size_of(to.id()) <= u64::MAX
            &&& to.id() == SLAB_CLASSES ==> moved % PAGE == 0
            &&& moved % 16 == 0
            &&& bytes_of(final(store).owned(), moved as nat, (STRIDE * len) as nat)
                == bytes_of(old(store).owned(), list.0 as nat, (STRIDE * len) as nat)
            &&& forall|a: nat| moved <= a < moved + size_of(to.id()) ==> !#[trigger] old(store).owned().contains_key(a)
        },
        forall|a: nat| #[trigger] old(store).owned().contains_key(a) && !(list.0 <= a < list.0 + size_of(list.1.id()))
            ==> final(store).owned().contains_key(a) && final(store).owned()[a] == old(store).owned()[a],
))]
pub(super) fn move_list<M: Memory>(
    store: &mut Store<M>,
    list: (u64, Class),
    len: u8,
    to: Class,
) -> Option<u64> {
    let (base, class) = list;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
        let ghost size = size_of(class.id());
        let ghost n = STRIDE * len;
    }
    let mut bytes = [0; 4096];
    let used = bytes.get_mut(..usize::from(len) * 24)?;
    let moved = store.take(to);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost taken = store.owned();
        assert(before.submap_of(taken));
        assert forall|a: nat| base <= a < base + size implies #[trigger] taken.dom().contains(a) by {
            assert(before.dom().contains(a));
        }
    }
    store.read(base, used);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|a: nat| (base as nat) <= a < (base as nat) + (n as nat) implies #[trigger] before.contains_key(a) && taken[a] == before[a] by {
            assert(before.dom().contains(a));
            assert(taken.dom().contains(a));
        }
        assert(n <= size);
        lemma_kept(taken, before, base as nat, n as nat);
    }
    store.write(moved, used);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost copied = store.owned();
        assert(copied.dom() == taken.dom());
        lemma_inside(taken, moved as int, used@, 0, n as int);
        assert(used@.subrange(0, n as int) =~= used@);
    }
    store.give(class, base);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes_of(store.owned(), moved as nat, n as nat) == bytes_of(copied, moved as nat, n as nat)) by {
            assert forall|a: nat| moved <= a < moved + n implies #[trigger] copied.contains_key(a)
                && store.owned()[a] == copied[a] by {
                assert(!before.contains_key(a));
            }
            lemma_kept(store.owned(), copied, moved as nat, n as nat);
        }
        assert forall|a: nat| #[trigger] before.contains_key(a) && !(base <= a < base + size)
            implies store.owned().contains_key(a) && store.owned()[a] == before[a] by {
            assert(before.dom().contains(a));
            assert(taken.dom().contains(a));
            assert(taken[a] == before[a]);
            assert(!(moved <= a < moved + size_of(to.id())));
        }
        assert forall|a: nat| moved <= a < moved + size_of(to.id()) implies #[trigger] store.owned().dom().contains(a) by {
            assert(!before.contains_key(a));
        }
        store.lemma_bounded(moved as int, size_of(to.id()) as int);
    }
    Some(moved)
}

/// The first bytes of a record naming a list of `count` heads at `base` of an extent of `class`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@.len() == RECORD,
        r@[0] == LIST,
        r@[1] == count,
        r@[2] == class,
        base_of(r@) == base,
))]
pub(super) fn list_front(count: u8, class: u8, base: u64) -> [u8; RECORD] {
    let mut bytes = [0; RECORD];
    bytes[0] = LIST;
    bytes[1] = count;
    bytes[2] = class;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost named = bytes@;
    }
    le::put_u64(&mut bytes, 8, base);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@[0] == named[0] && bytes@[1] == named[1] && bytes@[2] == named[2]);
        le::lemma_u64();
        assert(window(bytes@, 8, 8) =~= u64_bytes(base));
    }
    bytes
}

/// Whether byte `k` of a record is one a list leaves free for hints ([`super::HINTS`]).
#[cfg(verus_keep_ghost)]
verus! {

pub(super) open spec fn hint_byte(k: int) -> bool {
    (3 <= k <= 7) || (16 <= k <= 23)
}

/// Record bytes `a` keep what `b` says of a list but its length and hints: shape, class, base and
/// every byte past the edge part.
pub(super) open spec fn kept_front(a: Seq<u8>, b: Seq<u8>) -> bool {
    &&& a.len() == b.len()
    &&& a[0] == b[0]
    &&& a[2] == b[2]
    &&& window(a, 8, 8) == window(b, 8, 8)
    &&& forall|k: int| RECORD <= k < a.len() ==> #[trigger] a[k] == b[k]
}

/// Record bytes whose count alone changed from `b` to `counted`, then whose hints alone changed to
/// `a`, keep what `b` says of the list but its length and hints.
pub(super) proof fn lemma_counted(a: Seq<u8>, counted: Seq<u8>, b: Seq<u8>)
    requires
        b.len() >= RECORD,
        counted == b.update(1, counted[1]),
        a.len() == counted.len(),
        forall|k: int| 0 <= k < a.len() && !hint_byte(k) ==> #[trigger] a[k] == counted[k],
    ensures
        kept_front(a, b),
{
    assert(!hint_byte(0) && !hint_byte(2));
    assert(window(a, 8, 8) =~= window(counted, 8, 8));
    assert(window(counted, 8, 8) =~= window(b, 8, 8));
    assert forall|k: int| RECORD <= k < a.len() implies #[trigger] a[k] == b[k] by {
        assert(!hint_byte(k));
        assert(a[k] == counted[k]);
    }
}

} // verus!

/// The record byte that hints at the key of a list's `j`-th head: bytes 3 to 7, then 16 to 23.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        j < super::HINTS,
    ensures
        hint_byte(r as int),
        r < RECORD,
))]
pub(super) fn hint_at(j: u8) -> usize {
    if j < 5 {
        3 + usize::from(j)
    } else {
        11 + usize::from(j)
    }
}

/// Hints at `key` for the `j`-th head of a list in its record's `bytes`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        j < super::HINTS,
        old(bytes)@.len() >= RECORD,
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        forall|k: int| 0 <= k < final(bytes)@.len() && !hint_byte(k) ==> #[trigger] final(bytes)@[k] == old(bytes)@[k],
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(super) fn hint(bytes: &mut [u8], j: u8, key: Key) {
    bytes[hint_at(j)] = super::hint_of(key);
}

/// Moves the hints of the heads of a list of `len` from the `p`-th on one place later, for a head
/// put in at `p`; past the hinted heads nothing moves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        p <= len,
        old(bytes)@.len() >= RECORD,
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        forall|k: int| 0 <= k < final(bytes)@.len() && !hint_byte(k) ==> #[trigger] final(bytes)@[k] == old(bytes)@[k],
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(super) fn shift_hints(bytes: &mut [u8], p: u8, len: u8) {
    let last = super::HINTS - 1;
    let mut j = if len < last { len } else { last };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            last == super::HINTS - 1,
            j <= last,
            old(bytes)@.len() >= RECORD,
            bytes@.len() == old(bytes)@.len(),
            forall|k: int| 0 <= k < bytes@.len() && !hint_byte(k) ==> #[trigger] bytes@[k] == old(bytes)@[k],
        decreases j,
    ))]
    while j > p {
        let from = bytes[hint_at(j - 1)];
        bytes[hint_at(j)] = from;
        j -= 1;
    }
}

/// Moves the hints of the heads of a list of `len` after the `p`-th one place earlier, for the
/// head taken out at `p`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(bytes)@.len() >= RECORD,
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        forall|k: int| 0 <= k < final(bytes)@.len() && !hint_byte(k) ==> #[trigger] final(bytes)@[k] == old(bytes)@[k],
))]
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
pub(super) fn close_hints(bytes: &mut [u8], p: u8, len: u8) {
    let last = super::HINTS - 1;
    let end = if len < last { len } else { last };
    let mut j = p;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            last == super::HINTS - 1,
            end <= last,
            old(bytes)@.len() >= RECORD,
            bytes@.len() == old(bytes)@.len(),
            forall|k: int| 0 <= k < bytes@.len() && !hint_byte(k) ==> #[trigger] bytes@[k] == old(bytes)@[k],
        decreases end - j,
    ))]
    while j < end {
        let from = bytes[hint_at(j + 1)];
        bytes[hint_at(j)] = from;
        j += 1;
    }
}

/// Hints at the keys of a list made of the heads of a pair and `fresh` put in at `p`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        p <= 2,
        old(bytes)@.len() >= RECORD,
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        forall|k: int| 0 <= k < final(bytes)@.len() && !hint_byte(k) ==> #[trigger] final(bytes)@[k] == old(bytes)@[k],
))]
pub(super) fn hint_three(bytes: &mut [u8], moved: (Head, Option<Head>), fresh: &Head, p: u8) {
    hint(bytes, p, fresh.key());
    hint(
        bytes,
        match p {
            0 => 1,
            _ => 0,
        },
        moved.0.key(),
    );
    if let Some(second) = moved.1 {
        hint(bytes, if p <= 1 { 2 } else { 1 }, second.key());
    }
}

/// Hints at the key of `fresh`, put in at `at.0` of a list of `at.1`, moving the later hints on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        at.0 <= at.1,
        old(bytes)@.len() >= RECORD,
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        forall|k: int| 0 <= k < final(bytes)@.len() && !hint_byte(k) ==> #[trigger] final(bytes)@[k] == old(bytes)@[k],
))]
pub(super) fn hint_put(bytes: &mut [u8], at: (u8, u8), fresh: &Head) {
    if at.0 < super::HINTS {
        shift_hints(bytes, at.0, at.1);
        hint(bytes, at.0, fresh.key());
    }
}

/// The front of a list made of the heads of a pair and `fresh` put in at `p`, with its hints.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        pair.2 <= 2,
    ensures
        r@.len() == RECORD,
        r@[0] == LIST,
        r@[1] == count,
        r@[2] == class,
        base_of(r@) == base,
))]
pub(super) fn hinted_front(
    count: u8,
    class: u8,
    base: u64,
    pair: ((Head, Option<Head>), &Head, u8),
) -> [u8; RECORD] {
    let mut bytes = list_front(count, class, base);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost front = bytes@;
    }
    hint_three(&mut bytes, pair.0, pair.1, pair.2);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(window(bytes@, 8, 8) =~= window(front, 8, 8));
    }
    bytes
}

/// Counts one more head, `fresh` put in at `at.0` of a list of `at.1`, in the record's `bytes`,
/// and hints at it.
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        at.0 <= at.1 < 255,
        old(bytes)@.len() >= RECORD,
    ensures
        final(bytes)@[1] == at.1 + 1,
        kept_front(final(bytes)@, old(bytes)@),
))]
pub(super) fn count_in(bytes: &mut [u8], at: (u8, u8), fresh: &Head) {
    bytes[1] = at.1 + 1;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost counted = bytes@;
    }
    hint_put(bytes, at, fresh);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_counted(bytes@, counted, old(bytes)@);
    }
}

/// Counts one head fewer, the one taken out at `p`, in the record's `bytes` of a list now `len`
/// long, and moves the later hints back.
#[expect(
    clippy::indexing_slicing,
    reason = "Verus proves the indices in bounds"
)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(bytes)@.len() >= RECORD,
    ensures
        final(bytes)@[1] == len,
        kept_front(final(bytes)@, old(bytes)@),
))]
pub(super) fn count_out(bytes: &mut [u8], p: u8, len: u8) {
    bytes[1] = len;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost counted = bytes@;
    }
    close_hints(bytes, p, len);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_counted(bytes@, counted, old(bytes)@);
    }
}

/// Where `fresh` goes among the heads of a pair, rising by key: after those that rank no higher.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ordered(listed(moved)),
    ensures
        r <= listed(moved).len(),
        forall|i: int| 0 <= i < r ==> #[trigger] rank_of(listed(moved)[i].spec_key()) <= rank_of(fresh.spec_key()),
        forall|i: int| r <= i < listed(moved).len() ==> #[trigger] rank_of(listed(moved)[i].spec_key()) >= rank_of(fresh.spec_key()),
))]
pub(super) fn rank_among(moved: (Head, Option<Head>), fresh: &Head) -> u8 {
    let r = rank(fresh.key());
    if r < rank(moved.0.key()) {
        #[cfg(verus_keep_ghost)]
        proof! {
            if moved.1 is Some {
                assert(rank_of(listed(moved)[0].spec_key()) < rank_of(listed(moved)[1].spec_key()));
            }
        }
        return 0;
    }
    let Some(h) = moved.1 else {
        return 1;
    };
    if r < rank(h.key()) { 1 } else { 2 }
}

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

/// Writes `moved`'s heads to a new list at `base`, with `fresh` put at entry `p` among them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(base as int, STRIDE * 3),
        base + STRIDE * 3 <= u64::MAX,
        p <= listed(moved).len(),
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|i: int| 0 <= i <= listed(moved).len() ==> #[trigger] listed(moved).insert(p as int, fresh)[i].written(Slot::Full,
            bytes_of(final(store).owned(), (base + STRIDE * i) as nat, FULL as nat)),
        forall|a: nat| old(store).owned().contains_key(a) && !(base <= a < base + STRIDE * 3)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
))]
pub(super) fn lay<M: Memory>(
    store: &mut Store<M>,
    base: u64,
    moved: (Head, Option<Head>),
    fresh: Head,
    p: u8,
) {
    let len: u8 = match moved.1 {
        Some(_) => 2,
        None => 1,
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost later = listed(moved).insert(p as int, fresh);
        listed(moved).insert_ensures(p as int, fresh);
        let ghost start = *store;
    }
    let mut i: u8 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            store.id() == start.id(),
            store.spare() == start.spare(),
            store.nodes() == start.nodes(),
            forall|k: int| #[trigger] store.spec_record_at(k) == start.spec_record_at(k),
            forall|k: int| #[trigger] store.record_bytes(k) == start.record_bytes(k),
            store.owned().dom() == start.owned().dom(),
            start.owns(base as int, STRIDE * 3),
            base + STRIDE * 3 <= u64::MAX,
            len as int == listed(moved).len(),
            p <= len,
            later == listed(moved).insert(p as int, fresh),
            later.len() == len + 1,
            i <= len + 1,
            forall|k: int| 0 <= k < i ==> #[trigger] later[k].written(Slot::Full,
                bytes_of(store.owned(), (base + STRIDE * k) as nat, FULL as nat)),
            forall|a: nat| start.owned().contains_key(a) && !(base <= a < base + STRIDE * 3)
                ==> #[trigger] store.owned()[a] == start.owned()[a],
        decreases len + 1 - i,
    ))]
    while i <= len {
        let head = pick(moved, fresh, p, i);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = store.owned();
            assert forall|a: nat| base + STRIDE * i <= a < base + STRIDE * i + FULL implies #[trigger] store.owned().dom().contains(a) by {
                assert(start.owned().dom().contains(a));
            }
        }
        write_full(store, base + u64::from(i) * STRIDE, &head);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < i implies #[trigger] later[k].written(Slot::Full,
                bytes_of(store.owned(), (base + STRIDE * k) as nat, FULL as nat)) by {
                lemma_kept(store.owned(), was, (base + STRIDE * k) as nat, FULL as nat);
            }
        }
        i += 1;
    }
}

/// Head `i` of `moved`'s heads with `fresh` put at `p` among them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        p <= listed(moved).len(),
        i <= listed(moved).len(),
    ensures
        r == listed(moved).insert(p as int, fresh)[i as int],
))]
fn pick(moved: (Head, Option<Head>), fresh: Head, p: u8, i: u8) -> Head {
    if i == p {
        return fresh;
    }
    let k = if i < p { i } else { i - 1 };
    #[cfg(verus_keep_ghost)]
    proof! {
        listed(moved).insert_ensures(p as int, fresh);
        assert(0 <= k < listed(moved).len());
    }
    match moved.1 {
        Some(h) if k == 1 => h,
        _ => moved.0,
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
pub(super) fn write_full<M: Memory>(store: &mut Store<M>, at: u64, head: &Head) {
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
