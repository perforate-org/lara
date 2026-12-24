//! Splicing a packed list: putting, dropping and widening heads, in place or in a new extent.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    Class, Entry, FULL, HINTS, Head, List, Memory, Scratch, Slot, Store, hint, le, prefix,
    record_sizes,
};

#[cfg(verus_keep_ghost)]
verus! {

/// The hints `kept` in the record of a list spliced from `list` at `index` by `change`: the ones
/// of `list` shifted past the change, and `next`, the list's first hint past the record's.
pub(super) open spec fn kept_from(kept: u64, list: List, index: int, change: Change<'_>, next: u8) -> bool {
    &&& index >= HINTS ==> kept == list.hints
    &&& index < HINTS ==> forall|j: int| 0 <= j < HINTS ==> #[trigger] byte_of(kept, j) == match change {
        Change::Put(head, _) => if j < index { byte_of(list.hints, j) } else if j == index {
            hint_of(head.spec_key())
        } else {
            byte_of(list.hints, j - 1)
        },
        Change::Swap(..) => byte_of(list.hints, j),
        Change::Drop => if j < index { byte_of(list.hints, j) } else if j < 7 { byte_of(list.hints, j + 1) } else { next },
    }
}

/// A hint the record keeps after a splice ([`kept_from`]) is the hint of the head it comes from,
/// or the new head's.
proof fn lemma_kept_hint<M: Memory>(before: &Store<M>, list: List, kept: u64, e: int, change: Change<'_>, j: int)
    requires
        kept_from(kept, list, e, change, if list.count > HINTS { list.ext(before)[list.count as int] } else { 0 }),
        0 <= j < HINTS,
        0 <= e,
        j < count_after(kind_of(change), list.count as int),
        kind_of(change) == 0 ==> e <= list.count,
        kind_of(change) > 0 ==> e < list.count,
    ensures
        byte_of(kept, j) == if source(kind_of(change), e, j) >= 0 {
            list.hint_of(before, source(kind_of(change), e, j))
        } else {
            new_hint(before, list, e, change)
        },
{
    let kind = kind_of(change);
    if e >= HINTS {
        assert(source(kind, e, j) == j);
    } else if kind == 0 {
        if j > e {
            assert(list.hint_at(j - 1) == list.hint_of(before, j - 1));
        }
    } else if kind == 1 {
        assert(list.hint_at(j) == list.hint_of(before, j));
    } else if j >= e && j < 7 {
        assert(list.hint_at(j + 1) == list.hint_of(before, j + 1));
    } else if j == 7 {
        assert(list.hint_of(before, 8) == list.ext(before)[list.count as int]);
    }
}

/// A head written in `laid` at `at` stays written once the bytes past it change.
proof fn lemma_piece_kept(head: Head, size: u8, laid: Seq<u8>, now: Seq<u8>, at: int)
    requires
        0 <= at,
        at + FULL <= laid.len(),
        at + size <= now.len(),
        size <= FULL,
        head.fits(Slot::Fit(size)),
        head.written(Slot::Fit(size), laid.subrange(at, at + FULL)),
        forall|k: int| at <= k < at + size ==> #[trigger] now[k] == laid[k],
    ensures
        head.written(Slot::Fit(size), now.subrange(at, at + size)),
{
    let (out, piece) = (laid.subrange(at, at + FULL), now.subrange(at, at + size));
    assert(piece =~= out.take(size as int)) by {
        assert forall|x: int| 0 <= x < size implies #[trigger] piece[x] == out[x] by {
            assert(now[at + x] == laid[at + x]);
        }
    }
    assert(piece.take(size as int) =~= piece);
    head.lemma_written_take(Slot::Fit(size), out, piece);
}

broadcast use crate::bucket::lemma_fitted;

} // verus!

/// What a splice does at an entry.
#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Change<'h> {
    /// Puts in a head of a size before the entry.
    Put(&'h Head, u8),
    /// Replaces the entry's head with one of a size.
    Swap(&'h Head, u8),
    /// Drops the entry.
    Drop,
}

/// The extent a list of `after` bytes, now `list`'s, is to be in: its own, or a new one of the
/// class that fits it when it outgrows its own or shrinks well below.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1 || after <= size_of(list.class.id()),
        list.wf(),
        list.right(old(store)),
    ensures
        r is None ==> *final(store) == *old(store),
        after <= PAGE ==> r is Some,
        r matches Some((class, base)) ==> {
            &&& class.valid()
            &&& after <= size_of(class.id())
            &&& base % 16 == 0
            &&& class.id() == SLAB_CLASSES ==> base % PAGE == 0
            &&& final(store).owns(base as int, size_of(class.id()) as int)
            &&& base + size_of(class.id()) < 0x1000_0000_0000
            &&& if base == list.base {
                class == list.class && *final(store) == *old(store)
            } else {
                &&& final(store).wf()
                &&& final(store).id() == old(store).id()
                &&& final(store).nodes() == old(store).nodes()
                &&& final(store).spare() + 1 >= old(store).spare()
                &&& forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i)
                &&& forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i)
                &&& old(store).owned() <= final(store).owned()
                &&& forall|a: nat| base <= a < base + size_of(class.id()) ==> !#[trigger] old(store).owned().contains_key(a)
            }
        },
))]
#[expect(clippy::as_conversions, reason = "a list's bytes fit a page")]
pub(super) fn extent_for<M: Memory>(
    store: &mut Store<M>,
    list: &List,
    after: usize,
) -> Option<(Class, u64)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost len = size_of(list.class.id());
        list.class.lemma_valid();
        lemma_class_bytes(list.class.id());
    }
    let bytes = after as u64;
    let grows = bytes > list.class.bytes();
    let index = list.class.index();
    // A list that fits the class below with room to spare moves to the smallest class that fits
    // it, when a page is spare for it: as small as a list laid anew, but not moved back and
    // forth by an edge removed and added again.
    let shrinks = index >= 1
        && match Class::of(index - 1) {
            Some(c) => c.bytes() >= SHRINK_ROOM && bytes <= c.bytes() - SHRINK_ROOM,
            None => false,
        }
        && store.has_spare();
    if grows || shrinks {
        let class = Class::fitting(bytes)?;
        let base = store.take(class);
        #[cfg(verus_keep_ghost)]
        proof! {
            class.lemma_valid();
            store.lemma_bounded(base as int, size_of(class.id()) as int);
            assert(before.owned().contains_key(list.base as nat));
            assert(!before.owned().contains_key(base as nat));
        }
        Some((class, base))
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            store.lemma_bounded(list.base as int, len as int);
        }
        Some((list.class, list.base))
    }
}

/// The bytes a list leaves free in the smaller class it moves to when it shrinks: two edges
/// without values, so that removing an edge and adding it back does not move it each time.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SHRINK_ROOM: u64 = 8;

/// The hints the record keeps after `change` at the `index`-th head of `list`, worked out in a
/// register: built byte by byte in memory, they would be read back before the bytes land.
/// `next` is the hint of the list's first head past the record's, which a drop moves in.
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "inlined, the hints stay a word in registers; out of line their bytes stall store forwarding (measured on adds)"
)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        kept_from(r, *list, index as int, change, next),
))]
pub(super) fn kept_hints(list: &List, index: u8, change: Change<'_>, next: u8) -> u64 {
    let old = list.hints;
    if usize::from(index) >= HINTS {
        return old;
    }
    let shift = 8 * u64::from(index);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(shift <= 56 ==> 1u64 << shift >= 1) by (bit_vector);
    }
    let low = (1u64 << shift) - 1;
    match change {
        Change::Put(head, _) => {
            let mark = u64::from(hint(super::super::extent::rank(head.key())));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| 0 <= j < HINTS implies #[trigger] byte_of((old & low) | ((old & !low) << 8u64) | (mark << shift), j)
                    == if j < index { byte_of(old, j) } else if j == index { mark as u8 } else { byte_of(old, j - 1) } by {
                    lemma_hint_put(old, index as int, mark, j);
                }
            }
            (old & low) | ((old & !low) << 8) | (mark << shift)
        }
        Change::Swap(..) => old,
        Change::Drop => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| 0 <= j < HINTS implies #[trigger] byte_of((old & low) | ((old >> 8u64) & !low) | ((next as u64) << 56u64), j)
                    == if j < index { byte_of(old, j) } else if j < 7 { byte_of(old, j + 1) } else { next } by {
                    lemma_hint_drop(old, index as int, next as u64, j);
                }
            }
            (old & low) | ((old >> 8) & !low) | (u64::from(next) << 56)
        }
    }
}

/// Bytes past a head a swap moves at once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const NEAR: usize = 256;

/// Replaces the head of `entry` with `head` of `size`, when the list's extent holds it and the
/// heads past it are few: moves only those, reading from the head's own line on, and rewrites
/// the head's size, leaving the list's start, which the record stands for, unread.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        list.wf(),
        list.right(old(store)),
        entry.index < list.count,
        entry.offset == list.offset(old(store), entry.index as int),
        entry.size == list.ext(old(store))[entry.index as int],
        head.fits(Slot::Fit(size)),
        head.least() <= size,
    ensures
        r is None ==> *final(store) == *old(store),
        r matches Some((next, put)) ==> {
            &&& relaid(final(store), old(store), list, next)
            &&& swapped(final(store), old(store), list, next, entry.index as int, *head, size)
            &&& next.base == list.base
            &&& next.class == list.class
            &&& put == list.base + entry.offset
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(80))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(
    clippy::as_conversions,
    reason = "offsets within a page widen to the store's"
)]
pub(super) fn swap_near<M: Memory>(
    store: &mut Store<M>,
    list: List,
    entry: Entry,
    head: &Head,
    size: u8,
) -> Option<(List, u64)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost (was, count, e) = (list.ext(store), list.count as int, entry.index as int);
        let ghost len = size_of(list.class.id());
        lemma_offsets(was, count, e, count);
        lemma_offsets(was, count, e, e + 1);
        list.class.lemma_valid();
        lemma_class_bytes(list.class.id());
        lemma_class_lanes(list.class.id());
    }
    let used = usize::from(list.used);
    let (off, old, new) = (entry.offset, usize::from(entry.size), usize::from(size));
    let after = (used + new).checked_sub(old)?;
    let class = usize::try_from(list.class.bytes()).ok()?;
    let start = off & !(LANE - 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(off & !15usize == off - off % 16) by (bit_vector);
    }
    if after > class || used - start > NEAR || after - start > NEAR {
        return None;
    }
    let length = u16::try_from(after).ok()?;
    let i = usize::from(entry.index);
    let at = off - start;
    let mut from = [0; 2 * NEAR];
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_lanes_end(start as int, used as int, len as int);
        lemma_lanes_end(start as int, after as int, len as int);
    }
    read_lanes(store, list.base + start as u64, &mut from, used - start);
    let mut to = [0; 2 * NEAR + FULL];
    span(&mut to, 0, from.get(0..NEAR)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost spanned = to@;
    }
    head.encode(Slot::Fit(size), to.get_mut(at..at + FULL)?);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out = to@.subrange(at as int, at + FULL);
        let ghost laid = to@;
    }
    span(&mut to, at + new, from.get(at + old..at + old + NEAR)?)?;
    write_lanes(store, list.base + start as u64, &to, after - start);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost lanes = store.owned();
    }
    store.write(list.base + i as u64, &[size]);
    let sizes = if i < HINTS {
        let shift = 5 * u64::from(entry.index);
        (list.sizes & !(31u64 << shift)) | (u64::from(size) << shift)
    } else {
        list.sizes
    };
    let next = List {
        used: length,
        sizes,
        ..list
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let now = next.ext(store);
        let base = list.base as int;
        assert forall|k: int| 0 <= k < used - start implies #[trigger] from@[k] == was[start + k] by {
            assert(from@[k] == before.owned()[(base + start + k) as nat]);
        }
        assert forall|k: int| 0 <= k < len && k != e && start <= k < after implies #[trigger] now[k] == to@[k - start] by {
            assert(store.owned().dom().contains((base + k) as nat));
            assert(now[k] == store.owned()[(base + k) as nat]);
            assert(store.owned()[(base + k) as nat] == lanes[(base + k) as nat]);
        }
        assert forall|k: int| 0 <= k < len && k != e && k < start implies #[trigger] now[k] == was[k] by {
            assert(store.owned().dom().contains((base + k) as nat));
            assert(now[k] == store.owned()[(base + k) as nat]);
            assert(store.owned()[(base + k) as nat] == lanes[(base + k) as nat]);
        }
        assert(store.owned().dom().contains((base + e) as nat));
        assert(now[e] == store.owned()[(base + e) as nat]);
        assert forall|x: int| 0 <= x < at implies #[trigger] to@[x] == from@[x] by {
            assert(to@[x] == laid[x]);
            assert(laid[x] == spanned[x]);
        }
        assert forall|x: int| at <= x < at + new implies #[trigger] to@[x] == out[x - at] by {
            assert(to@[x] == laid[x]);
        }
        assert forall|m: int| 0 <= m < NEAR implies #[trigger] to@[at + new + m] == from@[at + old + m] by {}
        lemma_swap_bytes(now, was, from@, to@, out, count, e, start as int, at as int, old as int, new as int, used as int, after as int);
        assert(now.subrange(off as int, off + new).take(new as int) =~= now.subrange(off as int, off + new));
        head.lemma_written_take(Slot::Fit(size), out, now.subrange(off as int, off + new));
        lemma_swapped(store, &before, list, next, e, *head, size);
    }
    Some((next, list.base + off as u64))
}

/// Copies `src` into `dst` at `at`: a copy of the known length of `src`.
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "a copy of a constant length, which out of line becomes a call to memcpy"
)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some <==> at + src@.len() <= old(dst)@.len(),
        r is Some ==> final(dst)@ == old(dst)@.take(at as int) + src@ + old(dst)@.skip(at + src@.len()),
        r is None ==> final(dst)@ == old(dst)@,
))]
pub(super) fn span(dst: &mut [u8], at: usize, src: &[u8]) -> Option<()> {
    if at > dst.len() || src.len() > dst.len() - at {
        return None;
    }
    le::put(dst, at, src);
    Some(())
}

/// Bytes moved at once by a copy of a length known only at run time: every copy is of this
/// known length, so none is a call whose length the processor must guess.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const LANE: usize = 16;

/// Reads the `len` bytes at `at`, a lane at a time, into `buf`: as many lanes as cover them,
/// which the list's extent, a whole number of lanes, holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        store.wf(),
        store.owns(at as int, in_lanes(len as int)),
        in_lanes(len as int) <= old(buf)@.len(),
        at + in_lanes(len as int) <= u64::MAX,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int| 0 <= k < in_lanes(len as int) ==> #[trigger] final(buf)@[k] == store.owned()[(at + k) as nat],
        forall|k: int| in_lanes(len as int) <= k < old(buf)@.len() ==> #[trigger] final(buf)@[k] == old(buf)@[k],
))]
#[expect(clippy::as_conversions, reason = "a lane's offset is below a page")]
pub(super) fn read_lanes<M: Memory>(store: &Store<M>, at: u64, buf: &mut [u8], len: usize) {
    let mut k = 0;
    #[cfg(verus_keep_ghost)]
    let n = buf.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == buf@.len(),
            store.wf(),
            store.owns(at as int, in_lanes(len as int)),
            in_lanes(len as int) <= buf@.len(),
            at + in_lanes(len as int) <= u64::MAX,
            k % 16 == 0,
            k <= in_lanes(len as int),
            buf@.len() == old(buf)@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] buf@[j] == store.owned()[(at + j) as nat],
            forall|j: int| k <= j < old(buf)@.len() ==> #[trigger] buf@[j] == old(buf)@[j],
        decreases in_lanes(len as int) - k,
    ))]
    while k < len {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = buf@;
            lemma_lane_step(k as int, len as int);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(k + LANE <= n);
        }
        if let Some(lane) = buf.get_mut(k..k + LANE) {
            store.read(at + k as u64, lane);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < k + LANE implies #[trigger] buf@[j] == store.owned()[(at + j) as nat] by {
                if j >= k {
                    assert(buf@[j] == bytes_of(store.owned(), (at + k) as nat, LANE as nat)[j - k]);
                }
            }
        }
        k += LANE;
    }
}

/// Writes the first `len` bytes of `buf` at `at`, a lane at a time: as many lanes as cover them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(at as int, in_lanes(len as int)),
        in_lanes(len as int) <= buf@.len(),
        at + in_lanes(len as int) <= u64::MAX,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| final(store).owned().dom().contains(a)
            ==> #[trigger] final(store).owned()[a] == if at <= a < at + in_lanes(len as int) { buf@[a - at] } else { old(store).owned()[a] },
))]
#[expect(clippy::as_conversions, reason = "a lane's offset is below a page")]
pub(super) fn write_lanes<M: Memory>(store: &mut Store<M>, at: u64, buf: &[u8], len: usize) {
    let mut k = 0;
    #[cfg(verus_keep_ghost)]
    let n = buf.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == buf@.len(),
            store.wf(),
            store.id() == old(store).id(),
            store.spare() == old(store).spare(),
            store.nodes() == old(store).nodes(),
            forall|i: int| #[trigger] store.spec_record_at(i) == old(store).spec_record_at(i),
            forall|i: int| #[trigger] store.record_bytes(i) == old(store).record_bytes(i),
            store.owned().dom() == old(store).owned().dom(),
            old(store).owns(at as int, in_lanes(len as int)),
            in_lanes(len as int) <= buf@.len(),
            at + in_lanes(len as int) <= u64::MAX,
            k % 16 == 0,
            k <= in_lanes(len as int),
            forall|a: nat| store.owned().dom().contains(a)
                ==> #[trigger] store.owned()[a] == if at <= a < at + k { buf@[a - at] } else { old(store).owned()[a] },
        decreases in_lanes(len as int) - k,
    ))]
    while k < len {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            lemma_lane_step(k as int, len as int);
            let ghost was = store.owned();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(k + LANE <= n);
        }
        if let Some(lane) = buf.get(k..k + LANE) {
            store.write(at + k as u64, lane);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| store.owned().dom().contains(a)
                implies #[trigger] store.owned()[a] == if at <= a < at + k + LANE { buf@[a - at] } else { old(store).owned()[a] } by {
                assert(was.dom().contains(a));
            }
        }
        k += LANE;
    }
}

/// Replaces the head at `entry` of the list with `new`'s, in a slot of its size: where the list is
/// when the heads past it are few ([`swap_near`]), else laid out anew ([`splice`]).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        list.wf(),
        list.right(old(store)),
        entry.index < list.count,
        entry.offset == list.offset(old(store), entry.index as int),
        entry.size == list.ext(old(store))[entry.index as int],
        new.0.fits(Slot::Fit(new.1)),
        new.0.least() <= new.1,
        old(scratch).ready(),
    ensures
        final(scratch).ready(),
        r is Some,
        r matches Some((next, put)) ==> {
            &&& relaid(final(store), old(store), list, next)
            &&& spliced(final(store), old(store), list, next, entry.index as int, Change::Swap(new.0, new.1))
            &&& put == next.base + next.offset(final(store), entry.index as int)
        },
))]
pub(super) fn swap<M: Memory>(
    store: &mut Store<M>,
    scratch: &mut Scratch,
    list: List,
    entry: Entry,
    new: (&Head, u8),
) -> Option<(List, u64)> {
    let change = Change::Swap(new.0, new.1);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
    }
    if let Some(done) = swap_near(store, list, entry, new.0, new.1) {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_swap_spliced(store, &before, list, done.0, entry.index as int, change);
        }
        return Some(done);
    }
    let (from, to) = scratch.both();
    read_whole(store, &list, from)?;
    splice(store, list, (entry, change), from, to)
}

/// Reads the list's bytes in use into `buf`, unless it is too short.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        list.used + FULL <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r is Some,
        front_read(store, *list, final(buf)@, list.used as int),
))]
pub(super) fn read_whole<M: Memory>(store: &Store<M>, list: &List, buf: &mut [u8]) -> Option<()> {
    let used = usize::from(list.used);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (ext, count) = (list.ext(store), list.count as int);
        list.class.lemma_valid();
        lemma_class_bytes(list.class.id());
        lemma_offsets(ext, count, count, count);
        lemma_offset_least(ext, count, count);
        store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
    }
    let bytes = buf.get_mut(..used)?;
    store.read(list.base, bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < used implies #[trigger] buf@[k] == ext[k] by {}
    }
    Some(())
}

/// Copies `src` into `dst` at `at`: a short run a byte at a time, which costs less than a call
/// to copy it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(dst)@.len() == old(dst)@.len(),
        r is Some <==> at + src@.len() <= old(dst)@.len(),
        r is Some ==> forall|k: int| 0 <= k < old(dst)@.len()
            ==> #[trigger] final(dst)@[k] == if at <= k < at + src@.len() { src@[k - at] } else { old(dst)@[k] },
))]
fn run(dst: &mut [u8], at: usize, src: &[u8]) -> Option<()> {
    if at > dst.len() || src.len() > dst.len() - at {
        return None;
    }
    let len = src.len();
    if len >= CALL {
        le::put(dst, at, src);
        return Some(());
    }
    let mut k = 0;
    // Bound: slice: `len` is the run's length.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= len,
            len == src@.len(),
            dst@.len() == old(dst)@.len(),
            at + len <= dst@.len(),
            dst@.len() <= usize::MAX,
            forall|j: int| 0 <= j < dst@.len()
                ==> #[trigger] dst@[j] == if at <= j < at + k { src@[j - at] } else { old(dst)@[j] },
        decreases len - k,
    ))]
    while k < len {
        if let (Some(to), Some(from)) = (dst.get_mut(at + k), src.get(k)) {
            *to = *from;
        }
        k += 1;
    }
    Some(())
}

/// The shortest run [`run`] copies with a call.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const CALL: usize = 24;

/// Lays out in `to` the list whose bytes in use are `from`, with `change` made at `entry`;
/// returns where the entry's head is. The bytes kept are four runs: the sizes before the entry;
/// the sizes past it and the hints before the one that comes or goes; the hints past that one
/// and the heads before the entry; and the heads past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(300))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(wext): Ghost<Seq<u8>>
    requires
        list.wf(),
        kind_of(change) == 0 ==> entry.index <= list.count && list.count < MOST,
        kind_of(change) > 0 ==> entry.index < list.count,
        list.count <= MOST,
        forall|i: int| 0 <= i < list.count ==> NAME <= #[trigger] wext[i] <= FULL,
        list.used as int == offset_in(wext, list.count as int, list.count as int),
        list.used <= wext.len(),
        list.used <= from@.len(),
        entry.offset == offset_in(wext, list.count as int, entry.index as int),
        kind_of(change) > 0 ==> entry.size == wext[entry.index as int],
        forall|k: int| 0 <= k < list.used ==> #[trigger] from@[k] == wext[k],
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.fits(Slot::Fit(size)) && head.least() <= size,
            Change::Drop => true,
        },
        old(to)@.len() >= PAGE + FULL,
    ensures
        final(to)@.len() == old(to)@.len(),
        r is Some,
        r matches Some(at) ==> {
            let (cnt, e, kind) = (list.count as int, entry.index as int, kind_of(change));
            let (n, put) = (count_after(kind, cnt), put_of(change));
            &&& at == entry.offset - prefix_of(cnt) + prefix_of(n)
            &&& spliced_ext(final(to)@, wext, cnt, kind, e, put)
            &&& forall|j: int| HINTS <= j < n ==> #[trigger] ext_hint(final(to)@, n, j)
                == if source(kind, e, j) >= 0 { hint_from(*list, wext, source(kind, e, j)) } else { new_hint_from(*list, wext, e, change) }
            &&& match change {
                Change::Put(head, size) | Change::Swap(head, size) => head.written(Slot::Fit(size), final(to)@.subrange(at as int, at + size)),
                Change::Drop => true,
            }
        },
))]
#[expect(
    clippy::too_many_lines,
    reason = "two thirds is the proof that the bytes laid out are the list's spliced"
)]
fn lay(from: &[u8], list: &List, entry: Entry, change: Change<'_>, to: &mut [u8]) -> Option<usize> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (cnt, e, kind) = (list.count as int, entry.index as int, kind_of(change));
        let ghost n = count_after(kind, cnt);
        lemma_offsets(wext, cnt, e, cnt);
        if kind > 0 {
            lemma_offsets(wext, cnt, e, e + 1);
        }
        lemma_offset_front(wext, cnt, e);
        lemma_splice_fits(wext, cnt, kind, e, put_of(change));
    }
    let (i, count, used) = (
        usize::from(entry.index),
        usize::from(list.count),
        usize::from(list.used),
    );
    let (off, old) = (entry.offset, usize::from(entry.size));
    // The bytes of sizes, of hints and of heads that go, and that come.
    let (gone, come) = match change {
        Change::Put(_, size) => (
            (0, 0, 0),
            (1, prefix(count + 1) - prefix(count) - 1, usize::from(size)),
        ),
        Change::Swap(_, size) => ((1, 0, old), (1, 0, usize::from(size))),
        Change::Drop => ((1, prefix(count) - prefix(count - 1) - 1, old), (0, 0, 0)),
    };
    let past = i.saturating_sub(HINTS);
    let turn = count + past;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_offsets(wext, cnt, 0, e);
        assert(prefix_of(cnt) <= off <= used);
        assert(past == if e > HINTS { e - HINTS } else { 0 });
        assert(gone.1 == if kind == 2 && cnt > HINTS { 1int } else { 0 });
        assert(come.1 == if kind == 0 && cnt >= HINTS { 1int } else { 0 });
        assert(prefix_of(cnt) == if cnt <= HINTS { cnt } else { 2 * cnt - HINTS });
        assert(turn + gone.1 <= prefix_of(cnt));
        assert(used <= PAGE + 2 * FULL);
    }
    let turned = turn + come.0 - gone.0;
    let at = turned + come.1 + (off - turn - gone.1);
    run(to, 0, from.get(..i)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t1 = to@;
    }
    if let Change::Put(_, size) | Change::Swap(_, size) = change {
        *to.get_mut(i)? = size;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t2 = to@;
    }
    run(to, i + come.0, from.get(i + gone.0..turn)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t3 = to@;
    }
    if let Change::Put(head, _) = change {
        // The hint that comes past the record's: the new head's, or the record's last.
        *to.get_mut(turned)? = if i < HINTS {
            last_hint(list)
        } else {
            hint(super::super::extent::rank(head.key()))
        };
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t4 = to@;
    }
    run(to, turned + come.1, from.get(turn + gone.1..off)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t5 = to@;
    }
    if let Change::Put(head, size) | Change::Swap(head, size) = change {
        head.encode(Slot::Fit(size), to.get_mut(at..at + FULL)?);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost laid = to@;
        let ghost out = to@.subrange(at as int, at + FULL);
    }
    run(to, at + come.2, from.get(off + gone.2..used)?)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        let (p, q) = (prefix_of(cnt), prefix_of(n));
        assert(at == off - p + q);
        assert forall|k: int| 0 <= k < at implies #[trigger] to@[k] == t5[k] by {
            assert(to@[k] == laid[k]);
        }
        assert forall|k: int| 0 <= k < e implies #[trigger] to@[k] == wext[k] by {
            assert(to@[k] == t5[k] && t5[k] == t4[k] && t4[k] == t3[k] && t3[k] == t2[k] && t2[k] == t1[k]);
            assert(t1[k] == from@[k]);
        }
        if kind < 2 {
            assert(to@[e] == t5[e] && t5[e] == t4[e] && t4[e] == t3[e] && t3[e] == t2[e]);
        }
        assert forall|k: int| e + gone.0 <= k < turn implies #[trigger] to@[k + come.0 - gone.0] == wext[k] by {
            let m = k + come.0 - gone.0;
            assert(to@[m] == t5[m] && t5[m] == t4[m] && t4[m] == t3[m]);
            assert(t3[m] == from@[k]);
        }
        if come.1 == 1 {
            assert(to@[turned as int] == t5[turned as int] && t5[turned as int] == t4[turned as int]);
        }
        assert forall|k: int| turn + gone.1 <= k < off implies #[trigger] to@[k + turned + come.1 - turn - gone.1] == wext[k] by {
            let m = k + turned + come.1 - turn - gone.1;
            assert(to@[m] == t5[m]);
            assert(t5[m] == from@[k]);
        }
        assert(spliced_ext(to@, wext, cnt, kind, e, put_of(change))) by {
            assert forall|j: int| 0 <= j < n && source(kind, e, j) >= 0 implies #[trigger] to@[j] == wext[source(kind, e, j)] by {
                let k = source(kind, e, j);
                if k >= e + gone.0 {
                    assert(to@[k + come.0 - gone.0] == wext[k]);
                }
            }
            assert forall|x: int| 0 <= x < off - p implies #[trigger] to@[q + x] == wext[p + x] by {
                let k = p + x;
                assert(to@[k + turned + come.1 - turn - gone.1] == wext[k]);
            }
            assert forall|x: int| 0 <= x < used - off - gone.2 implies #[trigger] to@[off - p + q + come.2 + x] == wext[off + gone.2 + x] by {
                assert(to@[at + come.2 + x] == from@[off + gone.2 + x]);
            }
        }
        assert forall|j: int| HINTS <= j < n implies #[trigger] ext_hint(to@, n, j)
                == if source(kind, e, j) >= 0 { hint_from(*list, wext, source(kind, e, j)) } else { new_hint_from(*list, wext, e, change) } by {
            let s = source(kind, e, j);
            let m = n + j - HINTS;
            assert(ext_hint(to@, n, j) == to@[m]);
            if s >= HINTS {
                let k = cnt + s - HINTS;
                assert(hint_from(*list, wext, s) == wext[k]);
                if k < turn {
                    assert(to@[k + come.0 - gone.0] == wext[k]);
                } else {
                    assert(to@[k + turned + come.1 - turn - gone.1] == wext[k]);
                }
            } else {
                assert(m == turned);
            }
        }
        if let Change::Put(head, size) | Change::Swap(head, size) = change {
            lemma_piece_kept(*head, size, laid, to@, at as int);
        }
    }
    Some(at)
}

/// The hint the record keeps of the last head it hints at.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == list.hint_at(HINTS - 1),
))]
#[expect(clippy::as_conversions, reason = "a hint is the word's top byte")]
const fn last_hint(list: &List) -> u8 {
    #[cfg(verus_keep_ghost)]
    proof! {
        let h = list.hints;
        assert(h >> 56u64 < 256 && (h >> 56u64) & 0xffu64 == h >> 56u64) by (bit_vector);
    }
    (list.hints >> 56) as u8
}

/// Makes the change `edit.1` at the entry `edit.0` of the list, whose bytes in use are in `from`, laying it out in `to`,
/// and moves it to a larger extent when it outgrows its own or a smaller one when it shrinks
/// well below; returns the list and where the entry's new head is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1 || kind_of(edit.1) == 2,
        list.wf(),
        list.right(old(store)),
        kind_of(edit.1) == 0 ==> edit.0.index <= list.count && list.count < MOST,
        kind_of(edit.1) > 0 ==> edit.0.index < list.count,
        edit.0.offset == list.offset(old(store), edit.0.index as int),
        kind_of(edit.1) > 0 ==> edit.0.size == list.ext(old(store))[edit.0.index as int],
        match edit.1 {
            Change::Put(head, size) | Change::Swap(head, size) => head.fits(Slot::Fit(size)) && head.least() <= size,
            Change::Drop => true,
        },
        front_read(old(store), list, from@, list.used as int),
        old(to)@.len() >= PAGE + FULL,
    ensures
        final(to)@.len() == old(to)@.len(),
        r is Some,
        r matches Some((next, put)) ==> {
            &&& relaid(final(store), old(store), list, next)
            &&& spliced(final(store), old(store), list, next, edit.0.index as int, edit.1)
            &&& put == next.base + next.offset(final(store), edit.0.index as int)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(400))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(
    clippy::too_many_lines,
    reason = "two thirds is the proof that the new list is the old one spliced; split up, each step would take the same dozen ghost facts in and out"
)]
#[expect(
    clippy::as_conversions,
    reason = "offsets within a page widen to the store's"
)]
pub(super) fn splice<M: Memory>(
    store: &mut Store<M>,
    list: List,
    edit: (Entry, Change<'_>),
    from: &[u8],
    to: &mut [u8],
) -> Option<(List, u64)> {
    let (entry, change) = edit;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost (wext, cnt, e, kind) = (list.ext(store), list.count as int, entry.index as int, kind_of(change));
        let ghost len = size_of(list.class.id());
        list.class.lemma_valid();
        lemma_class_bytes(list.class.id());
        lemma_offsets(wext, cnt, e, cnt);
        if kind > 0 {
            lemma_offsets(wext, cnt, e, e + 1);
        }
        lemma_offset_least(wext, cnt, cnt);
        assert(cnt <= prefix_of(cnt));
        lemma_splice_fits(wext, cnt, kind, e, put_of(change));
    }
    #[cfg(verus_keep_ghost)]
    let off = entry.offset;
    let old = usize::from(entry.size);
    let count = usize::from(list.count);
    let used = usize::from(list.used);
    let (gone, put, after_count) = match change {
        Change::Put(_, size) => (0, usize::from(size), count + 1),
        Change::Swap(_, size) => (old, usize::from(size), count),
        Change::Drop => (old, 0, count.checked_sub(1)?),
    };
    let (was, will) = (prefix(count), prefix(after_count));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = after_count as int;
        assert(gone == gone_of(wext, kind, e) && put == put_of(change));
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(wext));
    let head_at = lay(from, &list, entry, change, to)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spliced_ext(to@, wext, cnt, kind, e, put as int));
    }
    let after = used + will + put - was - gone;
    let length = u16::try_from(after).ok()?;
    let n8 = u8::try_from(after_count).ok()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_class_bytes(list.class.id());
    }
    let (class, base) = extent_for(store, &list, after)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost moved = base != list.base;
        let ghost taken = store.owned();
        let ghost nlen = size_of(class.id());
        class.lemma_valid();
        lemma_class_bytes(class.id());
        assert forall|a: nat| list.base <= a < list.base + len implies #[trigger] taken.contains_key(a) by {
            assert(before.owned().contains_key(a));
        }
    }
    store.write(base, to.get(..after)?);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost lanes = store.owned();
        assert forall|a: nat| list.base <= a < list.base + len implies #[trigger] lanes.contains_key(a) by {
            assert(taken.contains_key(a));
        }
    }
    if base != list.base {
        store.give(list.class, list.base);
    }
    let next = if count > HINTS { *from.get(count)? } else { 0 };
    let kept = kept_hints(&list, entry.index, change, next);
    let next = List {
        count: n8,
        class,
        base,
        used: length,
        hints: kept,
        sizes: record_sizes(to, after_count),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let now = next.ext(store);
        let (p, q) = (was as int, will as int);
        assert(p == prefix_of(cnt) && q == prefix_of(count_after(kind, cnt)) && n == count_after(kind, cnt));
        assert(off == offset_in(wext, cnt, e) && used == offset_in(wext, cnt, cnt));
        assert(gone == gone_of(wext, kind, e) && put == put_of(change));
        assert forall|a: nat| base <= a < base + nlen implies #[trigger] store.owned().contains_key(a) && store.owned()[a] == lanes[a] by {
            assert(taken.contains_key(a));
            if moved {
                assert(!before.owned().contains_key(a));
                if list.base <= a < list.base + len {
                    assert(before.owned().contains_key(a));
                }
            }
        }
        assert forall|k: int| 0 <= k < after implies #[trigger] now[k] == to@[k] by {
            assert(store.owned()[(base + k) as nat] == lanes[(base + k) as nat]);
        }
        lemma_spliced_same(now, to@, wext, cnt, kind, e, put as int);
        if let Change::Put(head, size) | Change::Swap(head, size) = change {
            assert(now.subrange(head_at as int, head_at + put) =~= to@.subrange(head_at as int, head_at + put));
        }
        assert forall|j: int| 0 <= j < n && j < HINTS implies #[trigger] next.size_at(j) == now[j] by {
            let x = to@[j];
            assert(x < 32 ==> x & 31 == x) by (bit_vector);
            assert(now[j] == to@[j]);
            if source(kind, e, j) >= 0 {
                assert(to@[j] == wext[source(kind, e, j)]);
            }
        }
        assert forall|j: int| 0 <= j < n implies #[trigger] next.hint_of(store, j)
            == if source(kind, e, j) >= 0 { list.hint_of(&before, source(kind, e, j)) } else { new_hint(&before, list, e, change) } by {
            let s = source(kind, e, j);
            if s >= 0 {
                assert(hint_from(list, wext, s) == list.hint_of(&before, s));
            } else {
                assert(new_hint_from(list, wext, e, change) == new_hint(&before, list, e, change));
            }
            let want = if s >= 0 { list.hint_of(&before, s) } else { new_hint(&before, list, e, change) };
            if j >= HINTS {
                assert(n + j - HINTS < q);
                assert(q <= after);
                assert(now[n + j - HINTS] == to@[n + j - HINTS]);
                assert(next.hint_of(store, j) == now[n + j - HINTS]);
                assert(to@[n + j - HINTS] == ext_hint(to@, n, j));
                assert(ext_hint(to@, n, j) == want);
            } else {
                assert(next.hint_of(store, j) == byte_of(kept, j));
                lemma_kept_hint(&before, list, kept, e, change, j);
            }
            assert(next.hint_of(store, j) == want);
        }
        lemma_spliced(store, &before, list, next, e, change);
        lemma_spliced_ext(now, wext, cnt, kind, e, put as int);
        assert(head_at == next.offset(store, e));
        if moved {
            assert forall|a: nat| next.base <= a < next.base + nlen implies !#[trigger] before.owned().contains_key(a) by {}
        }
        assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(list.base <= a < list.base + len)
            implies store.owned().contains_key(a) && store.owned()[a] == before.owned()[a] by {
            assert(taken.contains_key(a));
            assert(lanes[a] == taken[a]);
        }
    }
    Some((next, base + head_at as u64))
}
