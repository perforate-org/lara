//! Splicing a packed list: putting, dropping and widening heads, in place or in a new extent.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    Class, Entry, FRONT, FULL, HINTS, Head, List, Memory, Slot, Store, WIDE, hint, le, move_parts,
    prefix, record_sizes,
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
proof fn lemma_kept_hint<M>(before: &Store<M>, list: List, kept: u64, e: int, change: Change<'_>, j: int)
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

/// Writes a list's sizes and hints, `front`, at `to`, and the new head of `change`, if it puts
/// one in, at `head_at` past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(to as int, front@.len() as int),
        front@.len() <= head_at,
        old(store).owns(to + head_at, put_of(change)),
        to + head_at + put_of(change) < 0x1000_0000_0000,
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.fits(Slot::Fit(size)) && head.least() <= size,
            Change::Drop => true,
        },
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).area() == old(store).area(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i),
        forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] final(store).owned().contains_key(a) && !(to + head_at <= a < to + head_at + put_of(change))
            ==> final(store).owned()[a] == if to <= a < to + front@.len() { front@[a - to] } else { old(store).owned()[a] },
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.written(Slot::Fit(size),
                bytes_of(final(store).owned(), (to + head_at) as nat, size as nat)),
            Change::Drop => true,
        },
))]
#[expect(
    clippy::as_conversions,
    reason = "offsets within a page widen to the store's"
)]
pub(super) fn write_front<M: Memory>(
    store: &mut Store<M>,
    to: u64,
    front: &[u8],
    head_at: usize,
    change: Change<'_>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = store.owned();
    }
    store.write(to, front);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost fronted = store.owned();
    }
    if let Change::Put(head, size) | Change::Swap(head, size) = change {
        let mut encoded = [0; FULL];
        head.encode(Slot::Fit(size), &mut encoded);
        let put = usize::from(size);
        if let Some(bytes) = encoded.get(0..put) {
            store.write(to + head_at as u64, bytes);
            #[cfg(verus_keep_ghost)]
            proof! {
                let at = (to + head_at) as nat;
                let piece = bytes_of(store.owned(), at, size as nat);
                assert forall|x: int| 0 <= x < size implies #[trigger] piece[x] == encoded@.take(size as int)[x] by {
                    assert(fronted.contains_key((at + x) as nat));
                }
                assert(piece =~= encoded@.take(size as int));
                assert(piece.take(size as int) =~= piece);
                head.lemma_written_take(Slot::Fit(size), encoded@, piece);
            }
        }
    }
}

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

/// Makes `change` at `entry` of the list, moving the list to a larger extent when it outgrows its
/// own or a smaller one when it shrinks well below; returns the list and where the entry's new
/// head is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1 || kind_of(change) == 2,
        list.wf(),
        list.right(old(store)),
        kind_of(change) == 0 ==> entry.index <= list.count && list.count < MOST,
        kind_of(change) > 0 ==> entry.index < list.count,
        entry.offset == list.offset(old(store), entry.index as int),
        kind_of(change) > 0 ==> entry.size == list.ext(old(store))[entry.index as int],
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.fits(Slot::Fit(size)) && head.least() <= size,
            Change::Drop => true,
        },
    ensures
        r is Some,
        r matches Some((next, put)) ==> {
            &&& relaid(final(store), old(store), list, next)
            &&& spliced(final(store), old(store), list, next, entry.index as int, change)
            &&& put == next.base + next.offset(final(store), entry.index as int)
        },
))]
pub(super) fn splice<M: Memory>(
    store: &mut Store<M>,
    list: List,
    entry: Entry,
    change: Change<'_>,
) -> Option<(List, u64)> {
    if let Change::Swap(head, size) = change {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
        }
        if let Some(done) = swap_near(store, list, entry, head, size) {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_swap_spliced(store, &before, list, done.0, entry.index as int, change);
            }
            return Some(done);
        }
    }
    let used = usize::from(list.used) + 2 + FULL;
    if used <= SMALL {
        return splice_small::<SMALL, { 2 * SMALL }, SPAN, { 2 * SPAN }, M>(
            store, list, entry, change,
        );
    }
    if used <= 2 * SMALL {
        return splice_small::<{ 2 * SMALL }, { 4 * SMALL }, { 2 * SPAN }, { 4 * SPAN }, M>(
            store, list, entry, change,
        );
    }
    if usize::from(list.count) < SPAN - 1 {
        splice_in::<{ 2 * SPAN }, SPAN, { 2 * SPAN }, M>(store, list, entry, change)
    } else {
        splice_in::<FRONT, WIDE, FRONT, M>(store, list, entry, change)
    }
}

/// Bytes of a list a splice reads and writes whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SMALL: usize = 256;

/// The sizes and hints of the list a splice lays out, from the list's bytes `from`.
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "inlined into the splice, its copies keep constant lengths and stay a few loads (measured on adds)"
)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(200))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(wext): Ghost<Seq<u8>>
    requires
        list.wf(),
        kind_of(change) == 0 ==> entry.index <= list.count && list.count < MOST,
        kind_of(change) > 0 ==> entry.index < list.count,
        list.count < P,
        list.count <= MOST,
        list.used as int == offset_in(wext, list.count as int, list.count as int),
        list.used <= wext.len(),
        forall|k: int| 0 <= k < prefix_of(list.count as int) ==> #[trigger] from@[k] == wext[k],
        list.count + P + 1 <= D,
        list.count + P + 1 <= Q,
        HINTS + P <= Q,
    ensures
        r is Some,
        r matches Some((sizes, hints)) ==> {
            let (cnt, e, kind) = (list.count as int, entry.index as int, kind_of(change));
            forall|j: int| 0 <= j < count_after(kind, cnt) ==> {
                &&& #[trigger] sizes@[j] == if source(kind, e, j) >= 0 { wext[source(kind, e, j)] as int } else { put_of(change) }
                &&& hints@[j] == if source(kind, e, j) >= 0 { hint_from(*list, wext, source(kind, e, j)) } else { new_hint_from(*list, wext, e, change) }
            }
        },
))]
pub(super) fn small_sizes<const D: usize, const P: usize, const Q: usize>(
    from: &[u8; D],
    list: &List,
    entry: Entry,
    change: Change<'_>,
) -> Option<([u8; Q], [u8; Q])> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (cnt, e, kind) = (list.count as int, entry.index as int, kind_of(change));
        let ghost n = count_after(kind, cnt);
        let ghost put = put_of(change);
        lemma_offset_front(wext, cnt, cnt);
        assert(cnt <= prefix_of(cnt));
    }
    let i = usize::from(entry.index);
    let count = usize::from(list.count);
    let mut olds = [0; Q];
    le::put_u64(&mut olds, 0, list.hints);
    #[cfg(verus_keep_ghost)]
    proof! {
        le::lemma_u64();
        le::lemma_u64_byte(le::u64_bytes(list.hints));
        assert forall|j: int| 0 <= j < HINTS implies #[trigger] olds@[j] == list.hint_at(j) by {
            assert(olds@[j] == le::u64_bytes(list.hints)[j]);
        }
    }
    span(&mut olds, HINTS, from.get(count..count + P)?)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < cnt implies #[trigger] olds@[j] == hint_from(*list, wext, j) by {
            if j >= HINTS {
                assert(olds@[j] == from@[count + j - HINTS]);
            }
        }
    }
    let mut sizes = [0; Q];
    let mut hints = [0; Q];
    span(&mut sizes, 0, from.get(0..P)?)?;
    span(&mut hints, 0, olds.get(0..P)?)?;
    match change {
        Change::Put(head, size) => {
            span(&mut sizes, i + 1, from.get(i..i + P)?)?;
            span(&mut hints, i + 1, olds.get(i..i + P)?)?;
            *sizes.get_mut(i)? = size;
            *hints.get_mut(i)? = hint(super::super::extent::rank(head.key()));
        }
        Change::Swap(_, size) => *sizes.get_mut(i)? = size,
        Change::Drop => {
            span(&mut sizes, i, from.get(i + 1..i + 1 + P)?)?;
            span(&mut hints, i, olds.get(i + 1..i + 1 + P)?)?;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < n implies {
            &&& #[trigger] sizes@[j] == if source(kind, e, j) >= 0 { wext[source(kind, e, j)] as int } else { put as int }
            &&& hints@[j] == if source(kind, e, j) >= 0 { hint_from(*list, wext, source(kind, e, j)) } else { new_hint_from(*list, wext, e, change) }
        } by {
            let s = source(kind, e, j);
            if s >= 0 {
                assert(from@[s] == wext[s]);
                assert(olds@[s] == hint_from(*list, wext, s));
            }
        }
    }
    Some((sizes, hints))
}

/// The list [`splice_small`] lays out in `to`, from the list's bytes `from`: its sizes, its
/// hints past the record's, its heads before the entry, the new head and the heads past it;
/// returns its sizes.
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "inlined into the splice, its copies keep constant lengths and stay a few loads (measured on adds)"
)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(300))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(wext): Ghost<Seq<u8>>
    requires
        list.wf(),
        kind_of(change) == 0 ==> entry.index <= list.count && list.count < MOST,
        kind_of(change) > 0 ==> entry.index < list.count,
        list.count < P,
        list.count <= MOST,
        forall|i: int| 0 <= i < list.count ==> NAME <= #[trigger] wext[i] <= FULL,
        list.used as int == offset_in(wext, list.count as int, list.count as int),
        list.used <= wext.len(),
        entry.offset == offset_in(wext, list.count as int, entry.index as int),
        kind_of(change) > 0 ==> entry.size == wext[entry.index as int],
        forall|k: int| 0 <= k < list.used ==> #[trigger] from@[k] == wext[k],
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.fits(Slot::Fit(size)) && head.least() <= size,
            Change::Drop => true,
        },
        list.used + 2 + FULL <= S,
        (S == 256 && D == 512 && P == 64 && Q == 128) || (S == 512 && D == 1024 && P == 128 && Q == 256),
    ensures
        final(to)@.len() == D,
        r is Some,
        r matches Some(sizes) ==> {
            let (cnt, e, kind) = (list.count as int, entry.index as int, kind_of(change));
            let (n, put) = (count_after(kind, cnt), put_of(change));
            let at = entry.offset - prefix_of(cnt) + prefix_of(n);
            &&& spliced_ext(final(to)@, wext, cnt, kind, e, put)
            &&& forall|j: int| 0 <= j < n ==> {
                &&& #[trigger] sizes@[j] == final(to)@[j]
                &&& HINTS <= j ==> ext_hint(final(to)@, n, j)
                    == if source(kind, e, j) >= 0 { hint_from(*list, wext, source(kind, e, j)) } else { new_hint_from(*list, wext, e, change) }
            }
            &&& match change {
                Change::Put(head, size) | Change::Swap(head, size) => head.written(Slot::Fit(size), final(to)@.subrange(at, at + size)),
                Change::Drop => true,
            }
        },
))]
pub(super) fn lay_small<const S: usize, const D: usize, const P: usize, const Q: usize>(
    from: &[u8; D],
    list: &List,
    entry: Entry,
    change: Change<'_>,
    to: &mut [u8; D],
) -> Option<[u8; Q]> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (cnt, e, kind) = (list.count as int, entry.index as int, kind_of(change));
        lemma_offsets(wext, cnt, e, cnt);
        if kind > 0 {
            lemma_offsets(wext, cnt, e, e + 1);
        }
        assert(cnt <= prefix_of(cnt));
    }
    let off = entry.offset;
    let old = usize::from(entry.size);
    let count = usize::from(list.count);
    #[cfg(verus_keep_ghost)]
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
    let (sizes, hints) = small_sizes::<D, P, Q>(from, list, entry, change)?;
    span(to, 0, sizes.get(0..P)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t0 = to@;
    }
    span(to, after_count, hints.get(HINTS..HINTS + P)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t1 = to@;
    }
    let head_at = off + will - was;
    let tail_to = head_at + put;
    span(to, will, from.get(was..was + S)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost spanned = to@;
    }
    if let Change::Put(head, size) | Change::Swap(head, size) = change {
        head.encode(Slot::Fit(size), to.get_mut(head_at..head_at + FULL)?);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost laid = to@;
        let ghost out = to@.subrange(head_at as int, head_at + FULL);
    }
    span(to, tail_to, from.get(off + gone..off + gone + S)?)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        let (p, q) = (was as int, will as int);
        assert forall|k: int| 0 <= k < n implies #[trigger] to@[k] == sizes@[k] by {
            assert(to@[k] == laid[k]);
            assert(laid[k] == spanned[k]);
            assert(spanned[k] == t1[k]);
            assert(t1[k] == t0[k]);
        }
        assert forall|j: int| HINTS <= j < n implies #[trigger] to@[n + j - HINTS] == hints@[j] by {
            let k = n + j - HINTS;
            assert(to@[k] == laid[k]);
            assert(laid[k] == spanned[k]);
            assert(spanned[k] == t1[k]);
        }
        assert(spliced_ext(to@, wext, cnt, kind, e, put as int)) by {
            assert forall|j: int| 0 <= j < n && source(kind, e, j) >= 0 implies #[trigger] to@[j] == wext[source(kind, e, j)] by {
                assert(sizes@[j] == wext[source(kind, e, j)]);
            }
            if kind < 2 {
                assert(sizes@[e] == put);
            }
            assert forall|x: int| 0 <= x < off - p implies #[trigger] to@[q + x] == wext[p + x] by {
                assert(to@[q + x] == laid[q + x]);
                assert(laid[q + x] == spanned[q + x]);
                assert(from@[p + x] == wext[p + x]);
            }
            assert forall|x: int| 0 <= x < used - off - gone implies #[trigger] to@[off - p + q + put + x] == wext[off + gone + x] by {
                assert(to@[tail_to + x] == from@[off + gone + x]);
                assert(from@[off + gone + x] == wext[off + gone + x]);
            }
        }
        if let Change::Put(head, size) | Change::Swap(head, size) = change {
            lemma_piece_kept(*head, size, laid, to@, head_at as int);
        }
        assert(spliced_ext(to@, wext, cnt, kind, e, put as int));
        assert forall|j: int| HINTS <= j < n implies #[trigger] ext_hint(to@, n, j)
                == if source(kind, e, j) >= 0 { hint_from(*list, wext, source(kind, e, j)) } else { new_hint_from(*list, wext, e, change) } by {
            assert(to@[n + j - HINTS] == hints@[j]);
            let z = sizes@[j];
        }
    }
    Some(sizes)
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
                &&& final(store).area() == old(store).area()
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

/// [`splice`] of a small list: reads it whole, lays out the new list in a buffer and writes it
/// whole.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1 || kind_of(change) == 2,
        list.wf(),
        list.right(old(store)),
        kind_of(change) == 0 ==> entry.index <= list.count && list.count < MOST,
        kind_of(change) > 0 ==> entry.index < list.count,
        entry.offset == list.offset(old(store), entry.index as int),
        kind_of(change) > 0 ==> entry.size == list.ext(old(store))[entry.index as int],
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.fits(Slot::Fit(size)) && head.least() <= size,
            Change::Drop => true,
        },
        list.used + 2 + FULL <= S,
        (S == 256 && D == 512 && P == 64 && Q == 128) || (S == 512 && D == 1024 && P == 128 && Q == 256),
    ensures
        r is Some,
        r matches Some((next, put)) ==> {
            &&& relaid(final(store), old(store), list, next)
            &&& spliced(final(store), old(store), list, next, entry.index as int, change)
            &&& put == next.base + next.offset(final(store), entry.index as int)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(400))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(
    clippy::as_conversions,
    reason = "offsets within a page widen to the store's"
)]
#[expect(
    clippy::too_many_lines,
    reason = "two thirds is the proof that the new list is the old one spliced; split up, each step would take the same dozen ghost facts in and out"
)]
pub(super) fn splice_small<
    const S: usize,
    const D: usize,
    const P: usize,
    const Q: usize,
    M: Memory,
>(
    store: &mut Store<M>,
    list: List,
    entry: Entry,
    change: Change<'_>,
) -> Option<(List, u64)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = *store;
        let ghost (wext, cnt, e, kind) = (list.ext(store), list.count as int, entry.index as int, kind_of(change));
        let ghost len = size_of(list.class.id());
        list.class.lemma_valid();
        lemma_class_bytes(list.class.id());
        lemma_class_lanes(list.class.id());
        lemma_offsets(wext, cnt, e, cnt);
        if kind > 0 {
            lemma_offsets(wext, cnt, e, e + 1);
        }
        lemma_offset_least(wext, cnt, cnt);
        assert(cnt <= prefix_of(cnt));
        assert(cnt < P);
    }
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
        lemma_lanes_end(0, used as int, len as int);
    }
    let mut from = [0; D];
    read_lanes(store, list.base, &mut from, used);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < used implies #[trigger] from@[k] == wext[k] by {
            assert(from@[k] == before.owned()[(list.base + k) as nat]);
        }
    }
    let mut to = [0; D];
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(wext));
    let sizes = lay_small::<S, D, P, Q>(&from, &list, entry, change, &mut to)?;
    let head_at = off + will - was;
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
        lemma_class_lanes(class.id());
        assert forall|a: nat| list.base <= a < list.base + len implies #[trigger] taken.contains_key(a) by {
            assert(before.owned().contains_key(a));
        }
        lemma_lanes_end(0, after as int, nlen as int);
    }
    write_lanes(store, base, &to, after);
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
        sizes: record_sizes(&sizes, after_count),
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
            let x = sizes@[j];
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
                assert(sizes@[j] == to@[j]);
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

/// More heads than a small list holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const SPAN: usize = 64;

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
        final(store).area() == old(store).area(),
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
            store.area() == old(store).area(),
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

/// [`splice`] of a large list: reads its sizes and hints into, and writes them from, `D` bytes,
/// and moves its heads in place or to a new extent.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(store).wf(),
        old(store).spare() >= 1 || kind_of(change) == 2,
        list.wf(),
        list.right(old(store)),
        kind_of(change) == 0 ==> entry.index <= list.count && list.count < MOST,
        kind_of(change) > 0 ==> entry.index < list.count,
        entry.offset == list.offset(old(store), entry.index as int),
        kind_of(change) > 0 ==> entry.size == list.ext(old(store))[entry.index as int],
        match change {
            Change::Put(head, size) | Change::Swap(head, size) => head.fits(Slot::Fit(size)) && head.least() <= size,
            Change::Drop => true,
        },
        list.count < P,
        list.count + P + 1 <= D,
        D == Q,
        HINTS + P <= Q,
    ensures
        r is Some,
        r matches Some((next, put)) ==> {
            &&& relaid(final(store), old(store), list, next)
            &&& spliced(final(store), old(store), list, next, entry.index as int, change)
            &&& put == next.base + next.offset(final(store), entry.index as int)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(1000))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(
    clippy::as_conversions,
    reason = "offsets within a page widen to the store's"
)]
#[expect(
    clippy::too_many_lines,
    reason = "two thirds is the proof that the new list is the old one spliced; split up, each step would take the same dozen ghost facts in and out"
)]
pub(super) fn splice_in<const D: usize, const P: usize, const Q: usize, M: Memory>(
    store: &mut Store<M>,
    list: List,
    entry: Entry,
    change: Change<'_>,
) -> Option<(List, u64)> {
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
        lemma_offset_front(wext, cnt, e);
        assert(cnt <= prefix_of(cnt));
        store.lemma_bounded(list.base as int, len as int);
    }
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
        let ghost (p, q) = (was as int, will as int);
        assert(gone == gone_of(wext, kind, e) && put == put_of(change));
        assert(p == prefix_of(cnt) && q == prefix_of(count_after(kind, cnt)) && n == count_after(kind, cnt));
    }
    let mut buf = [0; D];
    store.read(list.base, buf.get_mut(0..was)?);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < prefix_of(cnt) implies #[trigger] buf@[k] == wext[k] by {
            assert(buf@[k] == before.owned()[(list.base + k) as nat]);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(wext));
    let (sizes, hints) = small_sizes::<D, P, Q>(&buf, &list, entry, change)?;
    let next = if count > HINTS { *buf.get(count)? } else { 0 };
    // The old front is read: its buffer takes the new one.
    let mut front = buf;
    span(&mut front, 0, sizes.get(0..P)?)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost t0 = front@;
    }
    span(&mut front, after_count, hints.get(HINTS..HINTS + P)?)?;
    let after = used + will + put - was - gone;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_splice_fits(wext, cnt, kind, e, put as int);
    }
    let length = u16::try_from(after).ok()?;
    let n8 = u8::try_from(after_count).ok()?;
    let (class, base) = extent_for(store, &list, after)?;
    let head_at = off + will - was;
    let tail_to = head_at + put;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost moved = base != list.base;
        let ghost taken = store.owned();
        let ghost nlen = size_of(class.id());
        class.lemma_valid();
        lemma_class_bytes(class.id());
        if moved {
            assert(before.owned() <= taken);
        } else {
            assert(taken == before.owned());
        }
        assert(list.right(&before));
        assert(before.owns(list.base as int, len as int));
        assert forall|a: nat| list.base <= a < list.base + len implies #[trigger] taken.contains_key(a) && taken[a] == before.owned()[a] by {
            assert(before.owned().dom().contains(a));
            assert(before.owned().contains_key(a));
            if moved {
                assert(before.owned() <= taken);
                assert(taken.contains_key(a));
                assert(taken[a] == before.owned()[a]);
            } else {
                assert(taken == before.owned());
            }
        }
        if moved {
            if !(base + nlen <= list.base || list.base + len <= base) {
                let a = if base < list.base { list.base as nat } else { base as nat };
                assert(before.owned().contains_key(a));
            }
        }
    }
    move_parts(
        store,
        list.base,
        base,
        (was as u64, will as u64, (off - was) as u64),
        (
            (off + gone) as u64,
            tail_to as u64,
            (used - off - gone) as u64,
        ),
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost moves = store.owned();
    }
    write_front(store, base, front.get(0..will)?, head_at, change);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost headed = store.owned();
    }
    if base != list.base {
        store.give(list.class, list.base);
    }
    let kept = kept_hints(&list, entry.index, change, next);
    let next = List {
        count: n8,
        class,
        base,
        used: length,
        hints: kept,
        sizes: record_sizes(&sizes, after_count),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let now = next.ext(store);
        assert(off == offset_in(wext, cnt, e) && used == offset_in(wext, cnt, cnt));
        assert forall|k: int| 0 <= k < after implies #[trigger] now[k] == headed[(base + k) as nat] by {
            let a = (base + k) as nat;
            assert(taken.contains_key(a));
            if moved {
                assert(!before.owned().contains_key(a));
                if list.base <= a < list.base + len {
                    assert(before.owned().contains_key(a));
                }
            }
        }
        assert forall|k: int| 0 <= k < q implies #[trigger] now[k] == front@[k] by {
            let a = (base + k) as nat;
            assert(taken.contains_key(a));
            assert(now[k] == headed[a]);
        }
        assert forall|k: int| q <= k < head_at implies #[trigger] now[k] == wext[p + k - q] by {
            let a = (base + k) as nat;
            assert(taken.contains_key(a));
            assert(now[k] == headed[a]);
            assert(headed[a] == moves[a]);
            assert(moves[a] == taken[(list.base + p + k - q) as nat]);
            assert(taken.contains_key((list.base + p + k - q) as nat));
            assert(wext[p + k - q] == before.owned()[(list.base + p + k - q) as nat]);
        }
        assert forall|k: int| tail_to <= k < after implies #[trigger] now[k] == wext[off + gone + k - tail_to] by {
            let a = (base + k) as nat;
            assert(taken.contains_key(a));
            assert(now[k] == headed[a]);
            assert(headed[a] == moves[a]);
            assert(moves[a] == taken[(list.base + off + gone + k - tail_to) as nat]);
            assert(taken.contains_key((list.base + off + gone + k - tail_to) as nat));
            assert(wext[off + gone + k - tail_to] == before.owned()[(list.base + off + gone + k - tail_to) as nat]);
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] front@[k] == sizes@[k] by {
            assert(front@[k] == t0[k]);
        }
        assert(spliced_ext(now, wext, cnt, kind, e, put as int)) by {
            assert forall|j: int| 0 <= j < n && source(kind, e, j) >= 0 implies #[trigger] now[j] == wext[source(kind, e, j)] by {
                assert(sizes@[j] == wext[source(kind, e, j)]);
            }
            if kind < 2 {
                assert(sizes@[e] == put);
            }
            assert forall|x: int| 0 <= x < off - p implies #[trigger] now[q + x] == wext[p + x] by {}
            assert forall|x: int| 0 <= x < used - off - gone implies #[trigger] now[off - p + q + put + x] == wext[off + gone + x] by {}
        }
        if let Change::Put(head, size) | Change::Swap(head, size) = change {
            assert forall|x: int| 0 <= x < put implies #[trigger] now.subrange(head_at as int, head_at + put)[x]
                == bytes_of(headed, (base + head_at) as nat, size as nat)[x] by {
                let a = (base + head_at + x) as nat;
                assert(taken.contains_key(a));
                if moved {
                    assert(!before.owned().contains_key(a));
                    if list.base <= a < list.base + len {
                        assert(before.owned().contains_key(a));
                    }
                }
            }
            assert(now.subrange(head_at as int, head_at + put) =~= bytes_of(headed, (base + head_at) as nat, size as nat));
        }
        assert forall|j: int| 0 <= j < n && j < HINTS implies #[trigger] next.size_at(j) == now[j] by {
            let x = sizes@[j];
            assert(x < 32 ==> x & 31 == x) by (bit_vector);
            if source(kind, e, j) >= 0 {
                assert(sizes@[j] == wext[source(kind, e, j)]);
            }
        }
        assert forall|j: int| 0 <= j < n implies #[trigger] next.hint_of(store, j)
            == if source(kind, e, j) >= 0 { list.hint_of(&before, source(kind, e, j)) } else { new_hint(&before, list, e, change) } by {
            let s = source(kind, e, j);
            let z = sizes@[j];
            let want = if s >= 0 { list.hint_of(&before, s) } else { new_hint(&before, list, e, change) };
            if j >= HINTS {
                assert(now[n + j - HINTS] == front@[n + j - HINTS]);
                assert(front@[n + j - HINTS] == hints@[j]);
                assert(next.hint_of(store, j) == now[n + j - HINTS]);
                assert(hints@[j] == want);
            } else {
                assert(next.hint_of(store, j) == byte_of(kept, j));
                lemma_kept_hint(&before, list, kept, e, change, j);
            }
            assert(next.hint_of(store, j) == want);
        }
        lemma_spliced(store, &before, list, next, e, change);
        lemma_spliced_ext(now, wext, cnt, kind, e, put as int);
        if moved {
            assert forall|a: nat| next.base <= a < next.base + nlen implies !#[trigger] before.owned().contains_key(a) by {}
        }
        assert forall|a: nat| #[trigger] before.owned().contains_key(a) && !(list.base <= a < list.base + len)
            implies store.owned().contains_key(a) && store.owned()[a] == before.owned()[a] by {
            assert(taken.contains_key(a));
        }
    }
    Some((next, base + head_at as u64))
}
