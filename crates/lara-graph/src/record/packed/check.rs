//! Checking the packed list a record names, for an open that takes nothing on trust.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{HINTS, List, MOST, Memory, Store, prefix, total};
use crate::bucket::{FULL, NAME};
#[cfg(verus_keep_ghost)]
use crate::record::is_packed;
#[cfg(verus_keep_ghost)]
use crate::record::{lemma_front_bytes, list_ok, packed_ok, record_size, used_of};
use crate::store::{Marks, PAGE, SLAB_CLASSES};
use alloc::vec;

#[cfg(verus_keep_ghost)]
verus! {

/// Offsets never fall below the sizes and hints before the heads.
proof fn lemma_offset_grows(ext: Seq<u8>, count: int, i: int)
    ensures
        offset_in(ext, count, i) >= prefix_of(count),
    decreases i,
{
    if i > 0 {
        lemma_offset_grows(ext, count, i - 1);
    }
}

} // verus!

/// The packed list a record's `bytes` name, if it is right in `store`, its extent taken in
/// `marks`: none when its extent is not one the graph owns apart from all taken before, or when
/// its sizes or the bytes it uses contradict the record.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        bytes.len() >= RECORD,
        is_packed(bytes@),
        old(marks).spares(store.owned()),
    ensures
        final(marks).spares(store.owned()),
        final(marks).grew(old(marks)),
        r matches Some(list) ==> {
            &&& list.named(bytes@)
            &&& list.wf()
            &&& list.right(store)
            &&& size_of(list.class.id()) % 16 == 0
            &&& list.base + size_of(list.class.id()) <= old(marks).len()
            &&& forall|u: int| 0 <= u < old(marks).len() / 16 ==> #[trigger] final(marks).taken(u)
                == (old(marks).taken(u) || list.base / 16 <= u < (list.base + size_of(list.class.id())) / 16)
            &&& forall|u: int| list.base / 16 <= u < (list.base + size_of(list.class.id())) / 16
                ==> !#[trigger] old(marks).taken(u)
        },
        list_ok(store, bytes@)
            && (forall|a: int| list_base(bytes@) <= a < list_base(bytes@) + size_of(bytes@[2] as int)
                ==> #[trigger] old(marks).free_at(a))
            ==> r is Some,
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::as_conversions,
    reason = "a byte's index and a list's count widen"
)]
pub(in crate::record) fn checked<M: Memory>(
    store: &Store<M>,
    marks: &mut Marks,
    bytes: &[u8],
) -> Option<List> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost left = list_ok(store, bytes@)
            && (forall|a: int| list_base(bytes@) <= a < list_base(bytes@) + size_of(bytes@[2] as int)
                ==> #[trigger] marks.free_at(a));
        lemma_front_bytes(bytes@);
    }
    let list = List::of(bytes)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        list.class.lemma_valid();
        if left {
            store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
            marks.lemma_fits(list.base as int, size_of(list.class.id()) as int);
        }
    }
    let size = list.class.bytes();
    if list.class.index() == SLAB_CLASSES && list.base % PAGE != 0 {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(store.owned()));
    let taken = marks.mark(list.base, size);
    if !taken {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        list.class.lemma_valid();
        store.lemma_bounded(list.base as int, size as int);
    }
    let count = usize::from(list.count);
    #[cfg(verus_keep_ghost)]
    proof! {
        if left {
            lemma_offset_grows(list.ext(store), count as int, count as int);
        }
    }
    if list.count > MOST || count as u64 > size {
        return None;
    }
    let mut sizes = vec![0u8; count];
    store.read(list.base, &mut sizes);
    #[cfg(verus_keep_ghost)]
    proof! {
        let ext = list.ext(store);
        assert(ext.subrange(0, count as int) =~= sizes@);
        if left {
            let t = tail_of(bytes@);
            assert forall|i: int| 0 <= i < count implies NAME <= #[trigger] sizes@[i] <= FULL by {
                assert(ext[i] == sizes@[i]);
            }
            assert forall|j: int| 0 <= j < count && j < HINTS implies #[trigger] list.size_at(j) == sizes@[j] by {
                let s = (5 * j) as u64;
                assert(s <= 35 ==> ((t & 0xff_ffff_ffffu64) >> s) & 31u64 == (t >> s) & 31u64) by (bit_vector);
                assert(record_size(bytes@, j) == ext[j]);
                assert(ext[j] == sizes@[j]);
            }
        }
    }
    if !sizes_right(&list, &sizes) {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if left {
            lemma_offsets_sum(list.ext(store), count as int, 0, count as int);
            let t = tail_of(bytes@);
            assert((t >> 40u64) & 0x1fffu64 < 0x2000u64) by (bit_vector);
            assert(used_of(bytes@) == list.used as int);
        }
    }
    let used = prefix(count).checked_add(total(&sizes))?;
    if used != usize::from(list.used) || used as u64 > size {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let ext = list.ext(store);
        assert(ext.subrange(0, count as int) =~= sizes@);
        assert forall|i: int| 0 <= i < count implies NAME <= #[trigger] ext[i] <= FULL by {
            assert(ext[i] == sizes@[i]);
        }
        assert forall|i: int| 0 <= i < count && i < HINTS implies #[trigger] list.size_at(i) == ext[i] by {
            assert(ext[i] == sizes@[i]);
        }
        lemma_offsets_sum(ext, count as int, 0, count as int);
        let (m, t) = (middle_of(bytes@), tail_of(bytes@));
        assert((m & 0xff_ffff_ffffu64) * 16 < 0x1000_0000_0000u64) by (bit_vector);
        assert((t >> 40u64) & 0x1fffu64 < 0x2000u64) by (bit_vector);
        assert(t & 0xff_ffff_ffffu64 < 0x100_0000_0000u64) by (bit_vector);
        assert(list.base % 16 == 0);
        assert(list.wf());
        assert(used as int == offset_in(ext, count as int, count as int));
        assert(list.right(store));
    }
    Some(list)
}

/// Whether each of `sizes`, the sizes of `list`'s heads, is a head's, and the first [`HINTS`]
/// are as the list's hints say.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sizes@.len() == list.count as int,
    ensures
        r ==> forall|i: int| 0 <= i < sizes@.len() ==> NAME <= #[trigger] sizes@[i] <= FULL,
        r ==> forall|i: int| 0 <= i < sizes@.len() && i < HINTS ==> #[trigger] list.size_at(i) == sizes@[i],
        (forall|i: int| 0 <= i < sizes@.len() ==> NAME <= #[trigger] sizes@[i] <= FULL)
            && (forall|i: int| 0 <= i < sizes@.len() && i < HINTS ==> #[trigger] list.size_at(i) == sizes@[i])
            ==> r,
))]
#[expect(clippy::as_conversions, reason = "a byte's index widens")]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
fn sizes_right(list: &List, sizes: &[u8]) -> bool {
    let count = sizes.len();
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= count,
            count == list.count as int,
            sizes@.len() == count,
            forall|i: int| 0 <= i < j ==> NAME <= #[trigger] sizes@[i] <= FULL,
            forall|i: int| 0 <= i < j && i < HINTS ==> #[trigger] list.size_at(i) == sizes@[i],
        decreases count - j,
    ))]
    while j < count {
        let Some(&s) = sizes.get(j) else {
            return false;
        };
        let size = s as usize;
        if size < NAME || size > FULL {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(s == sizes@[j as int]);
            if j < HINTS {
                assert(list.size_at(j as int) == ((list.sizes >> (5 * j as u64)) & 31) as int);
            }
        }
        if j < HINTS && ((list.sizes >> (5 * j as u64)) & 31) != u64::from(s) {
            return false;
        }
        j += 1;
    }
    true
}
