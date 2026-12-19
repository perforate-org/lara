//! A rising list of `u16` held aside: two bytes each, least significant byte first, at the
//! front of an extent whose token the caller holds. A node's spilled labels are one; so is each
//! chunk of a label's nodes.

#[cfg(verus_keep_ghost)]
use crate::node::label::rising;
#[cfg(verus_keep_ghost)]
use crate::node::label::{lemma_rising_insert, lemma_rising_remove};
#[cfg(verus_keep_ghost)]
use crate::store::Span;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u16, u16_bytes};
#[cfg(verus_keep_ghost)]
use crate::store::le::{u16_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::written;
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where a value is in a list, or would go.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Seek {
    /// At this index.
    Found(u64),
    /// Not in it; it would go at this index.
    Missing(u64),
}

/// The values between `lo` and `hi`, outside which the one sought is not.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Between {
    lo: u64,
    hi: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The `count` values at the front of `bytes`.
pub(crate) open spec fn listed(bytes: Seq<u8>, count: nat) -> Seq<u16> {
    Seq::new(count, |i: int| u16_of(bytes.subrange(2 * i, 2 * i + 2)))
}

/// A token for a list of `count` values at `at`, rising, that [`seek`] can search.
pub(crate) open spec fn searchable(span: Span, at: u64, count: u64) -> bool {
    &&& span.start() == at
    &&& at < 0x10_0000_0000_0000
    &&& count <= 2048
    &&& 2 * count <= span.bytes().len()
    &&& 16 <= span.bytes().len()
    &&& rising(listed(span.bytes(), count as nat))
}

/// `r` says where `x` is among `ls`, or would go.
pub(crate) open spec fn sought(ls: Seq<u16>, x: u16, r: Seek) -> bool {
    match r {
        Seek::Found(i) => i < ls.len() && ls[i as int] == x,
        Seek::Missing(i) => {
            &&& i <= ls.len()
            &&& forall|j: int| 0 <= j < i ==> #[trigger] ls[j] < x
            &&& forall|j: int| i <= j < ls.len() ==> #[trigger] ls[j] > x
        }
    }
}

/// `after` is `before` but for bytes held aside: the same owned bytes, records and room.
pub(crate) open spec fn aside_written<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.spare() == before.spare()
    &&& after.owned() == before.owned()
    &&& after.nodes() == before.nodes()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

/// The first `2 * count` bytes of an extent list what the whole extent does.
pub(crate) proof fn lemma_listed_prefix(bytes: Seq<u8>, count: nat)
    requires
        2 * count <= bytes.len(),
    ensures
        listed(bytes.subrange(0, 2 * count as int), count) == listed(bytes, count),
{
    let front = bytes.subrange(0, 2 * count as int);
    assert forall|i: int| 0 <= i < count implies #[trigger] listed(front, count)[i] == listed(bytes, count)[i] by {
        assert(front.subrange(2 * i, 2 * i + 2) =~= bytes.subrange(2 * i, 2 * i + 2));
    }
    assert(listed(front, count) =~= listed(bytes, count));
}

/// `b` leaves at most eight of `ls`, outside which `x` is not.
spec fn narrowed_to(ls: Seq<u16>, x: u16, b: Between) -> bool {
    &&& b.lo <= b.hi <= ls.len()
    &&& b.hi - b.lo <= 8
    &&& forall|j: int| 0 <= j < b.lo ==> #[trigger] ls[j] < x
    &&& forall|j: int| b.hi <= j < ls.len() ==> #[trigger] ls[j] > x
}

} // verus!

/// Where `x` is among the `count` rising values at `at` held aside, or would go: past the last,
/// as when nodes are added in order, else a binary search, two bytes read at each step, down to
/// at most eight, then those read at once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
    requires
        store.wf(),
        span.id() == store.id(),
        searchable(*span, at, count),
    ensures
        sought(listed(span.bytes(), count as nat), x, r),
        r is Found <==> listed(span.bytes(), count as nat).contains(x),
))]
pub(crate) fn seek<M: Memory>(store: &Store<M>, at: u64, count: u64, x: u16) -> Seek {
    if count > 8 {
        let mut two = [0; 2];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        store.read_aside(at + 2 * (count - 1), &mut two);
        let last = le::u16_at(&two, 0);
        if last < x {
            #[cfg(verus_keep_ghost)]
            proof! {
                let ls = listed(span.bytes(), count as nat);
                let k = count - 1;
                assert(two@ =~= span.bytes().subrange(2 * k as int, 2 * k + 2));
                assert(window(two@, 0, 2) =~= two@);
                assert(last == ls[k as int]);
                assert forall|j: int| 0 <= j < count implies #[trigger] ls[j] < x by {
                    if j < k {
                        assert(ls[j] < ls[k as int]);
                    }
                }
            }
            return Seek::Missing(count);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    let narrowed = narrow(store, at, count, x);
    let r = match narrowed {
        Ok(between) => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(span));
            scan(store, at, count, x, &between)
        }
        Err(found) => found,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let ls = listed(span.bytes(), count as nat);
        if let Seek::Missing(i) = r {
            assert forall|j: int| 0 <= j < ls.len() implies #[trigger] ls[j] != x by {
                if j < i {
                    assert(ls[j] < x);
                } else {
                    assert(ls[j] > x);
                }
            }
        } else if let Seek::Found(i) = r {
            assert(ls[i as int] == x);
        }
    }
    r
}

/// Halves the list until `x` is found (`Err`), or left among at most eight.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
    requires
        store.wf(),
        span.id() == store.id(),
        searchable(*span, at, count),
    ensures
        r matches Err(f) ==> f is Found && sought(listed(span.bytes(), count as nat), x, f),
        r matches Ok(b) ==> narrowed_to(listed(span.bytes(), count as nat), x, b),
))]
fn narrow<M: Memory>(store: &Store<M>, at: u64, count: u64, x: u16) -> Result<Between, Seek> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ls = listed(span.bytes(), count as nat);
    }
    let mut lo = 0;
    let mut hi = count;
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= count,
            store.wf(),
            span.id() == store.id(),
            searchable(*span, at, count),
            ls == listed(span.bytes(), count as nat),
            forall|j: int| 0 <= j < lo ==> #[trigger] ls[j] < x,
            forall|j: int| hi <= j < count ==> #[trigger] ls[j] > x,
        decreases hi - lo,
    ))]
    while hi - lo > 8 {
        let mid = lo + (hi - lo) / 2;
        let mut two = [0; 2];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(span));
        store.read_aside(at + 2 * mid, &mut two);
        let y = le::u16_at(&two, 0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(two@ =~= span.bytes().subrange(2 * mid as int, 2 * mid + 2));
            assert(window(two@, 0, 2) =~= two@);
            assert(y == ls[mid as int]);
        }
        if y == x {
            return Err(Seek::Found(mid));
        }
        if y < x {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| 0 <= j < mid + 1 implies #[trigger] ls[j] < x by {
                    if j >= lo && j < mid {
                        assert(ls[j] < ls[mid as int]);
                    }
                }
            }
            lo = mid + 1;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| mid <= j < count implies #[trigger] ls[j] > x by {
                    if mid < j && j < hi {
                        assert(ls[mid as int] < ls[j]);
                    }
                }
            }
            hi = mid;
        }
    }
    Ok(Between { lo, hi })
}

/// Where `x` is among the at most eight values `between` leaves, read at once: eight from where
/// they start, or from eight before the end, within the extent.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(span): Tracked<&Span>
    requires
        store.wf(),
        span.id() == store.id(),
        searchable(*span, at, count),
        narrowed_to(listed(span.bytes(), count as nat), x, *between),
    ensures
        sought(listed(span.bytes(), count as nat), x, r),
))]
fn scan<M: Memory>(store: &Store<M>, at: u64, count: u64, x: u16, between: &Between) -> Seek {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ls = listed(span.bytes(), count as nat);
    }
    let lo = between.lo;
    let hi = between.hi;
    let from = if count <= 8 {
        0
    } else if lo < count - 8 {
        lo
    } else {
        count - 8
    };
    let mut near = [0; 16];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(span));
    store.read_aside(at + 2 * from, &mut near);
    let mut j = lo;
    // Bound: constant: `narrow` leaves at most eight to scan.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= lo <= j <= hi <= from + 8,
            hi <= count,
            searchable(*span, at, count),
            ls == listed(span.bytes(), count as nat),
            2 * from + 16 <= span.bytes().len(),
            near@ == span.bytes().subrange(2 * from as int, 2 * from + 16),
            forall|k: int| 0 <= k < j ==> #[trigger] ls[k] < x,
        decreases hi - j,
    ))]
    while j < hi {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 16 (proved); Verus has no `usize::try_from`"
        )]
        let y = le::u16_at(&near, 2 * (j - from) as usize);
        #[cfg(verus_keep_ghost)]
        proof! {
            let k = 2 * (j - from) as int;
            assert(window(near@, k, 2) =~= near@.subrange(k, k + 2));
            assert(window(near@, k, 2) =~= span.bytes().subrange(2 * j as int, 2 * j + 2));
            assert(y == ls[j as int]);
        }
        if y == x {
            return Seek::Found(j);
        }
        if y > x {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| j <= k < ls.len() implies #[trigger] ls[k] > x by {
                    if k > j {
                        assert(ls[j as int] < ls[k]);
                    }
                }
            }
            return Seek::Missing(j);
        }
        j += 1;
    }
    Seek::Missing(hi)
}

/// Puts `x` in the list at `i`, where [`seek`] found it would go, moving those after it up.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        searchable(*old(span), at, count),
        count < 2048,
        2 * count + 2 <= old(span).bytes().len(),
        sought(listed(old(span).bytes(), count as nat), x, Seek::Missing(i)),
    ensures
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == old(span).start(),
        final(span).bytes().len() == old(span).bytes().len(),
        listed(final(span).bytes(), (count + 1) as nat) == listed(old(span).bytes(), count as nat).insert(i as int, x),
        searchable(*final(span), at, (count + 1) as u64),
))]
pub(crate) fn insert<M: Memory>(store: &mut Store<M>, at: u64, count: u64, i: u64, x: u16) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
        let ghost ls = listed(was, count as nat);
    }
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "at most 4096 (proved); Verus has no `usize::try_from`"
    )]
    let mut tail = vec![0; 2 * (count - i) as usize];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&*span));
    store.read_aside(at + 2 * i, &mut tail);
    let mut two = [0; 2];
    le::put_u16(&mut two, 0, x);
    let mut moved = Vec::new();
    moved.extend_from_slice(&two);
    moved.extend_from_slice(&tail);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u16();
        assert(u16_bytes(x).len() == 2);
        assert(two@ =~= u16_bytes(x));
        assert(moved@.subrange(0, 2) =~= u16_bytes(x));
        assert(moved@.subrange(2, moved@.len() as int) =~= tail@);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + 2 * i, &moved);
    #[cfg(verus_keep_ghost)]
    proof! {
        let now = span.bytes();
        assert(now =~= written(was, 2 * i as int, moved@));
        let more = ls.insert(i as int, x);
        assert forall|j: int| 0 <= j < count + 1 implies #[trigger] listed(now, (count + 1) as nat)[j] == more[j] by {
            if j < i {
                assert(now.subrange(2 * j, 2 * j + 2) =~= was.subrange(2 * j, 2 * j + 2));
            } else if j == i {
                assert(now.subrange(2 * j, 2 * j + 2) =~= u16_bytes(x));
            } else {
                assert(now.subrange(2 * j, 2 * j + 2) =~= was.subrange(2 * j - 2, 2 * j));
            }
        }
        assert(listed(now, (count + 1) as nat) =~= more);
        lemma_rising_insert(ls, i as int, x);
    }
}

/// Takes the value at `i` out of the list, moving those after it down.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(span): Tracked<&mut Span>
    requires
        old(store).wf(),
        old(span).id() == old(store).id(),
        searchable(*old(span), at, count),
        i < count,
    ensures
        aside_written(final(store), old(store)),
        final(span).id() == old(span).id(),
        final(span).start() == old(span).start(),
        final(span).bytes().len() == old(span).bytes().len(),
        listed(final(span).bytes(), (count - 1) as nat) == listed(old(span).bytes(), count as nat).remove(i as int),
        searchable(*final(span), at, (count - 1) as u64),
))]
pub(crate) fn remove<M: Memory>(store: &mut Store<M>, at: u64, count: u64, i: u64) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = span.bytes();
        let ghost ls = listed(was, count as nat);
    }
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "at most 4096 (proved); Verus has no `usize::try_from`"
    )]
    let mut tail = vec![0; 2 * (count - i - 1) as usize];
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&*span));
    store.read_aside(at + 2 * i + 2, &mut tail);
    #[cfg(verus_keep_ghost)]
    proof_with!(Tracked(&mut *span));
    store.write_aside(at + 2 * i, &tail);
    #[cfg(verus_keep_ghost)]
    proof! {
        let now = span.bytes();
        assert(now =~= written(was, 2 * i as int, tail@));
        let fewer = ls.remove(i as int);
        assert forall|j: int| 0 <= j < count - 1 implies #[trigger] listed(now, (count - 1) as nat)[j] == fewer[j] by {
            if j < i {
                assert(now.subrange(2 * j, 2 * j + 2) =~= was.subrange(2 * j, 2 * j + 2));
            } else {
                assert(now.subrange(2 * j, 2 * j + 2) =~= was.subrange(2 * j + 2, 2 * j + 4));
            }
        }
        assert(listed(now, (count - 1) as nat) =~= fewer);
        lemma_rising_remove(ls, i as int);
    }
}
