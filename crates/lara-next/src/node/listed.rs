//! A rising list of `u16` held aside: two bytes each, least significant byte first, at the
//! front of an extent whose token the caller holds. A node's spilled labels are one; so is each
//! chunk of a label's nodes.

#[cfg(verus_keep_ghost)]
use crate::node::label::rising;
#[cfg(verus_keep_ghost)]
use crate::store::Span;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u16_of, window};
use lara_graph::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Where a value is in a list, or would go.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    dead_code,
    reason = "the indices are for the label postings, which come next"
)]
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

/// `b` leaves at most eight of `ls`, outside which `x` is not.
spec fn narrowed_to(ls: Seq<u16>, x: u16, b: Between) -> bool {
    &&& b.lo <= b.hi <= ls.len()
    &&& b.hi - b.lo <= 8
    &&& forall|j: int| 0 <= j < b.lo ==> #[trigger] ls[j] < x
    &&& forall|j: int| b.hi <= j < ls.len() ==> #[trigger] ls[j] > x
}

} // verus!

/// Where `x` is among the `count` rising values at `at` held aside, or would go: a binary search,
/// two bytes read at each step, down to at most eight, then those read at once.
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
