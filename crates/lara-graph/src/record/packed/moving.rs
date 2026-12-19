//! Moving bytes within the store: a copy a part at a time, in the order that keeps the bytes it
//! has yet to read, and the two parts a splice moves.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Memory, PART, PEEK, Store};

#[cfg(verus_keep_ghost)]
verus! {

/// The `len` bytes at `from` can be copied to `to` in `store`: it owns both.
pub(super) open spec fn copyable<M: Memory>(store: &Store<M>, from: int, to: int, len: int) -> bool {
    &&& store.wf()
    &&& store.owns(from, len)
    &&& store.owns(to, len)
    &&& from + len <= u64::MAX
    &&& to + len <= u64::MAX
}

} // verus!

/// Copies the `len` bytes at `from` to `to`, a part at a time, from the end when they move on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        copyable(old(store), from as int, to as int, len as int),
    ensures
        only_bytes(final(store), old(store)),
        copied(final(store).owned(), old(store).owned(), from as int, to as int, len as int),
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a part is shorter than a page"
)]
pub(super) fn copy<M: Memory>(store: &mut Store<M>, from: u64, to: u64, len: u64) {
    if from == to || len == 0 {
        return;
    }
    if len <= PEEK as u64 {
        let mut part = [0; PEEK];
        if let Some(bytes) = part.get_mut(0..len as usize) {
            store.read(from, bytes);
            store.write(to, bytes);
        }
        return;
    }
    if to > from {
        copy_down(store, from, to, len);
    } else {
        copy_up(store, from, to, len);
    }
}

/// [`copy`] onto bytes past the ones it reads: a part at a time from the end.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        copyable(old(store), from as int, to as int, len as int),
        to > from,
    ensures
        only_bytes(final(store), old(store)),
        copied(final(store).owned(), old(store).owned(), from as int, to as int, len as int),
))]
#[expect(clippy::as_conversions, reason = "a part is shorter than a page")]
#[expect(
    clippy::implicit_saturating_sub,
    reason = "Verus has no specification of `u64::saturating_sub`"
)]
fn copy_down<M: Memory>(store: &mut Store<M>, from: u64, to: u64, len: u64) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
    }
    let mut part = [0; PART];
    let step = PART as u64;
    let mut end = len;
    // Bound: constant: a part of a list, whose bytes in use the record counts in a u16.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= len,
            only_bytes(store, old(store)),
            before == old(store).owned(),
            old(store).owns(from as int, len as int),
            old(store).owns(to as int, len as int),
            to + len <= u64::MAX,
            to > from,
            step == PART,
            part@.len() == PART,
            store.owned().dom() == before.dom(),
            forall|a: nat| #[trigger] store.owned().contains_key(a)
                ==> store.owned()[a] == if to + end <= a < to + len { before[(from + a - to) as nat] } else { before[a] },
        decreases end,
    ))]
    while end > 0 {
        let start = if end > step { end - step } else { 0 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| from + start <= a < from + end implies #[trigger] store.owned()[a] == before[a] by {
                assert(before.contains_key(a));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before));
        copy_part(store, &mut part, (from, to), (start, end));
        end = start;
    }
}

/// [`copy`] onto bytes before the ones it reads: a part at a time from the start.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        copyable(old(store), from as int, to as int, len as int),
        to < from,
    ensures
        only_bytes(final(store), old(store)),
        copied(final(store).owned(), old(store).owned(), from as int, to as int, len as int),
))]
#[expect(clippy::as_conversions, reason = "a part is shorter than a page")]
fn copy_up<M: Memory>(store: &mut Store<M>, from: u64, to: u64, len: u64) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = store.owned();
    }
    let mut part = [0; PART];
    let step = PART as u64;
    let mut start = 0;
    // Bound: constant: a part of a list, whose bytes in use the record counts in a u16.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= len,
            only_bytes(store, old(store)),
            before == old(store).owned(),
            old(store).owns(from as int, len as int),
            old(store).owns(to as int, len as int),
            from + len <= u64::MAX,
            to < from,
            step == PART,
            part@.len() == PART,
            store.owned().dom() == before.dom(),
            forall|a: nat| #[trigger] store.owned().contains_key(a)
                ==> store.owned()[a] == if to <= a < to + start { before[(from + a - to) as nat] } else { before[a] },
        decreases len - start,
    ))]
    while start < len {
        let end = if len - start < step {
            len
        } else {
            start + step
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| from + start <= a < from + end implies #[trigger] store.owned()[a] == before[a] by {
                assert(before.contains_key(a));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(before));
        copy_part(store, &mut part, (from, to), (start, end));
        start = end;
    }
}

/// Moves the heads of a list before and past the entry a splice changes, `before` and `rest`,
/// each from an offset in the extent at `from` to one in the extent at `to`, of a length: the
/// part that moves on first when the list stays where it is and the heads past the entry move on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(store).wf(),
        old(store).owns(from + before.0, before.2 as int),
        old(store).owns(to + before.1, before.2 as int),
        old(store).owns(from + rest.0, rest.2 as int),
        old(store).owns(to + rest.1, rest.2 as int),
        from + rest.0 + rest.2 < 0x1000_0000_0000,
        to + rest.1 + rest.2 < 0x1000_0000_0000,
        before.0 + before.2 <= rest.0,
        before.1 + before.2 <= rest.1,
        from == to || to + rest.1 + rest.2 <= from || from + rest.0 + rest.2 <= to,
    ensures
        only_bytes(final(store), old(store)),
        parts_moved(final(store).owned(), old(store).owned(), from as int, to as int, before, rest),
))]
pub(super) fn move_parts<M: Memory>(
    store: &mut Store<M>,
    from: u64,
    to: u64,
    before: (u64, u64, u64),
    rest: (u64, u64, u64),
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = store.owned();
    }
    // When the list stays where it is and the heads past the entry move on, they go first, so
    // that the heads before the entry do not land on them before they are read.
    let (first, second) = if from == to && rest.1 > rest.0 {
        (rest, before)
    } else {
        (before, rest)
    };
    copy(store, from + first.0, to + first.1, first.2);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid = store.owned();
    }
    copy(store, from + second.0, to + second.1, second.2);
    #[cfg(verus_keep_ghost)]
    proof! {
        let ((bs, bd, bl), (rs, rd, rl)) = (before, rest);
        assert forall|a: nat| #[trigger] store.owned().contains_key(a) implies store.owned()[a] == if to + bd <= a < to + bd + bl {
            was[(from + bs + a - to - bd) as nat]
        } else if to + rd <= a < to + rd + rl {
            was[(from + rs + a - to - rd) as nat]
        } else {
            was[a]
        } by {
            assert(mid.contains_key(a));
            if to + second.1 <= a < to + second.1 + second.2 {
                assert(mid.contains_key((from + second.0 + a - to - second.1) as nat));
            }
        }
    }
}

/// Copies the bytes `span` of the ones at `at.0` (offsets in them, the first and past the last)
/// to the same offsets of the ones at `at.1`, through `part`: the bytes `before` held there.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(before): Ghost<Map<nat, u8>>
    requires
        old(store).wf(),
        old(part)@.len() == PART,
        span.0 < span.1,
        span.1 - span.0 <= PART,
        old(store).owns(at.0 + span.0, span.1 - span.0),
        old(store).owns(at.1 + span.0, span.1 - span.0),
        at.0 + span.1 <= u64::MAX,
        at.1 + span.1 <= u64::MAX,
        forall|a: nat| at.0 + span.0 <= a < at.0 + span.1 ==> #[trigger] old(store).owned()[a] == before[a],
    ensures
        only_bytes(final(store), old(store)),
        final(part)@.len() == PART,
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| #[trigger] final(store).owned().contains_key(a) ==> final(store).owned()[a]
            == if at.1 + span.0 <= a < at.1 + span.1 { before[(at.0 + a - at.1) as nat] } else { old(store).owned()[a] },
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "a part is shorter than a page"
)]
fn copy_part<M: Memory>(
    store: &mut Store<M>,
    part: &mut [u8; PART],
    at: (u64, u64),
    span: (u64, u64),
) {
    let ((from, to), (start, end)) = (at, span);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost was = store.owned();
    }
    if let Some(bytes) = part.get_mut(0..(end - start) as usize) {
        store.read(from + start, bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < end - start implies #[trigger] bytes@[k] == before[(from + start + k) as nat] by {
                assert(was[(from + start + k) as nat] == before[(from + start + k) as nat]);
            }
        }
        store.write(to + start, bytes);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a: nat| #[trigger] store.owned().contains_key(a) implies store.owned()[a]
                == if to + start <= a < to + end { before[(from + a - to) as nat] } else { was[a] } by {
                assert(was.contains_key(a));
                if to + start <= a < to + end {
                    assert(store.owned()[a] == bytes@[a - (to + start)]);
                }
            }
        }
    }
}
