//! Quick reads of a short packed list's head of a key, from the record and the head's bytes alone.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{Bucket, FULL, Head, Key, List, Memory, Place, Slot, Store, short_hit};
use crate::store::ids::Ids;

#[cfg(verus_keep_ghost)]
verus! {

broadcast use crate::bucket::lemma_fitted;

} // verus!

/// What a quick read of a key's head found.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Peek {
    /// The head's bytes, a full head's, and where it is.
    Head([u8; FULL], Place),
    /// The node has no edges of the key.
    Missing,
    /// The quick way does not reach the head.
    Slow,
}

/// What a probe of a key's head found.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Probe {
    /// The key's head, an inline one: its bytes, its entry's size and its edge count.
    Inline([u8; FULL], u8, (usize, Ids)),
    /// The key's head, an array's: where its targets begin and its edge count.
    Array((u64, Ids), u16),
    /// The bucket of the key, if there is one.
    Done(Option<Bucket>),
    /// The quick way does not reach the head.
    Slow,
}

/// What a reader of a key's bucket needs of it.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Need {
    /// Only the targets and their count: an array's head may answer with where they lie.
    Targets,
    /// The bucket, or an inline head's bytes.
    Bucket,
}

#[cfg(verus_keep_ghost)]
verus! {

/// A quick read of the list's head of `key` found what `peek` says: the bytes and place of the
/// head of `key`, or that the list has none.
pub(in crate::record) open spec fn peeked_in<M: Memory>(store: &Store<M>, list: List, heads: Seq<Head>, key: Key, peek: Peek) -> bool {
    match peek {
        Peek::Head(bytes, place) => exists|j: int| 0 <= j < list.count && #[trigger] list.place_at(store, j) == place
            && heads[j].spec_key() == key && heads[j].fits(place.slot_of()) && heads[j].written(place.slot_of(), bytes@),
        Peek::Missing => forall|i: int| 0 <= i < list.count ==> #[trigger] heads[i].spec_key() != key,
        Peek::Slow => true,
    }
}

/// A probe of the list's head of `key` found what `probe` says: an inline head's bytes, the
/// bucket of `key`, or that the list has none.
pub(in crate::record) open spec fn probed_in<M: Memory>(store: &Store<M>, list: List, heads: Seq<Head>, key: Key, probe: Probe) -> bool {
    match probe {
        Probe::Inline(bytes, size, count) => exists|j: int| 0 <= j < list.count
            && #[trigger] list.place_at(store, j).slot_of().size() == size
            && heads[j].spec_key() == key && heads[j].fits(Slot::Fit(size)) && heads[j].written(Slot::Fit(size), bytes@)
            && heads[j].is_inline() && count.0 == heads[j].count_spec() && count.1 == heads[j].ids_spec(),
        Probe::Array(a, c) => exists|j: int| 0 <= j < list.count && #[trigger] heads[j].arrays(a, c) && heads[j].spec_key() == key,
        Probe::Done(Some(b)) => exists|j: int| 0 <= j < list.count && b.place_of() == #[trigger] list.place_at(store, j)
            && b.head_of() == heads[j] && heads[j].spec_key() == key,
        Probe::Done(None) => forall|i: int| 0 <= i < list.count ==> #[trigger] heads[i].spec_key() != key,
        Probe::Slow => true,
    }
}

/// A quick read of node `node`'s head of `key` found what `peek` says: the bytes and place of
/// the head of `key`, or that the node has none.
pub(crate) open spec fn peek_found<M: Memory>(store: &Store<M>, node: int, heads: Seq<Head>, key: Key, peek: Peek) -> bool {
    match peek {
        Peek::Head(bytes, place) => place is Packed && exists|j: int| 0 <= j < heads.len() && #[trigger] places(store, node)[j] == place
            && heads[j].spec_key() == key && heads[j].fits(place.slot_of()) && heads[j].written(place.slot_of(), bytes@),
        Peek::Missing => forall|i: int| 0 <= i < heads.len() ==> #[trigger] heads[i].spec_key() != key,
        Peek::Slow => true,
    }
}

/// A probe of node `node`'s head of `key` found what `probe` says: an inline head's bytes, the
/// bucket of `key`, or that the node has none.
pub(crate) open spec fn probe_found<M: Memory>(store: &Store<M>, node: int, heads: Seq<Head>, key: Key, probe: Probe) -> bool {
    match probe {
        Probe::Inline(bytes, size, count) => exists|j: int| 0 <= j < heads.len()
            && #[trigger] places(store, node)[j].slot_of().size() == size
            && heads[j].spec_key() == key && heads[j].fits(Slot::Fit(size)) && heads[j].written(Slot::Fit(size), bytes@)
            && heads[j].is_inline() && count.0 == heads[j].count_spec() && count.1 == heads[j].ids_spec(),
        Probe::Array(a, c) => exists|j: int| 0 <= j < heads.len() && #[trigger] heads[j].arrays(a, c) && heads[j].spec_key() == key,
        Probe::Done(Some(b)) => exists|j: int| 0 <= j < heads.len() && b.place_of() == #[trigger] places(store, node)[j]
            && b.head_of() == heads[j] && heads[j].spec_key() == key,
        Probe::Done(None) => forall|i: int| 0 <= i < heads.len() ==> #[trigger] heads[i].spec_key() != key,
        Probe::Slow => true,
    }
}

} // verus!

/// [`Peek`] at `key` in a list of at most [`HINTS`](super::HINTS) heads: the record names where each is, so
/// only the head is read.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        list.count <= HINTS,
    ensures
        peeked_in(store, *list, heads, key, r),
))]
#[expect(
    clippy::as_conversions,
    reason = "an offset within a list is below a page"
)]
pub(super) fn peek_short<M: Memory>(store: &Store<M>, list: &List, key: Key) -> Peek {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let hit = short_hit(store, list, super::super::extent::rank(key));
    match hit {
        None => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < list.count implies #[trigger] heads[i].spec_key() != key by {
                    if heads[i].spec_key() == key {
                        assert(rank_of(heads[i].spec_key()) == rank_of(key));
                    }
                }
            }
            Peek::Missing
        }
        Some((j, offset, bytes)) => match u8::try_from(j) {
            Ok(index) => {
                let size = list.size(j);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_offsets(list.ext(store), list.count as int, j as int, list.count as int);
                    super::super::lemma_rank_unique(heads[j as int].spec_key(), key);
                    assert(list.place_at(store, j as int) == Place::Packed { at: (list.base + offset) as u64, size, index: j as u8 });
                }
                Peek::Head(
                    bytes,
                    Place::Packed {
                        at: list.base + offset as u64,
                        size,
                        index,
                    },
                )
            }
            Err(_) => Peek::Slow,
        },
    }
}

/// The bucket of a head `peek` read, at `place`.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(head): Ghost<Head>
    requires
        place is Packed,
        head.fits(place.slot_of()),
        head.written(place.slot_of(), bytes@),
    ensures
        r matches Some(b) && b.place_of() == place && b.head_of() == head,
))]
pub(crate) fn peeked(bytes: &[u8; FULL], place: Place) -> Option<Bucket> {
    let Place::Packed { size, .. } = place else {
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(place.slot_of().size() == size);
        assert(head.fits(Slot::Fit(size)) && head.written(Slot::Fit(size), bytes@));
    }
    let decoded = Head::decode(Slot::Fit(size), bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(h) = decoded {
            Head::lemma_unique(h, head, Slot::Fit(size), bytes@);
        }
    }
    Some(Bucket::new(place, decoded?))
}

/// [`Probe`] at `key` in a list of at most [`HINTS`](super::HINTS) heads: the record names where each is, so
/// only the head is read, deciding there whether the head is an inline one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        list.count <= HINTS,
    ensures
        probed_in(store, *list, heads, key, r),
        need is Bucket ==> !(r is Array),
))]
#[expect(
    clippy::as_conversions,
    reason = "an offset within a list is below a page"
)]
pub(super) fn probe_short<M: Memory>(store: &Store<M>, list: &List, key: Key, need: Need) -> Probe {
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let hit = short_hit(store, list, super::super::extent::rank(key));
    let Some((j, offset, bytes)) = hit else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < list.count implies #[trigger] heads[i].spec_key() != key by {
                if heads[i].spec_key() == key {
                    assert(rank_of(heads[i].spec_key()) == rank_of(key));
                }
            }
        }
        return Probe::Done(None);
    };
    let size = list.size(j);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_offsets(list.ext(store), list.count as int, j as int, list.count as int);
        super::super::lemma_rank_unique(heads[j as int].spec_key(), key);
        assert(heads[j as int].fits(Slot::Fit(size)) && heads[j as int].written(Slot::Fit(size), bytes@));
        assert(list.place_at(store, j as int).slot_of().size() == size);
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads[j as int]), Ghost(Slot::Fit(size)));
    let inline = crate::bucket::peek_inline(&bytes, size);
    if let Some(edges) = inline {
        return Probe::Inline(bytes, size, edges);
    }
    if let Need::Targets = need {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads[j as int]), Ghost(Slot::Fit(size)));
        let array = crate::bucket::peek_array(&bytes);
        if let Some((at, count)) = array {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = Probe::Array(at, count);
                assert(p matches Probe::Array(a, c) && a == at && c == count);
                assert(heads[j as int].arrays(at, count) && 0 <= j < list.count);
            }
            return Probe::Array(at, count);
        }
    }
    let decoded = Head::decode(Slot::Fit(size), &bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(h) = decoded {
            Head::lemma_unique(h, heads[j as int], Slot::Fit(size), bytes@);
        }
    }
    let (Ok(index), Some(head)) = (u8::try_from(j), decoded) else {
        return Probe::Slow;
    };
    let place = Place::Packed {
        at: list.base + offset as u64,
        size,
        index,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(list.place_at(store, j as int) == place);
    }
    Probe::Done(Some(Bucket::new(place, head)))
}
