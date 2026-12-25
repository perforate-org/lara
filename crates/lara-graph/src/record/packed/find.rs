//! Finding a key's head in a packed list, and reading the list's heads by index.

#[cfg(verus_keep_ghost)]
use super::*;
use super::{
    Bucket, Entry, FRONT, FULL, HINTS, Head, Key, List, Memory, PEEK, Place, Slot, Store,
    head_bytes, hint, le, peek_to, prefix, rank_in, read_head, total,
};

/// Bit `8k + 7` is set for each byte `k` of `word` that is `mark`; no other bit is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r & !0x8080_8080_8080_8080u64 == 0,
        forall|k: u64| k < 8 ==> #[trigger] lane(r, k) == ((word >> (8 * k)) & 0xff == mark as u64),
))]
#[expect(
    clippy::as_conversions,
    reason = "Verus has no specification of `u64::from` in a const fn"
)]
pub(super) const fn marked(word: u64, mark: u8) -> u64 {
    // Each byte's low seven bits plus seven ones carry into its top bit unless all are zero, and
    // never past it: a byte of zeros is the only one left with no top bit.
    let x = word ^ (mark as u64 * 0x0101_0101_0101_0101);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((x & 0x7f7f_7f7f_7f7f_7f7fu64) <= 0x7f7f_7f7f_7f7f_7f7fu64) by (bit_vector);
    }
    let low = (x & 0x7f7f_7f7f_7f7f_7f7f) + 0x7f7f_7f7f_7f7f_7f7f;
    let r = !(low | x | 0x7f7f_7f7f_7f7f_7f7f);
    #[cfg(verus_keep_ghost)]
    proof! {
        let m = mark as u64;
        assert(m < 256 ==> m * 0x0101_0101_0101_0101 == m | m << 8 | m << 16 | m << 24 | m << 32 | m << 40 | m << 48 | m << 56) by (bit_vector);
        assert((x & 0x7f7f_7f7f_7f7f_7f7fu64) <= 0x7f7f_7f7f_7f7f_7f7fu64) by (bit_vector);
        assert(!(low | x | 0x7f7f_7f7f_7f7f_7f7fu64) & !0x8080_8080_8080_8080u64 == 0) by (bit_vector);
        assert forall|k: u64| k < 8 implies #[trigger] lane(r, k) == ((word >> (8 * k)) & 0xff == m) by {
            assert(k < 8 && m < 256
                && x == word ^ (m | m << 8 | m << 16 | m << 24 | m << 32 | m << 40 | m << 48 | m << 56)
                && low == (x & 0x7f7f_7f7f_7f7f_7f7fu64) + 0x7f7f_7f7f_7f7f_7f7fu64
                && (x & 0x7f7f_7f7f_7f7f_7f7fu64) <= 0x7f7f_7f7f_7f7f_7f7fu64
                ==> ((!(low | x | 0x7f7f_7f7f_7f7f_7f7fu64) >> (8 * k + 7)) & 1 == 1) == ((word >> (8 * k)) & 0xff == m)) by (bit_vector);
        }
    }
    r
}

/// The bytes a lookup in a list of `count` reads at once: enough for its sizes and hints, and a
/// head past them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count <= MOST,
    ensures
        r as int == prefix_of(count as int) + FULL,
))]
pub(super) const fn reach(count: usize) -> usize {
    prefix(count) + FULL
}

/// The lowest marked lane of `found`, a word of lanes marked by their top bits, and the word
/// with that lane cleared.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        found != 0,
        found & !0x8080_8080_8080_8080u64 == 0,
    ensures
        r.0 < 8,
        lane(found, r.0 as u64),
        r.1 < found,
        r.1 & !0x8080_8080_8080_8080u64 == 0,
        forall|k: u64| k < 8 ==> #[trigger] lane(r.1, k) == (lane(found, k) && k != r.0),
))]
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "a few instructions in the loops of a search, where a call costs more than they do"
)]
#[expect(clippy::as_conversions, reason = "a lane's number is below 8")]
fn next_lane(found: u64) -> (usize, u64) {
    let t = found.trailing_zeros();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::bits::axiom_u64_trailing_zeros(found);
        let t = t as u64;
        assert(found & !0x8080_8080_8080_8080u64 == 0 && t < 64 && (found >> t) & 1 == 1 ==> t % 8 == 7) by (bit_vector);
        assert(lane(found, t / 8)) by {
            assert(t % 8 == 7 ==> 8 * (t / 8) + 7 == t) by (bit_vector);
        }
        assert(t & 63 < 64) by (bit_vector);
    }
    let bit = 1u64 << (t & 63);
    let cleared = found ^ bit;
    #[cfg(verus_keep_ghost)]
    proof! {
        let (x, t) = (found, t as u64);
        assert(t < 64 ==> (1u64 << (t & 63)) == (1u64 << t)) by (bit_vector);
        assert(bit == 1u64 << t);
        assert(cleared == x ^ (1u64 << t));
        assert((x >> t) & 1 == 1 && t < 64 ==> x ^ (1u64 << t) < x) by (bit_vector);
        assert(t < 64 && t % 8 == 7 && x & !0x8080_8080_8080_8080u64 == 0 ==> (x ^ (1u64 << t)) & !0x8080_8080_8080_8080u64 == 0) by (bit_vector);
        assert forall|k: u64| k < 8 implies #[trigger] lane(x ^ (1u64 << t), k) == (lane(x, k) && k != t / 8) by {
            assert(t % 8 == 7 && t < 64 && k < 8 && (x >> t) & 1 == 1 ==> (((x ^ (1u64 << t)) >> (8 * k + 7)) & 1 == 1)
                == ((x >> (8 * k + 7)) & 1 == 1 && k != t / 8)) by (bit_vector);
        }
    }
    ((t / 8) as usize, cleared)
}

/// Lanes of a word holding `n` bytes, at most eight: their top bits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        n <= 8,
    ensures
        forall|x: u64, k: u64| k < 8 ==> #[trigger] lane(x & r, k) == (lane(x, k) && k < n),
))]
pub(super) const fn lanes(n: usize) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = (8 * n) as u64;
        assert(s < 64 ==> 1u64 << s >= 1) by (bit_vector);
    }
    let r = if n >= 8 { u64::MAX } else { (1 << (8 * n)) - 1 };
    #[cfg(verus_keep_ghost)]
    proof! {
        let n = n as u64;
        assert forall|x: u64, k: u64| k < 8 implies #[trigger] lane(x & r, k) == (lane(x, k) && k < n) by {
            if n >= 8 {
                assert(r == 0xffff_ffff_ffff_ffffu64);
                assert(k < 8 ==> ((x & 0xffff_ffff_ffff_ffffu64) >> (8 * k + 7)) & 1 == (x >> (8 * k + 7)) & 1) by (bit_vector);
            } else {
                assert(n < 8 && k < 8 ==> ((x & sub(1u64 << (8 * n), 1)) >> (8 * k + 7)) & 1
                    == if k < n { (x >> (8 * k + 7)) & 1 } else { 0 }) by (bit_vector);
            }
        }
    }
    r
}

/// The index, offset and bytes of the head of rank `want` in a list of at most [`HINTS`] heads,
/// all of whose hints the list holds: only the heads whose hints match are read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        list.count <= HINTS,
    ensures
        r matches Some((j, offset, bytes)) ==> {
            &&& j < list.count
            &&& offset as int == list.offset(store, j as int)
            &&& rank_of(heads[j as int].spec_key()) == want
            &&& heads[j as int].written(Slot::Fit(list.ext(store)[j as int]), bytes@)
        },
        r is None ==> forall|i: int| 0 <= i < list.count ==> #[trigger] rank_of(heads[i].spec_key()) != want,
))]
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "inlined, the record's words stay in registers through the check (measured on one-hop reads)"
)]
pub(super) fn short_hit<M: Memory>(
    store: &Store<M>,
    list: &List,
    want: u32,
) -> Option<(usize, usize, [u8; FULL])> {
    let count = usize::from(list.count);
    let lanes = lanes(count);
    let marks = marked(list.hints, hint(want));
    let mut found = marks & lanes;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(marks & !0x8080_8080_8080_8080u64 == 0 ==> (marks & lanes) & !0x8080_8080_8080_8080u64 == 0) by (bit_vector);
        assert forall|i: int| 0 <= i < count && !lane(found, i as u64)
            implies #[trigger] rank_of(heads[i].spec_key()) != want by {
            assert(lane(marks & lanes, i as u64) == (lane(marks, i as u64) && (i as u64) < count as u64));
            if rank_of(heads[i].spec_key()) == want {
                assert(list.hint_of(store, i) == hint_of(heads[i].spec_key()));
                let (h, k) = (list.hints, i as u64);
                assert((h >> (8 * k)) & 0xff < 256) by (bit_vector);
            }
        }
    }
    // Bound: constant: each step clears one of the 64 bits of `found`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
    invariant
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        count == list.count,
        count <= HINTS,
        found & !0x8080_8080_8080_8080u64 == 0,
        forall|k: u64| count <= k < 8 ==> !#[trigger] lane(found, k),
        forall|i: int| 0 <= i < count && !lane(found, i as u64) ==> #[trigger] rank_of(heads[i].spec_key()) != want,
    decreases found,
    ))]
    while found != 0 {
        let (lane_at, cleared) = next_lane(found);
        let j = lane_at;
        found = cleared;
        #[cfg(verus_keep_ghost)]
        proof! {
            list.lemma_sizes_bound(j as int);
        }
        let offset = prefix(count) + list.before(j);
        #[cfg(verus_keep_ghost)]
        proof! {
            list.lemma_short_offset(store, j as int);
            lemma_offsets(list.ext(store), count as int, j as int, count as int);
        }
        let bytes = read_head(store, list, offset);
        #[cfg(verus_keep_ghost)]
        proof! {
            let (ext, size) = (list.ext(store), list.ext(store)[j as int]);
            let written = bytes_of(store.owned(), (list.base + offset) as nat, size as nat);
            assert(written =~= ext.subrange(offset as int, offset + size));
            assert(bytes@.subrange(0, size as int) =~= written.subrange(0, size as int));
            assert(heads[j as int].fits(Slot::Fit(size)));
            crate::bucket::lemma_fitted(heads[j as int], Slot::Fit(size));
            heads[j as int].lemma_prefix(Slot::Fit(size), written, bytes@);
            heads[j as int].lemma_names(Slot::Fit(size), bytes@, heads[j as int].spec_key());
        }
        if rank_in(&bytes) == want {
            return Some((j, offset, bytes));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: u64| !#[trigger] lane(0, k) by {
            assert((0u64 >> (8 * k + 7)) & 1 == 0) by (bit_vector);
        }
    }
    None
}

/// The bytes a lookup of `key` in the list reads, for a prefetch, from the first offset up to the
/// second: the first head whose hint the record matches or, when the record does not hold every
/// hint, the list as far as [`AHEAD`]. `None` when no hint matches: the lookup reads nothing then.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[expect(
    clippy::as_conversions,
    reason = "an offset within a list is below a page"
)]
pub(super) fn sought_in(list: &List, key: Key) -> Option<(u64, u64)> {
    let count = usize::from(list.count);
    if count > HINTS {
        let used = u64::from(list.used);
        let len = if used < AHEAD { used } else { AHEAD };
        return Some((list.base, list.base.saturating_add(len)));
    }
    let marks = marked(list.hints, hint(super::super::extent::rank(key)));
    let lanes = lanes(count);
    let found = marks & lanes;
    if found == 0 {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(marks & !0x8080_8080_8080_8080u64 == 0 ==> (marks & lanes) & !0x8080_8080_8080_8080u64 == 0) by (bit_vector);
    }
    let (j, _) = next_lane(found);
    #[cfg(verus_keep_ghost)]
    proof! {
        list.lemma_sizes_bound(j as int);
    }
    let offset = prefix(count) + list.before(j);
    let from = list.base.saturating_add(offset as u64);
    Some((from, from.saturating_add(u64::from(list.size(j)))))
}

/// The most bytes of a list worth a prefetch: a lookup in a longer one reads its first bytes and
/// then a head that they place.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const AHEAD: u64 = 256;

/// The bucket of `key` in a list of at most [`HINTS`] heads, all of whose hints the record holds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        list.count <= HINTS,
    ensures
        r matches Some(b) ==> exists|j: int| 0 <= j < list.count && b.place_of() == #[trigger] list.place_at(store, j)
            && b.head_of() == heads[j] && heads[j].spec_key() == key,
        r is None ==> forall|i: int| 0 <= i < list.count ==> #[trigger] heads[i].spec_key() != key,
))]
#[inline]
#[expect(
    clippy::as_conversions,
    reason = "an offset within a list is below a page"
)]
pub(super) fn find_short<M: Memory>(store: &Store<M>, list: &List, key: Key) -> Option<Bucket> {
    let want = super::super::extent::rank(key);
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(heads));
    let hit = short_hit(store, list, want);
    let (j, offset, bytes) = hit?;
    let size = list.size(j);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(heads[j as int].fits(Slot::Fit(size)) && heads[j as int].written(Slot::Fit(size), bytes@));
    }
    let decoded = Head::decode(Slot::Fit(size), &bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(h) = decoded {
            Head::lemma_unique(h, heads[j as int], Slot::Fit(size), bytes@);
        }
        lemma_offsets(list.ext(store), list.count as int, j as int, list.count as int);
        assert(list.place_at(store, j as int) == Place::Packed { at: (list.base + offset) as u64, size, index: j as u8 });
        super::super::lemma_rank_unique(heads[j as int].spec_key(), key);
    }
    let head = decoded?;
    let place = Place::Packed {
        at: list.base + offset as u64,
        size,
        index: u8::try_from(j).ok()?,
    };
    Some(Bucket::new(place, head))
}

/// The entry of the head of `key` in the list, with the head, if there is one: the list's
/// first bytes, its sizes and hints, are read at once into the shortest of three buffers that
/// holds them and a head.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
    ensures
        r matches Some((e, h)) ==> list.base + e.offset <= u64::MAX && exists|j: int| 0 <= j < list.count
            && (Place::Packed { at: (list.base + e.offset) as u64, size: e.size, index: e.index }) == #[trigger] list.place_at(store, j)
            && h == heads[j] && heads[j].spec_key() == key,
        r is None ==> forall|i: int| 0 <= i < list.count ==> #[trigger] heads[i].spec_key() != key,
))]
pub(super) fn find<M: Memory>(store: &Store<M>, list: &List, key: Key) -> Option<(Entry, Head)> {
    let count = usize::from(list.count);
    if reach(count) <= PEEK {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        find_in::<PEEK, M>(store, list, key)
    } else if reach(count) <= 2 * PEEK {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        find_in::<{ 2 * PEEK }, M>(store, list, key)
    } else {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        find_in::<FRONT, M>(store, list, key)
    }
}

/// [`find`], with the list's first `N` bytes, which hold its sizes and hints, read at once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        prefix_of(list.count as int) + FULL <= N,
        32 + FULL <= N,
    ensures
        r matches Some((e, h)) ==> list.base + e.offset <= u64::MAX && exists|j: int| 0 <= j < list.count
            && (Place::Packed { at: (list.base + e.offset) as u64, size: e.size, index: e.index }) == #[trigger] list.place_at(store, j)
            && h == heads[j] && heads[j].spec_key() == key,
        r is None ==> forall|i: int| 0 <= i < list.count ==> #[trigger] heads[i].spec_key() != key,
))]
fn find_in<const N: usize, M: Memory>(
    store: &Store<M>,
    list: &List,
    key: Key,
) -> Option<(Entry, Head)> {
    let want = super::super::extent::rank(key);
    let count = usize::from(list.count);
    let mark = hint(want);
    let mut front = Front {
        bytes: [0; N],
        read: None,
    };
    let mut first = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ext = list.ext(store);
        list.class.lemma_valid();
        store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            list.right(store),
            list.holds(store, heads),
            ext == list.ext(store),
            count == list.count,
            count <= MOST,
            want == rank_of(key),
            mark == hint_of(key),
            front.ready(store, *list),
            first <= count,
            first < HINTS ==> first == 0 || first == count,
            forall|i: int| 0 <= i < first ==> #[trigger] rank_of(heads[i].spec_key()) != want,
        decreases count - first,
    ))]
    while first < count {
        let end = if first < HINTS {
            if count < HINTS { count } else { HINTS }
        } else if first + 8 < count {
            first + 8
        } else {
            count
        };
        let word = hints_from(store, list, &mut front, first)?;
        let kept = end - first;
        let lanes = lanes(kept);
        let marks = marked(word, mark);
        let found = marks & lanes;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(marks & !0x8080_8080_8080_8080u64 == 0 ==> (marks & lanes) & !0x8080_8080_8080_8080u64 == 0) by (bit_vector);
            assert forall|k: u64| kept <= k < 8 implies !#[trigger] lane(found, k) by {
                assert(lane(marks & lanes, k) == (lane(marks, k) && k < kept as u64));
            }
            assert forall|i: int| first <= i < end && !lane(found, (i - first) as u64)
                implies #[trigger] rank_of(heads[i].spec_key()) != want by {
                let k = (i - first) as u64;
                assert(lane(marks & lanes, k) == (lane(marks, k) && k < kept as u64));
                if rank_of(heads[i].spec_key()) == want {
                    assert(list.hint_of(store, i) == hint_of(heads[i].spec_key()));
                    assert(((word >> (8 * k) as u64) & 0xff) as u8 == list.hint_of(store, first + k as int));
                    assert((word >> (8 * k)) & 0xff < 256) by (bit_vector);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let hit = check_marked(store, list, &mut front, (first, end, found), key);
        if hit.is_some() {
            return hit;
        }
        first = end;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < count implies #[trigger] heads[i].spec_key() != key by {
            assert(rank_of(heads[i].spec_key()) != want);
        }
    }
    None
}

/// A list's first bytes, its sizes and hints and the heads they reach, as far as they are read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Front<const N: usize> {
    /// The bytes.
    bytes: [u8; N],
    /// How many of them are read, once they are.
    read: Option<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl<const N: usize> Front<N> {
    /// The bytes read are `list`'s, as `store` holds it, and they hold its sizes, hints and a head.
    spec fn ready<M: Memory>(self, store: &Store<M>, list: List) -> bool {
        &&& prefix_of(list.count as int) + FULL <= N
        &&& 32 + FULL <= N
        &&& self.read matches Some(len) ==> front_read(store, list, self.bytes@, len as int)
    }
}

} // verus!

/// The hints of heads `first` on, eight to a word: the record's for the first heads, the list's
/// own past them, read into `front` with the list's first bytes unless they are.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        list.count <= MOST,
        old(front).ready(store, *list),
        first < list.count,
        first < HINTS ==> first == 0,
    ensures
        final(front).ready(store, *list),
        r matches Some(word) ==> forall|k: int| 0 <= k < 8 && first + k < list.count && (first < HINTS ==> k < HINTS)
            ==> ((word >> (8 * k) as u64) & 0xff) as u8 == #[trigger] list.hint_of(store, first + k),
        r is Some,
))]
fn hints_from<const N: usize, M: Memory>(
    store: &Store<M>,
    list: &List,
    front: &mut Front<N>,
    first: usize,
) -> Option<u64> {
    if first < HINTS {
        return Some(list.hints);
    }
    if front.read.is_none() {
        let len = peek_to(store, list, &mut front.bytes, usize::MAX)?;
        front.read = Some(len);
    }
    let count = usize::from(list.count);
    let word = le::u64_at(&front.bytes, count + first - HINTS);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < 8 && first + k < count
            implies ((word >> (8 * k) as u64) & 0xff) as u8 == #[trigger] list.hint_of(store, first + k) by {
            let at = (count + first - HINTS) as int;
            let w = window(front.bytes@, at, 8);
            le::lemma_u64_byte(w);
            assert(w[k] == front.bytes@[at + k]);
            assert(at + k < prefix_of(count as int));
        }
    }
    Some(word)
}

/// The head of `key`, with its entry, among heads `first` to `end` whose lanes of `found` are
/// marked, if it is one of them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        list.count <= MOST,
        old(front).ready(store, *list),
        marked.0 < marked.1 <= list.count,
        marked.1 - marked.0 <= 8,
        marked.2 & !0x8080_8080_8080_8080u64 == 0,
        forall|k: u64| marked.1 - marked.0 <= k < 8 ==> !#[trigger] lane(marked.2, k),
        forall|i: int| marked.0 <= i < marked.1 && !lane(marked.2, (i - marked.0) as u64)
            ==> #[trigger] rank_of(heads[i].spec_key()) != rank_of(key),
    ensures
        final(front).ready(store, *list),
        r matches Some((e, h)) ==> list.base + e.offset <= u64::MAX && exists|j: int| 0 <= j < list.count
            && (Place::Packed { at: (list.base + e.offset) as u64, size: e.size, index: e.index }) == #[trigger] list.place_at(store, j)
            && h == heads[j] && heads[j].spec_key() == key,
        r is None ==> forall|i: int| marked.0 <= i < marked.1 ==> #[trigger] rank_of(heads[i].spec_key()) != rank_of(key),
))]
fn check_marked<const N: usize, M: Memory>(
    store: &Store<M>,
    list: &List,
    front: &mut Front<N>,
    marked: (usize, usize, u64),
    key: Key,
) -> Option<(Entry, Head)> {
    let (first, mut found) = (marked.0, marked.2);
    let want = super::super::extent::rank(key);
    let count = usize::from(list.count);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ext = list.ext(store);
        let ghost end = marked.1;
        let ghost kept = end - first;
        list.class.lemma_valid();
        store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
    }
    // Bound: constant: each step clears one of the 64 bits of `found`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            list.right(store),
            list.holds(store, heads),
            ext == list.ext(store),
            count == list.count,
            count <= MOST,
            want == rank_of(key),
            front.ready(store, *list),
            first < end <= count,
            kept == end - first,
            kept <= 8,
            found & !0x8080_8080_8080_8080u64 == 0,
            forall|k: u64| kept <= k < 8 ==> !#[trigger] lane(found, k),
            forall|i: int| first <= i < end && !lane(found, (i - first) as u64)
                ==> #[trigger] rank_of(heads[i].spec_key()) != want,
        decreases found,
    ))]
    while found != 0 {
        let (lane_at, cleared) = next_lane(found);
        let j = first + lane_at;
        found = cleared;
        let len = if let Some(len) = front.read {
            len
        } else {
            peek_to(
                store,
                list,
                &mut front.bytes,
                prefix(count) + FULL * (j + 1),
            )?
        };
        front.read = Some(len);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        let hit = check(store, list, (&front.bytes, len), j, want);
        if let Some((e, h)) = hit {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_offsets(ext, count as int, j as int, count as int);
                super::super::lemma_rank_unique(heads[j as int].spec_key(), key);
                assert(list.place_at(store, j as int) == Place::Packed { at: (list.base + e.offset) as u64, size: e.size, index: e.index });
            }
            return Some((e, h));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: u64| !#[trigger] lane(0, k) by {
            assert((0u64 >> (8 * k + 7)) & 1 == 0) by (bit_vector);
        }
        assert forall|i: int| first <= i < end implies #[trigger] rank_of(heads[i].spec_key()) != want by {
            assert(!lane(found, (i - first) as u64));
        }
    }
    None
}

/// Where a key's head is among a list's, or where it goes.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) enum Sought {
    /// The entry of the key's head.
    At(Entry),
    /// The entry the key's head goes before.
    Before(Entry),
}

/// Where the head of rank `want` is among the list's entries, or goes when the list lacks it, by
/// halving: `whole` holds the list's bytes in use.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        front_read(store, *list, whole@, list.used as int),
    ensures
        r is Some,
        r matches Some(Sought::Before(e)) ==> sought(store, *list, heads, e, want as int),
        r matches Some(Sought::At(e)) ==> {
            &&& e.index < list.count
            &&& e.offset == list.offset(store, e.index as int)
            &&& e.size == list.ext(store)[e.index as int]
            &&& rank_of(heads[e.index as int].spec_key()) == want
        },
))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the store is for the proofs")
)]
pub(super) fn seek<M: Memory>(
    store: &Store<M>,
    list: &List,
    whole: &[u8],
    want: u32,
) -> Option<Sought> {
    let count = usize::from(list.count);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ext = list.ext(store);
        list.class.lemma_valid();
        assert(count <= prefix_of(count as int));
        lemma_offsets(ext, count as int, 0, count as int);
    }
    let (mut low, mut high) = (0, count);
    let mut low_at = prefix(count);
    // Bound: halves: a binary search.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            list.right(store),
            list.holds(store, heads),
            front_read(store, *list, whole@, list.used as int),
            count == list.count,
            ext == list.ext(store),
            ext.len() == size_of(list.class.id()),
            count <= prefix_of(count as int),
            0 <= low <= high <= count,
            low_at as int == list.offset(store, low as int),
            forall|i: int| 0 <= i < low ==> #[trigger] rank_of(heads[i].spec_key()) < want,
            forall|i: int| high <= i < count ==> #[trigger] rank_of(heads[i].spec_key()) > want,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_offsets_sum(ext, count as int, low as int, mid as int);
            lemma_offsets(ext, count as int, mid as int, count as int);
            lemma_offset_front(ext, count as int, mid as int);
            lemma_offsets(ext, count as int, mid as int + 1, count as int);
            assert(whole@.subrange(low as int, mid as int) =~= ext.subrange(low as int, mid as int));
        }
        let sizes = whole.get(low..mid)?;
        let at = low_at + total(sizes);
        let size = *whole.get(mid)?;
        let head = whole.get(at..at + FULL)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let j = mid as int;
            let slot = Slot::Fit(size);
            let written = bytes_of(store.owned(), (list.base + at) as nat, size as nat);
            assert(written =~= ext.subrange(at as int, at + size));
            assert(head@.subrange(0, size as int) =~= written.subrange(0, size as int));
            assert(heads[j].fits(slot));
            crate::bucket::lemma_fitted(heads[j], slot);
            heads[j].lemma_prefix(slot, written, head@);
            heads[j].lemma_names(slot, head@, heads[j].spec_key());
        }
        let rank = rank_in(head);
        if rank == want {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(rank_of(heads[mid as int].spec_key()) == want);
            }
            return Some(Sought::At(Entry {
                index: u8::try_from(mid).ok()?,
                offset: at,
                size,
            }));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let j = mid as int;
            assert forall|i: int| 0 <= i < count && i != j implies
                (i < j ==> rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()))
                && (i > j ==> rank_of(heads[i].spec_key()) > rank_of(heads[j].spec_key())) by {
                if i < j {
                    assert(rank_of(heads[i].spec_key()) < rank_of(heads[j].spec_key()));
                } else {
                    assert(rank_of(heads[j].spec_key()) < rank_of(heads[i].spec_key()));
                }
            }
        }
        if rank < want {
            low = mid + 1;
            low_at = at + usize::from(size);
        } else {
            high = mid;
        }
    }
    Some(Sought::Before(Entry {
        index: u8::try_from(low).ok()?,
        offset: low_at,
        size: 0,
    }))
}

/// The list's `i`-th entry and its head, if there is one.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
    ensures
        r matches Some((e, h)) ==> i < list.count && e.index == i && list.base + e.offset <= u64::MAX
            && (Place::Packed { at: (list.base + e.offset) as u64, size: e.size, index: e.index }) == list.place_at(store, i as int)
            && list.held_at(store, i as int, h),
        r is None && i < list.count ==> forall|h: Head| !#[trigger] list.held_at(store, i as int, h),
))]
pub(super) fn nth<M: Memory>(store: &Store<M>, list: &List, i: u8) -> Option<(Entry, Head)> {
    let count = usize::from(list.count);
    if i >= list.count {
        None
    } else if reach(count) <= PEEK {
        nth_in::<PEEK, M>(store, list, i)
    } else if reach(count) <= 2 * PEEK {
        nth_in::<{ 2 * PEEK }, M>(store, list, i)
    } else {
        nth_in::<FRONT, M>(store, list, i)
    }
}

/// [`nth`], with the list's first `N` bytes read at once.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        i < list.count,
        prefix_of(list.count as int) + FULL <= N,
        32 + FULL <= N,
    ensures
        r matches Some((e, h)) ==> e.index == i && list.base + e.offset <= u64::MAX
            && (Place::Packed { at: (list.base + e.offset) as u64, size: e.size, index: e.index }) == list.place_at(store, i as int)
            && list.held_at(store, i as int, h),
        r is None ==> forall|h: Head| !#[trigger] list.held_at(store, i as int, h),
))]
pub(super) fn nth_in<const N: usize, M: Memory>(
    store: &Store<M>,
    list: &List,
    i: u8,
) -> Option<(Entry, Head)> {
    let mut buf = [0; N];
    let len = peek_to(store, list, &mut buf, usize::MAX)?;
    let (count, j) = (usize::from(list.count), usize::from(i));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ext = list.ext(store);
        list.class.lemma_valid();
        lemma_offsets(ext, count as int, j as int, count as int);
        lemma_offsets_sum(ext, count as int, 0, j as int);
        lemma_offset_front(ext, count as int, j as int);
        assert(count <= prefix_of(count as int));
        assert(buf@.subrange(0, j as int) =~= ext.subrange(0, j as int));
        store.lemma_bounded(list.base as int, size_of(list.class.id()) as int);
    }
    let sizes = buf.get(..j)?;
    let offset = prefix(count) + total(sizes);
    let size = *buf.get(j)?;
    let head = head_bytes(store, list, (offset, size), (&buf, len));
    let decoded = Head::decode(Slot::Fit(size), &head);
    #[cfg(verus_keep_ghost)]
    proof! {
        let slot = Slot::Fit(size);
        let written = bytes_of(store.owned(), (list.base + offset) as nat, size as nat);
        assert(written =~= ext.subrange(offset as int, offset + size));
        assert(head@.subrange(0, size as int) =~= written.subrange(0, size as int));
        assert(list.head_at(store, i as int) == written);
        if let Some(h) = decoded {
            crate::bucket::lemma_fitted(h, slot);
            h.lemma_prefix(slot, written, head@);
        } else {
            assert forall|h: Head| !#[trigger] list.held_at(store, i as int, h) by {
                if list.held_at(store, i as int, h) {
                    crate::bucket::lemma_fitted(h, slot);
                    h.lemma_prefix(slot, written, head@);
                }
            }
        }
    }
    let head = decoded?;
    Some((
        Entry {
            index: i,
            offset,
            size,
        },
        head,
    ))
}

/// The bucket of the `i`-th head of a list of at most [`HINTS`] heads, whose record names where
/// each is.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        store.wf(),
        list.right(store),
        list.count <= HINTS,
    ensures
        r matches Some(b) ==> i < list.count && b.place_of() == list.place_at(store, i as int)
            && list.held_at(store, i as int, b.head_of()),
        r is None && i < list.count ==> forall|h: Head| !#[trigger] list.held_at(store, i as int, h),
))]
#[expect(
    clippy::as_conversions,
    reason = "an offset within a list is below a page"
)]
pub(super) fn short_nth<M: Memory>(store: &Store<M>, list: &List, i: usize) -> Option<Bucket> {
    if i >= usize::from(list.count) {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        list.lemma_sizes_bound(i as int);
    }
    let offset = prefix(usize::from(list.count)) + list.before(i);
    let size = list.size(i);
    #[cfg(verus_keep_ghost)]
    proof! {
        list.lemma_short_offset(store, i as int);
        lemma_offsets(list.ext(store), list.count as int, i as int, list.count as int);
    }
    let bytes = read_head(store, list, offset);
    #[cfg(verus_keep_ghost)]
    proof! {
        let (ext, slot) = (list.ext(store), Slot::Fit(size));
        let written = list.head_at(store, i as int);
        assert(written =~= ext.subrange(offset as int, offset + size));
        assert(bytes@.subrange(0, size as int) =~= written.subrange(0, size as int));
        assert forall|h: Head| #[trigger] list.held_at(store, i as int, h) implies h.written(slot, bytes@) by {
            crate::bucket::lemma_fitted(h, slot);
            h.lemma_prefix(slot, written, bytes@);
        }
    }
    let decoded = Head::decode(Slot::Fit(size), &bytes);
    #[cfg(verus_keep_ghost)]
    proof! {
        let (ext, slot) = (list.ext(store), Slot::Fit(size));
        let written = list.head_at(store, i as int);
        if let Some(h) = decoded {
            crate::bucket::lemma_fitted(h, slot);
            h.lemma_prefix(slot, written, bytes@);
            assert(list.held_at(store, i as int, h));
        }
        assert(list.place_at(store, i as int) == Place::Packed { at: (list.base + offset) as u64, size, index: i as u8 });
    }
    let head = decoded?;
    let place = Place::Packed {
        at: list.base + offset as u64,
        size,
        index: u8::try_from(i).ok()?,
    };
    Some(Bucket::new(place, head))
}

/// The place of `entry` of the list at `base`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        base + entry.offset <= u64::MAX,
    ensures
        r == (Place::Packed { at: (base + entry.offset) as u64, size: entry.size, index: entry.index }),
))]
#[expect(
    clippy::as_conversions,
    reason = "an offset within a list is below a page"
)]
pub(super) fn place_of(base: u64, entry: Entry) -> Place {
    Place::Packed {
        at: base + entry.offset as u64,
        size: entry.size,
        index: entry.index,
    }
}

/// The list's `j`-th head if it is of rank `want`, with its entry: `front` holds the list's first
/// bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        store.wf(),
        list.right(store),
        list.holds(store, heads),
        front_read(store, *list, front.0@, front.1 as int),
        j < list.count,
    ensures
        r matches Some((e, h)) ==> {
            &&& e.index == j
            &&& e.offset == list.offset(store, j as int)
            &&& e.size == list.ext(store)[j as int]
            &&& h == heads[j as int]
            &&& rank_of(heads[j as int].spec_key()) == want
        },
        r is None ==> rank_of(heads[j as int].spec_key()) != want,
))]
fn check<M: Memory>(
    store: &Store<M>,
    list: &List,
    front: (&[u8], usize),
    j: usize,
    want: u32,
) -> Option<(Entry, Head)> {
    let (bytes, len) = front;
    let count = usize::from(list.count);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ext = list.ext(store);
        list.class.lemma_valid();
        lemma_offsets(ext, count as int, j as int, count as int);
        lemma_offsets_sum(ext, count as int, 0, j as int);
        lemma_offset_front(ext, count as int, j as int);
        assert(count <= prefix_of(count as int));
        assert(bytes@.subrange(0, j as int) =~= ext.subrange(0, j as int));
    }
    let sizes = bytes.get(..j)?;
    let offset = prefix(count) + total(sizes);
    let size = *bytes.get(j)?;
    let head = head_bytes(store, list, (offset, size), (bytes, len));
    #[cfg(verus_keep_ghost)]
    proof! {
        let slot = Slot::Fit(size);
        let written = bytes_of(store.owned(), (list.base + offset) as nat, size as nat);
        assert(written =~= ext.subrange(offset as int, offset + size));
        assert(head@.subrange(0, size as int) =~= written.subrange(0, size as int));
        assert(heads[j as int].fits(slot));
        crate::bucket::lemma_fitted(heads[j as int], slot);
        heads[j as int].lemma_prefix(slot, written, head@);
        heads[j as int].lemma_names(slot, head@, heads[j as int].spec_key());
    }
    if rank_in(&head) != want {
        return None;
    }
    let decoded = Head::decode(Slot::Fit(size), &head);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(h) = decoded {
            Head::lemma_unique(h, heads[j as int], Slot::Fit(size), head@);
        }
    }
    let head = decoded?;
    Some((
        Entry {
            index: u8::try_from(j).ok()?,
            offset,
            size,
        },
        head,
    ))
}
