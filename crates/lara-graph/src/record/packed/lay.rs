//! Laying out a new packed list head by head, rising by key, then writing it to an extent of the
//! class that fits it.

#[cfg(verus_keep_ghost)]
use super::MOST_BYTES;
use super::{HINTS, List, hint, prefix, read_head, record_sizes};
#[cfg(verus_keep_ghost)]
use crate::bucket::NAME;
use crate::bucket::{FULL, Head, Slot};
use crate::labels::Labels;
#[cfg(verus_keep_ghost)]
use crate::record::MOST;
use crate::record::extent::write_full;
#[cfg(verus_keep_ghost)]
use crate::record::{
    STRIDE, entries, hint_of, lemma_offsets, lemma_offsets_same, offset_in, ordered, prefix_of,
    rank_of, width_for,
};
use crate::store::ids::Ids;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u64_of, window};
use crate::store::memory::Memory;
use crate::store::{Class, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, bytes_of, lemma_inside, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes enough to lay out a list of three heads, each in a full slot: a record's two and one more.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::record) const FEW: usize = 72;

/// A packed list of `count` heads being laid out: its sizes, the hints past the record's and the
/// heads laid so far, and the hints the record is to keep.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(in crate::record) struct Laying<const N: usize> {
    /// The list's bytes so far.
    out: [u8; N],
    /// The hints of its first [`HINTS`] heads.
    hints: [u8; HINTS],
    /// How many heads it is to hold.
    count: usize,
    /// How many it holds so far.
    done: usize,
    /// The bytes it takes so far.
    used: usize,
}

#[cfg(verus_keep_ghost)]
verus! {

/// An entry written past the ones of a page keeps them entries.
proof fn lemma_entry_put<M: Memory>(after: &Store<M>, before: &Store<M>, page: int, full: Seq<Head>, moved: Head)
    requires
        0 <= page,
        page + PAGE < 0x1000_0000_0000,
        full.len() < MOST,
        entries(before, page, full),
        before.owns(page, PAGE as int),
        after.owned().dom() == before.owned().dom(),
        forall|a: nat| before.owned().contains_key(a) && !(page + STRIDE * full.len() <= a < page + STRIDE * full.len() + FULL)
            ==> #[trigger] after.owned()[a] == before.owned()[a],
        moved.fits(Slot::Full),
        moved.written(Slot::Full, bytes_of(after.owned(), (page + STRIDE * full.len()) as nat, FULL as nat)),
    ensures
        entries(after, page, full.push(moved)),
{
    let (i, at) = (full.len() as int, page + STRIDE * full.len());
    let later = full.push(moved);
    assert(STRIDE * later.len() <= PAGE) by (nonlinear_arith)
        requires later.len() == i + 1, i < MOST, MOST == 164, STRIDE == 24, PAGE == 4096;
    assert(page + STRIDE * later.len() <= u64::MAX);
    assert forall|j: int| 0 <= j < later.len() implies {
        &&& after.owns(page + STRIDE * j, FULL as int)
        &&& #[trigger] later[j].fits(Slot::Full)
        &&& later[j].written(Slot::Full, bytes_of(after.owned(), (page + STRIDE * j) as nat, FULL as nat))
    } by {
        assert(STRIDE * j + FULL <= PAGE) by (nonlinear_arith)
            requires 0 <= j <= i, i < MOST, MOST == 164, STRIDE == 24, FULL == 23, PAGE == 4096;
        assert forall|a: nat| page + STRIDE * j <= a < page + STRIDE * j + FULL
            implies #[trigger] after.owned().dom().contains(a) by {
            assert(before.owned().dom().contains(a));
        }
        if j < i {
            assert(later[j] == full[j]);
            assert(full[j].fits(Slot::Full));
            assert forall|k: int| 0 <= k < FULL implies #[trigger] bytes_of(after.owned(), (page + STRIDE * j) as nat, FULL as nat)[k]
                == bytes_of(before.owned(), (page + STRIDE * j) as nat, FULL as nat)[k] by {
                let a = (page + STRIDE * j + k) as nat;
                assert(before.owned().dom().contains(a));
                assert(!(at <= a < at + FULL)) by (nonlinear_arith)
                    requires a == page + STRIDE * j + k, at == page + STRIDE * i, 0 <= k < FULL, j < i, STRIDE == 24, FULL == 23;
            }
            assert(bytes_of(after.owned(), (page + STRIDE * j) as nat, FULL as nat)
                =~= bytes_of(before.owned(), (page + STRIDE * j) as nat, FULL as nat));
        }
    }
    assert forall|j: int| 0 <= j < later.len() implies #[trigger] after.owns(page + STRIDE * j, FULL as int) by {
        assert(later[j].fits(Slot::Full));
    }
}

/// The store as [`unpack`] goes: `before` with a new page and, in it, the first heads of `list`,
/// `heads` in `before`, moved to full slots as `full`; `taken` is `before` with the page.
pub(in crate::record) open spec fn unpacking<M: Memory>(store: &Store<M>, before: &Store<M>, taken: &Store<M>, labels: &Labels, list: List, heads: Seq<Head>, full: Seq<Head>, page: u64) -> bool {
    let ext = list.ext(before);
    &&& store.wf()
    &&& store.id() == taken.id()
    &&& store.spare() == taken.spare()
    &&& store.nodes() == taken.nodes()
    &&& forall|j: int| #[trigger] store.spec_record_at(j) == taken.spec_record_at(j)
    &&& forall|j: int| #[trigger] store.record_bytes(j) == taken.record_bytes(j)
    &&& store.owned().dom() == taken.owned().dom()
    &&& forall|a: nat| #[trigger] taken.owned().contains_key(a) && !(page <= a < page + PAGE)
        ==> store.owned()[a] == taken.owned()[a]
    &&& store.owns(page as int, PAGE as int)
    &&& page % PAGE == 0
    &&& page + PAGE < 0x1000_0000_0000
    &&& list.right(taken)
    &&& list.ext(taken) == ext
    &&& list.holds(before, heads)
    &&& list.right(before)
    &&& forall|a: nat| page <= a < page + PAGE ==> !#[trigger] before.owned().contains_key(a)
    &&& before.owned() <= taken.owned()
    &&& list.count <= MOST
    &&& full.len() <= list.count
    &&& entries(store, page as int, full)
    &&& forall|j: int| 0 <= j < full.len() ==> {
        &&& #[trigger] full[j].spec_key() == heads[j].spec_key()
        &&& full[j].laid(Slot::Full, width_for(labels, full[j]))
        &&& full[j].held(Slot::Full, width_for(labels, full[j])) == heads[j].held(Slot::Fit(ext[j]), width_for(labels, heads[j]))
    }
    &&& forall|j: int| 0 <= j < heads.len()
        ==> #[trigger] heads[j].laid(Slot::Fit(ext[j]), width_for(labels, heads[j]))
}

/// The heads of `list`, `heads` in `before`, all moved to full slots as `full` in a new page
/// ([`unpacking`]), and the list's extent given back after: the store is [`unpacked`].
proof fn lemma_unpacked<M: Memory>(store: &Store<M>, moved: &Store<M>, was: (&Store<M>, &Store<M>), labels: &Labels, list: List, heads: Seq<Head>, full: Seq<Head>, page: u64)
    requires
        unpacking(moved, was.0, was.1, labels, list, heads, full, page),
        full.len() == list.count,
        list.class.valid(),
        was.1.id() == was.0.id(),
        was.1.nodes() == was.0.nodes(),
        was.1.spare() + 1 >= was.0.spare(),
        forall|i: int| #[trigger] was.1.spec_record_at(i) == was.0.spec_record_at(i),
        forall|i: int| #[trigger] was.1.record_bytes(i) == was.0.record_bytes(i),
        forall|a: nat| #[trigger] was.1.owned().contains_key(a) ==> was.0.owned().contains_key(a) || page <= a < page + PAGE,
        store.wf(),
        store.id() == moved.id(),
        store.nodes() == moved.nodes(),
        store.spare() >= moved.spare(),
        store.owned() == moved.owned().remove_keys(crate::store::range(list.base as nat, size_of(list.class.id()))),
        forall|i: int| #[trigger] store.spec_record_at(i) == moved.spec_record_at(i),
        forall|i: int| #[trigger] store.record_bytes(i) == moved.record_bytes(i),
    ensures
        unpacked(store, was.0, labels, list, heads, page),
{
    let (s0, s1, s3) = (was.0, was.1, moved);
    let (base, len, ext, n) = (list.base as int, size_of(list.class.id()), list.ext(s0), list.count as int);
    assert(ordered(full)) by {
        assert forall|x: int, y: int| 0 <= x < y < full.len()
            implies #[trigger] rank_of(full[x].spec_key()) < #[trigger] rank_of(full[y].spec_key()) by {
            assert(rank_of(heads[x].spec_key()) < rank_of(heads[y].spec_key()));
        }
    }
    assert(STRIDE * full.len() <= PAGE) by (nonlinear_arith)
        requires full.len() <= MOST, MOST == 164, STRIDE == 24, PAGE == 4096;
    assert(page + PAGE < 0x1000_0000_0000);
    assert(page + STRIDE * full.len() <= u64::MAX);
    assert(full.len() == n);
    assert forall|a: nat| page <= a < page + STRIDE * full.len()
        implies !#[trigger] crate::store::range(base as nat, len).contains(a) by {
        if base <= a < base + len {
            assert(s0.owned().dom().contains(a));
        }
    }
    lemma_kept_entries(s3, store, page as int, full, crate::store::range(base as nat, len));
    assert(entries(store, page as int, full));
    assert(spread(store, labels, heads, full, page, ext));
    assert forall|a: nat| page <= a < page + PAGE implies #[trigger] store.owned().dom().contains(a) by {
        if base <= a < base + len {
            assert(s0.owned().dom().contains(a));
        }
        assert(s3.owned().dom().contains(a));
        assert(!crate::store::range(base as nat, len).contains(a));
    }
    assert forall|a: nat| #[trigger] s0.owned().contains_key(a) && !(base <= a < base + len)
        implies store.owned().contains_key(a) && store.owned()[a] == s0.owned()[a] by {
        assert(s0.owned().dom().contains(a));
        assert(s1.owned().dom().contains(a));
        assert(!(page <= a < page + PAGE));
        assert(s3.owned()[a] == s1.owned()[a]);
        assert(!crate::store::range(base as nat, len).contains(a));
    }
    assert forall|a: nat| #[trigger] store.owned().contains_key(a)
        implies (s0.owned().contains_key(a) && !(base <= a < base + len)) || page <= a < page + PAGE by {
        assert(s3.owned().dom().contains(a));
        assert(!crate::store::range(base as nat, len).contains(a));
    }
    assert(unpacked(store, s0, labels, list, heads, page));
}

/// Entries stay entries once bytes `gone` are given back, none of them theirs.
proof fn lemma_kept_entries<M: Memory>(was: &Store<M>, store: &Store<M>, base: int, heads: Seq<Head>, gone: Set<nat>)
    requires
        0 <= base,
        entries(was, base, heads),
        store.owned() == was.owned().remove_keys(gone),
        forall|a: nat| base <= a < base + STRIDE * heads.len() ==> !#[trigger] gone.contains(a),
    ensures
        entries(store, base, heads),
{
    assert forall|j: int| 0 <= j < heads.len() implies {
        &&& store.owns(base + STRIDE * j, FULL as int)
        &&& #[trigger] heads[j].fits(Slot::Full)
        &&& heads[j].written(Slot::Full, bytes_of(store.owned(), (base + STRIDE * j) as nat, FULL as nat))
    } by {
        assert(STRIDE * j + FULL <= STRIDE * heads.len()) by (nonlinear_arith)
            requires 0 <= j < heads.len(), STRIDE == 24, FULL == 23;
        assert(heads[j].fits(Slot::Full));
        assert(was.owns(base + STRIDE * j, FULL as int));
        assert forall|a: nat| base + STRIDE * j <= a < base + STRIDE * j + FULL
            implies #[trigger] store.owned().dom().contains(a) by {
            assert(was.owned().dom().contains(a));
            assert(!gone.contains(a));
        }
        assert forall|k: int| 0 <= k < FULL implies #[trigger] bytes_of(store.owned(), (base + STRIDE * j) as nat, FULL as nat)[k]
            == bytes_of(was.owned(), (base + STRIDE * j) as nat, FULL as nat)[k] by {
            let a = (base + STRIDE * j + k) as nat;
            assert(base + STRIDE * j <= a < base + STRIDE * j + FULL);
            assert(was.owned().dom().contains(a));
            assert(!gone.contains(a));
            assert(store.owned()[a] == was.owned()[a]);
        }
        assert(bytes_of(store.owned(), (base + STRIDE * j) as nat, FULL as nat)
            =~= bytes_of(was.owned(), (base + STRIDE * j) as nat, FULL as nat));
    }
    assert forall|j: int| 0 <= j < heads.len() implies #[trigger] store.owns(base + STRIDE * j, FULL as int) by {
        assert(heads[j].fits(Slot::Full));
    }
}

broadcast use crate::bucket::lemma_fitted;

impl<const N: usize> Laying<N> {
    /// The list laid so far holds `heads`, rising by key, each in a slot of its size at its
    /// offset, with its hint, and has room for the heads still to come in full slots.
    pub(in crate::record) closed spec fn laid(self, heads: Seq<Head>) -> bool {
        let (out, count, done) = (self.out@, self.count as int, self.done as int);
        &&& 1 <= count <= MOST
        &&& done == heads.len()
        &&& done <= count
        &&& self.used as int == offset_in(out, count, done)
        &&& HINTS <= N <= MOST_BYTES
        &&& self.used + FULL * (count - done) <= N
        &&& forall|j: int| 0 <= j < done ==> NAME <= #[trigger] out[j] <= FULL
        &&& forall|j: int| 0 <= j < done ==> {
            &&& #[trigger] heads[j].fits(Slot::Fit(out[j]))
            &&& heads[j].written(Slot::Fit(out[j]), out.subrange(offset_in(out, count, j), offset_in(out, count, j) + out[j]))
        }
        &&& forall|j: int| HINTS <= j < done ==> #[trigger] out[count + j - HINTS] == hint_of(heads[j].spec_key())
        &&& forall|j: int| 0 <= j < done && j < HINTS ==> #[trigger] self.hints@[j] == hint_of(heads[j].spec_key())
        &&& ordered(heads)
    }

    /// How many heads the list is to hold.
    pub(in crate::record) closed spec fn count_of(self) -> int {
        self.count as int
    }

    /// The offset in the list of its `j`-th head, once laid.
    pub(in crate::record) closed spec fn offset_of(self, j: int) -> int {
        offset_in(self.out@, self.count as int, j)
    }

    /// The size of the list's `j`-th head, once laid.
    pub(in crate::record) closed spec fn size_of_head(self, j: int) -> u8 {
        self.out@[j]
    }
}

/// `full` are `heads`, of the list whose extent was `ext`, moved to full slots one entry apart at
/// `page`, holding what they held.
pub(in crate::record) open spec fn spread<M: Memory>(store: &Store<M>, labels: &Labels, heads: Seq<Head>, full: Seq<Head>, page: u64, ext: Seq<u8>) -> bool {
    &&& full.len() == heads.len()
    &&& entries(store, page as int, full)
    &&& ordered(full)
    &&& forall|i: int| 0 <= i < full.len() ==> {
        &&& #[trigger] full[i].spec_key() == heads[i].spec_key()
        &&& full[i].laid(Slot::Full, width_for(labels, full[i]))
        &&& full[i].held(Slot::Full, width_for(labels, full[i])) == heads[i].held(Slot::Fit(ext[i]), width_for(labels, heads[i]))
    }
}

/// The store `after` is `before` with `list`'s heads, `heads`, moved to full slots in a new
/// `page`, and the list's extent given back.
pub(in crate::record) open spec fn unpacked<M: Memory>(after: &Store<M>, before: &Store<M>, labels: &Labels, list: List, heads: Seq<Head>, page: u64) -> bool {
    let (base, len) = (list.base as int, size_of(list.class.id()));
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.spare() + 1 >= before.spare()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| #[trigger] after.record_bytes(i) == before.record_bytes(i)
    &&& page % PAGE == 0
    &&& after.owns(page as int, PAGE as int)
    &&& forall|a: nat| page <= a < page + PAGE ==> !#[trigger] before.owned().contains_key(a)
    &&& forall|a: nat| #[trigger] before.owned().contains_key(a) && !(base <= a < base + len)
        ==> after.owned().contains_key(a) && after.owned()[a] == before.owned()[a]
    &&& forall|a: nat| #[trigger] after.owned().contains_key(a)
        ==> (before.owned().contains_key(a) && !(base <= a < base + len)) || page <= a < page + PAGE
    &&& exists|full: Seq<Head>| #[trigger] spread(after, labels, heads, full, page, list.ext(before))
}

/// The bytes of `count` heads, each of a full slot at most, and their front fit a page.
proof fn lemma_room(count: int)
    requires
        1 <= count <= MOST,
    ensures
        prefix_of(count) + FULL * count <= MOST_BYTES,
{
    assert(FULL * count <= FULL * MOST) by (nonlinear_arith)
        requires count <= MOST, FULL == 23;
}

/// The low five bits of a size below 32 are the size.
proof fn lemma_low(x: u8)
    requires
        x < 32,
    ensures
        x & 31 == x,
{
    assert(x < 32 ==> x & 31 == x) by (bit_vector);
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<const N: usize> Laying<N> {
    /// Starts a list of `count` heads, laid out in a page's bytes, or in fewer when the heads
    /// are few enough to fit them each in a full slot: three in [`FEW`], twenty in 512.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            1 <= count <= MOST,
            N == MOST_BYTES || (N == FEW && count <= 3) || (N == 512 && count <= 20),
        ensures
            r.laid(Seq::empty()),
            r.count_of() == count,
    ))]
    pub(in crate::record) fn new(count: usize) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! {
            if N == MOST_BYTES {
                lemma_room(count as int);
            } else if N == 512 {
                assert(FULL * count <= FULL * 20) by (nonlinear_arith)
                    requires count <= 20, FULL == 23;
            } else {
                assert(prefix_of(count as int) == count);
                assert(FULL * count <= FULL * 3) by (nonlinear_arith)
                    requires count <= 3, FULL == 23;
            }
        }
        Self {
            out: [0; N],
            hints: [0; HINTS],
            count,
            done: 0,
            used: prefix(count),
        }
    }

    /// Lays `head` out next, in a slot of `size`; returns its offset in the list.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(self).laid(heads),
            heads.len() < old(self).count_of(),
            head.fits(Slot::Fit(size)),
            head.least() <= size,
            heads.len() > 0 ==> rank_of(heads.last().spec_key()) < rank_of(head.spec_key()),
        ensures
            final(self).laid(heads.push(*head)),
            final(self).count_of() == old(self).count_of(),
            r is Some,
            r matches Some(at) ==> at as int == old(self).offset_of(heads.len() as int),
            forall|j: int| 0 <= j <= heads.len() ==> #[trigger] final(self).offset_of(j) == old(self).offset_of(j),
            forall|j: int| 0 <= j < heads.len() ==> #[trigger] final(self).size_of_head(j) == old(self).size_of_head(j),
            final(self).size_of_head(heads.len() as int) == size,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(200))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::record) fn put(&mut self, head: &Head, size: u8) -> Option<usize> {
        let (i, count, at) = (self.done, self.count, self.used);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = self.out@;
            let ghost n = count as int;
            lemma_offsets(was, n, 0, i as int);
            assert(at + FULL <= N) by (nonlinear_arith)
                requires at + FULL * (n - i) <= N, i < n;
        }
        let mut encoded = [0; FULL];
        head.encode(Slot::Fit(size), &mut encoded);
        let mark = hint(super::super::extent::rank(head.key()));
        *self.out.get_mut(i)? = size;
        if i >= HINTS {
            *self.out.get_mut(count + i - HINTS)? = mark;
        } else {
            *self.hints.get_mut(i)? = mark;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost fronted = self.out@;
        }
        le::put(&mut self.out, at, le::slice(&encoded, 0, usize::from(size)));
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = self.out@;
            let later = heads.push(*head);
            let s = size as int;
            assert(n <= prefix_of(n));
            assert forall|k: int| 0 <= k < n && k != i implies #[trigger] now[k] == was[k] by {
                assert(now[k] == fronted[k]);
            }
            assert(now[i as int] == size) by {
                assert(now[i as int] == fronted[i as int]);
            }
            assert forall|j: int| 0 <= j <= i implies #[trigger] offset_in(now, n, j) == offset_in(was, n, j) by {
                lemma_offsets_same(now, was, n, j);
            }
            assert(offset_in(now, n, i as int) == at);
            assert(offset_in(now, n, i + 1) == offset_in(now, n, i as int) + now[i as int]);
            assert(offset_in(now, n, i + 1) == at + s);
            assert forall|j: int| 0 <= j < i implies {
                &&& #[trigger] later[j].fits(Slot::Fit(now[j]))
                &&& later[j].written(Slot::Fit(now[j]), now.subrange(offset_in(now, n, j), offset_in(now, n, j) + now[j]))
            } by {
                lemma_offsets(was, n, j, i as int);
                let o = offset_in(was, n, j);
                assert(later[j] == heads[j]);
                assert(now[j] == was[j]);
                assert(heads[j].fits(Slot::Fit(was[j])));
                assert(offset_in(now, n, j) == o);
                assert(now.subrange(o, o + now[j]) =~= was.subrange(o, o + was[j])) by {
                    assert forall|x: int| 0 <= x < was[j] implies #[trigger] now[o + x] == was[o + x] by {
                        assert(now[o + x] == fronted[o + x]);
                    }
                }
            }
            let piece = now.subrange(at as int, at + s);
            assert(piece =~= encoded@.take(s)) by {
                assert forall|x: int| 0 <= x < s implies #[trigger] piece[x] == encoded@[x] by {}
            }
            assert(piece.take(s) =~= piece);
            head.lemma_written_take(Slot::Fit(size), encoded@, piece);
            assert forall|j: int| HINTS <= j <= i implies #[trigger] now[n + j - HINTS] == hint_of(later[j].spec_key()) by {
                assert(now[n + j - HINTS] == fronted[n + j - HINTS]);
            }
            assert(ordered(later)) by {
                assert forall|x: int, y: int| 0 <= x < y < later.len()
                    implies #[trigger] rank_of(later[x].spec_key()) < #[trigger] rank_of(later[y].spec_key()) by {
                    if y == i && x < i - 1 {
                        assert(rank_of(heads[x].spec_key()) < rank_of(heads[i - 1].spec_key()));
                    }
                }
            }
            assert(at + s + FULL * (n - i - 1) <= N) by (nonlinear_arith)
                requires at + FULL * (n - i) <= N, s <= FULL;
        }
        self.used = at + usize::from(size);
        self.done = i + 1;
        Some(at)
    }

    /// Lays `head`, of a full slot, out next in a slot of no more room than it holds; returns the
    /// head as laid.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            old(self).laid(heads),
            heads.len() < old(self).count_of(),
            head.fits(Slot::Full),
            head.laid(Slot::Full, width_for(labels, *head)),
            heads.len() > 0 ==> rank_of(heads.last().spec_key()) < rank_of(head.spec_key()),
        ensures
            final(self).count_of() == old(self).count_of(),
            forall|j: int| 0 <= j <= heads.len() ==> #[trigger] final(self).offset_of(j) == old(self).offset_of(j),
            forall|j: int| 0 <= j < heads.len() ==> #[trigger] final(self).size_of_head(j) == old(self).size_of_head(j),
            r is Some,
            r matches Some(h) ==> {
                let slot = Slot::Fit(final(self).size_of_head(heads.len() as int));
                &&& final(self).laid(heads.push(h))
                &&& h.spec_key() == head.spec_key()
                &&& h.laid(slot, width_for(labels, h))
                &&& h.held(slot, width_for(labels, h)) == head.held(Slot::Full, width_for(labels, *head))
            },
    ))]
    pub(in crate::record) fn put_full(&mut self, labels: &Labels, head: &Head) -> Option<Head> {
        let width = labels.width(head.key().label());
        let size = head.fit(width, (0, Ids::Short));
        let packed = head.moved(Slot::Full, Slot::Fit(size), width);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads));
        self.put(&packed, size)?;
        Some(packed)
    }

    /// Writes the list, all its heads laid, to a new extent of the class that fits it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
        requires
            self.laid(heads),
            heads.len() == self.count_of(),
            old(store).wf(),
            old(store).spare() >= 1,
        ensures
            r is Some,
            r matches Some(list) ==> {
                &&& list.wf()
                &&& list.right(final(store))
                &&& list.holds(final(store), heads)
                &&& list.count as int == heads.len()
                &&& forall|j: int| 0 <= j < heads.len() ==> #[trigger] list.offset(final(store), j) == self.offset_of(j)
                &&& forall|j: int| 0 <= j < heads.len() ==> #[trigger] list.ext(final(store))[j] == self.size_of_head(j)
                &&& final(store).wf()
                &&& final(store).id() == old(store).id()
                &&& final(store).nodes() == old(store).nodes()
                &&& final(store).spare() + 1 >= old(store).spare()
                &&& forall|i: int| #[trigger] final(store).spec_record_at(i) == old(store).spec_record_at(i)
                &&& forall|i: int| #[trigger] final(store).record_bytes(i) == old(store).record_bytes(i)
                &&& old(store).owned() <= final(store).owned()
                &&& forall|a: nat| list.base <= a < list.base + size_of(list.class.id())
                    ==> !#[trigger] old(store).owned().contains_key(a)
                &&& forall|a: nat| #[trigger] final(store).owned().contains_key(a)
                    ==> old(store).owned().contains_key(a) || list.base <= a < list.base + size_of(list.class.id())
            },
    ))]
    #[expect(clippy::as_conversions, reason = "a list's bytes fit a page")]
    pub(in crate::record) fn finish<M: Memory>(&self, store: &mut Store<M>) -> Option<List> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = store.owned();
            let ghost (out, n) = (self.out@, self.count as int);
            lemma_offsets(out, n, 0, n);
            assert(n <= prefix_of(n));
        }
        let class = Class::fitting(self.used as u64)?;
        let base = store.take(class);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost taken = store.owned();
            class.lemma_valid();
            store.lemma_bounded(base as int, size_of(class.id()) as int);
        }
        let data = self.out.get(..self.used)?;
        store.write(base, data);
        let list = List {
            count: u8::try_from(self.count).ok()?,
            class,
            base,
            used: u16::try_from(self.used).ok()?,
            hints: le::u64_at(&self.hints, 0),
            sizes: record_sizes(&self.out, self.count),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let now = store.owned();
            let ext = list.ext(store);
            let used = self.used as int;
            assert(data@ =~= out.take(used));
            assert forall|k: int| 0 <= k < used implies #[trigger] ext[k] == out[k] by {
                lemma_inside(taken, base as int, data@, k, 1);
                assert(bytes_of(now, (base + k) as nat, 1)[0] == now[(base + k) as nat]);
            }
            lemma_offsets_same(ext, out, n, n);
            assert forall|j: int| 0 <= j < n implies #[trigger] list.offset(store, j) == self.offset_of(j) by {
                lemma_offsets_same(ext, out, n, j);
            }
            assert forall|j: int| 0 <= j < n && j < HINTS implies #[trigger] list.size_at(j) == ext[j] by {
                lemma_low(out[j]);
            }
            assert forall|i: int| 0 <= i < n implies {
                &&& #[trigger] heads[i].fits(Slot::Fit(ext[i]))
                &&& heads[i].written(Slot::Fit(ext[i]), bytes_of(now, (base + offset_in(ext, n, i)) as nat, ext[i] as nat))
            } by {
                lemma_offsets_same(ext, out, n, i);
                lemma_offsets(out, n, i, n);
                let o = offset_in(out, n, i);
                lemma_inside(taken, base as int, data@, o, out[i] as int);
                assert(data@.subrange(o, o + out[i]) =~= out.subrange(o, o + out[i]));
            }
            le::lemma_u64_byte(window(self.hints@, 0, 8));
            assert forall|j: int| 0 <= j < n implies #[trigger] list.hint_of(store, j) == hint_of(heads[j].spec_key()) by {
                if j < HINTS {
                    assert(window(self.hints@, 0, 8)[j] == self.hints@[j]);
                }
            }
            assert(forall|a: nat| #[trigger] before.contains_key(a) ==> taken.contains_key(a) && taken[a] == before[a]);
            assert forall|a: nat| #[trigger] before.contains_key(a) implies now.contains_key(a) && now[a] == before[a] by {
                assert(!(base <= a < base + size_of(class.id())));
            }
            assert(before <= now);
        }
        Some(list)
    }
}

/// Moves the list's heads to full slots, one entry apart, in a new page, giving the list's extent
/// back; returns the page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>
    requires
        old(store).wf(),
        old(store).spare() >= 1,
        list.wf(),
        list.right(old(store)),
        list.holds(old(store), heads),
        forall|i: int| 0 <= i < heads.len()
            ==> #[trigger] heads[i].laid(Slot::Fit(list.ext(old(store))[i]), width_for(labels, heads[i])),
    ensures
        r is Some,
        r matches Some(page) ==> unpacked(final(store), old(store), labels, *list, heads, page),
))]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(200))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the heads as moved are for the proofs")
)]
pub(in crate::record) fn unpack<M: Memory>(
    store: &mut Store<M>,
    labels: &Labels,
    list: &List,
) -> Option<u64> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost ext = list.ext(&s0);
        let ghost n = list.count as int;
        let ghost (base, len) = (list.base as int, size_of(list.class.id()));
        list.class.lemma_valid();
        store.lemma_bounded(base, len as int);
    }
    let page = store.take(Class::page());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
        store.lemma_bounded(page as int, PAGE as int);
        assert(list.ext(&s1) =~= ext) by {
            assert forall|k: int| 0 <= k < len implies #[trigger] list.ext(&s1)[k] == ext[k] by {
                assert(s0.owned().dom().contains((base + k) as nat));
                assert(s1.owned().dom().contains((base + k) as nat));
                assert(s1.owned()[(base + k) as nat] == s0.owned()[(base + k) as nat]);
            }
        }
        assert forall|a: nat| base <= a < base + len implies #[trigger] s1.owned().dom().contains(a) by {
            assert(s0.owned().dom().contains(a));
        }
        assert(list.right(&s1));
        let ghost mut full: Seq<Head> = Seq::empty();
    }
    let count = usize::from(list.count);
    let mut offset = prefix(count);
    let mut i = 0;
    // Bound: constant: a list's count is a u8.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            base == list.base as int,
            len == size_of(list.class.id()),
            ext == list.ext(&s0),
            count == n,
            n == list.count as int,
            i <= n,
            offset == offset_in(ext, n, i as int),
            full.len() == i,
            unpacking(store, &s0, &s1, labels, *list, heads, full, page),
        decreases n - i,
    ))]
    while i < count {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s2 = *store;
            assert(list.ext(store) =~= ext) by {
                assert forall|k: int| 0 <= k < len implies #[trigger] list.ext(store)[k] == ext[k] by {
                    assert(s0.owned().dom().contains((base + k) as nat));
                    assert(s1.owned().dom().contains((base + k) as nat));
                    assert(store.owned()[(base + k) as nat] == s1.owned()[(base + k) as nat]);
                    assert(list.ext(&s1)[k] == s1.owned()[(base + k) as nat]);
                }
            }
            assert(list.right(store));
            lemma_offsets(ext, n, i as int, n);
            assert(offset + ext[i as int] <= list.used <= len);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(heads), Ghost(s0));
        let unpacked = unpack_head(store, labels, list, page, (i, offset));
        let (moved, size) = unpacked?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_entry_put(store, &s2, page as int, full, moved);
            assert forall|a: nat| #[trigger] s1.owned().contains_key(a) && !(page <= a < page + PAGE)
                implies store.owned()[a] == s1.owned()[a] by {
                assert(s2.owned().contains_key(a));
                assert(STRIDE * i + FULL <= PAGE) by (nonlinear_arith)
                    requires i < n, n <= MOST, MOST == 164, STRIDE == 24, FULL == 23, PAGE == 4096;
            }
            full = full.push(moved);
        }
        offset += usize::from(size);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s3 = *store;
        assert(store.owns(list.base as int, size_of(list.class.id()) as int));
    }
    store.give(list.class, list.base);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_unpacked(store, &s3, (&s0, &s1), labels, *list, heads, full, page);
    }
    Some(page)
}

/// Moves `list`'s `i`-th head, `offset` into the list, to a full slot: the `i`-th entry of the page
/// at `page`. The head as moved and its size in the list; `s0` holds the list as `store` does.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(heads): Ghost<Seq<Head>>, Ghost(s0): Ghost<Store<M>>
    requires
        old(store).wf(),
        list.right(old(store)),
        list.right(&s0),
        list.holds(&s0, heads),
        list.ext(old(store)) == list.ext(&s0),
        list.count <= MOST,
        at.0 < list.count,
        at.1 == offset_in(list.ext(&s0), list.count as int, at.0 as int),
        forall|j: int| 0 <= j < heads.len()
            ==> #[trigger] heads[j].laid(Slot::Fit(list.ext(&s0)[j]), width_for(labels, heads[j])),
        old(store).owns(page as int, PAGE as int),
        page + PAGE < 0x1000_0000_0000,
    ensures
        final(store).wf(),
        final(store).id() == old(store).id(),
        final(store).spare() == old(store).spare(),
        final(store).nodes() == old(store).nodes(),
        forall|j: int| #[trigger] final(store).spec_record_at(j) == old(store).spec_record_at(j),
        forall|j: int| #[trigger] final(store).record_bytes(j) == old(store).record_bytes(j),
        final(store).owned().dom() == old(store).owned().dom(),
        forall|a: nat| old(store).owned().contains_key(a) && !(page + STRIDE * at.0 <= a < page + STRIDE * at.0 + FULL)
            ==> #[trigger] final(store).owned()[a] == old(store).owned()[a],
        r is Some,
        r matches Some((moved, size)) ==> {
            let (j, w) = (at.0 as int, width_for(labels, moved));
            &&& size == list.ext(&s0)[j]
            &&& moved.fits(Slot::Full)
            &&& moved.written(Slot::Full, bytes_of(final(store).owned(), (page + STRIDE * at.0) as nat, FULL as nat))
            &&& moved.spec_key() == heads[j].spec_key()
            &&& moved.laid(Slot::Full, w)
            &&& moved.held(Slot::Full, w) == heads[j].held(Slot::Fit(size), width_for(labels, heads[j]))
        },
))]
#[expect(
    clippy::as_conversions,
    reason = "a list holds no more than MOST heads, each an entry of the page"
)]
fn unpack_head<M: Memory>(
    store: &mut Store<M>,
    labels: &Labels,
    list: &List,
    page: u64,
    at: (usize, usize),
) -> Option<(Head, u8)> {
    let (i, offset) = at;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ext = list.ext(&s0);
        let ghost n = list.count as int;
        let ghost base = list.base as int;
        list.class.lemma_valid();
        lemma_offsets(ext, n, i as int, n);
        lemma_offsets(ext, n, 0, i as int);
        assert(n <= prefix_of(n));
        assert(NAME <= ext[i as int]);
        assert(offset + ext[i as int] <= list.used <= size_of(list.class.id()));
    }
    let size = read_head(store, list, i)[0];
    let bytes = read_head(store, list, offset);
    #[cfg(verus_keep_ghost)]
    proof! {
        let j = i as int;
        let h = heads[j];
        let at = bytes_of(s0.owned(), (base + offset) as nat, size as nat);
        assert(size == ext[j]);
        assert(heads[j].fits(Slot::Fit(ext[j])));
        assert(h.fits(Slot::Fit(size)) && h.written(Slot::Fit(size), at));
        assert(bytes@.take(size as int) =~= at.take(size as int)) by {
            assert forall|k: int| 0 <= k < size implies #[trigger] bytes@[k] == at[k] by {
                assert(bytes@[k] == ext[offset + k]);
            }
        }
        h.lemma_written_take(Slot::Fit(size), at, bytes@);
    }
    let head = Head::decode(Slot::Fit(size), &bytes)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        Head::lemma_unique(head, heads[i as int], Slot::Fit(size), bytes@);
        head.lemma_widens_from(Slot::Fit(size), width_for(labels, head));
        crate::bucket::lemma_least_small(head);
    }
    let width = labels.width(head.key().label());
    let moved = head.moved(Slot::Fit(size), Slot::Full, width);
    let to = page + (STRIDE_USIZE * i) as u64;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(STRIDE * i + FULL <= PAGE) by (nonlinear_arith)
            requires i < n, n <= MOST, MOST == 164, STRIDE == 24, FULL == 23, PAGE == 4096;
        assert(to == page + STRIDE * i);
    }
    write_full(store, to, &moved);
    Some((moved, size))
}

/// [`STRIDE`](super::super::STRIDE) as a length.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const STRIDE_USIZE: usize = 24;
