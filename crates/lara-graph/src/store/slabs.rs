//! Slab extents: the store's units below a page, 16 B to 2 KiB, and whole pages as the last
//! class.
//!
//! The classes rise by about half and by a third in turn (16, 32, 48, 64, 96, 128, 192, 256, 400,
//! 512, 816, 1024, 1360, 2048 bytes), all multiples of 16, so that an extent wastes at most about a
//! third of what it holds rather than half. Those that do not divide a page are the largest
//! multiples of 16 that fit as many to a page as they do: 400 fits ten and 816 five, and 1360 fits
//! three where 1536 would fit two, as many as 2048, and leave a quarter of the page unused.
//! A class below a page carves its extents from a page of its own, in order, after skipping the
//! page's first `PAGE % size` bytes so that the last extent ends the page (the header holds where
//! it carves next, 0 when it has no page), and
//! keeps the extents freed in a list linked through them: the first eight bytes of a free extent
//! hold the next one's offset, 0 ending the list, and the header holds the first. An extent is
//! taken from the list before any is carved. A free extent also holds, in its next eight bytes,
//! the offset of the one before it on the list (the first holds nothing there that is read), so
//! that an extent can leave the list from anywhere. Each page counts its free extents
//! ([`counts`]), and a page whose last extent is freed goes back to the pages at once: its
//! extents leave the list and the page is whole again. For that, a class whose extents leave
//! bytes at the front of a page links its pages through those bytes ([`fronts`]).
//!
//! # Proof
//!
//! Checked by Verus (`just verus`), as for [`super::pages`]: `Slabs::wf` says the slabs
//! hold the token of every extent on a free list and of the rest of every page being carved,
//! and the free lists are linked through the extents; [`Slabs::take`] and [`Slabs::give`] keep
//! it, and an extent taken is one held nowhere else.

use super::bytes::Bytes;
use super::claims::{Claims, UNIT};
#[cfg(verus_keep_ghost)]
use super::header::FIELDS;
use super::header::{Header, PAGE, field};
use super::pages::{PageId, Pages};
#[cfg(verus_keep_ghost)]
use crate::store::le::{lemma_u64, u64_bytes, u64_of};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
use super::span::{Span, lemma_written_inside, lemma_written_outside, take};

mod counts;
mod fronts;
mod tally;

use counts::{Added, Counts, Fronting, Seen};
#[cfg(verus_keep_ghost)]
use counts::{page_of, tracked};
use fronts::Fronts;
#[cfg(verus_keep_ghost)]
use fronts::front_of;
#[cfg(verus_keep_ghost)]
use tally::{
    all, index_of, lemma_slot_at, lemma_slot_index, lemma_tally_adopted, lemma_tally_empty,
    lemma_tally_fronted, lemma_tally_given, lemma_tally_gone, lemma_tally_less, lemma_tally_none,
    lemma_tally_relisted, lemma_tally_same, lemma_tally_taken, lemma_tally_uncounted,
    lemma_tally_whole, per_of, slot, slot_at, tallied, with, without,
};

/// How many extents are freed to a class the counts do not count in full, as after the store
/// is opened, before its free list is counted: the count reads the whole list, which a store
/// that frees little need not pay for.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ADOPT_AFTER: u8 = 63;

/// Classes below a page: they carve pages into extents.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const SLAB_CLASSES: u8 = 14;

/// The size of an extent of class `c`: see [`Class::bytes`], up to a page for class 14.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Class(u8);

#[cfg(verus_keep_ghost)]
verus! {

/// The bytes of an extent of class `c`.
pub(crate) open spec fn size_of(c: int) -> nat {
    if c == 0 { 16 }
    else if c == 1 { 32 }
    else if c == 2 { 48 }
    else if c == 3 { 64 }
    else if c == 4 { 96 }
    else if c == 5 { 128 }
    else if c == 6 { 192 }
    else if c == 7 { 256 }
    else if c == 8 { 400 }
    else if c == 9 { 512 }
    else if c == 10 { 816 }
    else if c == 11 { 1024 }
    else if c == 12 { 1360 }
    else if c == 13 { 2048 }
    else { 4096 }
}

impl Class {
    /// The class's number.
    pub(crate) closed spec fn id(self) -> int {
        self.0 as int
    }

    /// Classes of one number are one class.
    pub(crate) proof fn lemma_same(self, other: Self)
        requires
            self.id() == other.id(),
        ensures
            self == other,
    {
    }

    /// Whether the class is one there is: 0 to 14.
    pub(crate) closed spec fn valid(self) -> bool {
        self.0 <= SLAB_CLASSES
    }

    /// A class is valid when its number is at most 14.
    pub(crate) proof fn lemma_valid(self)
        ensures
            self.valid() <==> 0 <= self.id() <= SLAB_CLASSES,
    {
    }

    /// Classes with the same number are the same.
    pub(crate) proof fn lemma_numbered(a: Self, b: Self)
        ensures
            a.id() == b.id() ==> a == b,
    {
    }

    /// Whether the class is one of the slabs' own, below whole pages.
    pub(crate) open spec fn slab(self) -> bool {
        self.valid() && self.id() < SLAB_CLASSES
    }
}

/// Past the first `PAGE % size` bytes, a page is a whole number of extents of any class, at
/// least one, and extents carved there from the page's start stay 16-byte aligned.
proof fn lemma_page_divides(c: int)
    requires
        0 <= c <= SLAB_CLASSES,
    ensures
        ((PAGE as int) - (PAGE as int) % (size_of(c) as int)) % (size_of(c) as int) == 0,
        (PAGE as int) - (PAGE as int) % (size_of(c) as int) >= size_of(c),
        ((PAGE as nat) % size_of(c)) % 16 == 0,
        size_of(c) % 16 == 0,
        0 < size_of(c) <= PAGE,
        c == SLAB_CLASSES ==> (PAGE as nat) % size_of(c) == 0,
{
    let size = size_of(c);
    assert(0 < size <= 4096 && size % 16 == 0 && 4096nat % size % 16 == 0 && 4096nat - 4096nat % size >= size) by {
        if c == 0 {
            assert(size == 16);
            assert(4096nat % 16 == 0);
        } else if c == 1 {
            assert(size == 32);
            assert(4096nat % 32 == 0);
        } else if c == 2 {
            assert(size == 48);
            assert(4096nat % 48 == 16);
        } else if c == 3 {
            assert(size == 64);
            assert(4096nat % 64 == 0);
        } else if c == 4 {
            assert(size == 96);
            assert(4096nat % 96 == 64);
        } else if c == 5 {
            assert(size == 128);
            assert(4096nat % 128 == 0);
        } else if c == 6 {
            assert(size == 192);
            assert(4096nat % 192 == 64);
        } else if c == 7 {
            assert(size == 256);
            assert(4096nat % 256 == 0);
        } else if c == 8 {
            assert(size == 400);
            assert(4096nat % 400 == 96);
        } else if c == 9 {
            assert(size == 512);
            assert(4096nat % 512 == 0);
        } else if c == 10 {
            assert(size == 816);
            assert(4096nat % 816 == 16);
        } else if c == 11 {
            assert(size == 1024);
            assert(4096nat % 1024 == 0);
        } else if c == 12 {
            assert(size == 1360);
            assert(4096nat % 1360 == 16);
        } else if c == 13 {
            assert(size == 2048);
            assert(4096nat % 2048 == 0);
        } else if true {
            assert(size == 4096);
            assert(4096nat % 4096 == 0);
        }
    }
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(PAGE as int, size as int);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((PAGE as int) / (size as int), size as int);
}

/// Each class is at least 16 bytes larger than the one before, 32 from 64 bytes up.
pub(crate) proof fn lemma_sizes_rise(c: int)
    requires
        0 <= c < SLAB_CLASSES,
    ensures
        16 <= size_of(c),
        size_of(c) + 16 <= size_of(c + 1) <= PAGE,
        size_of(c + 1) - size_of(c) >= 32 || size_of(c) <= 48,
        size_of(c) <= 48 ==> c <= 2 && size_of(c + 1) == size_of(c) + 16,
{
}

/// Carving `size` bytes from the `len` bytes at `at`, which end on a page boundary, leaves a
/// multiple of `size`, and ends the page exactly when `at + size` is a page boundary.
proof fn lemma_carve_step(at: int, len: int, size: int)
    requires
        0 < size <= PAGE,
        0 < len <= PAGE,
        len % size == 0,
        (at + len) % (PAGE as int) == 0,
    ensures
        len >= size,
        (len - size) % size == 0,
        ((at + size) % (PAGE as int) == 0) <==> len == size,
{
    if len < size {
        vstd::arithmetic::div_mod::lemma_small_mod(len as nat, size as nat);
    }
    vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(len, size);
}


/// Where a class carves is a multiple of 16: the rest of its page ends at a page's end and
/// holds whole extents, whose size is a multiple of 16.
proof fn lemma_carve_unit(at: int, len: int, size: int)
    requires
        0 <= at,
        0 <= len,
        0 < size,
        size % 16 == 0,
        len % size == 0,
        (at + len) % (PAGE as int) == 0,
    ensures
        at % 16 == 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len, size);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(size, 16);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(at + len, PAGE as int);
    let (a, b, q) = (len / size, size / 16, (at + len) / (PAGE as int));
    assert(at == 16 * (256 * q - b * a)) by (nonlinear_arith)
        requires
            len == size * a,
            size == 16 * b,
            at + len == 4096 * q,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(256 * q - b * a, 16);
}

/// A list of distinct extents with one more in front, not among them, has none twice.
proof fn lemma_prepended(list: Seq<u64>, o: u64)
    requires
        list.no_duplicates(),
        !list.contains(o),
    ensures
        (seq![o] + list).no_duplicates(),
{
    let l = seq![o] + list;
    assert forall|a: int, b: int| 0 <= a < b < l.len() implies l[a] != l[b] by {
        assert(l[b] == list[b - 1]);
        if a > 0 {
            assert(l[a] == list[a - 1]);
        }
    }
}

/// The extent that follows the `i`-th of free list `list`, or 0 after the last.
pub(crate) open spec fn next_of(list: Seq<u64>, i: int) -> u64 {
    if i + 1 < list.len() { list[i + 1] } else { 0 }
}

/// The offset a free extent's first bytes name.
pub(crate) open spec fn link(span: Span) -> u64 {
    u64_of(span.bytes().take(8))
}

/// The offset a free extent's second eight bytes name: the entry before it on its free list,
/// for every entry but the first, whose bytes there mean nothing.
pub(crate) open spec fn back(span: Span) -> u64 {
    u64_of(span.bytes().subrange(8, 16))
}

/// Every entry of `list`, class `c`'s free list, but the first links back to the one before it.
#[verifier::opaque]
pub(crate) closed spec fn backs(list: Seq<u64>, free: Map<(int, u64), Span>, c: int) -> bool {
    forall|i: int| #![trigger list[i]] 0 < i < list.len() ==> back(free[(c, list[i])]) == list[i - 1]
}

/// A list links back under tokens that are the same for its entries but perhaps the first.
proof fn lemma_backs_same(list: Seq<u64>, a: Map<(int, u64), Span>, b: Map<(int, u64), Span>, c: int)
    requires
        backs(list, a, c),
        forall|i: int| #![trigger list[i]] 0 < i < list.len() ==> b[(c, list[i])] == a[(c, list[i])],
    ensures
        backs(list, b, c),
{
    reveal(backs);
}

/// A list without its first entry links back, with or without that entry's token.
proof fn lemma_backs_dropped(list: Seq<u64>, free: Map<(int, u64), Span>, c: int)
    requires
        backs(list, free, c),
        list.no_duplicates(),
        list.len() > 0,
    ensures
        backs(list.drop_first(), free.remove((c, list[0])), c),
{
    reveal(backs);
    let l = list.drop_first();
    assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies back(free.remove((c, list[0]))[(c, l[i])]) == l[i - 1] by {
        assert(l[i] == list[i + 1]);
        assert(l[i - 1] == list[i]);
        assert(list[i + 1] != list[0]);
    }
}

/// A list with `o`, which was not in it, put first links back, once its old first entry
/// links back to `o`.
proof fn lemma_backs_prepended(list: Seq<u64>, free: Map<(int, u64), Span>, c: int, o: u64, span: Span)
    requires
        backs(list, free, c),
        !list.contains(o),
        list.len() > 0 ==> back(free[(c, list[0])]) == o,
    ensures
        backs(seq![o] + list, free.insert((c, o), span), c),
{
    reveal(backs);
    let l = seq![o] + list;
    assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies back(free.insert((c, o), span)[(c, l[i])]) == l[i - 1] by {
        assert(l[i] == list[i - 1]);
        assert(list.contains(list[i - 1]));
        if i > 1 {
            assert(l[i - 1] == list[i - 2]);
        }
    }
}

/// Entry `j` of class `c`'s free list read so far: an extent taken in `claims`, whose token is
/// in `free`, of authority `id`, linked to the next entry.
spec fn walked_at(list: Seq<u64>, free: Map<(int, u64), Span>, claims: Claims, id: Loc, c: int, j: int) -> bool {
    let o = list[j];
    &&& o / 16 < claims.len() / 16
    &&& claims.taken(o as int / 16)
    &&& free.contains_key((c, o))
    &&& extent_of(free[(c, o)], o, c, id)
    &&& j + 1 < list.len() ==> link(free[(c, o)]) == list[j + 1]
}

/// Class `c`'s free list read so far: `list`'s extents are distinct and each entry is as
/// `walked_at` says.
#[verifier::opaque]
spec fn walked(list: Seq<u64>, free: Map<(int, u64), Span>, claims: Claims, id: Loc, c: int) -> bool {
    &&& list.no_duplicates()
    &&& forall|j: int| #![trigger list[j]] 0 <= j < list.len() ==> walked_at(list, free, claims, id, c, j)
    &&& backs(list, free, c)
}

/// Reading the extent at `o`, which the last extent links to, whose first unit `claims` took
/// and `before` had not, extends the list.
proof fn lemma_walk(
    list: Seq<u64>,
    free: Map<(int, u64), Span>,
    before: Claims,
    claims: Claims,
    id: Loc,
    c: int,
    o: u64,
    span: Span,
)
    requires
        walked(list, free, before, id, c),
        claims.grew(&before),
        o / 16 < before.len() / 16,
        !before.taken(o as int / 16),
        claims.taken(o as int / 16),
        list.len() > 0 ==> link(free[(c, list.last())]) == o,
        list.len() > 0 ==> back(span) == list.last(),
        extent_of(span, o, c, id),
    ensures
        walked(list.push(o), free.insert((c, o), span), claims, id, c),
{
    reveal(walked);
    let (l, f) = (list.push(o), free.insert((c, o), span));
    assert(!list.contains(o)) by {
        if list.contains(o) {
            let j = choose|j: int| 0 <= j < list.len() && list[j] == o;
            assert(before.taken(list[j] as int / 16));
        }
    }
    assert forall|j: int| #![trigger l[j]] 0 <= j < l.len() implies walked_at(l, f, claims, id, c, j) by {
        if j < list.len() {
            assert(l[j] == list[j]);
            assert(list[j] != o);
            assert(before.taken(list[j] as int / 16));
        }
    }
    assert(backs(l, f, c)) by {
        reveal(backs);
        assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies back(f[(c, l[i])]) == l[i - 1] by {
            assert(l[i - 1] == list[i - 1]);
            if i < list.len() {
                assert(l[i] == list[i]);
                assert(list[i] != o);
            }
        }
    }
}

/// What a checked open reads with: a well formed header, of the memory `bytes`, whose units
/// `claims` keeps.
pub(crate) open spec fn checking<M>(header: &Header, bytes: &Bytes<M>, claims: &Claims) -> bool {
    &&& header.wf()
    &&& bytes.serves(header.id())
    &&& claims.wf()
    &&& claims.id() == header.id()
    &&& claims.len() == bytes.backed()
}

/// `extent` is a whole extent of class `c` at `at`, past the header page.
pub(crate) open spec fn extent_of(extent: Span, at: u64, c: int, id: Loc) -> bool {
    &&& extent.id() == id
    &&& at >= PAGE
    &&& at % 16 == 0
    &&& extent.start() == at
    &&& extent.bytes().len() == size_of(c)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Class {
    /// The smallest class whose extents hold `bytes`, if one does.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            match r {
                Some(c) => c.valid() && bytes <= size_of(c.id()),
                None => bytes > PAGE,
            },
    ))]
    pub(crate) fn fitting(bytes: u64) -> Option<Self> {
        let mut class = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class <= SLAB_CLASSES,
                class > 0 ==> bytes > size_of(class - 1),
            decreases SLAB_CLASSES - class,
        ))]
        while class < SLAB_CLASSES && bytes > Self(class).bytes() {
            class += 1;
        }
        if bytes <= Self(class).bytes() {
            Some(Self(class))
        } else {
            None
        }
    }

    /// The bytes of the class's extents.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.valid(),
        ensures
            r == size_of(self.id()),
    ))]
    pub(crate) const fn bytes(self) -> u64 {
        match self.0 {
            0 => 16,
            1 => 32,
            2 => 48,
            3 => 64,
            4 => 96,
            5 => 128,
            6 => 192,
            7 => 256,
            8 => 400,
            9 => 512,
            10 => 816,
            11 => 1024,
            12 => 1360,
            13 => 2048,
            _ => PAGE,
        }
    }
}

/// What a page of a class holds, without dividing: the allocator asks at every extent freed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Class {
    /// The bytes at the front of a page of the class that its extents leave.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.valid(),
        ensures
            r == front_of(self.id()),
    ))]
    const fn front(self) -> u64 {
        match self.0 {
            2 | 10 | 12 => 16,
            4 | 6 => 64,
            8 => 96,
            _ => 0,
        }
    }

    /// How many extents of the class a page holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.valid(),
        ensures
            r == per_of(self.id()),
    ))]
    const fn per(self) -> u64 {
        match self.0 {
            0 => 256,
            1 => 128,
            2 => 85,
            3 => 64,
            4 => 42,
            5 => 32,
            6 => 21,
            7 => 16,
            8 => 10,
            9 => 8,
            10 => 5,
            11 => 4,
            12 => 3,
            13 => 2,
            _ => 1,
        }
    }
}

/// Classes as the graph records them: one byte each.
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Class {
    /// The class's number, 0 to 14.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r as int == self.id(),
    ))]
    pub(crate) const fn index(self) -> u8 {
        self.0
    }

    /// The class numbered `index`, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r matches Some(c) ==> c.id() == index as int && c.valid(),
            r is Some <==> index <= SLAB_CLASSES,
    ))]
    pub(crate) const fn of(index: u8) -> Option<Self> {
        if index <= SLAB_CLASSES {
            Some(Self(index))
        } else {
            None
        }
    }

    /// The class of a whole page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.id() == SLAB_CLASSES,
            r.valid(),
            size_of(r.id()) == PAGE,
    ))]
    pub(crate) const fn page() -> Self {
        Self(SLAB_CLASSES)
    }

    /// The next larger class, if there is one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.valid(),
        ensures
            r matches Some(c) ==> c.id() == self.id() + 1 && c.valid(),
            r is Some <== self.id() < SLAB_CLASSES,
    ))]
    pub(crate) const fn larger(self) -> Option<Self> {
        Self::of(self.0 + 1)
    }
}

/// The slab allocator: for each class below a page, its free list and the page it carves.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Slabs {
    /// The first free extent of each class, or 0.
    heads: [u64; 14],
    /// Where each class carves its next extent, or 0 when it has no page to carve.
    bumps: [u64; 14],
    /// What each page counts of its class's free extents.
    counts: Counts,
    /// Which classes' free lists the counts count in full.
    seen: [Seen; 14],
    /// How many extents were freed to each class not counted in full since it last was.
    owed: [u8; 14],
    /// Each class's free list, in order.
    #[cfg(verus_keep_ghost)]
    lists: Ghost<Seq<Seq<u64>>>,
    /// The token of each free extent, by class and offset.
    #[cfg(verus_keep_ghost)]
    free: Tracked<Map<(int, u64), Span>>,
    /// The token of the rest of the page each class carves, for a class that has one.
    #[cfg(verus_keep_ghost)]
    carved: Tracked<Map<int, Span>>,
    /// The pages of each class whose extents leave bytes at the front of a page.
    fronts: Fronts,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Slabs {
    /// The slabs and pages are well formed and the pages have a page to spare: what taking an
    /// extent needs.
    pub(crate) open spec fn ready<M>(&self, pages: &Pages, header: &Header, bytes: &Bytes<M>) -> bool {
        &&& self.wf(header)
        &&& pages.wf(header, bytes)
        &&& pages.spare() >= 1
    }

    /// After taking an extent, the slabs and pages are well formed, the header changed in the
    /// allocator's fields alone, and at most one spare page was used.
    pub(crate) open spec fn took<M>(
        &self,
        pages: &Pages,
        pages_before: &Pages,
        header: &Header,
        header_before: &Header,
        bytes: &Bytes<M>,
    ) -> bool {
        &&& self.wf(header)
        &&& pages.wf(header, bytes)
        &&& header.wf()
        &&& header.id() == header_before.id()
        &&& header.area() == header_before.area()
        &&& forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] header.value(f) == header_before.value(f)
        &&& pages.spare() + 1 >= pages_before.spare()
    }

    /// The slabs are well formed and the header changed in field `f` alone.
    /// Well formed under `header`, over its memory, for a slab class.
    spec fn serves<M>(&self, header: &Header, bytes: &Bytes<M>, class: Class) -> bool {
        &&& self.laid(header)
        &&& bytes.serves(header.id())
        &&& class.slab()
    }

    /// Handed out `extent`, at `at` of class `c`, changing header field `f` alone.
    spec fn gave<M>(
        &self,
        header: &Header,
        header_before: &Header,
        bytes: &Bytes<M>,
        bytes_before: &Bytes<M>,
        f: int,
        extent: Span,
        at: u64,
        c: int,
    ) -> bool {
        &&& bytes.kept(bytes_before)
        &&& self.moved(header, header_before, f)
        &&& extent_of(extent, at, c, header_before.id())
    }

    closed spec fn moved(&self, header: &Header, header_before: &Header, f: int) -> bool {
        &&& self.laid(header)
        &&& header.same_but(header_before, f)
    }

    /// Class `c`'s free list agrees with its tokens and the header.
    pub(crate) closed spec fn list_wf(&self, header: &Header, c: int) -> bool {
        let list = self.lists@[c];
        &&& header.value(field::SLAB_HEADS + c) == self.heads[c]
        &&& list.no_duplicates()
        &&& self.heads[c] == (if list.len() > 0 { list[0] } else { 0 })
        &&& forall|i: int| #![trigger list[i]] 0 <= i < list.len() ==> self.entry_wf(header.id(), c, list, i)
        &&& backs(list, self.free@, c)
    }

    /// Entry `i` of `list`, class `c`'s free list, is a free extent of the class that links to
    /// the next entry.
    closed spec fn entry_wf(&self, id: Loc, c: int, list: Seq<u64>, i: int) -> bool {
        let o = list[i];
        &&& o >= PAGE
        &&& self.free@.contains_key((c, o))
        &&& extent_of(self.free@[(c, o)], o, c, id)
        &&& link(self.free@[(c, o)]) == next_of(list, i)
    }

    /// The page class `c` carves agrees with its token and the header.
    pub(crate) closed spec fn carve_wf(&self, header: &Header, c: int) -> bool {
        let bump = self.bumps[c];
        &&& header.value(field::SLAB_BUMPS + c) == bump
        &&& (bump == 0 <==> !self.carved@.contains_key(c))
        &&& bump != 0 ==> {
            let rest = self.carved@[c];
            &&& rest.id() == header.id()
            &&& rest.start() == bump
            &&& rest.bytes().len() > 0
            &&& rest.bytes().len() % size_of(c) == 0
            &&& rest.bytes().len() <= PAGE
            &&& rest.end() % (PAGE as nat) == 0
            &&& rest.end() <= u64::MAX
            &&& bump >= PAGE
        }
    }

    /// Class `c`'s free list and the page it carves agree with their tokens and the header.
    pub(crate) open spec fn class_wf(&self, header: &Header, c: int) -> bool {
        self.list_wf(header, c) && self.carve_wf(header, c)
    }

    /// The slabs are laid out as the header says, and their counts agree with their lists.
    pub(crate) closed spec fn wf(&self, header: &Header) -> bool {
        &&& self.laid(header)
        &&& self.counts.wf()
        &&& tallied(self.lists@, self.seen@, self.counts, self.fronts)
    }

    /// What the counts are tied to is as in `other`: the lists, the classes counted in full,
    /// the counts and the pages with front bytes.
    pub(crate) closed spec fn tally_as(&self, other: &Slabs) -> bool {
        &&& self.lists@ == other.lists@
        &&& self.seen == other.seen
        &&& self.counts == other.counts
        &&& self.fronts == other.fronts
    }

    /// The slabs are `before` but for the counts, the classes counted in full and what is
    /// owed them.
    closed spec fn same_but_counts(&self, before: &Slabs) -> bool {
        &&& self.heads == before.heads
        &&& self.bumps == before.bumps
        &&& self.lists@ == before.lists@
        &&& self.free@ == before.free@
        &&& self.carved@ == before.carved@
        &&& self.fronts == before.fronts
    }

    /// Every class agrees with its tokens and the header.
    pub(crate) closed spec fn laid(&self, header: &Header) -> bool {
        &&& header.wf()
        &&& self.lists@.len() == SLAB_CLASSES
        &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] self.class_wf(header, c)
        &&& self.fronts.wf(header)
    }

    /// Classes below `c` are as in `other`: their heads, bumps, lists, free extents and carved
    /// pages.
    closed spec fn same_below(&self, other: &Slabs, c: int) -> bool {
        &&& self.lists@.len() == other.lists@.len()
        &&& forall|k: int| #![trigger self.lists@[k]] 0 <= k < c ==> {
            &&& self.heads[k] == other.heads[k]
            &&& self.bumps[k] == other.bumps[k]
            &&& self.lists@[k] == other.lists@[k]
            &&& self.carved@.contains_key(k) == other.carved@.contains_key(k)
            &&& self.carved@.contains_key(k) ==> self.carved@[k] == other.carved@[k]
        }
        &&& forall|key: (int, u64)| 0 <= key.0 < c ==> {
            &&& #[trigger] self.free@.contains_key(key) == other.free@.contains_key(key)
            &&& self.free@.contains_key(key) ==> self.free@[key] == other.free@[key]
        }
    }

    /// Classes below `c` that are well formed in `other` are in slabs the same below `c`.
    proof fn lemma_below(&self, other: &Slabs, header: &Header, c: int)
        requires
            self.same_below(other, c),
            other.lists@.len() == SLAB_CLASSES,
            forall|k: int| 0 <= k < c ==> #[trigger] other.class_wf(header, k),
        ensures
            forall|k: int| 0 <= k < c ==> #[trigger] self.class_wf(header, k),
    {
        assert forall|k: int| 0 <= k < c implies #[trigger] self.class_wf(header, k) by {
            assert(other.class_wf(header, k));
            let l = self.lists@[k];
            assert(self.heads[k] == other.heads[k]);
            assert(l == other.lists@[k]);
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(other.entry_wf(header.id(), k, l, i));
                assert(self.free@.contains_key((k, l[i])) == other.free@.contains_key((k, l[i])));
            }
            assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies self.free@[(k, l[i])] == other.free@[(k, l[i])] by {
                assert(other.entry_wf(header.id(), k, l, i));
                assert(self.free@.contains_key((k, l[i])) == other.free@.contains_key((k, l[i])));
            }
            lemma_backs_same(l, other.free@, self.free@, k);
        }
    }

    /// The slabs stay well formed under a header whose slab fields are the same.
    pub(crate) proof fn lemma_keeps(&self, a: &Header, b: &Header)
        requires
            self.wf(a),
            b.wf(),
            b.id() == a.id(),
            forall|f: int| field::SLAB_HEADS <= f < field::SLAB_PAGES + SLAB_CLASSES ==> #[trigger] b.value(f) == a.value(f),
        ensures
            self.wf(b),
    {
        self.lemma_stays(a, b);
    }

    /// The slabs stay laid out under a header whose slab fields are the same.
    pub(crate) proof fn lemma_stays(&self, a: &Header, b: &Header)
        requires
            self.laid(a),
            b.wf(),
            b.id() == a.id(),
            forall|f: int| field::SLAB_HEADS <= f < field::SLAB_PAGES + SLAB_CLASSES ==> #[trigger] b.value(f) == a.value(f),
        ensures
            self.laid(b),
    {
        self.fronts.lemma_keeps(a, b);
        self.lemma_classes(a, b);
    }

    /// The classes stay well formed under a header whose free lists' and carved pages' fields
    /// are the same.
    proof fn lemma_classes(&self, a: &Header, b: &Header)
        requires
            forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] self.class_wf(a, c),
            b.id() == a.id(),
            forall|f: int| field::SLAB_HEADS <= f < field::SLAB_PAGES ==> #[trigger] b.value(f) == a.value(f),
        ensures
            forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] self.class_wf(b, c),
    {
        assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] self.class_wf(b, c) by {
            assert(self.class_wf(a, c));
            assert(b.value(field::SLAB_HEADS + c) == a.value(field::SLAB_HEADS + c));
            assert(b.value(field::SLAB_BUMPS + c) == a.value(field::SLAB_BUMPS + c));
        }
    }

    /// After class `c` pops the first extent of its free list, the slabs are well formed again.
    proof fn lemma_popped(&self, before: &Slabs, mid: &Header, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(mid),
            before.lists@[c].len() > 0,
            header.wf(),
            header.same_outside(mid, field::SLAB_HEADS + c, field::SLAB_HEADS + c + 1),
            header.value(field::SLAB_HEADS + c) == self.heads[c],
            self.lists@ == before.lists@.update(c, before.lists@[c].drop_first()),
            self.heads[c] == link(before.free@[(c, before.lists@[c][0])]),
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.heads[k] == before.heads[k],
            self.bumps == before.bumps,
            self.carved@ == before.carved@,
            self.free@ == before.free@.remove((c, before.lists@[c][0])),
            self.fronts == before.fronts,
        ensures
            self.laid(header),
    {
        before.fronts.lemma_keeps(mid, header);
        let list = before.lists@[c];
        assert forall|k: int| 0 <= k < SLAB_CLASSES && k != c implies #[trigger] self.class_wf(header, k) by {
            assert(before.class_wf(mid, k));
            assert(header.value(field::SLAB_BUMPS + k) == mid.value(field::SLAB_BUMPS + k));
            assert(header.value(field::SLAB_HEADS + k) == mid.value(field::SLAB_HEADS + k));
            let l = self.lists@[k];
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(l[i] == before.lists@[k][i]);
            }
            lemma_backs_same(l, before.free@, self.free@, k);
        }
        self.lemma_popped_own(before, mid, header, c);
        assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
            if k != c {
                assert(self.class_wf(header, k));
            }
        }
    }

    /// After class `c` pops, the class itself is well formed again.
    proof fn lemma_popped_own(&self, before: &Slabs, mid: &Header, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(mid),
            before.lists@[c].len() > 0,
            header.wf(),
            header.same_outside(mid, field::SLAB_HEADS + c, field::SLAB_HEADS + c + 1),
            header.value(field::SLAB_HEADS + c) == self.heads[c],
            self.lists@ == before.lists@.update(c, before.lists@[c].drop_first()),
            self.heads[c] == link(before.free@[(c, before.lists@[c][0])]),
            self.bumps == before.bumps,
            self.carved@ == before.carved@,
            self.free@ == before.free@.remove((c, before.lists@[c][0])),
        ensures
            self.class_wf(header, c),
    {
        let list = before.lists@[c];
        assert(before.class_wf(mid, c));
        assert(header.value(field::SLAB_BUMPS + c) == mid.value(field::SLAB_BUMPS + c));
        let l = self.lists@[c];
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), c, l, i) by {
            assert(list[i + 1] == l[i]);
            assert(l[i] != list[0]);
        }
        lemma_backs_dropped(list, before.free@, c);
        assert(self.heads[c] == (if l.len() > 0 { l[0] } else { 0 })) by {
            assert(link(before.free@[(c, list[0])]) == next_of(list, 0));
        }
    }

    /// Slabs that differ from well formed ones in the token of the first entry of class `c`'s free
    /// list alone, which is the same extent with the same link, are well formed: what that entry
    /// links back to means nothing.
    proof fn lemma_rebacked(&self, before: &Slabs, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(header),
            before.lists@[c].len() > 0,
            self.lists@ == before.lists@,
            self.heads == before.heads,
            self.bumps == before.bumps,
            self.carved@ == before.carved@,
            self.fronts == before.fronts,
            ({
                let o = before.lists@[c][0];
                let token = self.free@[(c, o)];
                &&& self.free@ == before.free@.insert((c, o), token)
                &&& extent_of(token, o, c, header.id())
                &&& link(token) == link(before.free@[(c, o)])
            }),
        ensures
            self.laid(header),
    {
        let o = before.lists@[c][0];
        assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
            assert(before.class_wf(header, k));
            let l = self.lists@[k];
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(before.entry_wf(header.id(), k, l, i));
            }
            assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies self.free@[(k, l[i])] == before.free@[(k, l[i])] by {
                if k == c {
                    assert(l[i] != l[0]);
                }
            }
            lemma_backs_same(l, before.free@, self.free@, k);
        }
    }

    /// After class `c` pushes `offset` on its free list, the slabs are well formed again.
    proof fn lemma_pushed(&self, before: &Slabs, mid: &Header, header: &Header, c: int, offset: u64)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(mid),
            header.wf(),
            header.same_outside(mid, field::SLAB_HEADS + c, field::SLAB_HEADS + c + 1),
            header.value(field::SLAB_HEADS + c) == offset,
            !before.lists@[c].contains(offset),
            offset >= PAGE,
            offset % 16 == 0,
            self.lists@ == before.lists@.update(c, seq![offset] + before.lists@[c]),
            self.heads[c] == offset,
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.heads[k] == before.heads[k],
            self.bumps == before.bumps,
            self.carved@ == before.carved@,
            self.free@ == before.free@.insert((c, offset), self.free@[(c, offset)]),
            self.free@[(c, offset)].id() == header.id(),
            self.free@[(c, offset)].start() == offset,
            self.free@[(c, offset)].bytes().len() == size_of(c),
            link(self.free@[(c, offset)]) == before.heads[c],
            before.lists@[c].len() > 0 ==> back(before.free@[(c, before.lists@[c][0])]) == offset,
            self.fronts == before.fronts,
        ensures
            self.laid(header),
    {
        before.fronts.lemma_keeps(mid, header);
        assert forall|k: int| 0 <= k < SLAB_CLASSES && k != c implies #[trigger] self.class_wf(header, k) by {
            assert(before.class_wf(mid, k));
            assert(header.value(field::SLAB_BUMPS + k) == mid.value(field::SLAB_BUMPS + k));
            assert(header.value(field::SLAB_HEADS + k) == mid.value(field::SLAB_HEADS + k));
            let l = self.lists@[k];
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(l[i] == before.lists@[k][i]);
            }
            lemma_backs_same(l, before.free@, self.free@, k);
        }
        self.lemma_pushed_own(before, mid, header, c, offset);
        assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
            if k != c {
                assert(self.class_wf(header, k));
            }
        }
    }

    /// After class `c` pushes `offset`, the class itself is well formed again.
    #[verifier::spinoff_prover]
    proof fn lemma_pushed_own(&self, before: &Slabs, mid: &Header, header: &Header, c: int, offset: u64)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(mid),
            header.wf(),
            header.same_outside(mid, field::SLAB_HEADS + c, field::SLAB_HEADS + c + 1),
            header.value(field::SLAB_HEADS + c) == offset,
            !before.lists@[c].contains(offset),
            offset >= PAGE,
            offset % 16 == 0,
            self.lists@ == before.lists@.update(c, seq![offset] + before.lists@[c]),
            self.heads[c] == offset,
            self.bumps == before.bumps,
            self.carved@ == before.carved@,
            self.free@ == before.free@.insert((c, offset), self.free@[(c, offset)]),
            self.free@[(c, offset)].id() == header.id(),
            self.free@[(c, offset)].start() == offset,
            self.free@[(c, offset)].bytes().len() == size_of(c),
            link(self.free@[(c, offset)]) == before.heads[c],
            before.lists@[c].len() > 0 ==> back(before.free@[(c, before.lists@[c][0])]) == offset,
        ensures
            self.class_wf(header, c),
    {
        assert(before.class_wf(mid, c));
        assert(header.value(field::SLAB_BUMPS + c) == mid.value(field::SLAB_BUMPS + c));
        let old_list = before.lists@[c];
        let l = self.lists@[c];
        assert(header.id() == mid.id());
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), c, l, i) by {
            if i > 0 {
                assert(l[i] == old_list[i - 1]);
                assert(before.entry_wf(mid.id(), c, old_list, i - 1));
                assert(l[i] != offset);
                assert(next_of(l, i) == next_of(old_list, i - 1));
            } else {
                if old_list.len() > 0 {
                    assert(l[1] == old_list[0]);
                }
                assert(next_of(l, 0) == before.heads[c]);
            }
        }
        lemma_prepended(old_list, offset);
        lemma_backs_prepended(old_list, before.free@, c, offset, self.free@[(c, offset)]);
    }

    /// Whether class `c`'s free list holds the extent at `at`.
    pub(crate) closed spec fn listed(&self, c: int, at: u64) -> bool {
        self.lists@[c].contains(at)
    }

    /// Where `at` is on class `c`'s free list.
    pub(crate) closed spec fn place(&self, c: int, at: u64) -> int {
        choose|i: int| 0 <= i < self.lists@[c].len() && self.lists@[c][i] == at
    }

    /// Slabs that differ from `before` in class `c`'s free list, its tokens and its head alone:
    /// the same but for an extent taken from anywhere on that list.
    pub(crate) closed spec fn same_but_list(&self, before: &Slabs, c: int) -> bool {
        &&& self.lists@.len() == before.lists@.len()
        &&& forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.lists@[k] == before.lists@[k]
            && self.heads[k] == before.heads[k]
        &&& self.bumps == before.bumps
        &&& self.carved@ == before.carved@
        &&& self.fronts == before.fronts
        &&& self.seen == before.seen
        &&& self.counts == before.counts
        &&& forall|key: (int, u64)| key.0 != c ==> {
            &&& #[trigger] self.free@.contains_key(key) == before.free@.contains_key(key)
            &&& self.free@[key] == before.free@[key]
        }
    }

    /// The classes other than `c`, and the page `c` carves, are well formed in slabs the same but
    /// for `c`'s list.
    proof fn lemma_others(&self, before: &Slabs, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(header),
            self.same_but_list(before, c),
        ensures
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.class_wf(header, k),
            self.carve_wf(header, c),
            self.fronts.wf(header),
            self.lists@.len() == SLAB_CLASSES,
    {
        assert(before.class_wf(header, c));
        assert forall|k: int| 0 <= k < SLAB_CLASSES && k != c implies #[trigger] self.class_wf(header, k) by {
            assert(before.class_wf(header, k));
            let l = self.lists@[k];
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(before.entry_wf(header.id(), k, l, i));
                assert(self.free@.contains_key((k, l[i])) == before.free@.contains_key((k, l[i])));
            }
            assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies self.free@[(k, l[i])] == before.free@[(k, l[i])] by {
                assert(self.free@.contains_key((k, l[i])) == before.free@.contains_key((k, l[i])));
            }
            lemma_backs_same(l, before.free@, self.free@, k);
        }
    }

    /// After entry `i`, not the first, of class `c`'s free list leaves it, the entry before
    /// linking to the one after and that one back, the class's list is well formed.
    #[verifier::spinoff_prover]
    proof fn lemma_unlinked(&self, before: &Slabs, header: &Header, c: int, i: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.lists@.len() == SLAB_CLASSES,
            self.lists@.len() == SLAB_CLASSES,
            before.list_wf(header, c),
            0 < i < before.lists@[c].len(),
            self.lists@[c] == before.lists@[c].remove(i),
            self.heads[c] == before.heads[c],
            forall|o: u64| o != before.lists@[c][i] && o != before.lists@[c][i - 1] && o != next_of(before.lists@[c], i) ==> {
                &&& #[trigger] self.free@.contains_key((c, o)) == before.free@.contains_key((c, o))
                &&& self.free@[(c, o)] == before.free@[(c, o)]
            },
            ({
                let p = before.lists@[c][i - 1];
                &&& self.free@.contains_key((c, p))
                &&& extent_of(self.free@[(c, p)], p, c, header.id())
                &&& link(self.free@[(c, p)]) == next_of(before.lists@[c], i)
                &&& back(self.free@[(c, p)]) == back(before.free@[(c, p)])
            }),
            i + 1 < before.lists@[c].len() ==> {
                let n = before.lists@[c][i + 1];
                &&& self.free@.contains_key((c, n))
                &&& extent_of(self.free@[(c, n)], n, c, header.id())
                &&& link(self.free@[(c, n)]) == link(before.free@[(c, n)])
                &&& back(self.free@[(c, n)]) == before.lists@[c][i - 1]
            },
        ensures
            self.list_wf(header, c),
            forall|o: u64| #[trigger] self.listed(c, o) == (before.listed(c, o) && o != before.lists@[c][i]),
    {
        let list = before.lists@[c];
        let l = self.lists@[c];
        assert forall|j: int| 0 <= j < l.len() implies l[j] == list[if j < i { j } else { j + 1 }] by {}
        assert(l.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < l.len() && 0 <= b < l.len() && a != b implies l[a] != l[b] by {
                let (a0, b0) = (if a < i { a } else { a + 1 }, if b < i { b } else { b + 1 });
                assert(l[a] == list[a0] && l[b] == list[b0]);
            }
        }
        assert(before.entry_wf(header.id(), c, list, i));
        assert forall|j: int| 0 <= j < l.len() implies #[trigger] self.entry_wf(header.id(), c, l, j) by {
            let j0 = if j < i { j } else { j + 1 };
            assert(l[j] == list[j0]);
            assert(before.entry_wf(header.id(), c, list, j0));
            assert(list[j0] != list[i]);
            if j0 == i - 1 {
                assert(next_of(l, j) == next_of(list, i)) by {
                    if i + 1 < list.len() {
                        assert(l[i] == list[i + 1]);
                    }
                }
            } else if j0 == i + 1 {
                assert(next_of(l, j) == next_of(list, j0)) by {
                    if j0 + 1 < list.len() {
                        assert(l[j + 1] == list[j0 + 1]);
                    }
                }
            } else {
                assert(self.free@.contains_key((c, list[j0])) == before.free@.contains_key((c, list[j0])));
                assert(list[j0] != list[i - 1]);
                assert(list[j0] != next_of(list, i)) by {
                    if i + 1 < list.len() {
                        assert(list[j0] != list[i + 1]);
                    }
                }
                assert(next_of(l, j) == next_of(list, j0)) by {
                    if j + 1 < l.len() {
                        assert(l[j + 1] == list[if j + 1 < i { j + 1 } else { j + 2 }]);
                    }
                }
            }
        }
        assert(backs(l, self.free@, c)) by {
            reveal(backs);
            assert forall|j: int| #![trigger l[j]] 0 < j < l.len() implies back(self.free@[(c, l[j])]) == l[j - 1] by {
                let j0 = if j < i { j } else { j + 1 };
                assert(l[j] == list[j0]);
                assert(l[j - 1] == list[if j - 1 < i { j - 1 } else { j }]);
                assert(before.entry_wf(header.id(), c, list, j0));
                if j0 != i - 1 && j0 != i + 1 {
                    assert(self.free@.contains_key((c, list[j0])) == before.free@.contains_key((c, list[j0])));
                    assert(list[j0] != list[i] && list[j0] != list[i - 1]);
                    assert(list[j0] != next_of(list, i)) by {
                        if i + 1 < list.len() {
                            assert(list[j0] != list[i + 1]);
                        }
                    }
                }
            }
        }
        assert(l[0] == list[0]);
        assert forall|o: u64| #[trigger] self.listed(c, o) == (before.listed(c, o) && o != list[i]) by {
            if l.contains(o) {
                let j = choose|j: int| 0 <= j < l.len() && l[j] == o;
                assert(list[if j < i { j } else { j + 1 }] == o);
            }
            if list.contains(o) && o != list[i] {
                let j = choose|j: int| 0 <= j < list.len() && list[j] == o;
                assert(l[if j < i { j } else { j - 1 }] == o);
            }
        }
    }

    /// After class `c` carves, with its bump and carved page alone changed and the header changed
    /// in its bump alone, the slabs are well formed again.
    proof fn lemma_carved(&self, before: &Slabs, mid: &Header, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(mid),
            header.wf(),
            header.same_outside(mid, field::SLAB_BUMPS + c, field::SLAB_BUMPS + c + 1),
            self.lists@ == before.lists@,
            self.heads == before.heads,
            self.free@ == before.free@,
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.bumps[k] == before.bumps[k]
                && (self.carved@.contains_key(k) <==> before.carved@.contains_key(k))
                && self.carved@[k] == before.carved@[k],
            self.carve_wf(header, c),
            self.fronts == before.fronts,
        ensures
            self.laid(header),
    {
        before.fronts.lemma_keeps(mid, header);
        assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
            assert(before.class_wf(mid, k));
            assert(header.value(field::SLAB_HEADS + k) == mid.value(field::SLAB_HEADS + k));
            if k != c {
                assert(header.value(field::SLAB_BUMPS + k) == mid.value(field::SLAB_BUMPS + k));
                assert(self.bumps[k] == before.bumps[k]);
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// The slabs of a store being formatted: no free extents, no pages.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            header.wf(),
            forall|f: int| field::SLAB_HEADS <= f < field::SLAB_PAGES + SLAB_CLASSES ==> #[trigger] header.value(f) == 0,
        ensures
            r.wf(header),
    ))]
    pub(crate) fn format(header: &Header) -> Self {
        let slabs = Self::empty(Fronts::format(header), Seen::All);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] slabs.class_wf(header, c) by {
                assert(slabs.lists@[c] == Seq::<u64>::empty());
                assert(slabs.heads[c] == 0 && slabs.bumps[c] == 0);
                assert(header.value(field::SLAB_HEADS + c) == 0);
                assert(header.value(field::SLAB_BUMPS + c) == 0);
                assert(!slabs.carved@.contains_key(c));
                assert(backs(slabs.lists@[c], slabs.free@, c)) by {
                    reveal(backs);
                }
            }
            lemma_tally_empty(slabs.lists@, slabs.seen@, slabs.counts, slabs.fronts);
        }
        slabs
    }

    /// Slabs with no free extent and no page to carve in any class.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.lists@ == Seq::new(SLAB_CLASSES as nat, |_c: int| Seq::<u64>::empty()),
            r.free@ == Map::<(int, u64), Span>::empty(),
            r.carved@ == Map::<int, Span>::empty(),
            forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] r.heads[c] == 0,
            forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] r.bumps[c] == 0,
            r.fronts == fronts,
            r.seen@ == Seq::new(SLAB_CLASSES as nat, |_c: int| seen),
            r.counts.wf(),
            forall|p: int| #[trigger] r.counts.entry(p) == 0,
    ))]
    fn empty(fronts: Fronts, seen: Seen) -> Self {
        #[cfg(verus_keep_ghost_body)]
        proof_with! {
            lists: Ghost(Seq::new(SLAB_CLASSES as nat, |_c: int| Seq::empty())),
            free: Tracked(Map::tracked_empty()),
            carved: Tracked(Map::tracked_empty())
        }
        Self {
            heads: [0; 14],
            bumps: [0; 14],
            counts: Counts::new(),
            seen: [seen; 14],
            owed: [0; 14],
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            lists: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            free: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            carved: erased!(Tracked),
            fronts,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// Whether the counts count the extent of `class` at `offset` when it is free: the class
    /// is counted in full, and the extent lies where the class's extents do on a page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.slab(),
        ensures
            r == (all(self.seen@, class.id()) && slot(class.id(), offset)),
    ))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        clippy::manual_is_multiple_of,
        reason = "Verus proves the index in bounds and the extent past the front bytes, and has no specification of `is_multiple_of`"
    )]
    fn counts_it(&self, class: Class, offset: u64) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_page_divides(class.id());
        }
        let size = class.bytes();
        let front = class.front();
        let within = offset % PAGE;
        match self.seen[usize::from(class.0)] {
            Seen::All => within >= front && (within - front) % size == 0,
            Seen::Some => false,
        }
    }

    /// Stops counting class `class` in full, if it is a class.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            !all(final(self).seen@, class as int),
            final(self).seen@ == (if class < SLAB_CLASSES { old(self).seen@.update(class as int, Seen::Some) } else { old(self).seen@ }),
            final(self).heads == old(self).heads,
            final(self).bumps == old(self).bumps,
            final(self).lists@ == old(self).lists@,
            final(self).free@ == old(self).free@,
            final(self).carved@ == old(self).carved@,
            final(self).fronts == old(self).fronts,
            final(self).counts == old(self).counts,
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn uncount(&mut self, class: u8) {
        if class < SLAB_CLASSES {
            self.seen[usize::from(class)] = Seen::Some;
        }
    }

    /// Takes an extent of `class`: a free one if the class has any, else one carved, from a new
    /// page if the class has none to carve.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).ready(old(pages), old(header), old(bytes)),
            class.valid(),
        ensures
            final(self).took(final(pages), old(pages), final(header), old(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            extent_of(extent@, r, class.id(), old(header).id()),
            class.id() == SLAB_CLASSES ==> r % PAGE == 0,
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn take<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) -> u64 {
        if class.0 == SLAB_CLASSES {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let page = pages.take(bytes, header);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_stays(old(header), header);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            page.offset()
        } else if self.heads[usize::from(class.0)] != 0 {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let at = self.pop(bytes, header, class);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost popped = *self;
                let ghost c = class.id();
                pages.lemma_keeps(old(header), header, old(bytes), bytes);
                assert(old(self).class_wf(old(header), c));
                assert(old(self).lists@[c][0] == at);
                assert forall|o: u64| #[trigger] self.lists@[c].contains(o) == (old(self).lists@[c].contains(o) && o != at) by {
                    assert(self.listed(c, o) == (old(self).listed(c, o) && o != at));
                }
                assert(without(self.lists@, old(self).lists@, c, at));
            }
            if self.counts_it(class, at) {
                self.counts.remove(at);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_recounted(&popped, header);
                lemma_tally_taken(old(self).lists@, self.lists@, self.seen@, old(self).counts, self.counts, self.fronts, c, at);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            at
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let at = self.carve(bytes, header, pages, class);
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            at
        }
    }

    /// Takes the first extent of `class`'s free list.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).serves(old(header), old(bytes), class),
            old(self).heads[class.id()] != 0,
        ensures
            final(self).gave(final(header), old(header), final(bytes), old(bytes), field::SLAB_HEADS + class.id(), extent@, r, class.id()),
            final(self).lists@[class.id()].len() < old(self).lists@[class.id()].len(),
            r == old(self).heads[class.id()],
            final(self).same_but_list(old(self), class.id()),
            forall|o: u64| #[trigger] final(self).listed(class.id(), o) == (old(self).listed(class.id(), o) && o != r),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn pop<M: Memory>(&mut self, bytes: &mut Bytes<M>, header: &mut Header, class: Class) -> u64 {
        let c = usize::from(class.0);
        let head = self.heads[c];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost lists = self.lists@;
            let ghost list = lists[c as int];
            let ghost before = *header;
            assert(self.class_wf(header, c as int));
            assert(list[0] == head);
            let tracked span = self.free.borrow_mut().tracked_remove((c as int, head));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&span));
        let next = bytes.read_u64(head);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(span.at(head as int, 8) =~= span.bytes().take(8));
            assert(next == link(old(self).free@[(c as int, list[0])]));
            self.lists@ = lists.update(c as int, list.drop_first());
        }
        self.heads[c] = next;
        header.set(bytes, field::SLAB_HEADS + u64::from(class.0), next);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_popped(old(self), &before, header, c as int);
            let l = list.drop_first();
            assert forall|o: u64| #[trigger] self.listed(c as int, o) == (old(self).listed(c as int, o) && o != head) by {
                if l.contains(o) {
                    let j = choose|j: int| 0 <= j < l.len() && l[j] == o;
                    assert(list[j + 1] == o);
                }
                if list.contains(o) && o != head {
                    let j = choose|j: int| 0 <= j < list.len() && list[j] == o;
                    assert(l[j - 1] == o);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(span));
        head
    }

    /// Takes the extent at `at` out of `class`'s free list, wherever on the list it is, and
    /// returns `at`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).serves(old(header), old(bytes), class),
            old(self).listed(class.id(), at),
        ensures
            r == at,
            final(bytes).kept(old(bytes)),
            final(self).moved(final(header), old(header), field::SLAB_HEADS + class.id()),
            extent_of(extent@, at, class.id(), old(header).id()),
            final(self).same_but_list(old(self), class.id()),
            forall|o: u64| #[trigger] final(self).listed(class.id(), o) == (old(self).listed(class.id(), o) && o != at),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn unlink<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        at: u64,
    ) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let ci = class.id();
            assert(self.class_wf(header, ci));
            assert(self.entry_wf(header.id(), ci, self.lists@[ci], self.place(ci, at)));
        }
        if at == self.heads[usize::from(class.0)] {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let head = self.pop(bytes, header, class);
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            head
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let it = self.unlink_inner(bytes, header, class, at);
            #[cfg(verus_keep_ghost)]
            proof_with!(|= Tracked(span));
            it
        }
    }

    /// Takes the extent at `at`, not the first, out of `class`'s free list: the entry before it
    /// links to the one after, and that one back.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).serves(old(header), old(bytes), class),
            old(self).listed(class.id(), at),
            at != old(self).heads[class.id()],
        ensures
            r == at,
            final(bytes).kept(old(bytes)),
            final(self).moved(final(header), old(header), field::SLAB_HEADS + class.id()),
            extent_of(extent@, at, class.id(), old(header).id()),
            final(self).same_but_list(old(self), class.id()),
            forall|o: u64| #[trigger] final(self).listed(class.id(), o) == (old(self).listed(class.id(), o) && o != at),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the links within their extents"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the list and its tokens are ghost: only the proofs read them and the header"
        )
    )]
    fn unlink_inner<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        at: u64,
    ) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ci = class.id();
            let ghost list = self.lists@[ci];
            let ghost i = self.place(ci, at);
            assert(self.class_wf(header, ci));
            assert(self.entry_wf(header.id(), ci, list, i));
            lemma_sizes_rise(ci);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(i > 0);
            assert(self.entry_wf(header.id(), ci, list, i - 1));
            if i + 1 < list.len() {
                assert(self.entry_wf(header.id(), ci, list, i + 1));
            }
            assert(back(self.free@[(ci, at)]) == list[i - 1]) by {
                reveal(backs);
            }
            let tracked t = self.free.borrow_mut().tracked_remove((ci, at));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&t));
        let next = bytes.read_u64(at);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&t));
        let prev = bytes.read_u64(at + 8);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(t.at(at as int, 8) =~= t.bytes().take(8));
            assert(t.at(at + 8, 8) =~= t.bytes().subrange(8, 16));
            assert(next == next_of(list, i));
            assert(prev == list[i - 1]);
            assert(next != 0 <==> i + 1 < list.len());
            let tracked mut ta = self.free.borrow_mut().tracked_remove((ci, prev));
            let ghost old_a = ta.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut ta));
        bytes.write_u64(prev, next);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u64();
            lemma_written_inside(old_a, 0, u64_bytes(next));
            lemma_written_outside(old_a, 0, u64_bytes(next), 8, 8);
            assert(ta.bytes().take(8) =~= ta.bytes().subrange(0, 8));
            assert(link(ta) == next);
            assert(back(ta) == back(old(self).free@[(ci, prev)]));
            self.free.borrow_mut().tracked_insert((ci, prev), ta);
        }
        if next != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(list[i + 1] != list[i - 1]);
                let tracked mut tb = self.free.borrow_mut().tracked_remove((ci, next));
                let ghost old_b = tb.bytes();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut tb));
            bytes.write_u64(next + 8, prev);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_u64();
                lemma_written_inside(old_b, 8, u64_bytes(prev));
                lemma_written_outside(old_b, 8, u64_bytes(prev), 0, 8);
                assert(tb.bytes().take(8) =~= tb.bytes().subrange(0, 8));
                assert(old_b.take(8) =~= old_b.subrange(0, 8));
                assert(link(tb) == link(old(self).free@[(ci, next)]));
                assert(back(tb) == prev);
                self.free.borrow_mut().tracked_insert((ci, next), tb);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lists@ = self.lists@.update(ci, list.remove(i));
            assert(self.same_but_list(old(self), ci));
            self.lemma_unlinked(old(self), header, ci, i);
            self.lemma_others(old(self), header, ci);
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
                if k != ci {
                    assert(self.class_wf(header, k));
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(t));
        at
    }

    /// Carves an extent of `class` from the page it carves, giving it a page first if it has
    /// none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).ready(old(pages), old(header), old(bytes)),
            class.slab(),
        ensures
            final(self).took(final(pages), old(pages), final(header), old(header), final(bytes)),
            final(bytes).kept(old(bytes)),
            extent_of(extent@, r, class.id(), old(header).id()),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn carve<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) -> u64 {
        if self.bumps[usize::from(class.0)] == 0 {
            self.refill(bytes, header, pages, class);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *header;
            let ghost mid_bytes = *bytes;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
        let at = self.cut(bytes, header, class);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(extent));
        at
    }

    /// Gives `class` a page to carve.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).ready(old(pages), old(header), old(bytes)),
            class.slab(),
            old(self).bumps[class.id()] == 0,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() + 1 == old(pages).spare(),
            final(self).bumps[class.id()] != 0,
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn refill<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        let c = usize::from(class.0);
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = pages.take(bytes, header);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_stays(old(header), header);
            let ghost mid = *header;
            let ghost mid_bytes = *bytes;
            assert(self.class_wf(header, c as int));
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(page.id() as int + 1, PAGE as int);
            assert(span.end() == (page.id() + 1) * PAGE);
            lemma_page_divides(c as int);
        }
        let skip = PAGE % class.bytes();
        let start = page.offset() + skip;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked (skipped, rest) = span.split(skip as nat);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(page.id() as int, 16);
            self.carved.borrow_mut().tracked_insert(c as int, rest);
        }
        self.bumps[c] = start;
        header.set(bytes, field::SLAB_BUMPS + u64::from(class.0), start);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(&mid, header, &mid_bytes, bytes);
            assert(self.carve_wf(header, c as int));
            self.lemma_carved(old(self), &mid, header, c as int);
        }
        if skip != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost carved = *header;
                let ghost carved_bytes = *bytes;
                let ghost carved_self = *self;
                vstd::arithmetic::div_mod::lemma_mod_multiples_basic(page.id() as int, PAGE as int);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(skipped));
            self.fronts.link(bytes, header, class, page.offset());
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                pages.lemma_keeps(&carved, header, &carved_bytes, bytes);
                carved_self.lemma_classes(&carved, header);
                self.lemma_same_classes(&carved_self, header);
                let ghost linked = *self;
            }
            let base = page.offset();
            let fronting = self.counts.front(base, class.0);
            if let Fronting::Displaced(other) = fronting {
                self.uncount(other);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_recounted(&linked, header);
                if let Fronting::Displaced(other) = fronting {
                    if other < SLAB_CLASSES {
                        lemma_tally_less(old(self).lists@, old(self).seen@, old(self).counts, old(self).fronts, other as int);
                    }
                }
                lemma_tally_fronted(
                    self.lists@, self.seen@, old(self).counts, self.counts, old(self).fronts, self.fronts, c as int,
                    base, fronting,
                );
            }
        }
    }

    /// Cuts the next extent of `class` from the page it carves.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with -> extent: Tracked<Span>
        requires
            old(self).serves(old(header), old(bytes), class),
            old(self).bumps[class.id()] != 0,
        ensures
            final(self).gave(final(header), old(header), final(bytes), old(bytes), field::SLAB_BUMPS + class.id(), extent@, r, class.id()),
            final(self).tally_as(old(self)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(100))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn cut<M: Memory>(&mut self, bytes: &mut Bytes<M>, header: &mut Header, class: Class) -> u64 {
        let c = usize::from(class.0);
        let at = self.bumps[c];
        let size = class.bytes();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(self.class_wf(header, c as int));
            let tracked rest = self.carved.borrow_mut().tracked_remove(c as int);
            let ghost len = rest.bytes().len();
            lemma_carve_step(at as int, len as int, size as int);
            let tracked (extent, left) = rest.split(size as nat);
            lemma_sizes_rise(c as int);
            lemma_carve_unit(at as int, len as int, size as int);
            assert(extent_of(extent, at, c as int, header.id()));
        }
        #[expect(
            clippy::manual_is_multiple_of,
            reason = "Verus has no specification of `is_multiple_of`"
        )]
        let next = if (at + size) % PAGE == 0 {
            0
        } else {
            at + size
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(next == 0 <==> left.bytes().len() == 0);
            if next != 0 {
                self.carved.borrow_mut().tracked_insert(c as int, left);
            }
        }
        self.bumps[c] = next;
        header.set(bytes, field::SLAB_BUMPS + u64::from(class.0), next);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.carve_wf(header, c as int));
            self.lemma_carved(old(self), old(header), header, c as int);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(extent));
        at
    }

    /// Frees the extent of `class` at `offset`, given its token.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(extent): Tracked<Span>
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.valid(),
            extent.id() == old(header).id(),
            extent.start() == offset,
            extent.bytes().len() == size_of(class.id()),
            offset % 16 == 0,
            class.id() == SLAB_CLASSES ==> offset % PAGE == 0,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    pub(crate) fn give<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        offset: u64,
    ) {
        if class.0 == SLAB_CLASSES {
            #[cfg(verus_keep_ghost)]
            proof! {
                bytes.within(&extent);
                pages.lemma_backed(header, bytes);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            pages.give(bytes, header, PageId::at(offset));
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_stays(old(header), header);
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            self.push(bytes, header, class, offset);
            #[cfg(verus_keep_ghost)]
            proof! {
                pages.lemma_keeps(old(header), header, old(bytes), bytes);
            }
            if self.counts_it(class, offset) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(old(self).lists@));
                self.count(bytes, header, pages, class, offset);
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_tally_uncounted(
                        old(self).lists@, self.lists@, self.seen@, self.counts, self.fronts, class.id(), offset,
                    );
                }
                self.owe(bytes, header, pages, class);
            }
        }
    }

    /// Counts the extent of `class` at `offset`, just freed, on its page.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(was): Ghost<Seq<Seq<u64>>>
        requires
            old(self).laid(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            old(self).counts.wf(),
            tallied(was, old(self).seen@, old(self).counts, old(self).fronts),
            with(old(self).lists@, was, class.id(), offset),
            all(old(self).seen@, class.id()),
            slot(class.id(), offset),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    fn count<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        offset: u64,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pushed = *self;
            let ghost c = class.id();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(was), Ghost(self.lists@));
        let added = self.note(class, offset);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_recounted(&pushed, header);
            lemma_page_divides(c);
        }
        if matches!(added, Added::Joined | Added::Began)
            && self
                .counts
                .whole(offset, class.0, class.per(), class.front())
        {
            self.release(bytes, header, pages, class, offset);
        }
    }

    /// Counts the extent of `class` at `offset`, which its list now holds, on its page, and
    /// answers what the count did: after `Full`, the class is no longer counted in full.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(was): Ghost<Seq<Seq<u64>>>, Ghost(now): Ghost<Seq<Seq<u64>>>
        requires
            class.slab(),
            old(self).counts.wf(),
            tallied(was, old(self).seen@, old(self).counts, old(self).fronts),
            was.len() == SLAB_CLASSES,
            with(now, was, class.id(), offset),
            all(old(self).seen@, class.id()),
            slot(class.id(), offset),
        ensures
            final(self).counts.wf(),
            tallied(now, final(self).seen@, final(self).counts, final(self).fronts),
            final(self).same_but_counts(old(self)),
            r == Added::Joined || r == Added::Began ==> final(self).seen == old(self).seen,
            r != Added::Full ==> all(final(self).seen@, class.id()),
            r == Added::Full ==> !all(final(self).seen@, class.id()),
    ))]
    fn note(&mut self, class: Class, offset: u64) -> Added {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost c = class.id();
        }
        let added = self.counts.add(offset, class.0);
        match added {
            Added::Displaced(other) => self.uncount(other),
            Added::Full => self.uncount(class.0),
            Added::Joined | Added::Began | Added::Untracked => {}
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            match added {
                Added::Displaced(other) => {
                    if other < SLAB_CLASSES {
                        lemma_tally_less(was, before.seen@, before.counts, self.fronts, other as int);
                    }
                    lemma_tally_given(was, now, self.seen@, before.counts, self.counts, self.fronts, c, offset, added);
                }
                Added::Full => {
                    assert(self.counts.entry(page_of(offset)) == before.counts.entry(page_of(offset)));
                    lemma_tally_same(was, before.seen@, before.counts, self.counts, self.fronts);
                    lemma_tally_less(was, before.seen@, self.counts, self.fronts, c);
                    lemma_tally_uncounted(was, now, self.seen@, self.counts, self.fronts, c, offset);
                }
                Added::Untracked => {
                    lemma_tally_same(was, self.seen@, before.counts, self.counts, self.fronts);
                    lemma_tally_uncounted(was, now, self.seen@, self.counts, self.fronts, c, offset);
                }
                Added::Joined | Added::Began => {
                    lemma_tally_given(was, now, self.seen@, before.counts, self.counts, self.fronts, c, offset, added);
                }
            }
        }
        added
    }

    /// Notes an extent freed to `class` that the counts do not count, and counts the class in
    /// full once enough of them were: see [`ADOPT_AFTER`].
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "Verus proves the index in bounds and the tally below its bound"
    )]
    fn owe<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        let c = usize::from(class.0);
        #[cfg(verus_keep_ghost)]
        proof! {
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        match self.seen[c] {
            Seen::All => {}
            Seen::Some => {
                let owed = self.owed[c];
                if owed < ADOPT_AFTER {
                    self.owed[c] = owed + 1;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_recounted(old(self), header);
                    }
                } else {
                    self.owed[c] = 0;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        self.lemma_recounted(old(self), header);
                    }
                    self.adopt(bytes, header, pages, class);
                }
            }
        }
    }

    /// Counts `class`'s free list in full, from nothing: marks the class's pages with front
    /// bytes, counts every extent on the list, and gives `pages` the pages found whole.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            old(bytes).serves(old(header).id()),
            class.slab(),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    #[cold]
    #[inline(never)]
    fn adopt<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
            let ghost c = class.id();
            let ghost none = self.lists@.update(c, Seq::<u64>::empty());
        }
        self.counts.wipe(class.0);
        self.seen[usize::from(class.0)] = Seen::All;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.seen@ == start.seen@.update(c, Seen::All));
            lemma_tally_adopted(start.lists@, start.seen@, start.counts, self.counts, self.fronts, c);
            self.lemma_recounted(&start, header);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(none));
        self.mark(bytes, header, class);
        let whole = self.recount(bytes, header, class);
        let size = class.bytes();
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class.slab(),
                self.wf(header),
                pages.wf(header, bytes),
                bytes.kept(old(bytes)),
                header.wf(),
                header.id() == old(header).id(),
                header.area() == old(header).area(),
                forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] header.value(f) == old(header).value(f),
                pages.spare() >= old(pages).spare(),
                size == size_of(class.id()),
            decreases whole@.len() - j,
        ))]
        while j < whole.len() {
            let offset = whole[j];
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_page_divides(class.id());
            }
            if self.counts_it(class, offset)
                && self.counts.whole(offset, class.0, PAGE / size, PAGE % size)
            {
                self.release(bytes, header, pages, class, offset);
            }
            j += 1;
        }
    }

    /// Marks the pages on `class`'s list of pages with front bytes as on it.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(lists): Ghost<Seq<Seq<u64>>>
        requires
            old(self).laid(header),
            bytes.serves(header.id()),
            class.slab(),
            old(self).counts.wf(),
            tallied(lists, old(self).seen@, old(self).counts, old(self).fronts),
        ensures
            final(self).laid(header),
            final(self).counts.wf(),
            tallied(lists, final(self).seen@, final(self).counts, final(self).fronts),
            final(self).same_but_counts(old(self)),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn mark<M: Memory>(&mut self, bytes: &Bytes<M>, header: &Header, class: Class) {
        let fronted = self.fronts.walk(bytes, header, class);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class.slab(),
                self.counts.wf(),
                tallied(lists, self.seen@, self.counts, self.fronts),
                self.same_but_counts(old(self)),
                old(self).laid(header),
                forall|p: u64| fronted@.contains(p) ==> #[trigger] self.fronts.holds(class.id(), p),
            decreases fronted@.len() - i,
        ))]
        while i < fronted.len() {
            let page = fronted[i];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *self;
                assert(fronted@.contains(fronted@[i as int]));
                self.fronts.lemma_held(header, class.id(), page);
            }
            let fronting = self.counts.front(page, class.0);
            if let Fronting::Displaced(other) = fronting {
                self.uncount(other);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Fronting::Displaced(other) = fronting {
                    if other < SLAB_CLASSES {
                        lemma_tally_less(lists, before.seen@, before.counts, before.fronts, other as int);
                    }
                }
                lemma_tally_fronted(
                    lists, self.seen@, before.counts, self.counts, self.fronts, self.fronts, class.id(), page, fronting,
                );
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_recounted(old(self), header);
        }
    }

    /// Counts every extent on `class`'s free list, of which the counts count none, and answers
    /// the extents whose pages the counts then found whole. Stops, with the class not counted
    /// in full, if a page cannot count more.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).laid(header),
            bytes.serves(header.id()),
            class.slab(),
            old(self).counts.wf(),
            tallied(
                old(self).lists@.update(class.id(), Seq::<u64>::empty()),
                old(self).seen@,
                old(self).counts,
                old(self).fronts,
            ),
        ensures
            final(self).wf(header),
            final(self).same_but_counts(old(self)),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proofs read the header")
    )]
    fn recount<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        class: Class,
    ) -> alloc::vec::Vec<u64> {
        let mut whole = alloc::vec::Vec::new();
        let size = class.bytes();
        let mut at = self.heads[usize::from(class.0)];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = class.id();
            let ghost list = self.lists@[c];
            let ghost mut i: int = 0;
            self.lemma_first(header, c);
            assert(list.take(0) =~= Seq::<u64>::empty());
            lemma_page_divides(c);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                class.slab(),
                c == class.id(),
                size == size_of(c),
                0 < size <= PAGE,
                old(self).laid(header),
                bytes.serves(header.id()),
                list == old(self).lists@[c],
                0 <= i <= list.len(),
                at == (if i < list.len() { list[i] } else { 0 }),
                i < list.len() ==> at != 0,
                self.counts.wf(),
                self.same_but_counts(old(self)),
                tallied(old(self).lists@.update(c, list.take(i)), self.seen@, self.counts, self.fronts),
            decreases list.len() - i,
        ))]
        while at != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost was = old(self).lists@.update(c, list.take(i));
                let ghost now = old(self).lists@.update(c, list.take(i + 1));
                old(self).lemma_walked(header, c, i);
                let tracked t = self.free.borrow().tracked_borrow((c, at));
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(t));
            let next = bytes.read_u64(at);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_sizes_rise(c);
                assert(t.at(at as int, 8) =~= t.bytes().take(8));
                assert(next == next_of(list, i));
            }
            if self.counts_it(class, at) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(was), Ghost(now));
                let added = self.note(class, at);
                match added {
                    Added::Full => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            lemma_tally_relisted(now, old(self).lists@, self.seen@, self.counts, self.fronts, c);
                            self.lemma_recounted(old(self), header);
                        }
                        return whole;
                    }
                    Added::Joined | Added::Began => {
                        if self.counts.whole(at, class.0, PAGE / size, PAGE % size) {
                            whole.push(at);
                        }
                    }
                    Added::Displaced(_) | Added::Untracked => {}
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_tally_uncounted(was, now, self.seen@, self.counts, self.fronts, c, at);
                }
            }
            at = next;
            #[cfg(verus_keep_ghost)]
            proof! {
                i = i + 1;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(list.take(i) =~= list);
            assert(old(self).lists@.update(c, list) =~= old(self).lists@);
            self.lemma_recounted(old(self), header);
        }
        whole
    }

    /// Gives `pages` the page holding `offset`, a page of `class` every extent of which is
    /// free: takes the extents out of the class's free list, and the page out of the class's
    /// list for its front bytes if it has any.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            all(old(self).seen@, class.id()),
            tracked(offset),
            old(self).counts.class(page_of(offset)) == class.id(),
            old(self).counts.count(page_of(offset)) == per_of(class.id()),
            front_of(class.id()) != 0 ==> old(self).counts.fronted(page_of(offset)),
        ensures
            final(bytes).kept(old(bytes)),
            final(self).wf(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).id() == old(header).id(),
            final(header).area() == old(header).area(),
            forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] final(header).value(f) == old(header).value(f),
            final(pages).spare() >= old(pages).spare(),
    ))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "Verus proves the extents within their page"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the extents taken out are the page's"
    )]
    #[cold]
    #[inline(never)]
    fn release<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        offset: u64,
    ) {
        let size = class.bytes();
        let front = PAGE % size;
        let per = PAGE / size;
        let base = offset - offset % PAGE;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start = *self;
            let ghost c = class.id();
            let ghost p = page_of(offset);
            lemma_page_divides(c);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(offset as int, PAGE as int);
            assert(base == p * PAGE) by (nonlinear_arith)
                requires
                    offset == PAGE as int * p + offset as int % PAGE as int,
                    base == offset - offset as int % PAGE as int,
            ;
            lemma_tally_whole(self.lists@, self.seen@, self.counts, self.fronts, c, p);
            assert(per_of(c) >= 1) by (nonlinear_arith)
                requires
                    0 < size_of(c) <= PAGE,
                    per_of(c) == PAGE as int / size_of(c) as int,
            ;
            lemma_slot_at(c, p, 0);
            assert(self.listed(c, slot_at(c, p, 0) as u64));
            pages.lemma_keeps(old(header), old(header), old(bytes), old(bytes));
        }
        let mut at = base + front;
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(first)))]
        let _first = self.unlink(bytes, header, class, at);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            pages.lemma_keeps(old(header), header, old(bytes), bytes);
            let tracked mut extents = first;
            assert forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
                && page_of(o) == p && index_of(c, o) < 1)) by {
                assert(self.listed(c, o) == (start.listed(c, o) && o != at));
                if slot(c, o) && page_of(o) == p {
                    lemma_slot_index(c, o);
                }
            }
        }
        let mut k: u64 = 1;
        at += size;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= k <= per,
                per == per_of(c),
                size == size_of(c),
                front == front_of(c),
                c == class.id(),
                class.slab(),
                p == page_of(offset),
                0 <= p < 0x1_0000_0000,
                base == p * PAGE,
                at == slot_at(c, p, k as int),
                self.laid(header),
                pages.wf(header, bytes),
                bytes.kept(old(bytes)),
                bytes.serves(header.id()),
                header.same_but(old(header), field::SLAB_HEADS + c),
                self.seen == start.seen,
                self.counts == start.counts,
                self.fronts == start.fronts,
                self.lists@.len() == SLAB_CLASSES,
                forall|j: int| 0 <= j < SLAB_CLASSES && j != c ==> #[trigger] self.lists@[j] == start.lists@[j],
                forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
                    && page_of(o) == p && index_of(c, o) < k)),
                forall|j: int| 0 <= j < per_of(c) ==> start.lists@[c].contains(#[trigger] slot_at(c, p, j) as u64),
                extents.id() == header.id(),
                extents.start() == base + front,
                extents.bytes().len() == k * size,
            decreases per - k,
        ))]
        while k < per {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost head = *header;
                let ghost held = *bytes;
                let ghost lists = self.lists@;
                lemma_slot_at(c, p, k as int);
                assert(start.lists@[c].contains(slot_at(c, p, k as int) as u64));
                assert(self.listed(c, at));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(extent)))]
            let _next = self.unlink(bytes, header, class, at);
            #[cfg(verus_keep_ghost)]
            proof! {
                pages.lemma_keeps(&head, header, &held, bytes);
                assert(extents.end() == at) by (nonlinear_arith)
                    requires
                        extents.end() == base + front + k * size,
                        at == p * PAGE + front + k * size,
                        base == p * PAGE,
                ;
                extents = extents.join(extent);
                assert((k + 1) * size == k * size + size) by (nonlinear_arith);
                assert forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
                    && page_of(o) == p && index_of(c, o) < k + 1)) by {
                    assert(self.listed(c, o) == (lists[c].contains(o) && o != at));
                    if slot(c, o) && page_of(o) == p {
                        lemma_slot_index(c, o);
                    }
                }
            }
            k += 1;
            at += size;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost emptied = *self;
        }
        self.counts.clear(offset);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.lemma_recounted(&emptied, header);
            let ghost mid = *header;
            assert(k * size + front == PAGE) by (nonlinear_arith)
                requires
                    k == PAGE / size,
                    front == PAGE % size,
                    size > 0,
            ;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(p, PAGE as int);
            assert forall|o: u64| #[trigger] self.lists@[c].contains(o) == (start.lists@[c].contains(o) && !(slot(c, o)
                && page_of(o) == p)) by {
                if slot(c, o) && page_of(o) == p {
                    lemma_slot_index(c, o);
                }
            }
        }
        if front == 0 {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extents));
            self.give_page(bytes, header, pages, base);
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extents));
            self.give_fronted(bytes, header, pages, class, base);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_tally_gone(
                start.lists@, self.lists@, self.seen@, start.counts, self.counts, start.fronts, self.fronts, c, p,
            );
            assert forall|f: int| field::NODES <= f < field::SLAB_HEADS implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(mid.value(f) == old(header).value(f));
            }
        }
    }

    /// Puts the extent of `class` at `offset` first on the class's free list.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(extent): Tracked<Span>
        requires
            old(self).laid(old(header)),
            old(bytes).serves(old(header).id()),
            class.slab(),
            extent.id() == old(header).id(),
            extent.start() == offset,
            extent.bytes().len() == size_of(class.id()),
            offset % 16 == 0,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).laid(final(header)),
            final(header).same_but(old(header), field::SLAB_HEADS + class.id()),
            final(self).fronts == old(self).fronts,
            final(self).seen == old(self).seen,
            final(self).counts == old(self).counts,
            with(final(self).lists@, old(self).lists@, class.id(), offset),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn push<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        class: Class,
        offset: u64,
    ) {
        let c = usize::from(class.0);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut extent = extent;
            let ghost lists = self.lists@;
            let ghost list = lists[c as int];
            let ghost before = *header;
            assert(self.class_wf(header, c as int));
            header.apart(&mut extent);
            if list.contains(offset) {
                let j = choose|j: int| 0 <= j < list.len() && list[j] == offset;
                assert(self.entry_wf(header.id(), c as int, list, j));
                assert(self.free@.contains_key((c as int, offset)));
                assert(self.free@[(c as int, offset)].id() == header.id());
                extent.disjoint(self.free.borrow().tracked_borrow((c as int, offset)));
            }
            let ghost was = extent.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut extent));
        bytes.write_u64(offset, self.heads[c]);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_u64();
            let data = u64_bytes(self.heads[c as int]);
            assert(data.len() == 8);
            lemma_written_inside(was, 0, data);
            assert(extent.bytes().take(8) =~= extent.bytes().subrange(0, 8));
            assert(link(extent) == self.heads[c as int]);
            lemma_sizes_rise(c as int);
        }
        let head = self.heads[c];
        if head != 0 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost start = *self;
                assert(list.len() > 0 && list[0] == head);
                assert(self.entry_wf(header.id(), c as int, list, 0));
                let tracked mut first = self.free.borrow_mut().tracked_remove((c as int, head));
                let ghost first_was = first.bytes();
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut first));
            bytes.write_u64(head + 8, offset);
            #[cfg(verus_keep_ghost)]
            proof! {
                let data = u64_bytes(offset);
                assert(data.len() == 8);
                lemma_written_inside(first_was, 8, data);
                assert(first.bytes().take(8) =~= first_was.take(8));
                assert(back(first) == offset);
                self.free.borrow_mut().tracked_insert((c as int, head), first);
                assert(self.free@ =~= start.free@.insert((c as int, head), first));
                self.lemma_rebacked(&start, header, c as int);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost linked = *self;
            self.free.borrow_mut().tracked_insert((c as int, offset), extent);
            self.lists@ = lists.update(c as int, seq![offset] + list);
        }
        self.heads[c] = offset;
        header.set(bytes, field::SLAB_HEADS + u64::from(class.0), offset);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_pushed(&linked, &before, header, c as int, offset);
            let l = self.lists@[c as int];
            assert forall|o: u64| #[trigger] l.contains(o) == (list.contains(o) || o == offset) by {
                if l.contains(o) && o != offset {
                    let j = choose|j: int| 0 <= j < l.len() && l[j] == o;
                    assert(list[j - 1] == o);
                }
                if list.contains(o) {
                    let j = choose|j: int| 0 <= j < list.len() && list[j] == o;
                    assert(l[j + 1] == o);
                }
                assert(l[0] == offset);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Slabs {
    /// Class `c`'s first free extent is the first of its list.
    proof fn lemma_first(&self, header: &Header, c: int)
        requires
            self.laid(header),
            0 <= c < SLAB_CLASSES,
        ensures
            self.heads[c] == (if self.lists@[c].len() > 0 { self.lists@[c][0] } else { 0 }),
            self.lists@[c].len() > 0 ==> self.lists@[c][0] != 0,
    {
        assert(self.class_wf(header, c));
        if self.lists@[c].len() > 0 {
            assert(self.entry_wf(header.id(), c, self.lists@[c], 0));
        }
    }

    /// Entry `i` of class `c`'s list is a free extent, and the list up to it is the list
    /// before it with the entry, which was not there, put on.
    proof fn lemma_walked(&self, header: &Header, c: int, i: int)
        requires
            self.laid(header),
            0 <= c < SLAB_CLASSES,
            0 <= i < self.lists@[c].len(),
        ensures
            self.entry_wf(header.id(), c, self.lists@[c], i),
            with(
                self.lists@.update(c, self.lists@[c].take(i + 1)),
                self.lists@.update(c, self.lists@[c].take(i)),
                c,
                self.lists@[c][i],
            ),
            i + 1 < self.lists@[c].len() ==> self.lists@[c][i + 1] != 0,
    {
        let list = self.lists@[c];
        assert(self.class_wf(header, c));
        assert(self.entry_wf(header.id(), c, list, i));
        if i + 1 < list.len() {
            assert(self.entry_wf(header.id(), c, list, i + 1));
        }
        let (a, b) = (list.take(i), list.take(i + 1));
        assert(b =~= a.push(list[i]));
        assert forall|o: u64| #[trigger] b.contains(o) == (a.contains(o) || o == list[i]) by {
            if a.contains(o) {
                let j = choose|j: int| 0 <= j < a.len() && a[j] == o;
                assert(b[j] == o);
            }
            assert(b[i] == list[i]);
        }
        if a.contains(list[i]) {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == list[i];
            assert(list[j] == list[i]);
        }
    }

    /// Slabs that differ from laid out ones in their counts alone are laid out.
    proof fn lemma_recounted(&self, was: &Slabs, header: &Header)
        requires
            was.laid(header),
            self.heads == was.heads,
            self.bumps == was.bumps,
            self.lists@ == was.lists@,
            self.free@ == was.free@,
            self.carved@ == was.carved@,
            self.fronts == was.fronts,
        ensures
            self.laid(header),
    {
        self.lemma_same_classes(was, header);
    }

    /// Slabs whose classes are as in `was` are well formed in their classes as `was` is.
    proof fn lemma_same_classes(&self, was: &Slabs, header: &Header)
        requires
            forall|k: int| 0 <= k < SLAB_CLASSES ==> #[trigger] was.class_wf(header, k),
            self.heads == was.heads,
            self.bumps == was.bumps,
            self.lists@ == was.lists@,
            self.free@ == was.free@,
            self.carved@ == was.carved@,
        ensures
            forall|k: int| 0 <= k < SLAB_CLASSES ==> #[trigger] self.class_wf(header, k),
    {
        assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(header, k) by {
            assert(was.class_wf(header, k));
            let l = self.lists@[k];
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(was.entry_wf(header.id(), k, l, i));
            }
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// The slabs of a memory opened with nothing saved, read from the header and the free
    /// lists, taking from `claims` the token of every free extent and of the rest of every page
    /// being carved. `None` when a list names an extent twice, the header, or bytes held
    /// elsewhere, or a class carves from where its extents do not fit.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            checking(header, bytes, old(claims)),
        ensures
            final(claims).grew(old(claims)),
            r matches Some(slabs) ==> slabs.wf(header),
    ))]
    pub(crate) fn check<M: Memory>(
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
    ) -> Option<Self> {
        let mut slabs = Self::empty(Fronts::unread(), Seen::Some);
        let mut c: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= SLAB_CLASSES,
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                slabs.lists@.len() == SLAB_CLASSES,
                slabs.counts.wf(),
                forall|p: int| #[trigger] slabs.counts.entry(p) == 0,
                slabs.seen@ == Seq::new(SLAB_CLASSES as nat, |_c: int| Seen::Some),
                forall|k: int| 0 <= k < c ==> #[trigger] slabs.class_wf(header, k),
                forall|key: (int, u64)| #[trigger] slabs.free@.contains_key(key) ==> 0 <= key.0 < c,
                forall|k: int| #[trigger] slabs.carved@.contains_key(k) ==> 0 <= k < c,
            decreases SLAB_CLASSES - c,
        ))]
        while c < SLAB_CLASSES {
            if !slabs.check_class(bytes, header, claims, Class(c)) {
                return None;
            }
            c += 1;
        }
        match Fronts::check(bytes, header, claims) {
            Some(fronts) => {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost was = slabs;
                }
                slabs.fronts = fronts;
                #[cfg(verus_keep_ghost)]
                proof! {
                    slabs.lemma_same_classes(&was, header);
                    lemma_tally_none(slabs.lists@, slabs.seen@, slabs.counts, slabs.fronts);
                }
                Some(slabs)
            }
            None => None,
        }
    }

    /// Reads class `class`'s free list and carved page into the slabs, which hold nothing of it
    /// yet; false when they are not as [`Self::check`] needs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.slab(),
            checking(header, bytes, old(claims)),
            old(self).lists@.len() == SLAB_CLASSES,
            forall|k: int| 0 <= k < class.id() ==> #[trigger] old(self).class_wf(header, k),
            forall|key: (int, u64)| #[trigger] old(self).free@.contains_key(key) ==> 0 <= key.0 < class.id(),
            forall|k: int| #[trigger] old(self).carved@.contains_key(k) ==> 0 <= k < class.id(),
        ensures
            final(claims).grew(old(claims)),
            final(self).lists@.len() == SLAB_CLASSES,
            final(self).counts == old(self).counts,
            final(self).seen == old(self).seen,
            r ==> forall|k: int| 0 <= k <= class.id() ==> #[trigger] final(self).class_wf(header, k),
            forall|key: (int, u64)| #[trigger] final(self).free@.contains_key(key) ==> 0 <= key.0 <= class.id(),
            forall|k: int| #[trigger] final(self).carved@.contains_key(k) ==> 0 <= k <= class.id(),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    fn check_class<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        class: Class,
    ) -> bool {
        let c = class.0;
        let head = header.get(bytes, field::SLAB_HEADS + u64::from(c));
        let bump = header.get(bytes, field::SLAB_BUMPS + u64::from(c));
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        let listed = self.check_list(bytes, header, claims, class, head);
        if !listed {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost listed_state = *self;
        }
        let carved = self.check_carve(bytes, header, claims, class, bump);
        if !carved {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost carved_state = *self;
        }
        self.heads[usize::from(c)] = head;
        self.bumps[usize::from(c)] = bump;
        #[cfg(verus_keep_ghost)]
        proof! {
            let ci = c as int;
            assert forall|k: int| #![trigger self.lists@[k]] 0 <= k < ci implies {
                &&& self.heads[k] == before.heads[k]
                &&& self.bumps[k] == before.bumps[k]
                &&& self.lists@[k] == before.lists@[k]
                &&& self.carved@.contains_key(k) == before.carved@.contains_key(k)
                &&& self.carved@.contains_key(k) ==> self.carved@[k] == before.carved@[k]
            } by {
                assert(self.heads[k] == carved_state.heads[k]);
                assert(carved_state.heads[k] == listed_state.heads[k]);
                assert(listed_state.heads[k] == before.heads[k]);
                assert(listed_state.lists@[k] == before.lists@[k]);
                assert(carved_state.carved@.contains_key(k) == listed_state.carved@.contains_key(k));
            }
            assert forall|key: (int, u64)| 0 <= key.0 < ci implies {
                &&& #[trigger] self.free@.contains_key(key) == before.free@.contains_key(key)
                &&& self.free@.contains_key(key) ==> self.free@[key] == before.free@[key]
            } by {
                assert(listed_state.free@.contains_key(key) == before.free@.contains_key(key));
            }
            assert(self.lists@.len() == before.lists@.len());
            assert(self.same_below(&before, ci));
            self.lemma_below(&before, header, c as int);
            assert(self.class_wf(header, c as int)) by {
                let l = self.lists@[c as int];
                assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), c as int, l, i) by {
                }
            }
        }
        true
    }

    /// Reads class `class`'s free list, from `head`, into the slabs, taking each extent's token
    /// from `claims`; false when it names bytes held elsewhere or the header, or does not end.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.slab(),
            checking(header, bytes, old(claims)),
            old(self).lists@.len() == SLAB_CLASSES,
            forall|key: (int, u64)| #[trigger] old(self).free@.contains_key(key) ==> 0 <= key.0 < class.id(),
        ensures
            final(claims).grew(old(claims)),
            final(self).counts == old(self).counts,
            final(self).seen == old(self).seen,
            final(self).same_below(old(self), class.id()),
            final(self).heads == old(self).heads,
            final(self).bumps == old(self).bumps,
            final(self).carved == old(self).carved,
            forall|key: (int, u64)| #[trigger] final(self).free@.contains_key(key) ==> 0 <= key.0 <= class.id(),
            r ==> {
                let l = final(self).lists@[class.id()];
                &&& l.no_duplicates()
                &&& head == (if l.len() > 0 { l[0] } else { 0 })
                &&& forall|i: int| #![trigger l[i]] 0 <= i < l.len() ==> final(self).entry_wf(header.id(), class.id(), l, i)
                &&& backs(l, final(self).free@, class.id())
            },
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the lists and their tokens are ghost: only the proofs read the header and write them"
        )
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn check_list<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        class: Class,
        head: u64,
    ) -> bool {
        let size = class.bytes();
        let limit = bytes.len() / UNIT;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost ci = class.0 as int;
            let ghost mut list: Seq<u64> = Seq::empty();
            reveal(walked);
            assert(backs(list, self.free@, ci)) by {
                reveal(backs);
            }
        }
        let mut next = head;
        let mut prior: u64 = 0;
        let mut steps: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ci == class.id(),
                size == size_of(ci),
                0 <= ci < SLAB_CLASSES,
                header.wf(),
                bytes.serves(header.id()),
                claims.grew(old(claims)),
                claims.id() == header.id(),
                claims.len() == bytes.backed(),
                self.lists@ == old(self).lists@,
                self.heads == old(self).heads,
                self.bumps == old(self).bumps,
                self.carved == old(self).carved,
                forall|key: (int, u64)| 0 <= key.0 < ci ==> {
                    &&& #[trigger] self.free@.contains_key(key) == old(self).free@.contains_key(key)
                    &&& self.free@.contains_key(key) ==> self.free@[key] == old(self).free@[key]
                },
                forall|key: (int, u64)| #[trigger] self.free@.contains_key(key) ==> 0 <= key.0 <= ci,
                steps <= limit,
                list.len() == steps,
                steps == 0 ==> next == head,
                steps > 0 ==> list[0] == head,
                steps > 0 ==> link(self.free@[(ci, list[steps - 1])]) == next,
                steps > 0 ==> list[steps - 1] == prior,
                walked(list, self.free@, *claims, header.id(), ci),
            decreases limit - steps,
        ))]
        while next != 0 {
            if steps == limit || next < PAGE || next % 16 != 0 {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = *claims;
                lemma_page_divides(ci);
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
            let claimed = claims.claim(next, size);
            if !claimed {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&span));
            let after = bytes.read_u64(next);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_sizes_rise(ci);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&span));
            let behind = bytes.read_u64(next + 8);
            if steps > 0 && behind != prior {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(span.at(next as int + 8, 8) =~= span.bytes().subrange(8, 16));
                assert(span.at(next as int, 8) =~= span.bytes().take(8));
                assert(next / 16 < (next + size) / 16);
                assert(claims.taken(next as int / 16) && !before.taken(next as int / 16));
                lemma_walk(list, self.free@, before, *claims, header.id(), ci, next, span);
                list = list.push(next);
                self.free.borrow_mut().tracked_insert((ci, next), span);
            }
            prior = next;
            next = after;
            steps += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(walked);
            self.lists = Ghost(self.lists@.update(ci, list));
            let l = self.lists@[ci];
            assert(l == list);
            assert forall|i: int| #![trigger l[i]] 0 <= i < l.len() implies self.entry_wf(header.id(), ci, l, i) by {
            }
        }
        true
    }

    /// Reads where class `class` carves, `bump`, into the slabs, taking the token of the rest of
    /// its page from `claims`; false when the class's extents do not fit what is left of the page
    /// or its bytes are held elsewhere or are the header.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            class.slab(),
            checking(header, bytes, old(claims)),
            forall|k: int| #[trigger] old(self).carved@.contains_key(k) ==> 0 <= k < class.id(),
        ensures
            final(claims).grew(old(claims)),
            final(self).counts == old(self).counts,
            final(self).seen == old(self).seen,
            final(self).heads == old(self).heads,
            final(self).bumps == old(self).bumps,
            final(self).lists == old(self).lists,
            final(self).free == old(self).free,
            forall|k: int| k != class.id() ==> {
                &&& #[trigger] final(self).carved@.contains_key(k) == old(self).carved@.contains_key(k)
                &&& final(self).carved@.contains_key(k) ==> final(self).carved@[k] == old(self).carved@[k]
            },
            r ==> {
                &&& (bump == 0 <==> !final(self).carved@.contains_key(class.id()))
                &&& bump != 0 ==> {
                    let rest = final(self).carved@[class.id()];
                    &&& rest.id() == header.id()
                    &&& rest.start() == bump
                    &&& rest.bytes().len() > 0
                    &&& rest.bytes().len() % size_of(class.id()) == 0
                    &&& rest.bytes().len() <= PAGE
                    &&& rest.end() % (PAGE as nat) == 0
                    &&& rest.end() <= u64::MAX
                    &&& bump >= PAGE
                }
            },
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the carved pages' tokens are ghost: only the proofs read the header and write them"
        )
    )]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no specification of `is_multiple_of`"
    )]
    fn check_carve<M: Memory>(
        &mut self,
        bytes: &Bytes<M>,
        header: &Header,
        claims: &mut Claims,
        class: Class,
        bump: u64,
    ) -> bool {
        if bump == 0 {
            return true;
        }
        let rest = PAGE - bump % PAGE;
        if bump < PAGE || rest % class.bytes() != 0 {
            return false;
        }
        let len = bytes.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let claimed = claims.claim(bump, rest);
        #[cfg(verus_keep_ghost)]
        proof! {
            if claimed {
                assert((bump + rest) % 4096 == 0) by (nonlinear_arith)
                    requires rest == 4096 - bump % 4096;
                assert(bump + rest <= len);
                self.carved.borrow_mut().tracked_insert(class.id(), span);
            }
        }
        claimed
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// The slabs of a store being reopened, given what the store saved of them: their heads and
    /// bumps are read back from the header.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(saved): Tracked<Slabs>
        requires
            saved.wf(header),
            bytes.serves(header.id()),
        ensures
            r.wf(header),
    ))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Verus proves every index in bounds"
    )]
    pub(crate) fn reopen<M: Memory>(bytes: &Bytes<M>, header: &Header) -> Self {
        let mut heads = [0; 14];
        let mut bumps = [0; 14];
        let mut c: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= SLAB_CLASSES,
                saved.laid(header),
                bytes.serves(header.id()),
                forall|k: int| 0 <= k < c ==> #[trigger] heads[k] == saved.heads[k] && bumps[k] == saved.bumps[k],
            decreases SLAB_CLASSES - c,
        ))]
        while c < SLAB_CLASSES {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(saved.class_wf(header, c as int));
            }
            heads[usize::from(c)] = header.get(bytes, field::SLAB_HEADS + u64::from(c));
            bumps[usize::from(c)] = header.get(bytes, field::SLAB_BUMPS + u64::from(c));
            c += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = saved;
            let tracked Slabs { lists: Ghost(lists), free: Tracked(free), carved: Tracked(carved), fronts: saved_fronts, .. } = saved;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(saved_fronts)))]
        let fronts = Fronts::reopen(header);
        #[cfg(verus_keep_ghost_body)]
        proof_with! {lists: Ghost(lists), free: Tracked(free), carved: Tracked(carved)}
        let r = Self {
            heads,
            bumps,
            counts: Counts::new(),
            seen: [Seen::Some; 14],
            owed: [0; 14],
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            lists: erased!(Ghost),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            free: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            carved: erased!(Tracked),
            fronts,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] r.class_wf(header, k) by {
                assert(s0.class_wf(header, k));
                assert(r.heads[k] == s0.heads[k]);
                assert(r.bumps[k] == s0.bumps[k]);
                assert(r.lists@ == s0.lists@);
                assert(r.free@ == s0.free@);
                assert(r.carved@ == s0.carved@);
                let l = r.lists@[k];
                assert forall|i: int| 0 <= i < l.len() implies #[trigger] r.entry_wf(header.id(), k, l, i) by {
                    assert(s0.entry_wf(header.id(), k, l, i));
                }
            }
            lemma_tally_none(r.lists@, r.seen@, r.counts, r.fronts);
        }
        r
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// `header` is `before` but for the pages' fields and class `c`'s first free extent and page.
pub(crate) open spec fn swept_but(header: &Header, before: &Header, c: int) -> bool {
    &&& header.wf()
    &&& header.id() == before.id()
    &&& header.area() == before.area()
    &&& forall|f: int| 3 <= f < FIELDS && f != field::SLAB_HEADS + c && f != field::SLAB_PAGES + c
        ==> #[trigger] header.value(f) == before.value(f)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slabs {
    /// Gives `pages` the page at `at` of `class`, a class with front bytes, given the token of
    /// the rest of the page, its extents: takes the page out of the class's list for its front.
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(50))]
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(extents): Tracked<Span>
        requires
            old(self).laid(old(header)),
            old(pages).wf(old(header), old(bytes)),
            class.slab(),
            old(self).fronts.holds(class.id(), at),
            extents.id() == old(header).id(),
            extents.start() == at + front_of(class.id()),
            extents.bytes().len() + front_of(class.id()) == PAGE,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).laid(final(header)),
            final(pages).wf(final(header), final(bytes)),
            swept_but(final(header), old(header), class.id()),
            final(pages).spare() >= old(pages).spare(),
            forall|p: u64| #[trigger] final(self).fronts.holds(class.id(), p)
                == (old(self).fronts.holds(class.id(), p) && p != at),
            forall|k: int, q: u64| k != class.id() ==> #[trigger] final(self).fronts.holds(k, q) == old(self).fronts.holds(k, q),
            final(self).lists@ == old(self).lists@,
            final(self).seen == old(self).seen,
            final(self).counts == old(self).counts,
    ))]
    fn give_fronted<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        class: Class,
        at: u64,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost was = *self;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(edge)))]
        let _after = self.fronts.unlink(bytes, header, class, at);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            self.fronts.lemma_others_hold(&was.fronts, class.id());
            pages.lemma_keeps(old(header), header, old(bytes), bytes);
            assert forall|k: int| 0 <= k < SLAB_CLASSES implies #[trigger] self.class_wf(old(header), k) by {
                assert(was.class_wf(old(header), k));
            }
            self.lemma_classes(old(header), header);
            let tracked page = edge.join(extents);
            let ghost mid = *header;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(page));
        self.give_page(bytes, header, pages, at);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|f: int| 3 <= f < FIELDS && f != field::SLAB_HEADS + class.id() && f != field::SLAB_PAGES + class.id()
                implies #[trigger] header.value(f) == old(header).value(f) by {
                assert(header.value(f) == mid.value(f));
            }
        }
    }

    /// Gives `pages` the page at `at`, given its token.
    #[cfg_attr(verus_keep_ghost, verus_spec(with Tracked(page): Tracked<Span>
        requires
            old(self).laid(old(header)),
            old(pages).wf(old(header), old(bytes)),
            page.id() == old(header).id(),
            page.start() == at,
            page.bytes().len() == PAGE,
            at % PAGE == 0,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).laid(final(header)),
            final(pages).wf(final(header), final(bytes)),
            final(header).wf(),
            final(header).same_outside(old(header), 0, 3),
            final(pages).spare() >= old(pages).spare(),
            final(self).tally_as(old(self)),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            reason = "the slabs' tokens are ghost: only the proofs read them"
        )
    )]
    fn give_page<M: Memory>(
        &mut self,
        bytes: &mut Bytes<M>,
        header: &mut Header,
        pages: &mut Pages,
        at: u64,
    ) {
        #[cfg(verus_keep_ghost)]
        proof! {
            bytes.within(&page);
            pages.lemma_backed(header, bytes);
        }
        let id = PageId::at(at);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(page));
        pages.give(bytes, header, id);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_stays(old(header), header);
        }
    }
}
