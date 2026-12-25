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
#[cfg(verus_keep_ghost)]
use super::claims::Claims;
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

mod aside;
mod check;
#[cfg(verus_keep_ghost)]
pub(super) use check::{left, lemma_left_kept, unit};
mod counts;
mod fronts;
mod gather;
#[cfg(verus_keep_ghost)]
pub(super) use gather::lemma_same_fields;
mod moves;
mod tally;
mod unlink;
mod walk;
mod whole;

use counts::{Counts, Fronting, Mark, Seen};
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

/// How many extents are freed to a class the counts no longer count in full, because a page
/// could not count more or was taken by another class, before they count it again from
/// nothing.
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

/// A list with one more in front has that one and what it had.
pub(crate) proof fn lemma_prepended_has(list: Seq<u64>, o: u64)
    ensures
        forall|x: u64| #[trigger] (seq![o] + list).contains(x) == (list.contains(x) || x == o),
{
    let l = seq![o] + list;
    assert forall|x: u64| #[trigger] l.contains(x) == (list.contains(x) || x == o) by {
        if l.contains(x) && x != o {
            let j = choose|j: int| 0 <= j < l.len() && l[j] == x;
            assert(list[j - 1] == x);
        }
        if list.contains(x) {
            let j = choose|j: int| 0 <= j < list.len() && list[j] == x;
            assert(l[j + 1] == x);
        }
        assert(l[0] == o);
    }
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

/// Mark `m` of class `c` is not begun, past the last page, or at one of the class's pages with
/// front bytes.
pub(crate) open spec fn marking(fronts: Fronts, c: int, m: Mark) -> bool {
    match m {
        Mark::Unbegun => true,
        Mark::At(p) => p == 0 || fronts.holds(c, p),
    }
}

/// The first of `list`, or 0 when it is empty.
pub(crate) open spec fn first_of(list: Seq<u64>) -> u64 {
    if list.len() > 0 { list[0] } else { 0 }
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

/// What a checked open reads with: a well formed header, of the memory `bytes`, whose units
/// `claims` keeps.
pub(crate) open spec fn checking<M: Memory>(header: &Header, bytes: &Bytes<M>, claims: &Claims) -> bool {
    &&& header.wf()
    &&& bytes.serves(header.id())
    &&& claims.wf()
    &&& claims.id() == header.id()
    &&& claims.len() == bytes.backed()
}

/// The header's fields for class `c` lie in the pages minted: where its free list starts and
/// where it carves are 0 or offsets past the header's page, and its first page with front bytes
/// is 0 or the start of a page past it.
pub(crate) open spec fn fields_inside(header: &Header, c: int) -> bool {
    let end = header.value(field::MINTED as int) * PAGE;
    let (head, bump, page) = (
        header.value(field::SLAB_HEADS + c),
        header.value(field::SLAB_BUMPS + c),
        header.value(field::SLAB_PAGES + c),
    );
    &&& head == 0 || (PAGE <= head < end)
    &&& bump == 0 || (PAGE <= bump < end)
    &&& page == 0 || (PAGE <= page < end)
    &&& page % PAGE == 0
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

    /// Whether the extents of a smaller class hold `bytes`.
    #[inline]
    pub(crate) const fn exceeds(self, bytes: u64) -> bool {
        // Sizes rise with the class, so the one below decides.
        match self.0 {
            0 => false,
            class => match Self::of(class - 1) {
                Some(below) => bytes <= below.bytes(),
                None => false,
            },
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
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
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
    /// Where the count of each class's free list has got to: the first extent on it that the
    /// counts do not count yet, or 0 when they count all of it ([`Self::advance`]).
    walks: [u64; 14],
    /// The next of each class's pages with front bytes to mark on the counts as such, or 0.
    marks: [Mark; 14],
    /// How many of each class's free extents, from the head of its list, the counts count.
    #[cfg(verus_keep_ghost)]
    done: Ghost<Seq<int>>,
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
    pub(crate) open spec fn ready<M: Memory>(&self, pages: &Pages, header: &Header, bytes: &Bytes<M>) -> bool {
        &&& self.wf(header)
        &&& pages.wf(header, bytes)
        &&& pages.spare() >= 1
    }

    /// After taking an extent, the slabs and pages are well formed, the header changed in the
    /// allocator's fields alone, and at most one spare page was used.
    pub(crate) open spec fn took<M: Memory>(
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
        &&& header.named() == header_before.named()
        &&& forall|f: int| field::NODES <= f < field::SLAB_HEADS ==> #[trigger] header.value(f) == header_before.value(f)
        &&& pages.spare() + 1 >= pages_before.spare()
    }

    /// The slabs are well formed and the header changed in field `f` alone.
    /// Well formed under `header`, over its memory, for a slab class.
    spec fn serves<M: Memory>(&self, header: &Header, bytes: &Bytes<M>, class: Class) -> bool {
        &&& self.laid(header)
        &&& bytes.serves(header.id())
        &&& class.slab()
    }

    /// Handed out `extent`, at `at` of class `c`, changing header field `f` alone.
    spec fn gave<M: Memory>(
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

    /// The header's fields for class `c` lie in the pages minted: where its free list starts and
    /// where it carves are 0 or offsets past the header's page, and its first page with front
    /// bytes is 0 or the start of a page past it.
    pub(crate) proof fn lemma_class_fields<M: Memory>(tracked &self, header: &Header, tracked pages: &mut Pages, tracked bytes: &Bytes<M>, c: int)
        requires
            self.wf(header),
            old(pages).wf(header, bytes),
            0 <= c < SLAB_CLASSES,
        ensures
            final(pages).wf(header, bytes),
            final(pages).spare() == old(pages).spare(),
            final(pages).free_list() == old(pages).free_list(),
            fields_inside(header, c),
    {
        assert(self.laid(header));
        assert(self.class_wf(header, c));
        let list = self.lists@[c];
        if list.len() > 0 {
            assert(self.entry_wf(header.id(), c, list, 0));
            let tracked t = self.free.borrow().tracked_borrow((c, list[0]));
            pages.lemma_minted(header, bytes, t);
        }
        if self.bumps[c] != 0 {
            let tracked t = self.carved.borrow().tracked_borrow(c);
            pages.lemma_minted(header, bytes, t);
        }
        self.fronts.lemma_field(header, pages, bytes, c);
    }

    /// The header's fields for the first `n` classes lie in the pages minted.
    pub(crate) proof fn lemma_fields<M: Memory>(tracked &self, header: &Header, tracked pages: &mut Pages, tracked bytes: &Bytes<M>, n: int)
        requires
            self.wf(header),
            old(pages).wf(header, bytes),
            0 <= n <= SLAB_CLASSES,
        ensures
            final(pages).wf(header, bytes),
            final(pages).spare() == old(pages).spare(),
            final(pages).free_list() == old(pages).free_list(),
            forall|c: int| 0 <= c < n ==> #[trigger] fields_inside(header, c),
        decreases n,
    {
        if n > 0 {
            self.lemma_fields(header, pages, bytes, n - 1);
            self.lemma_class_fields(header, pages, bytes, n - 1);
        }
    }

    /// The slabs are laid out as the header says, and their counts agree with their lists.
    pub(crate) closed spec fn wf(&self, header: &Header) -> bool {
        &&& self.laid(header)
        &&& self.counts.wf()
        &&& tallied(self.counted(), self.seen@, self.counts, self.fronts)
        &&& self.walk_wf()
    }

    /// What the slabs read: every class's free list and where it carves, and every class's
    /// pages with front bytes.
    pub(crate) closed spec fn model(&self) -> (Seq<Seq<u64>>, Seq<u64>, Seq<Seq<u64>>) {
        (self.lists@, self.bumps@, self.fronts.lists())
    }

    /// Whether unit `u` lies in what the slabs hold: a free extent, the rest of a page a class
    /// carves, or a page's front bytes.
    pub(crate) closed spec fn holds_unit(&self, u: int) -> bool {
        ||| exists|c: int| 0 <= c < SLAB_CLASSES && #[trigger] check::region(self.lists@, self.bumps@, c, u)
        ||| self.fronts.covers(u)
    }

    /// A unit lies in what the slabs hold exactly when it lies in what their model names.
    pub(crate) proof fn lemma_holds_unit(&self, u: int)
        ensures
            self.holds_unit(u) == unit(self.model(), u),
    {
        self.fronts.lemma_covers(u);
        let m = self.model();
        assert(m.0 == self.lists@ && m.1 == self.bumps@ && m.2 == self.fronts.lists());
        if exists|c: int| 0 <= c < SLAB_CLASSES && #[trigger] check::region(self.lists@, self.bumps@, c, u) {
            let c = choose|c: int| 0 <= c < SLAB_CLASSES && #[trigger] check::region(self.lists@, self.bumps@, c, u);
            assert(check::region(m.0, m.1, c, u));
        }
        if exists|c: int| 0 <= c < SLAB_CLASSES && #[trigger] check::region(m.0, m.1, c, u) {
            let c = choose|c: int| 0 <= c < SLAB_CLASSES && #[trigger] check::region(m.0, m.1, c, u);
            assert(check::region(self.lists@, self.bumps@, c, u));
        }
        if self.fronts.covers(u) {
            let k = choose|k: int| 0 <= k < SLAB_CLASSES && #[trigger] fronts::covered(self.fronts.lists()[k], k, u);
            assert(fronts::covered(m.2[k], k, u));
        }
        if exists|d: int| 0 <= d < SLAB_CLASSES && #[trigger] fronts::covered(m.2[d], d, u) {
            let d = choose|d: int| 0 <= d < SLAB_CLASSES && #[trigger] fronts::covered(m.2[d], d, u);
            assert(fronts::covered(self.fronts.lists()[d], d, u));
        }
    }

    /// The part of each class's free list that the counts count: its first extents, as many as
    /// the count has got through.
    pub(crate) closed spec fn counted(&self) -> Seq<Seq<u64>> {
        Seq::new(SLAB_CLASSES as nat, |c: int| self.lists@[c].take(self.done@[c]))
    }

    /// The count of each class's list has got as far as it says, and each class's next page to
    /// mark is one of its pages with front bytes.
    pub(crate) closed spec fn walk_wf(&self) -> bool {
        &&& self.done@.len() == SLAB_CLASSES
        &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> 0 <= #[trigger] self.done@[c] <= self.lists@[c].len()
        &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] self.walks[c] == first_of(self.lists@[c].skip(self.done@[c]))
        &&& forall|c: int| 0 <= c < SLAB_CLASSES ==> marking(self.fronts, c, #[trigger] self.marks[c])
    }

    /// What the counts are tied to is as in `other`: the lists, the classes counted in full,
    /// the counts and the pages with front bytes.
    pub(crate) closed spec fn tally_as(&self, other: &Slabs) -> bool {
        &&& self.walks == other.walks
        &&& self.marks == other.marks
        &&& self.done == other.done
        &&& self.lists@ == other.lists@
        &&& self.seen == other.seen
        &&& self.counts == other.counts
        &&& self.fronts == other.fronts
    }

    /// The slabs are `before` but for the counts, the classes counted in full and what is
    /// owed them.
    closed spec fn same_but_counts(&self, before: &Slabs) -> bool {
        &&& self.walks == before.walks
        &&& self.marks == before.marks
        &&& self.done == before.done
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

    /// The classes other than `c` stay well formed when only class `c`'s list, head and free
    /// extents change.
    proof fn lemma_others_kept(&self, before: &Slabs, mid: &Header, header: &Header, c: int)
        requires
            0 <= c < SLAB_CLASSES,
            before.laid(mid),
            header.wf(),
            header.same_outside(mid, field::SLAB_HEADS + c, field::SLAB_HEADS + c + 1),
            self.lists@.len() == SLAB_CLASSES,
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.lists@[k] == before.lists@[k],
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.heads[k] == before.heads[k],
            self.bumps == before.bumps,
            self.carved@ == before.carved@,
            forall|key: (int, u64)|
                key.0 != c ==> {
                    &&& #[trigger] self.free@.contains_key(key) == before.free@.contains_key(key)
                    &&& self.free@.contains_key(key) ==> self.free@[key] == before.free@[key]
                },
        ensures
            forall|k: int| 0 <= k < SLAB_CLASSES && k != c ==> #[trigger] self.class_wf(header, k),
    {
        assert forall|k: int| 0 <= k < SLAB_CLASSES && k != c implies #[trigger] self.class_wf(header, k) by {
            assert(before.class_wf(mid, k));
            assert(header.value(field::SLAB_BUMPS + k) == mid.value(field::SLAB_BUMPS + k));
            assert(header.value(field::SLAB_HEADS + k) == mid.value(field::SLAB_HEADS + k));
            let l = self.lists@[k];
            assert(l == before.lists@[k]);
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] self.entry_wf(header.id(), k, l, i) by {
                assert(before.entry_wf(mid.id(), k, l, i));
                assert(self.free@.contains_key((k, l[i])) == before.free@.contains_key((k, l[i])));
            }
            assert forall|i: int| #![trigger l[i]] 0 < i < l.len() implies self.free@[(k, l[i])] == before.free@[(k, l[i])] by {
                assert(before.entry_wf(mid.id(), k, l, i));
                assert(self.free@.contains_key((k, l[i])) == before.free@.contains_key((k, l[i])));
            }
            lemma_backs_same(l, before.free@, self.free@, k);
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
        self.lemma_others_kept(before, mid, header, c);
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
        self.lemma_others_kept(before, mid, header, c);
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
        &&& self.walks == before.walks
        &&& self.marks == before.marks
        &&& self.done == before.done
        &&& forall|key: (int, u64)| key.0 != c ==> {
            &&& #[trigger] self.free@.contains_key(key) == before.free@.contains_key(key)
            &&& self.free@[key] == before.free@[key]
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
            slabs.lemma_counted_empty();
            lemma_tally_empty(slabs.counted(), slabs.seen@, slabs.counts, slabs.fronts);
            assert forall|c: int| 0 <= c < SLAB_CLASSES implies #[trigger] slabs.walks[c] == first_of(slabs.lists@[c].skip(slabs.done@[c])) by {
                assert(slabs.lists@[c].skip(0) =~= Seq::<u64>::empty());
            }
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
            r.done@ == Seq::new(SLAB_CLASSES as nat, |_c: int| 0int),
            forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] r.walks[c] == 0,
            forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] r.marks[c] == Mark::Unbegun,
    ))]
    fn empty(fronts: Fronts, seen: Seen) -> Self {
        let seens = [seen; 14];
        let marks = [Mark::Unbegun; 14];
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::array::axiom_spec_array_fill_for_copy_type::<Seen, 14>(seen);
            vstd::array::axiom_spec_array_fill_for_copy_type::<Mark, 14>(Mark::Unbegun);
            assert(seens@ =~= Seq::new(SLAB_CLASSES as nat, |_c: int| seen));
            assert(forall|c: int| 0 <= c < SLAB_CLASSES ==> #[trigger] marks[c] == Mark::Unbegun);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {
            lists: Ghost(Seq::new(SLAB_CLASSES as nat, |_c: int| Seq::empty())),
            free: Tracked(Map::tracked_empty()),
            carved: Tracked(Map::tracked_empty()),
            done: Ghost(Seq::new(SLAB_CLASSES as nat, |_c: int| 0int))
        }
        Self {
            heads: [0; 14],
            bumps: [0; 14],
            counts: Counts::new(),
            seen: seens,
            owed: [0; 14],
            walks: [0; 14],
            marks,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            done: erased!(Ghost),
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
            final(self).walks == old(self).walks,
            final(self).marks == old(self).marks,
            final(self).done == old(self).done,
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
            if self.walks[usize::from(class.0)] == at {
                // The count of the class's list had not begun: it begins at the new first.
                self.walks[usize::from(class.0)] = self.heads[usize::from(class.0)];
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_recounted(&popped, header);
                    self.lemma_took_uncounted(old(self), header, c);
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.done@ = self.done@.update(c, self.done@[c] - 1);
                    self.lemma_took_counted(old(self), c);
                }
                if self.counts_it(class, at) {
                    self.counts.remove(at);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_recounted(&popped, header);
                    lemma_tally_taken(old(self).counted(), self.counted(), self.seen@, old(self).counts, self.counts, self.fronts, c, at);
                }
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
            final(self).lists@[class.id()] == old(self).lists@[class.id()].drop_first(),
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
            final(header).named() == old(header).named(),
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
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(*header), Ghost(bytes.backed()));
            let minted = pages.mints(base);
            // A page taken is minted, but in a memory opened on trust that is not well formed
            // the free list can name one past them, and counting it would track every page up
            // to it.
            if !minted {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let tracked t = self.carved.borrow().tracked_borrow(c as int);
                    pages.lemma_minted(header, bytes, t);
                    assert(false);
                }
                return;
            }
            let fronting = self.counts.front(base, class.0);
            if let Fronting::Displaced(other) = fronting {
                self.uncount(other);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_recounted(&linked, header);
                assert(self.counted() == old(self).counted());
                if let Fronting::Displaced(other) = fronting {
                    if other < SLAB_CLASSES {
                        lemma_tally_less(old(self).counted(), old(self).seen@, old(self).counts, old(self).fronts, other as int);
                    }
                }
                lemma_tally_fronted(
                    self.counted(), self.seen@, old(self).counts, self.counts, old(self).fronts, self.fronts, c as int,
                    base, fronting,
                );
                self.lemma_marks_kept(old(self));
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
            final(header).named() == old(header).named(),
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
            // No extent is carved from page 0, whose second half the graph's label table holds
            // by a token of its own: one handed in from there is left alone. Nor from a page not
            // minted, where only a memory opened on trust that is not well formed points: counting
            // it would track every page up to it.
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(*header), Ghost(bytes.backed()));
            let minted = pages.mints(offset);
            if offset < PAGE || !minted {
                return;
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(extent));
            self.push(bytes, header, class, offset);
            #[cfg(verus_keep_ghost)]
            proof! {
                pages.lemma_keeps(old(header), header, old(bytes), bytes);
                let ghost pushed = *self;
                self.done@ = self.done@.update(class.id(), self.done@[class.id()] + 1);
                self.lemma_recounted(&pushed, header);
                self.lemma_gave_counted(old(self), class.id(), offset);
            }
            if self.counts_it(class, offset) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(old(self).counted()));
                self.count(bytes, header, pages, class, offset);
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_tally_uncounted(
                        old(self).counted(), self.counted(), self.seen@, self.counts, self.fronts, class.id(), offset,
                    );
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    pages.lemma_keeps(old(header), header, old(bytes), bytes);
                }
                self.owe(header, class);
            }
            self.advance(bytes, header, pages, class);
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
            offset >= PAGE,
        ensures
            final(bytes).kept(old(bytes)),
            final(self).laid(final(header)),
            final(header).same_but(old(header), field::SLAB_HEADS + class.id()),
            final(self).fronts == old(self).fronts,
            final(self).seen == old(self).seen,
            final(self).counts == old(self).counts,
            final(self).walks == old(self).walks,
            final(self).marks == old(self).marks,
            final(self).done == old(self).done,
            with(final(self).lists@, old(self).lists@, class.id(), offset),
            final(self).lists@[class.id()] == seq![offset] + old(self).lists@[class.id()],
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
            lemma_prepended_has(list, offset);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Slabs {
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
