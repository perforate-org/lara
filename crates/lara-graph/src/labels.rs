//! The label table: each label's value width and kind, and whether edges of it were added, one
//! byte per label.
//!
//! Bit 7 of a label's byte says edges of it were added. The low seven bits are
//! `17 * kind + width` for a width of 0 to 16, the kind one of the six of [`ValueKind`] by its
//! number, so at most 101: a byte of the bare width is that width of raw bytes. A width of 20, 24,
//! 28 or 32 is `102 + 4 * kind + (width - 20) / 4`, 102 to 125. No label has 126 or 127.
//!
//! The first [`HEAD`] labels' bytes fill the graph's area of the header page, whose last 64 bytes
//! list the table's pages: page `k` holds the bytes of the 4096 labels from `HEAD + 4096 k`, and is
//! taken only once one of them is written, so that a graph naming few labels holds no page of the
//! table. The pages are the table's own, held aside from the bytes the graph's buckets own: the
//! table keeps their tokens.

use crate::edge::{KINDS, Label, MAX_WIDTH, NARROW, ValueKind, WIDE_STEP, Width};
use crate::error::Error;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{fits, placed, u32_bytes, u32_of, window};
use crate::store::memory::Memory;
use crate::store::{GRAPH_AREA, LABEL_LIST, LABEL_LIST_LEN, Marks, PAGE, PageId, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{
    Span, agrees, is_area, is_gap, lemma_narrowed, lemma_narrowed_same, lemma_written_inside,
    lemma_written_outside, narrowed, reach, written,
};
use alloc::vec;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

/// The bit of a label's byte saying edges of it were added: its width is then fixed.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const USED: u8 = 0x80;

/// Widths a label's values may have to [`NARROW`]: what a kind's number is multiplied by in the
/// byte of a label of one of them.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDTHS: u8 = 17;

/// Where the numbers of the wider labels start: past every kind at every width to [`NARROW`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDE: u8 = 102;

/// The narrowest of the wider widths.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDE_LEAST: u8 = 20;

/// Widths past [`NARROW`]: what a kind's number is multiplied by past [`WIDE`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDES: u8 = 4;

/// Past the numbers of the wider labels: none has one from here on.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDE_END: u8 = 126;

const _: () = assert!(
    WIDTHS == NARROW + 1
        && WIDE == WIDTHS * KINDS
        && WIDE_LEAST == NARROW + WIDE_STEP
        && MAX_WIDTH == WIDE_LEAST + WIDE_STEP * (WIDES - 1)
        && WIDE_END == WIDE + WIDES * KINDS
        && WIDE_END <= USED
);

#[cfg(verus_keep_ghost)]
verus! {

/// The width that the low seven bits `low` of a label's byte give: none for numbers no label has.
pub(crate) open spec fn width_in(low: u8) -> u8 {
    if low < 102 {
        (low % 17) as u8
    } else if low < 126 {
        (20 + 4 * ((low - 102) % 4)) as u8
    } else {
        0
    }
}

/// The kind's number that the low seven bits `low` of a label's byte give: raw bytes for numbers
/// no label has.
pub(crate) open spec fn tag_in(low: u8) -> u8 {
    if low < 102 {
        (low / 17) as u8
    } else if low < 126 {
        ((low - 102) / 4) as u8
    } else {
        0
    }
}

/// Every number gives a width values may have, and a kind there is.
proof fn lemma_parts_in(low: u8)
    ensures
        Width::allows(width_in(low)),
        tag_in(low) < KINDS,
{
}

} // verus!

/// Labels whose bytes lie in the header page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const HEAD: usize = 1984;

/// [`HEAD`], as an offset into the graph's area.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HEAD_AT: u64 = 1984;

/// Labels per page of the table.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const PER_PAGE: usize = 4096;

/// Pages the table may take: with the header's, a byte for every `u16`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const TABLE_PAGES: usize = 16;

/// Bytes listing the table's pages after [`HEAD`]: a little-endian `u32` page id each, 0 for a
/// page not taken.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const LIST: usize = 4 * TABLE_PAGES;

const _: () = assert!(
    HEAD + LIST == 2048
        && HEAD + TABLE_PAGES * PER_PAGE >= 1 << 16
        && HEAD_AT == 1984
        && HEAD == 1984
        && PAGE == 4096
        && PER_PAGE == 4096
        && HEAD_AT == LABEL_LIST
        && LIST == LABEL_LIST_LEN
);

/// The low seven bits of the byte of a label whose values are `width` wide and of the kind
/// numbered `tag`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        tag < KINDS,
    ensures
        r < WIDE_END,
        width_in(r) == width.size(),
        tag_in(r) == tag,
))]
const fn number_of(width: Width, tag: u8) -> u8 {
    let bytes = width.bytes();
    if bytes <= NARROW {
        return WIDTHS * tag + bytes;
    }
    let step = (bytes - WIDE_LEAST) / WIDE_STEP;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(step < WIDES && bytes == WIDE_LEAST + WIDE_STEP * step);
    }
    WIDE + WIDES * tag + step
}

/// The kind's number in the low seven bits `low` of a label's byte: for a width to [`NARROW`],
/// `low / WIDTHS`, without a division. A sixteenth of `low` is that or one more.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        low < 128,
    ensures
        r == tag_in(low),
        r < KINDS,
))]
const fn kinds_in(low: u8) -> u8 {
    if low >= WIDE {
        return if low < WIDE_END {
            (low - WIDE) / WIDES
        } else {
            0
        };
    }
    let sixteenth = low >> 4;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(sixteenth <= 7 && 17 * sixteenth <= 255
            && (low < 17u8 * sixteenth ==> sixteenth >= 1 && sub(sixteenth, 1) == low / 17)
            && (low >= 17u8 * sixteenth ==> sixteenth == low / 17)) by (bit_vector)
            requires low < 102u8, sixteenth == low >> 4;
    }
    if low < WIDTHS * sixteenth {
        sixteenth - 1
    } else {
        sixteenth
    }
}

/// The width in the low seven bits `low` of the byte of a label whose values are not raw bytes of
/// a width to [`NARROW`]: for one to that width `low % WIDTHS`, without a division, which costs
/// several instructions where they are counted.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        low < 128,
    ensures
        r == Width::of_size(width_in(low)),
        r.size() <= MAX_WIDTH,
))]
#[cold]
#[inline(never)]
fn width_of_kind(low: u8) -> Width {
    #[cfg(verus_keep_ghost)]
    proof! {
        Width::lemma_of_size(0);
        lemma_parts_in(low);
    }
    let bytes = if low < WIDE {
        low - WIDTHS * kinds_in(low)
    } else if low < WIDE_END {
        WIDE_LEAST + WIDE_STEP * ((low - WIDE) % WIDES)
    } else {
        0
    };
    match Width::new(bytes) {
        Some(w) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(Width::of_size(w.size()) == w);
            }
            w
        }
        None => Width::none(),
    }
}

/// All a label's byte says of it, taken to be put back: its width and kind, for a label no edges
/// of were added.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Entry(u8);

#[cfg(verus_keep_ghost)]
verus! {

impl Entry {
    /// The byte taken.
    pub(crate) closed spec fn byte(self) -> u8 {
        self.0
    }
}

} // verus!

/// The label table, held in the heap and written through.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Labels {
    /// The labels' bytes: the header's, then those of each page up to the last taken.
    bytes: Vec<u8>,
    /// Each page's id, 0 for one not taken.
    pages: Vec<u32>,
    /// The token of each page taken.
    #[cfg(verus_keep_ghost)]
    spans: Tracked<Map<int, Span>>,
    /// The token of the graph's area of the header page: the header's labels, then the list of
    /// the pages.
    #[cfg(verus_keep_ghost)]
    area: Tracked<Span>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// The low seven bits of a byte are less than 128.
proof fn lemma_low(byte: u8)
    ensures
        byte & !USED < 128,
        byte & !USED == byte & 0x7fu8,
{
    assert(byte & !0x80u8 < 128) by (bit_vector);
    assert(byte & !0x80u8 == byte & 0x7fu8) by (bit_vector);
}

/// Where page `k`'s labels start.
spec fn start_of(k: int) -> int {
    HEAD + k * PER_PAGE
}

/// The page of label `n`, past [`HEAD`].
spec fn page_of(n: int) -> int {
    (n - HEAD) / PER_PAGE as int
}

/// Label `n` lies in page `page_of(n)`, within it.
proof fn lemma_page_of(n: int)
    requires
        HEAD <= n,
    ensures
        0 <= page_of(n),
        start_of(page_of(n)) <= n < start_of(page_of(n)) + PER_PAGE,
        n < HEAD + TABLE_PAGES * PER_PAGE ==> page_of(n) < TABLE_PAGES,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n - HEAD, PER_PAGE as int);
    let (q, r) = ((n - HEAD) / 4096, (n - HEAD) % 4096);
    if n < HEAD + TABLE_PAGES * PER_PAGE {
        assert(q < 16) by (nonlinear_arith)
            requires n - HEAD == 4096 * q + r, 0 <= r < 4096, n - HEAD < 16 * 4096;
    }
}

/// `bytes` hold the table's head and, past it, the pages before `k` that `pages` names, as
/// `spans` hold them, and zeros elsewhere.
spec fn filled(bytes: Seq<u8>, pages: Seq<u32>, spans: Map<int, Span>, k: int, head: Seq<u8>) -> bool {
    &&& HEAD <= bytes.len() <= HEAD + TABLE_PAGES * PER_PAGE
    &&& (bytes.len() - HEAD) % PER_PAGE as int == 0
    &&& bytes.subrange(0, HEAD as int) == head
    &&& forall|j: int| 0 <= j < k && #[trigger] pages[j] != 0 ==> {
        &&& start_of(j) + PER_PAGE <= bytes.len()
        &&& bytes.subrange(start_of(j), start_of(j) + PER_PAGE) == spans[j].bytes()
    }
    &&& forall|n: int| HEAD <= n < bytes.len() && (page_of(n) >= k || pages[page_of(n)] == 0) ==> #[trigger] bytes[n] == 0
}

/// Page `k` of the table, as the graph's area `area` lists it: 0 for none.
pub(crate) open spec fn listed(area: Seq<u8>, k: int) -> u32 {
    u32_of(area.subrange(HEAD + 4 * k, HEAD + 4 * k + 4))
}

/// The table's pages, as the graph's area `area` lists them, are distinct and none of their
/// units is taken in `marks`: what a checked open needs to read back the table a graph left.
pub(crate) open spec fn table_left(area: Seq<u8>, marks: Marks) -> bool {
    &&& forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] listed(area, k) != 0
        ==> marks.fits(listed(area, k) * PAGE, PAGE as int)
    &&& forall|j: int, k: int| 0 <= j < TABLE_PAGES && 0 <= k < TABLE_PAGES && j != k && #[trigger] listed(area, j) != 0
        ==> listed(area, j) != #[trigger] listed(area, k)
}

/// Unit `u` lies in one of the first `k` pages the graph's area `area` lists.
pub(crate) open spec fn in_table(area: Seq<u8>, k: int, u: int) -> bool {
    exists|j: int| 0 <= j < k && #[trigger] listed(area, j) != 0 && listed(area, j) * 256 <= u < listed(area, j) * 256 + 256
}

/// Label `n`'s byte in the table the graph's area `area` names in memory bytes `contents`: the
/// area's own for the header's labels, the page's for those of a page listed, 0 for others.
pub(crate) closed spec fn table_byte(area: Seq<u8>, contents: Seq<u8>, n: int) -> u8 {
    if 0 <= n < HEAD {
        area[n]
    } else if HEAD <= n < HEAD + TABLE_PAGES * PER_PAGE && listed(area, page_of(n)) != 0 {
        contents[listed(area, page_of(n)) * PAGE + (n - start_of(page_of(n)))]
    } else {
        0
    }
}

/// Taking page `k` the graph's area lists, from marks `m1` to `m2`, takes nothing but what the
/// pages to `k` hold, from `first` on.
proof fn lemma_took_page(area: Seq<u8>, marks: (Marks, Marks, Marks), k: int)
    requires
        0 <= k < TABLE_PAGES,
        listed(area, k) != 0,
        marks.1.len() == marks.0.len(),
        forall|u: int| 0 <= u < marks.0.len() / 16 && #[trigger] marks.1.taken(u)
            ==> marks.0.taken(u) || in_table(area, k, u),
        forall|u: int| 0 <= u < marks.1.len() / 16 ==> #[trigger] marks.2.taken(u)
            == (marks.1.taken(u) || listed(area, k) * PAGE / 16 <= u < (listed(area, k) * PAGE + PAGE) / 16),
    ensures
        forall|u: int| 0 <= u < marks.0.len() / 16 && #[trigger] marks.2.taken(u)
            ==> marks.0.taken(u) || in_table(area, k + 1, u),
{
    let (first, m1, m2) = marks;
    let id = listed(area, k) as int;
    assert(id * 4096 / 16 == id * 256 && (id * 4096 + 4096) / 16 == id * 256 + 256) by (nonlinear_arith);
    assert forall|u: int| 0 <= u < first.len() / 16 && #[trigger] m2.taken(u)
        implies first.taken(u) || in_table(area, k + 1, u) by {
        if !m1.taken(u) {
            assert(listed(area, k) != 0);
        } else if !first.taken(u) {
            let j = choose|j: int| 0 <= j < k && #[trigger] listed(area, j) != 0
                && listed(area, j) * 256 <= u < listed(area, j) * 256 + 256;
            assert(listed(area, j) != 0);
        }
    }
}

/// Taking page `k` the graph's area lists, from marks `m1` to `m2`, leaves the pages after it
/// untaken when the table was left whole in `first`.
proof fn lemma_left_on(area: Seq<u8>, marks: (Marks, Marks, Marks), pages: Seq<u32>, k: int)
    requires
        0 <= k < TABLE_PAGES,
        pages.len() == TABLE_PAGES,
        forall|j: int| 0 <= j < TABLE_PAGES ==> #[trigger] pages[j] == listed(area, j),
        listed(area, k) != 0,
        marks.2.len() == marks.1.len(),
        table_left(area, marks.0) ==> forall|j: int| k <= j < TABLE_PAGES && #[trigger] pages[j] != 0
            ==> marks.1.fits(pages[j] * PAGE, PAGE as int),
        forall|u: int| 0 <= u < marks.1.len() / 16 ==> #[trigger] marks.2.taken(u)
            == (marks.1.taken(u) || listed(area, k) * PAGE / 16 <= u < (listed(area, k) * PAGE + PAGE) / 16),
    ensures
        table_left(area, marks.0) ==> forall|j: int| k + 1 <= j < TABLE_PAGES && #[trigger] pages[j] != 0
            ==> marks.2.fits(pages[j] * PAGE, PAGE as int),
{
    let (first, m1, m2) = marks;
    if table_left(area, first) {
        assert forall|j: int| k + 1 <= j < TABLE_PAGES && #[trigger] pages[j] != 0
            implies m2.fits(pages[j] * PAGE, PAGE as int) by {
            assert(m1.fits(pages[j] * PAGE, PAGE as int));
            assert(listed(area, j) != 0);
            assert(listed(area, j) != listed(area, k));
            let (a, b) = (listed(area, j) as int, listed(area, k) as int);
            assert forall|u: int| a * 4096 / 16 <= u < (a * 4096 + 4096) / 16 implies !#[trigger] m2.taken(u) by {
                assert(a * 4096 / 16 == a * 256 && (a * 4096 + 4096) / 16 == a * 256 + 256) by (nonlinear_arith);
                assert(b * 4096 / 16 == b * 256 && (b * 4096 + 4096) / 16 == b * 256 + 256) by (nonlinear_arith);
                assert(!(b * 256 <= u < b * 256 + 256)) by (nonlinear_arith)
                    requires a * 256 <= u < a * 256 + 256, a != b;
                assert(u < m1.len() / 16) by (nonlinear_arith)
                    requires u < a * 256 + 256, a * 4096 + 4096 <= m1.len();
                assert(!m1.taken(u));
            }
        }
    }
}

/// Bytes `bytes` filled with the pages `area` lists, as `spans` hold them from `contents`, hold
/// label `n`'s byte where [`table_byte`] says.
proof fn lemma_table_byte(bytes: Seq<u8>, pages: Seq<u32>, spans: Map<int, Span>, area: Seq<u8>, contents: Seq<u8>, n: int)
    requires
        0 <= n < 65536,
        HEAD <= area.len(),
        filled(bytes, pages, spans, TABLE_PAGES as int, area.subrange(0, HEAD as int)),
        pages.len() == TABLE_PAGES,
        forall|j: int| 0 <= j < TABLE_PAGES ==> #[trigger] pages[j] == listed(area, j),
        forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] pages[j] != 0
            ==> pages[j] * PAGE + PAGE <= contents.len()
            && spans[j].bytes() == contents.subrange(pages[j] * PAGE, pages[j] * PAGE + PAGE),
    ensures
        (if 0 <= n < bytes.len() { bytes[n] } else { 0u8 }) == table_byte(area, contents, n),
{
    if n < HEAD {
        assert(bytes.subrange(0, HEAD as int)[n] == bytes[n]);
        assert(area.subrange(0, HEAD as int)[n] == area[n]);
    } else {
        lemma_page_of(n);
        let p = page_of(n);
        assert(pages[p] == listed(area, p));
        if pages[p] != 0 {
            let at = n - start_of(p);
            assert(bytes.subrange(start_of(p), start_of(p) + PER_PAGE)[at] == bytes[n]);
            assert(spans[p].bytes()[at] == contents[pages[p] * PAGE + at]);
        }
    }
}

/// Labels in page `k` are those whose page is `k`.
proof fn lemma_in_page(n: int, k: int)
    requires
        0 <= k,
        start_of(k) <= n < start_of(k) + PER_PAGE,
    ensures
        page_of(n) == k,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n - HEAD, PER_PAGE as int, k, n - HEAD - k * PER_PAGE);
}

impl Labels {
    /// Label `n`'s byte, 0 past the table's bytes.
    closed spec fn byte_at(&self, n: int) -> u8 {
        if 0 <= n < self.bytes@.len() { self.bytes@[n] } else { 0 }
    }

    /// The width of `label`'s values.
    pub(crate) closed spec fn width_of(&self, label: Label) -> Width {
        Width::of_size(width_in(self.byte_at(label.number() as int) & !USED))
    }

    /// The kind of `label`'s values: raw bytes until another is declared.
    pub(crate) open spec fn kind_of(&self, label: Label) -> ValueKind {
        ValueKind::tagged(tag_in(self.entry_of(label) & 0x7fu8))
    }

    /// All `label`'s byte says of it: its width, its kind and whether edges of it were added.
    pub(crate) closed spec fn entry_of(&self, label: Label) -> u8 {
        self.byte_at(label.number() as int)
    }

    /// Whether edges of `label` were added, so that its width is fixed.
    pub(crate) closed spec fn used(&self, label: Label) -> bool {
        self.byte_at(label.number() as int) & USED != 0
    }

    /// What `label`'s byte says sets its width.
    pub(crate) proof fn lemma_entry_width(&self, other: &Self, label: Label)
        requires
            self.entry_of(label) == other.entry_of(label),
        ensures
            self.width_of(label) == other.width_of(label),
    {
    }

    /// Whether edges of `label` were added is in what its byte says.
    pub(crate) proof fn lemma_entry_used(&self, label: Label)
        ensures
            self.used(label) <==> self.entry_of(label) & 0x80u8 != 0,
    {
    }

    /// Page `k`, taken, holds its token, which holds the page's bytes.
    closed spec fn page_ok(&self, k: int) -> bool {
        &&& self.spans@.contains_key(k)
        &&& self.spans@[k].start() == self.pages@[k] * PAGE
        &&& start_of(k) + PER_PAGE <= self.bytes@.len()
        &&& self.spans@[k].bytes() == self.bytes@.subrange(start_of(k), start_of(k) + PER_PAGE)
    }

    /// The table's bytes run whole pages past the header's, each taken page holds its token, and
    /// the bytes of a page not taken are 0.
    pub(crate) closed spec fn wf(&self) -> bool {
        let len = self.bytes@.len();
        &&& HEAD <= len <= HEAD + TABLE_PAGES * PER_PAGE
        &&& (len - HEAD) % PER_PAGE as int == 0
        &&& self.pages@.len() == TABLE_PAGES
        &&& forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] self.pages@[k] != 0 ==> self.page_ok(k)
        &&& forall|n: int| HEAD <= n < len && self.pages@[page_of(n)] == 0 ==> #[trigger] self.bytes@[n] == 0
        &&& !self.spans@.contains_key(-1)
        &&& self.spans@.contains_key(-2)
        &&& is_gap(self.spans@[-2], self.area@.id())
        &&& self.written()
    }

    /// The graph's area of the header page holds the header's labels and the list of the table's
    /// pages: what a memory copied, saved or opened again finds the table by.
    closed spec fn written(&self) -> bool {
        &&& self.area@.start() == GRAPH_AREA
        &&& self.area@.bytes().len() == HEAD + LIST
        &&& self.area@.bytes().subrange(0, HEAD as int) == self.bytes@.subrange(0, HEAD as int)
        &&& forall|k: int| 0 <= k < TABLE_PAGES
            ==> #[trigger] u32_of(self.area@.bytes().subrange(HEAD + 4 * k, HEAD + 4 * k + 4)) == self.pages@[k]
    }

    /// The table's pages are of the memory whose authority is `id`.
    pub(crate) closed spec fn at(&self, id: Loc) -> bool {
        &&& self.area@.id() == id
        &&& forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] self.pages@[k] != 0 ==> self.spans@[k].id() == id
    }

    /// Whether `label`'s byte has a place: in the header, or in a page taken.
    pub(crate) closed spec fn ready(&self, label: Label) -> bool {
        let n = label.number() as int;
        n < HEAD || self.pages@[page_of(n)] != 0
    }

    /// The tokens of the table's pages, and at -1 that of the graph's area.
    pub(crate) closed spec fn tokens(&self) -> Map<int, Span> {
        self.spans@.insert(-1, self.area@)
    }

    /// The tokens of the graph's area and of the roots it leaves are the table's.
    pub(crate) proof fn lemma_page_zero(&self, id: Loc)
        requires
            self.wf(),
            self.at(id),
        ensures
            self.tokens().contains_key(-1),
            is_area(self.tokens()[-1], id),
            self.tokens().contains_key(-2),
            is_gap(self.tokens()[-2], id),
    {
    }

    /// Each page the graph's area lists holds its token, a whole page of authority `id`.
    pub(crate) proof fn lemma_listed(&self, id: Loc)
        requires
            self.wf(),
            self.at(id),
        ensures
            forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] listed(self.tokens()[-1].bytes(), k) != 0 ==> {
                &&& self.tokens().contains_key(k)
                &&& self.tokens()[k].id() == id
                &&& self.tokens()[k].start() == listed(self.tokens()[-1].bytes(), k) * PAGE
                &&& self.tokens()[k].bytes().len() == PAGE
            },
    {
        assert forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] listed(self.tokens()[-1].bytes(), k) != 0 implies {
            &&& self.tokens().contains_key(k)
            &&& self.tokens()[k].id() == id
            &&& self.tokens()[k].start() == listed(self.tokens()[-1].bytes(), k) * PAGE
            &&& self.tokens()[k].bytes().len() == PAGE
        } by {
            assert(self.tokens()[-1] == self.area@);
            assert(listed(self.area@.bytes(), k) == self.pages@[k]);
            assert(self.page_ok(k));
            assert(self.tokens()[k] == self.spans@[k]);
        }
    }

    /// The table is left to read back in `marks` when every byte of its pages is free there and
    /// no two pages share one.
    pub(crate) proof fn lemma_table_left(&self, id: Loc, marks: Marks)
        requires
            self.wf(),
            self.at(id),
            forall|k: int, a: nat| self.tokens().contains_key(k) && self.tokens()[k].id() == id && k >= 0
                && #[trigger] reach(self.tokens(), k).contains(a) ==> marks.free_at(a as int),
            forall|j: int, k: int| self.tokens().contains_key(j) && self.tokens().contains_key(k) && j != k
                && self.tokens()[j].id() == id && self.tokens()[k].id() == id
                ==> #[trigger] reach(self.tokens(), j).disjoint(#[trigger] reach(self.tokens(), k)),
        ensures
            table_left(self.tokens()[-1].bytes(), marks),
    {
        let area = self.area@.bytes();
        assert forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] listed(area, k) != 0
            implies marks.fits(listed(area, k) * PAGE, PAGE as int) by {
            assert(listed(area, k) == self.pages@[k]);
            assert(self.page_ok(k));
            let p = self.pages@[k] as int;
            assert(self.tokens()[k] == self.spans@[k]);
            assert forall|a: int| p * PAGE <= a < p * PAGE + PAGE implies #[trigger] marks.free_at(a) by {
                assert(reach(self.tokens(), k).contains(a as nat));
            }
            marks.lemma_fits(p * PAGE, PAGE as int);
        }
        assert forall|j: int, k: int| 0 <= j < TABLE_PAGES && 0 <= k < TABLE_PAGES && j != k && #[trigger] listed(area, j) != 0
            implies listed(area, j) != #[trigger] listed(area, k) by {
            assert(listed(area, j) == self.pages@[j]);
            assert(listed(area, k) == self.pages@[k]);
            if self.pages@[j] == self.pages@[k] {
                assert(self.page_ok(j) && self.page_ok(k));
                assert(self.tokens()[j] == self.spans@[j]);
                assert(self.tokens()[k] == self.spans@[k]);
                assert(self.tokens().contains_key(j) && self.tokens().contains_key(k));
                assert(self.tokens()[j].id() == id && self.tokens()[k].id() == id);
                assert(reach(self.tokens(), j).disjoint(reach(self.tokens(), k)));
                assert(reach(self.tokens(), j).contains((self.pages@[j] * PAGE) as nat));
                assert(reach(self.tokens(), k).contains((self.pages@[j] * PAGE) as nat));
            }
        }
    }

    /// A table whose pages' tokens hold what memory bytes `contents` do says of each label what
    /// one read back from `contents` by its area would.
    pub(crate) proof fn lemma_read_back(&self, id: Loc, contents: Seq<u8>)
        requires
            self.wf(),
            self.at(id),
            forall|k: int| 0 <= k < TABLE_PAGES && #[trigger] self.tokens().contains_key(k) && self.tokens()[k].id() == id
                && self.tokens()[k].bytes().len() > 0 ==> self.tokens()[k].end() <= contents.len()
                && self.tokens()[k].bytes() == contents.subrange(self.tokens()[k].start() as int, self.tokens()[k].end() as int),
        ensures
            forall|l: Label| #[trigger] self.entry_of(l) == table_byte(self.tokens()[-1].bytes(), contents, l.number() as int),
    {
        let area = self.area@.bytes();
        let (bytes, pages, spans) = (self.bytes@, self.pages@, self.spans@);
        assert forall|j: int| 0 <= j < TABLE_PAGES implies #[trigger] pages[j] == listed(area, j) by {}
        assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] pages[j] != 0
            implies pages[j] * PAGE + PAGE <= contents.len()
            && spans[j].bytes() == contents.subrange(pages[j] * PAGE, pages[j] * PAGE + PAGE) by {
            assert(self.page_ok(j));
            assert(self.tokens()[j] == spans[j]);
            assert(self.tokens().contains_key(j));
        }
        assert(filled(bytes, pages, spans, TABLE_PAGES as int, area.subrange(0, HEAD as int))) by {
            assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] pages[j] != 0 implies {
                &&& start_of(j) + PER_PAGE <= bytes.len()
                &&& bytes.subrange(start_of(j), start_of(j) + PER_PAGE) == spans[j].bytes()
            } by {
                assert(self.page_ok(j));
            }
        }
        assert forall|l: Label| #[trigger] self.entry_of(l) == table_byte(area, contents, l.number() as int) by {
            lemma_table_byte(bytes, pages, spans, area, contents, l.number() as int);
        }
    }

    /// Tables that say the same of every label give each the same width, and both or neither
    /// say edges of it were added.
    pub(crate) proof fn lemma_same_entries(&self, other: &Self)
        requires
            forall|l: Label| #[trigger] self.entry_of(l) == other.entry_of(l),
        ensures
            forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l),
            forall|l: Label| #[trigger] self.used(l) == other.used(l),
    {
        assert forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l) by {
            assert(self.entry_of(l) == other.entry_of(l));
        }
        assert forall|l: Label| #[trigger] self.used(l) == other.used(l) by {
            assert(self.entry_of(l) == other.entry_of(l));
        }
    }

    /// A unit of a page the table's area lists lies in that page's token.
    pub(crate) proof fn lemma_table_unit(&self, id: Loc, u: int) -> (k: int)
        requires
            self.wf(),
            self.at(id),
            in_table(self.tokens()[-1].bytes(), TABLE_PAGES as int, u),
        ensures
            0 <= k < TABLE_PAGES,
            self.tokens().contains_key(k),
            self.tokens()[k].id() == id,
            self.tokens()[k].start() <= 16 * u,
            16 * u + 16 <= self.tokens()[k].end(),
    {
        let area = self.area@.bytes();
        let j = choose|j: int| 0 <= j < TABLE_PAGES && #[trigger] listed(area, j) != 0
            && listed(area, j) * 256 <= u < listed(area, j) * 256 + 256;
        assert(listed(area, j) == self.pages@[j]);
        assert(self.page_ok(j));
        assert(self.tokens()[j] == self.spans@[j]);
        j
    }

    /// The graph's area still holds the table once one of the header's labels is written to both.
    proof fn lemma_set_head(&self, before: &Labels, n: int, data: Seq<u8>)
        requires
            before.written(),
            0 <= n < HEAD,
            data.len() == 1,
            self.area@.start() == before.area@.start(),
            self.area@.bytes() == written(before.area@.bytes(), n, data),
            self.bytes@ == before.bytes@.update(n, data[0]),
            self.bytes@.len() >= HEAD,
            self.pages == before.pages,
        ensures
            self.written(),
    {
        let listed = before.area@.bytes();
        let now = self.area@.bytes();
        lemma_written_inside(listed, n, data);
        assert forall|i: int| 0 <= i < HEAD implies now[i] == self.bytes@[i] by {
            if i == n {
                assert(now.subrange(n, n + 1)[0] == data[0]);
            } else {
                assert(listed.subrange(0, HEAD as int)[i] == before.bytes@.subrange(0, HEAD as int)[i]);
                lemma_written_outside(listed, n, data, i, 1);
                assert(now.subrange(i, i + 1)[0] == listed.subrange(i, i + 1)[0]);
            }
        }
        assert(now.subrange(0, HEAD as int) =~= self.bytes@.subrange(0, HEAD as int));
        assert forall|j: int| 0 <= j < TABLE_PAGES implies
            #[trigger] u32_of(now.subrange(HEAD + 4 * j, HEAD + 4 * j + 4)) == self.pages@[j] by {
            lemma_written_outside(listed, n, data, HEAD + 4 * j, 4);
            assert(u32_of(listed.subrange(HEAD + 4 * j, HEAD + 4 * j + 4)) == before.pages@[j]);
        }
    }

    /// The table's tokens apart: those of its pages, and that of the graph's area.
    proof fn parted(&self, tracked tokens: Map<int, Span>) -> (tracked r: (Map<int, Span>, Span))
        requires
            self.wf(),
            tokens == self.tokens(),
        ensures
            r.0 == self.spans@,
            r.1 == self.area@,
    {
        let tracked mut spans = tokens;
        let tracked area = spans.tracked_remove(-1);
        assert(spans =~= self.spans@);
        (spans, area)
    }

    /// Every label's width is at most [`MAX_WIDTH`].
    pub(crate) proof fn lemma_narrow(&self, label: Label)
        ensures
            self.width_of(label).size() <= MAX_WIDTH,
    {
        let low = self.byte_at(label.number() as int) & !USED;
        lemma_parts_in(low);
        Width::lemma_of_size(width_in(low));
    }

    /// Tables of the same header bytes, pages and tokens give every label the same byte.
    proof fn lemma_alike(&self, other: &Labels)
        requires
            self.wf(),
            other.wf(),
            self.bytes@.subrange(0, HEAD as int) == other.bytes@.subrange(0, HEAD as int),
            self.pages@ == other.pages@,
            self.spans@ == other.spans@,
        ensures
            forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l),
            forall|l: Label| #[trigger] self.used(l) == other.used(l),
    {
        assert forall|n: int| 0 <= n < 0x10000 implies #[trigger] self.byte_at(n) == other.byte_at(n) by {
            if n < HEAD {
                assert(self.bytes@.len() >= HEAD);
                assert(other.bytes@.len() >= HEAD);
                let h = HEAD as int;
                assert(self.bytes@.subrange(0, h)[n] == self.bytes@[n]);
                assert(other.bytes@.subrange(0, h)[n] == other.bytes@[n]);
                assert(self.bytes@.subrange(0, h)[n] == other.bytes@.subrange(0, h)[n]);
                assert(self.byte_at(n) == other.byte_at(n));
            } else {
                lemma_page_of(n);
                let k = page_of(n);
                if self.pages@[k] != 0 {
                    assert(self.page_ok(k) && other.page_ok(k));
                    assert(self.bytes@[n] == self.bytes@.subrange(start_of(k), start_of(k) + PER_PAGE)[n - start_of(k)]);
                    assert(other.bytes@[n] == other.bytes@.subrange(start_of(k), start_of(k) + PER_PAGE)[n - start_of(k)]);
                    assert(self.byte_at(n) == other.byte_at(n));
                } else {
                    if n < self.bytes@.len() {
                        assert(self.bytes@[n] == 0);
                    }
                    if n < other.bytes@.len() {
                        assert(other.bytes@[n] == 0);
                    }
                }
            }
        }
        assert forall|l: Label| #[trigger] self.width_of(l) == other.width_of(l) by {
            assert(self.byte_at(l.number() as int) == other.byte_at(l.number() as int));
        }
        assert forall|l: Label| #[trigger] self.used(l) == other.used(l) by {
            assert(self.byte_at(l.number() as int) == other.byte_at(l.number() as int));
        }
    }

}

/// The store `after` is `before` with only its label area written.
pub(crate) open spec fn area_written<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& area_grown(after, before)
    &&& after.spare() == before.spare()
}

/// The store `after` is `before` with only its label area written and pages held aside taken.
pub(crate) open spec fn area_grown<M: Memory>(after: &Store<M>, before: &Store<M>) -> bool {
    &&& after.wf()
    &&& after.id() == before.id()
    &&& after.nodes() == before.nodes()
    &&& after.owned() == before.owned()
    &&& forall|i: int| #[trigger] after.spec_record_at(i) == before.spec_record_at(i)
    &&& forall|i: int| 0 <= i < before.nodes() ==> #[trigger] after.record_bytes(i) == before.record_bytes(i)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Labels {
    /// The width of `label`'s values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.width_of(label),
            r.size() <= MAX_WIDTH,
    ))]
    #[inline]
    pub(crate) fn width(&self, label: Label) -> Width {
        #[cfg(verus_keep_ghost)]
        proof! {
            Width::lemma_of_size(0);
        }
        let low = self.byte(label) & !USED;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_low(self.byte_at(label.number() as int));
        }
        if low >= WIDTHS {
            return width_of_kind(low);
        }
        // Raw bytes, the kind most labels are of, are their width as it is.
        match Width::new(low) {
            Some(w) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(low % WIDTHS == low);
                    assert(Width::of_size(w.size()) == w);
                }
                w
            }
            None => Width::none(),
        }
    }

    /// Whether edges of `label` were added, so that its width is fixed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.used(label),
    ))]
    pub(crate) fn is_used(&self, label: Label) -> bool {
        self.byte(label) & USED != 0
    }

    /// The kind of `label`'s values: raw bytes until another is declared.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.kind_of(label),
    ))]
    pub(crate) fn kind(&self, label: Label) -> ValueKind {
        let low = self.byte(label) & !USED;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_low(self.byte_at(label.number() as int));
        }
        ValueKind::of_tag(kinds_in(low))
    }

    /// `label`'s byte.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.byte_at(label.number() as int),
    ))]
    fn byte(&self, label: Label) -> u8 {
        match self.bytes.get(label.index()) {
            Some(b) => *b,
            None => 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Labels {
    /// The header's labels and the table's list of pages, as the store's area holds them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(area): Tracked<&Span>
        requires
            store.wf(),
            is_area(*area, store.id()),
        ensures
            r.0@ == area.bytes().subrange(0, HEAD as int),
            r.1@.len() == TABLE_PAGES,
            forall|k: int| 0 <= k < TABLE_PAGES
                ==> #[trigger] r.1@[k] == u32_of(area.bytes().subrange(HEAD + 4 * k, HEAD + 4 * k + 4)),
    ))]
    fn read_head<M: Memory>(store: &Store<M>) -> (Vec<u8>, Vec<u32>) {
        let mut bytes = vec![0; HEAD];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area));
        store.read_aside(GRAPH_AREA, bytes.as_mut_slice());
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area));
        let pages = Self::read_list(store);
        (bytes, pages)
    }

    /// The table's list of pages, as the store's area holds it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(area): Tracked<&Span>
        requires
            store.wf(),
            is_area(*area, store.id()),
        ensures
            r@.len() == TABLE_PAGES,
            forall|k: int| 0 <= k < TABLE_PAGES
                ==> #[trigger] r@[k] == u32_of(area.bytes().subrange(HEAD + 4 * k, HEAD + 4 * k + 4)),
    ))]
    fn read_list<M: Memory>(store: &Store<M>) -> Vec<u32> {
        let mut list = [0u8; LIST];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(area));
        store.read_aside(GRAPH_AREA + HEAD_AT, &mut list);
        let mut pages: Vec<u32> = Vec::new();
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                is_area(*area, store.id()),
                list@ == area.bytes().subrange(HEAD as int, HEAD + LIST),
                k <= TABLE_PAGES,
                pages@.len() == k,
                forall|j: int| 0 <= j < k
                    ==> #[trigger] pages@[j] == u32_of(area.bytes().subrange(HEAD + 4 * j, HEAD + 4 * j + 4)),
            decreases TABLE_PAGES - k,
        ))]
        while k < TABLE_PAGES {
            let id = le::u32_at(&list, 4 * k);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(window(list@, 4 * k as int, 4) == area.bytes().subrange(HEAD + 4 * k, HEAD + 4 * k + 4));
            }
            pages.push(id);
            k += 1;
        }
        pages
    }

    /// The table a reopened store holds, given the tokens of its pages: those of `was`, the
    /// table the store held when it was saved.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(spans): Tracked<Map<int, Span>>, Ghost(was): Ghost<Labels>
        requires
            store.wf(),
            was.wf(),
            was.at(store.id()),
            spans == was.tokens(),
        ensures
            r.wf(),
            r.at(store.id()),
            forall|l: Label| #[trigger] r.width_of(l) == was.width_of(l),
            forall|l: Label| #[trigger] r.used(l) == was.used(l),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    pub(crate) fn load<M: Memory>(store: &Store<M>) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked (spans, area) = was.parted(spans);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&area));
        let (mut bytes, pages) = Self::read_head(store);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pages@ =~= was.pages@);
            assert(bytes@.subrange(0, HEAD as int) =~= was.bytes@.subrange(0, HEAD as int));
        }
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf(),
                was.wf(),
                was.at(store.id()),
                spans == was.spans@,
                pages@ == was.pages@,
                k <= TABLE_PAGES,
                filled(bytes@, was.pages@, spans, k as int, was.bytes@.subrange(0, HEAD as int)),
            decreases TABLE_PAGES - k,
        ))]
        while k < TABLE_PAGES {
            let id = pages[k];
            if id != 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(was.page_ok(k as int));
                    assert(spans.contains_key(k as int));
                }
                let at = PageId::new(id).offset();
                let mut page = [0u8; PER_PAGE];
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(spans.tracked_borrow(k as int)));
                store.read_aside(at, &mut page);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(page@ =~= spans[k as int].bytes());
                    assert(spans.insert(k as int, spans[k as int]) =~= spans);
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost listed = was.pages@;
                    let ghost span = spans[k as int];
                    let ghost head = was.bytes@.subrange(0, HEAD as int);
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(listed), Ghost(spans), Ghost(span), Ghost(head));
                Self::place(&mut bytes, k, &page);
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {spans: Tracked(spans), area: Tracked(area)}
        let r = Self {
            bytes,
            pages,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            area: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] r.pages@[j] != 0 implies r.page_ok(j) by {
                assert(was.page_ok(j));
            }
            assert(r.wf());
            r.lemma_alike(&was);
        }
        r
    }

    /// The table a store opened with nothing saved holds, given the token of its area: each page
    /// the area lists is taken in `marks`, so that it is the graph's apart from all taken before,
    /// and held aside from the bytes the graph owns. None when one is not.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(area): Tracked<Span>, Tracked(gap): Tracked<Span>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            is_area(area, old(store).id()),
            is_gap(gap, old(store).id()),
            agrees(old(store).owned(), contents),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            r matches Some(labels) ==> labels.wf() && labels.at(final(store).id()),
            r matches Some(labels) ==> forall|l: Label| #[trigger] labels.entry_of(l)
                == table_byte(area.bytes(), contents, l.number() as int),
            forall|u: int| 0 <= u < old(marks).len() / 16 && #[trigger] final(marks).taken(u)
                ==> old(marks).taken(u) || in_table(area.bytes(), TABLE_PAGES as int, u),
            table_left(area.bytes(), *old(marks)) ==> r is Some,
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[expect(
        clippy::too_many_lines,
        reason = "most of the lines are the proof that the table a graph left is read back"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn checked<M: Memory>(store: &mut Store<M>, marks: &mut Marks) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *store;
            let ghost first = *marks;
            let tracked mut spans: Map<int, Span> = Map::tracked_empty();
            lemma_narrowed_same(store, marks);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&area));
        let (mut bytes, pages) = Self::read_head(&*store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost head = area.bytes().subrange(0, HEAD as int);
            assert(bytes@.subrange(0, HEAD as int) =~= head);
            if table_left(area.bytes(), first) {
                assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] pages@[j] != 0
                    implies marks.fits(pages@[j] * PAGE, PAGE as int) by {
                    assert(listed(area.bytes(), j) == pages@[j]);
                }
            }
        }
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                narrowed(store, &before, marks, &first),
                is_area(area, store.id()),
                head == area.bytes().subrange(0, HEAD as int),
                pages@.len() == TABLE_PAGES,
                forall|j: int| 0 <= j < TABLE_PAGES
                    ==> #[trigger] pages@[j] == u32_of(area.bytes().subrange(HEAD + 4 * j, HEAD + 4 * j + 4)),
                k <= TABLE_PAGES,
                filled(bytes@, pages@, spans, k as int, head),
                agrees(store.owned(), contents),
                forall|u: int| 0 <= u < first.len() / 16 && #[trigger] marks.taken(u)
                    ==> first.taken(u) || in_table(area.bytes(), k as int, u),
                table_left(area.bytes(), first) ==> forall|j: int| k <= j < TABLE_PAGES && #[trigger] pages@[j] != 0
                    ==> marks.fits(pages@[j] * PAGE, PAGE as int),
                forall|j: int| 0 <= j < k && #[trigger] pages@[j] != 0
                    ==> pages@[j] * PAGE + PAGE <= contents.len()
                    && spans[j].bytes() == contents.subrange(pages@[j] * PAGE, pages@[j] * PAGE + PAGE),
                forall|j: int| #[trigger] spans.contains_key(j) ==> 0 <= j < k && pages@[j] != 0,
                forall|j: int| 0 <= j < k && #[trigger] pages@[j] != 0 ==> {
                    &&& spans.contains_key(j)
                    &&& spans[j].id() == store.id()
                    &&& spans[j].start() == pages@[j] * PAGE
                },
            decreases TABLE_PAGES - k,
        ))]
        while k < TABLE_PAGES {
            let id = pages[k];
            if id != 0 {
                let at = u64::from(id) * PAGE;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost was = spans;
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(&mut spans), Ghost(k as int));
                let taken = store.set_aside(marks, at, PAGE);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &before, marks, &m1, &first);
                    assert(pages@[k as int] == listed(area.bytes(), k as int));
                }
                if !taken {
                    return None;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_took_page(area.bytes(), (first, m1, *marks), k as int);
                    lemma_left_on(area.bytes(), (first, m1, *marks), pages@, k as int);
                    let b = spans[k as int].bytes();
                    assert(s1.owned().dom().contains((at + PAGE - 1) as nat));
                    assert forall|i: int| 0 <= i < PAGE implies #[trigger] b[i] == contents[at + i] by {
                        assert(s1.owned().dom().contains((at + i) as nat));
                    }
                    assert(b =~= contents.subrange(at as int, at + PAGE));
                }
                let mut page = [0u8; PER_PAGE];
                #[cfg(verus_keep_ghost)]
                proof_with!(Tracked(spans.tracked_borrow(k as int)));
                store.read_aside(at, &mut page);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost span = spans[k as int];
                    assert(page@ =~= span.bytes());
                    assert(filled(bytes@, pages@, was, k as int, head));
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(pages@), Ghost(was), Ghost(span), Ghost(head));
                Self::place(&mut bytes, k, &page);
            }
            k += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost found = spans;
            spans.tracked_insert(-2, gap);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {spans: Tracked(spans), area: Tracked(area)}
        let r = Self {
            bytes,
            pages,
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            area: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] r.pages@[j] != 0 implies r.page_ok(j) by {
                assert(found.contains_key(j));
            }
            assert(r.written());
            assert(r.wf());
            assert forall|l: Label| #[trigger] r.entry_of(l) == table_byte(area.bytes(), contents, l.number() as int) by {
                lemma_table_byte(r.bytes@, pages@, found, area.bytes(), contents, l.number() as int);
            }
        }
        Some(r)
    }

    /// Puts page `k` of the table, `page`, whose token is `span`, into `bytes`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        with Ghost(pages): Ghost<Seq<u32>>, Ghost(spans): Ghost<Map<int, Span>>, Ghost(span): Ghost<Span>, Ghost(head): Ghost<Seq<u8>>
        requires
            k < TABLE_PAGES,
            pages.len() == TABLE_PAGES,
            pages[k as int] != 0,
            page@ == span.bytes(),
            filled(old(bytes)@, pages, spans, k as int, head),
        ensures
            filled(final(bytes)@, pages, spans.insert(k as int, span), k + 1, head),
    ))]
    fn place(bytes: &mut Vec<u8>, k: usize, page: &[u8; PER_PAGE]) {
        Self::cover(bytes, k);
        let from = HEAD + k * PER_PAGE;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = bytes@;
        }
        le::put(bytes.as_mut_slice(), from, page);
        #[cfg(verus_keep_ghost)]
        proof! {
            let more = spans.insert(k as int, span);
            assert(bytes@ == placed(before, from as int, page@));
            assert(bytes@.subrange(from as int, from + PER_PAGE) =~= span.bytes());
            assert(bytes@.subrange(0, HEAD as int) =~= before.subrange(0, HEAD as int));
            assert(before.subrange(0, HEAD as int) =~= old(bytes)@.subrange(0, HEAD as int));
            assert forall|j: int| 0 <= j < k + 1 && #[trigger] pages[j] != 0 implies {
                &&& start_of(j) + PER_PAGE <= bytes@.len()
                &&& bytes@.subrange(start_of(j), start_of(j) + PER_PAGE) == more[j].bytes()
            } by {
                if j < k {
                    assert(start_of(j) + PER_PAGE <= start_of(k as int)) by (nonlinear_arith)
                        requires j < k;
                    assert(bytes@.subrange(start_of(j), start_of(j) + PER_PAGE)
                        =~= old(bytes)@.subrange(start_of(j), start_of(j) + PER_PAGE));
                }
            }
            assert forall|n: int| HEAD <= n < bytes@.len() && (page_of(n) >= k + 1 || pages[page_of(n)] == 0)
                implies #[trigger] bytes@[n] == 0 by {
                lemma_page_of(n);
                if from <= n < from + PER_PAGE {
                    lemma_in_page(n, k as int);
                }
                assert(bytes@[n] == before[n]);
            }
        }
    }

    /// Lengthens `bytes` with zeros to hold page `k`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            k < TABLE_PAGES,
            HEAD <= old(bytes)@.len() <= HEAD + TABLE_PAGES * PER_PAGE,
            (old(bytes)@.len() - HEAD) % PER_PAGE as int == 0,
        ensures
            HEAD <= final(bytes)@.len() <= HEAD + TABLE_PAGES * PER_PAGE,
            (final(bytes)@.len() - HEAD) % PER_PAGE as int == 0,
            start_of(k as int) + PER_PAGE <= final(bytes)@.len(),
            final(bytes)@.len() >= old(bytes)@.len(),
            forall|n: int| 0 <= n < old(bytes)@.len() ==> #[trigger] final(bytes)@[n] == old(bytes)@[n],
            forall|n: int| old(bytes)@.len() <= n < final(bytes)@.len() ==> #[trigger] final(bytes)@[n] == 0,
            old(bytes)@.len() >= start_of(k as int) + PER_PAGE ==> final(bytes)@ == old(bytes)@,
    ))]
    fn cover(bytes: &mut Vec<u8>, k: usize) {
        let want = HEAD + (k + 1) * PER_PAGE;
        // Bound: constant: `k` is a label table page, below `TABLE_PAGES`.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k < TABLE_PAGES,
                want == start_of(k as int) + PER_PAGE,
                HEAD <= bytes@.len() <= HEAD + TABLE_PAGES * PER_PAGE,
                (bytes@.len() - HEAD) % PER_PAGE as int == 0,
                bytes@.len() >= old(bytes)@.len(),
                old(bytes)@.len() >= want ==> bytes@ == old(bytes)@,
                forall|n: int| 0 <= n < old(bytes)@.len() ==> #[trigger] bytes@[n] == old(bytes)@[n],
                forall|n: int| old(bytes)@.len() <= n < bytes@.len() ==> #[trigger] bytes@[n] == 0,
            decreases want - bytes@.len(),
        ))]
        while bytes.len() < want {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(bytes@.len() + PER_PAGE <= want) by (nonlinear_arith)
                    requires
                        bytes@.len() < want,
                        (bytes@.len() - 1984) % 4096 == 0,
                        (want - 1984) % 4096 == 0,
                        1984 <= bytes@.len();
            }
            bytes.extend_from_slice(&[0u8; PER_PAGE]);
        }
    }

    /// An empty table, written to a new store.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(area): Tracked<Span>, Tracked(gap): Tracked<Span>
        requires
            old(store).wf(),
            is_area(area, old(store).id()),
            is_gap(gap, old(store).id()),
        ensures
            area_written(final(store), old(store)),
            r.wf(),
            r.at(final(store).id()),
    ))]
    pub(crate) fn format<M: Memory>(store: &mut Store<M>) -> Self {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut area = area;
            let ghost was = area.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut area));
        store.write_aside(GRAPH_AREA, &[0u8; HEAD + LIST]);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut spans = Map::<int, Span>::tracked_empty();
            spans.tracked_insert(-2, gap);
        }
        #[cfg(verus_keep_ghost_body)]
        proof_with! {spans: Tracked(spans), area: Tracked(area)}
        let r = Self {
            bytes: vec![0; HEAD],
            pages: vec![0; TABLE_PAGES],
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            spans: erased!(Tracked),
            #[cfg(all(verus_keep_ghost, not(verus_keep_ghost_body)))]
            area: erased!(Tracked),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_written_inside(was, 0, Seq::new((HEAD + LIST) as nat, |_i: int| 0u8));
            assert(r.area@.bytes() =~= Seq::new((HEAD + LIST) as nat, |_i: int| 0u8));
            assert(r.area@.bytes().subrange(0, HEAD as int) =~= r.bytes@.subrange(0, HEAD as int));
            assert forall|k: int| 0 <= k < TABLE_PAGES implies
                #[trigger] u32_of(r.area@.bytes().subrange(HEAD + 4 * k, HEAD + 4 * k + 4)) == r.pages@[k] by {
                le::lemma_zeros(r.area@.bytes().subrange(HEAD + 4 * k, HEAD + 4 * k + 4));
            }
        }
        r
    }

    /// The tokens of the table's pages, for the graph to save with its memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(with -> spans: Tracked<Map<int, Span>>
        ensures
            spans@ == self.tokens(),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::unused_self,
            clippy::unused_unit,
            clippy::semicolon_if_nothing_returned,
            reason = "the tokens it gives up, beside the unit, exist only in proofs"
        )
    )]
    pub(crate) fn release(self) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked Labels { spans: Tracked(spans), area: Tracked(area), .. } = self;
            spans.tracked_insert(-1, area);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(|= Tracked(spans));
        ()
    }

    /// Makes sure `label`'s byte has a place, taking a page of the table for it if none does.
    ///
    /// # Errors
    ///
    /// As [`Store::ensure`]; nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(),
            old(self).at(old(store).id()),
        ensures
            area_grown(final(store), old(store)),
            final(self).wf(),
            final(self).at(final(store).id()),
            r is Ok ==> final(self).ready(label),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| #[trigger] final(self).used(l) == old(self).used(l),
            forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| old(self).ready(l) ==> #[trigger] final(self).ready(l),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    #[inline]
    pub(crate) fn reach<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: Label,
    ) -> Result<(), Error> {
        let n = label.index();
        if n < HEAD {
            return Ok(());
        }
        let k = (n - HEAD) / PER_PAGE;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_page_of(n as int);
        }
        if self.pages[k] != 0 {
            return Ok(());
        }
        self.add_page(store, label)
    }

    /// Takes the page of the table that `label`'s byte lies in, which has none yet.
    ///
    /// # Errors
    ///
    /// As [`Store::ensure`]; nothing changes then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(),
            old(self).at(old(store).id()),
            label.number() >= HEAD,
            old(self).pages@[page_of(label.number() as int)] == 0,
        ensures
            area_grown(final(store), old(store)),
            final(self).wf(),
            final(self).at(final(store).id()),
            r is Ok ==> final(self).ready(label),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| #[trigger] final(self).used(l) == old(self).used(l),
            forall|l: Label| #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| old(self).ready(l) ==> #[trigger] final(self).ready(l),
    ))]
    #[cold]
    #[inline(never)]
    fn add_page<M: Memory>(&mut self, store: &mut Store<M>, label: Label) -> Result<(), Error> {
        let n = label.index();
        let k = (n - HEAD) / PER_PAGE;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_page_of(n as int);
        }
        store.ensure(1)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(span)))]
        let page = store.take_page();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut span = span;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut span));
        store.write_aside(page.offset(), &[0u8; PER_PAGE]);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.bytes@;
            assert(span.bytes() =~= Seq::new(PER_PAGE as nat, |_i: int| 0u8));
        }
        Self::cover(&mut self.bytes, k);
        if let Some(slot) = self.pages.get_mut(k) {
            *slot = page.get();
        }
        // Written through at once: a memory copied, saved or opened again while the graph lives
        // (`Clone`, `Graph::save`, a file, a canister's upgrade) names the page as the table does.
        let slot = HEAD_AT + 4 * ((u64::from(label.id()) - HEAD_AT) / PAGE);
        let id = page.get();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost listed = self.area@.bytes();
            assert(slot == HEAD + 4 * k);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.area.borrow_mut()));
        store.write_aside(GRAPH_AREA + slot, &le::u32_to(id));
        #[cfg(verus_keep_ghost)]
        proof! {
            le::lemma_u32();
            let data = u32_bytes(id);
            lemma_written_inside(listed, HEAD + 4 * k, data);
            lemma_written_outside(listed, HEAD + 4 * k, data, 0, HEAD as int);
            assert(self.area@.bytes().subrange(0, HEAD as int) =~= self.bytes@.subrange(0, HEAD as int));
            assert forall|j: int| 0 <= j < TABLE_PAGES implies
                #[trigger] u32_of(self.area@.bytes().subrange(HEAD + 4 * j, HEAD + 4 * j + 4)) == self.pages@[j] by {
                if j != k {
                    lemma_written_outside(listed, HEAD + 4 * k, data, HEAD + 4 * j, 4);
                }
            }
            assert(self.written());
            self.spans.borrow_mut().tracked_insert(k as int, span);
            lemma_page_of(n as int);
            // The page's bytes were 0, as the bytes the cover added are.
            assert forall|i: int| start_of(k as int) <= i < start_of(k as int) + PER_PAGE implies #[trigger] self.bytes@[i] == 0 by {
                lemma_in_page(i, k as int);
                if i < before.len() {
                    assert(old(self).pages@[page_of(i)] == 0);
                }
            }
            assert(self.bytes@.subrange(start_of(k as int), start_of(k as int) + PER_PAGE) =~= span.bytes());
            assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] self.pages@[j] != 0 implies self.page_ok(j) by {
                if j != k {
                    assert(old(self).page_ok(j));
                    assert(self.bytes@.subrange(start_of(j), start_of(j) + PER_PAGE)
                        =~= before.subrange(start_of(j), start_of(j) + PER_PAGE));
                }
            }
            assert forall|i: int| HEAD <= i < self.bytes@.len() && self.pages@[page_of(i)] == 0
                implies #[trigger] self.bytes@[i] == 0 by {
                lemma_page_of(i);
                if i < before.len() {
                    assert(old(self).pages@[page_of(i)] == 0);
                }
            }
            assert(self.wf());
            assert forall|i: int| 0 <= i < 0x10000 implies #[trigger] self.byte_at(i) == old(self).byte_at(i) by {
                if i < before.len() {
                } else if i < self.bytes@.len() {
                    assert(self.bytes@[i] == 0);
                }
            }
            assert forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l) by {
                assert(self.byte_at(l.number() as int) == old(self).byte_at(l.number() as int));
            }
            assert forall|l: Label| #[trigger] self.used(l) == old(self).used(l) by {
                assert(self.byte_at(l.number() as int) == old(self).byte_at(l.number() as int));
            }
        }
        Ok(())
    }

    /// Declares the width of `label`'s values.
    ///
    /// # Errors
    ///
    /// [`Error::LabelInUse`] when edges of `label` were added with another width; as
    /// [`Store::ensure`] when the table needs a page the memory cannot hold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(),
            old(self).at(old(store).id()),
        ensures
            area_grown(final(store), old(store)),
            final(self).wf(),
            final(self).at(final(store).id()),
            r is Ok ==> final(self).width_of(label) == width,
            r is Err ==> final(self).width_of(label) == old(self).width_of(label),
            forall|l: Label| old(self).used(l) ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| l != label ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| #[trigger] final(self).used(l) == old(self).used(l),
            r is Ok ==> final(self).ready(label),
            r is Err || old(self).used(label) ==> final(self).entry_of(label) == old(self).entry_of(label),
            r is Ok && !old(self).used(label) ==> final(self).kind_of(label)
                == if kind == ValueKind::RawBytes && old(self).width_of(label) == width { old(self).kind_of(label) } else { kind },
            forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| old(self).ready(l) ==> #[trigger] final(self).ready(l),
    ))]
    pub(crate) fn declare<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: Label,
        width: Width,
        kind: ValueKind,
    ) -> Result<(), Error> {
        self.reach(store, label)?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        let byte = self.byte(label);
        #[cfg(verus_keep_ghost)]
        proof! {
            Width::lemma_of_size(0);
            assert(0u8 & 0x80u8 == 0) by (bit_vector);
        }
        if byte & USED != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(mid.entry_of(label) == old(self).entry_of(label));
                assert(old(self).used(label));
            }
            return if self.width(label).bytes() == width.bytes() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(Width::of_size(width.size()) == width);
                    assert(Width::of_size(self.width_of(label).size()) == self.width_of(label));
                }
                Ok(())
            } else {
                Err(Error::LabelInUse)
            };
        }
        // Raw bytes declared at the width the label has keep its kind: the low-level interface
        // checks a width only.
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_low(byte);
        }
        let tag =
            if matches!(kind, ValueKind::RawBytes) && self.width(label).bytes() == width.bytes() {
                kinds_in(byte & !USED)
            } else {
                kind.tag()
            };
        let tag = if tag < KINDS { tag } else { 0 };
        let bits = number_of(width, tag);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bits & USED == 0 && bits & !USED == bits) by (bit_vector)
                requires bits < 126u8;
            if matches!(kind, ValueKind::RawBytes) && mid.width_of(label) == width {
                assert(Width::of_size(width.size()) == width);
            }
        }
        self.set(store, label, bits);
        #[cfg(verus_keep_ghost)]
        proof! {
            Width::lemma_of_size(width.size());
            assert(self.byte_at(label.number() as int) == bits);
            assert(Width::of_size(width.size()) == width);
            assert forall|l: Label| l != label implies #[trigger] self.entry_of(l) == old(self).entry_of(l) by {
                Label::lemma_numbered(l, label);
                assert(self.byte_at(l.number() as int) == mid.byte_at(l.number() as int));
                assert(mid.entry_of(l) == old(self).entry_of(l));
            }
            assert forall|l: Label| l != label implies #[trigger] self.width_of(l) == old(self).width_of(l) by {
                Label::lemma_numbered(l, label);
                assert(self.byte_at(l.number() as int) == mid.byte_at(l.number() as int));
                assert(mid.width_of(l) == old(self).width_of(l));
            }
            assert(byte == mid.byte_at(label.number() as int));
            assert(!mid.used(label));
            assert(!self.used(label));
            assert forall|l: Label| #[trigger] self.used(l) == old(self).used(l) by {
                Label::lemma_numbered(l, label);
                assert(mid.used(l) == old(self).used(l));
                if l != label {
                    assert(self.byte_at(l.number() as int) == mid.byte_at(l.number() as int));
                }
            }
            assert forall|l: Label| old(self).used(l) implies #[trigger] self.width_of(l) == old(self).width_of(l) by {
                assert(mid.used(l));
                if l == label {
                    assert(false);
                }
            }
            assert forall|l: Label| old(self).ready(l) implies #[trigger] self.ready(l) by {
                assert(mid.ready(l));
            }
            assert(mid.entry_of(label) == old(self).entry_of(label));
            lemma_low(bits);
            assert(self.entry_of(label) == bits);
            assert(self.kind_of(label) == ValueKind::tagged(tag));
            if matches!(kind, ValueKind::RawBytes) && old(self).width_of(label) == width {
                assert(old(self).kind_of(label) == ValueKind::tagged(tag_in(byte & !USED)));
            }
        }
        Ok(())
    }

    /// What `label`'s byte says of it, to put back with [`Self::restore`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.byte() == self.entry_of(label),
            r.byte() & 0x80u8 == 0 <==> !self.used(label),
    ))]
    pub(crate) fn entry(&self, label: Label) -> Entry {
        Entry(self.byte(label))
    }

    /// Puts back what `label`'s byte said when `entry` was taken of it, no edges of it having
    /// been added since.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(),
            old(self).at(old(store).id()),
            old(self).ready(label),
            !old(self).used(label),
            entry.byte() & 0x80u8 == 0,
        ensures
            area_written(final(store), old(store)),
            final(self).wf(),
            final(self).at(final(store).id()),
            final(self).entry_of(label) == entry.byte(),
            forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| l != label ==> #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| #[trigger] final(self).used(l) == old(self).used(l),
            forall|l: Label| old(self).ready(l) ==> #[trigger] final(self).ready(l),
    ))]
    pub(crate) fn restore<M: Memory>(&mut self, store: &mut Store<M>, label: Label, entry: Entry) {
        self.set(store, label, entry.0);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|l: Label| l != label implies #[trigger] self.entry_of(l) == old(self).entry_of(l) by {
                Label::lemma_numbered(l, label);
            }
            assert forall|l: Label| l != label implies #[trigger] self.width_of(l) == old(self).width_of(l) by {
                Label::lemma_numbered(l, label);
            }
            assert forall|l: Label| #[trigger] self.used(l) == old(self).used(l) by {
                Label::lemma_numbered(l, label);
            }
            assert forall|l: Label| old(self).ready(l) implies #[trigger] self.ready(l) by {}
        }
    }

    /// Records that edges of `label` were added, fixing its width.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(),
            old(self).at(old(store).id()),
            old(self).ready(label),
        ensures
            area_written(final(store), old(store)),
            final(self).wf(),
            final(self).at(final(store).id()),
            forall|l: Label| #[trigger] final(self).width_of(l) == old(self).width_of(l),
            forall|l: Label| #[trigger] final(self).kind_of(l) == old(self).kind_of(l),
            forall|l: Label| l != label ==> #[trigger] final(self).used(l) == old(self).used(l),
            final(self).used(label),
            forall|l: Label| l != label ==> #[trigger] final(self).entry_of(l) == old(self).entry_of(l),
            forall|l: Label| old(self).ready(l) ==> #[trigger] final(self).ready(l),
    ))]
    pub(crate) fn use_label<M: Memory>(&mut self, store: &mut Store<M>, label: Label) {
        let byte = self.byte(label);
        if byte & USED == 0 {
            let marked = byte | USED;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(marked & !USED == byte & !USED && marked & USED != 0) by (bit_vector)
                    requires marked == byte | USED;
            }
            self.set(store, label, marked);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|l: Label| l != label implies #[trigger] self.used(l) == old(self).used(l) by {
                    Label::lemma_numbered(l, label);
                }
                assert forall|l: Label| #[trigger] self.width_of(l) == old(self).width_of(l) by {
                    Label::lemma_numbered(l, label);
                }
                assert forall|l: Label| #[trigger] self.kind_of(l) == old(self).kind_of(l) by {
                    Label::lemma_numbered(l, label);
                    lemma_low(byte);
                    lemma_low(marked);
                }
                assert forall|l: Label| l != label implies #[trigger] self.entry_of(l) == old(self).entry_of(l) by {
                    Label::lemma_numbered(l, label);
                }
            }
        }
    }

    /// Sets `label`'s byte, in the heap and the store.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(),
            old(self).at(old(store).id()),
            old(self).ready(label),
        ensures
            area_written(final(store), old(store)),
            final(self).wf(),
            final(self).at(final(store).id()),
            final(self).pages@ == old(self).pages@,
            final(self).byte_at(label.number() as int) == byte,
            forall|n: int| n != label.number() ==> #[trigger] final(self).byte_at(n) == old(self).byte_at(n),
    ))]
    #[expect(clippy::indexing_slicing, reason = "Verus proves the index in bounds")]
    fn set<M: Memory>(&mut self, store: &mut Store<M>, label: Label, byte: u8) {
        let n = label.index();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = self.bytes@;
            if n >= HEAD {
                lemma_page_of(n as int);
                assert(self.page_ok(page_of(n as int)));
            }
        }
        self.bytes[n] = byte;
        if n < HEAD {
            let one = [byte];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(self.area.borrow_mut()));
            store.write_aside(GRAPH_AREA + u64::from(label.id()), &one);
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_set_head(old(self), n as int, one@);
            }
        } else {
            let k = (n - HEAD) / PER_PAGE;
            let at = PageId::new(self.pages[k]).offset() + (u64::from(label.id()) - HEAD_AT) % PAGE;
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n - HEAD, PER_PAGE as int);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let tracked mut span = self.spans.borrow_mut().tracked_remove(k as int);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(&mut span));
            store.write_aside(at, &[byte]);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(at - old(self).spans@[k as int].start() == n - start_of(k as int));
                self.spans.borrow_mut().tracked_insert(k as int, span);
                assert(old(self).written());
                assert(self.bytes@.subrange(0, HEAD as int) =~= before.subrange(0, HEAD as int));
                assert(self.written());
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < TABLE_PAGES && #[trigger] self.pages@[j] != 0 implies self.page_ok(j) by {
                assert(old(self).page_ok(j));
                if n >= HEAD && j == page_of(n as int) {
                    let s = start_of(j);
                    let off = n - s;
                    let sb = before.subrange(s, s + PER_PAGE);
                    let w = written(sb, off, seq![byte]);
                    assert(old(self).spans@[j].bytes() == sb);
                    assert(0 <= off < PER_PAGE);
                    assert(w.len() == PER_PAGE);
                    assert forall|i: int| 0 <= i < PER_PAGE implies
                        #[trigger] self.bytes@.subrange(s, s + PER_PAGE)[i] == w[i] by {
                        if i < off {
                            assert(w[i] == sb.take(off)[i]);
                        } else if i == off {
                            assert(w[i] == byte);
                        } else {
                            assert(w[i] == sb.skip(off + 1)[i - off - 1]);
                        }
                    }
                    assert(self.bytes@.subrange(s, s + PER_PAGE) =~= w);
                    assert(self.spans@[j].bytes() == w);
                    assert(self.page_ok(j));
                } else {
                    assert(self.spans@[j] == old(self).spans@[j]);
                    if n >= HEAD {
                        lemma_page_of(n as int);
                        if start_of(j) <= n < start_of(j) + PER_PAGE {
                            lemma_in_page(n as int, j);
                        }
                    }
                    assert(self.bytes@.subrange(start_of(j), start_of(j) + PER_PAGE)
                        =~= before.subrange(start_of(j), start_of(j) + PER_PAGE));
                }
            }
            assert forall|i: int| HEAD <= i < self.bytes@.len() && self.pages@[page_of(i)] == 0
                implies #[trigger] self.bytes@[i] == 0 by {
                if i == n {
                    lemma_page_of(n as int);
                }
            }
        }
    }
}
