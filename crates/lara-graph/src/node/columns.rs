//! Node columns: for each column, one value of a fixed width for some of the nodes.
//!
//! Node ids are cut into blocks of 256 (`n / 256`); a column keeps, for each block that has any
//! of its values, a head (a bitmap of the block's nodes that have one, where their values are,
//! and bounds on them) and the values: a value's room for each of the block's nodes, nothing
//! else, so that values of 1, 2, 4, 8 or 16 bytes fill an extent of their class exactly. A block's
//! values wider than 16 bytes outgrow a page, the largest extent, and take two, of 128 nodes
//! each; what they need beside is done apart, so that the narrower ones pay for none of it. Every
//! page and extent is held aside, outside the bytes the graph's records own; the graph names the root
//! in the store's header when it saves itself.
//!
//! ```text
//! root page        256 directory page ids (u32), one per 256 columns; 0 where none is; then
//!                  one past the last column declared (u32), from which on none is
//! directory page   256 cells of 16 bytes: width (u32, 0 while undeclared), the first index
//!                  page's id (u32), the top page's id (u32), the number of the values' kind
//!                  (u32, 0 for raw bytes)
//! top page         32 index page ids (u32), one per 2^27 nodes; the first is unused, its page
//!                  named in the cell, so that a column of fewer nodes reads no top page
//! index page       1024 table page ids (u32), one per 512 blocks
//! table page       512 entries (u64), one per block: its head's offset plus its class, 0 where
//!                  none is
//! head             32 bytes of bitmap, bit `x % 8` of byte `x / 8` set where node offset `x`
//!                  has a value, then the values' offset plus their class (u64), then, only
//!                  where they are wider than 16 bytes, those of the second extent of them
//!                  (u64), then two values: one no greater and one no less than each value the bitmap marks, compared as
//!                  big-endian numbers, so that a range scan passes over a block outside it
//! values           256 values of the column's width, node offset `x`'s at `x` times it; wider
//!                  than 16 bytes, 128, the second extent's those of the offsets from 128 on
//! ```
//!
//! The way to a value is thus through four or five pages and the head, each likely a cache miss of
//! its own. The heap keeps a copy of what they say ([`copies`]), read when the graph is opened
//! ([`fill`]) and kept with every write: a value is read from its own page alone, and one written
//! over touches the head's page and its own. The proofs keep the copy equal to the pages in all that
//! it has; what it lacks is read from them.

mod check;
mod copies;
mod fill;
#[cfg(verus_keep_ghost)]
mod named;
#[cfg(test)]
mod tests;
mod visit;
#[cfg(verus_keep_ghost)]
pub(crate) use visit::worth;
mod write;

use crate::error::Error;
use crate::node::aside;
#[cfg(verus_keep_ghost)]
use crate::node::aside::{bit_in, u32_in, u64_in};
#[cfg(verus_keep_ghost)]
use crate::node::postings::page_at;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u32_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
pub(crate) use crate::store::spell::{be, lemma_be_concat, lemma_be_room, lemma_room, room};
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, Span, size_of};
use crate::store::{Store, le};
use copies::Copies;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

numbered!(
    /// A column of node values: one value of a fixed width for some of the nodes. The public
    /// name of a column is [`crate::Property`], which adds its values' type.
    Column,
    "column",
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unreachable_pub, reason = "exported to the proofs only; callers name Property")
    )]
);

/// The widest value a column holds, in bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        unreachable_pub,
        reason = "exported to the proofs only; a property's type sets it"
    )
)]
pub const MAX_COLUMN_WIDTH: u8 = 32;

/// Columns per directory page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const CELLS: u64 = 256;

/// Where the root page keeps one past the last column declared: the word after the directories'.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TOP: u64 = 256;

/// Nodes per block.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BLOCK: u64 = 256;

/// Blocks per table page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ENTRIES: u64 = 512;

/// Table pages per index page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const TABLES: u64 = 1024;

/// Bytes of a head's bitmap; the entry of the block's values follows it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BITMAP: u64 = 32;

/// Where a head keeps the bound below its block's values, and the one above them past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FLOOR: u64 = 40;

/// The widest value whose block's values fill no more than a page, the largest extent: a block
/// of wider ones keeps those of its nodes from [`HALF`] on in a second extent.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const ONE_PAGE: u64 = 16;

/// Nodes of a block whose values one extent holds, where they take two.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const HALF: u64 = 128;

/// Where the head of a block whose values take two extents keeps the second's entry, and the
/// bounds past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const SECOND: u64 = 40;

/// Where the head of a block whose values take two extents keeps the bound below them, and the
/// one above them past it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const WIDE_FLOOR: u64 = 48;

/// What a column's cell in its directory page says of it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Cell {
    /// The directory page, or 0 while none is: all else is 0 then.
    dir: u32,
    /// The width of the column's values, or 0 while it is undeclared.
    width: u32,
    /// The column's first index page, or 0 while none is.
    index: u32,
    /// The column's top page, or 0 while none is.
    top: u32,
    /// The number of the values' kind, 0 for raw bytes.
    kind: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cell {
    /// The cell of a column whose directory page is none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.dir == 0 && r.width == 0 && r.index == 0 && r.top == 0 && r.kind == 0,
    ))]
    const fn none() -> Self {
        Self {
            dir: 0,
            width: 0,
            index: 0,
            top: 0,
            kind: 0,
        }
    }
}

/// Where a node's value would sit: its column, the column's directory page, width, kind and index
/// page, and the node's block and offset there. Found once ([`Columns::slot`]), it serves the
/// checks of a write or a read and then the write or read itself.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Slot {
    /// The column.
    column: u16,
    /// The column's directory page.
    dir: u32,
    /// The width of the column's values.
    width: u64,
    /// The number of the kind of the column's values, 0 for raw bytes.
    kind: u32,
    /// The column's first index page, or 0 while none is.
    index: u32,
    /// The column's top page, or 0 while none is.
    top: u32,
    /// The node's block.
    block: u64,
    /// The node's offset within its block.
    offset: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Slot {
    /// The width of the column's values.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.width_is(),
    ))]
    pub(crate) const fn width(&self) -> u64 {
        self.width
    }

    /// The number of the kind of the column's values, 0 for raw bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == self.kind_is(),
    ))]
    pub(crate) const fn kind(&self) -> u32 {
        self.kind
    }
}

/// The columns of a graph.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Columns {
    /// The root page's offset, or 0 while no column is declared.
    root: u64,
    /// The heap's copy of what leads to the values.
    copies: Copies,
    /// The pages' tokens: the root (key -1), directories (`d`), index pages (`256 + 32 c + i`),
    /// top pages (`0x30_0000 + c`) and table pages (`0x400_0000 + 32768 c + t`).
    #[cfg(verus_keep_ghost)]
    pages: Tracked<Map<int, Span>>,
    /// The tokens of the heads, by `0x100_0000 c + b`, and of the values, past them.
    #[cfg(verus_keep_ghost)]
    bodies: Tracked<Map<int, Span>>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Column {
    /// Each column has its own number.
    pub proof fn lemma_numbered(a: Self, b: Self)
        ensures
            a.number() == b.number() ==> a == b,
    {
    }
}

/// The key of column `c`'s index page `i`.
pub(crate) open spec fn index_key(c: int, i: int) -> int {
    256 + 32 * c + i
}

/// The key of column `c`'s top page.
pub(crate) open spec fn top_key(c: int) -> int {
    0x30_0000 + c
}

/// The key of column `c`'s table page `t`.
pub(crate) open spec fn table_key(c: int, t: int) -> int {
    0x400_0000 + 32768 * c + t
}

/// The key of column `c`'s head of block `b`.
pub(crate) open spec fn body_key(c: int, b: int) -> int {
    0x100_0000 * c + b
}

/// The key of column `c`'s values of block `b`: past every head's.
pub(crate) open spec fn values_key(c: int, b: int) -> int {
    0x100_0000_0000 + body_key(c, b)
}

/// The key of column `c`'s second extent of values of block `b`: past every first's.
pub(crate) open spec fn seconds_key(c: int, b: int) -> int {
    0x200_0000_0000 + body_key(c, b)
}

/// Whether a block's values, `w` bytes wide, take two extents.
pub(crate) open spec fn halved(w: int) -> bool {
    w > 16
}

/// The nodes of a block whose values, `w` bytes wide, one extent holds.
pub(crate) open spec fn stretch(w: int) -> int {
    if halved(w) { 128 } else { 256 }
}

/// A block's values, `w` bytes wide, of which `first` and `second` are the extents.
pub(crate) open spec fn joined_values(w: int, first: Seq<u8>, second: Seq<u8>) -> Seq<u8> {
    if halved(w) { first.subrange(0, 128 * w) + second.subrange(0, 128 * w) } else { first }
}

/// The class of an entry's extent.
pub(crate) open spec fn class_of(e: u64) -> int {
    (e % 16) as int
}

/// The offset of an entry's extent.
pub(crate) open spec fn at_of(e: u64) -> int {
    e - e % 16
}

/// Where the value of node offset `x` of width `w` sits in a block's values.
pub(crate) open spec fn value_at(w: int, x: int) -> int {
    x * w
}

/// Where a head keeps the bound below its values, and the one above them past it.
pub(crate) open spec fn floor_at(w: int) -> int {
    if halved(w) { 48 } else { 40 }
}

/// The `w` bytes of `bytes` at `at`, as a big-endian number.
pub(crate) open spec fn be_at(bytes: Seq<u8>, at: int, w: int) -> nat {
    be(bytes.subrange(at, at + w))
}

/// Whether each value the bitmap of `head`, of values `vals` `w` wide, marks lies between the
/// head's bounds.
pub(crate) open spec fn bounded(head: Seq<u8>, vals: Seq<u8>, w: int) -> bool {
    forall|x: int| 0 <= x < 256 && #[trigger] bit_in(head, x) ==> {
        &&& be_at(head, floor_at(w), w) <= be_at(vals, value_at(w, x), w)
        &&& be_at(vals, value_at(w, x), w) <= be_at(head, floor_at(w) + w, w)
    }
}

/// Whether entry `e` names an extent of `len` bytes held aside: of its class, where it says.
pub(crate) open spec fn extent_as(e: u64, len: int) -> bool {
    &&& 0 <= class_of(e) <= SLAB_CLASSES
    &&& len == size_of(class_of(e))
    &&& at_of(e) >= PAGE
    &&& at_of(e) < 0x10_0000_0000_0000
    &&& at_of(e) % 16 == 0
    &&& class_of(e) == SLAB_CLASSES ==> at_of(e) % (PAGE as int) == 0
}

/// Whether `bytes`, a head of values `w` wide, is as entry `e` says: an extent of `e`'s class,
/// with room for the bitmap, the values' entries and the bounds.
pub(crate) open spec fn body_as(e: u64, w: int, bytes: Seq<u8>) -> bool {
    &&& extent_as(e, bytes.len() as int)
    &&& 1 <= w <= 32
    &&& floor_at(w) + 2 * w <= bytes.len()
}

/// Whether `bytes`, an extent of the values `w` wide of a block, are as entry `e` says: an extent
/// of `e`'s class, with room for the values of as many nodes as it holds.
pub(crate) open spec fn values_as(e: u64, w: int, bytes: Seq<u8>) -> bool {
    &&& extent_as(e, bytes.len() as int)
    &&& 1 <= w <= 32
    &&& stretch(w) * w <= bytes.len()
}

impl Columns {
    /// The root page's bytes.
    pub(crate) closed spec fn root_bytes(&self) -> Seq<u8> {
        self.pages@[-1].bytes()
    }

    /// The page of directory `d`, or 0.
    pub(crate) closed spec fn dir_id(&self, d: int) -> u32 {
        if self.root == 0 { 0 } else { u32_in(self.root_bytes(), d) }
    }

    /// Column `c`'s cell's slot `k`: its width (0), its first index page (1) or its top page (2).
    pub(crate) closed spec fn cell(&self, c: int, k: int) -> u32 {
        if self.dir_id(c / 256) == 0 { 0 } else { u32_in(self.pages@[c / 256].bytes(), 4 * (c % 256) + k) }
    }

    /// Column `c`'s width, or 0 while it is undeclared.
    pub(crate) open spec fn width_of(&self, c: int) -> u32 {
        self.cell(c, 0)
    }

    /// The number of column `c`'s values' kind, 0 for raw bytes.
    pub(crate) open spec fn kind_of(&self, c: int) -> u32 {
        self.cell(c, 3)
    }

    /// Column `c`'s first index page, or 0.
    pub(crate) open spec fn index_of(&self, c: int) -> u32 {
        self.cell(c, 1)
    }

    /// Column `c`'s top page, or 0.
    pub(crate) open spec fn top_of(&self, c: int) -> u32 {
        self.cell(c, 2)
    }

    /// Column `c`'s index page `i`, or 0: the first as its cell names it, the others as its
    /// top page does.
    pub(crate) closed spec fn index_at(&self, c: int, i: int) -> u32 {
        if i == 0 {
            self.index_of(c)
        } else if self.top_of(c) == 0 {
            0
        } else {
            u32_in(self.pages@[top_key(c)].bytes(), i)
        }
    }

    /// Column `c`'s table page `t`, or 0.
    pub(crate) closed spec fn table_of(&self, c: int, t: int) -> u32 {
        let i = t / 1024;
        if self.index_at(c, i) == 0 { 0 } else { u32_in(self.pages@[index_key(c, i)].bytes(), t % 1024) }
    }

    /// Column `c`'s entry for block `b`.
    pub(crate) closed spec fn entry(&self, c: int, b: int) -> u64 {
        let t = b / 512;
        if self.table_of(c, t) == 0 { 0 } else { u64_in(self.pages@[table_key(c, t)].bytes(), b % 512) }
    }

    /// Column `c`'s head of block `b`, as its token holds it.
    pub(crate) closed spec fn body(&self, c: int, b: int) -> Seq<u8> {
        self.bodies@[body_key(c, b)].bytes()
    }

    /// The entry of column `c`'s values of block `b`, as its head holds it.
    pub(crate) closed spec fn vals_entry(&self, c: int, b: int) -> u64 {
        u64_in(self.body(c, b), 4)
    }

    /// The entry of column `c`'s second extent of values of block `b`, as its head holds it.
    pub(crate) closed spec fn second_entry(&self, c: int, b: int) -> u64 {
        u64_in(self.body(c, b), 5)
    }

    /// Column `c`'s first extent of values of block `b`, as its token holds it.
    pub(crate) closed spec fn first(&self, c: int, b: int) -> Seq<u8> {
        self.bodies@[values_key(c, b)].bytes()
    }

    /// Column `c`'s second extent of values of block `b`, as its token holds it.
    pub(crate) closed spec fn second(&self, c: int, b: int) -> Seq<u8> {
        self.bodies@[seconds_key(c, b)].bytes()
    }

    /// Column `c`'s values of block `b`, as their tokens hold them.
    pub(crate) closed spec fn vals(&self, c: int, b: int) -> Seq<u8> {
        joined_values(self.width_of(c) as int, self.first(c, b), self.second(c, b))
    }

    /// The key of the extent that holds the value of node offset `x` of column `c`'s block `b`.
    pub(crate) closed spec fn extent_key(&self, c: int, b: int, x: int) -> int {
        if x < stretch(self.width_of(c) as int) { values_key(c, b) } else { seconds_key(c, b) }
    }

    /// Where the value of node offset `x` of column `c`'s block `b` starts in the store.
    pub(crate) closed spec fn value_start(&self, c: int, b: int, x: int) -> int {
        let w = self.width_of(c) as int;
        if x < stretch(w) { at_of(self.vals_entry(c, b)) + x * w } else { at_of(self.second_entry(c, b)) + (x - 128) * w }
    }

    /// Node `n`'s value in column `c`, if it has one.
    pub(crate) closed spec fn value(&self, c: int, n: int) -> Option<Seq<u8>> {
        let w = self.width_of(c) as int;
        let (b, x) = (n / 256, n % 256);
        if w == 0 || self.entry(c, b) == 0 || !bit_in(self.body(c, b), x) {
            None
        } else {
            Some(self.vals(c, b).subrange(value_at(w, x), value_at(w, x) + w))
        }
    }

    /// A column without a width holds no values.
    pub(crate) proof fn lemma_undeclared(&self, c: int, n: int)
        requires
            self.width_of(c) == 0,
        ensures
            self.value(c, n) is None,
    {
    }

    /// The root page's offset, or 0.
    pub(crate) closed spec fn root_of(&self) -> u64 {
        self.root
    }

    /// The tokens of the pages and of the bodies.
    pub(crate) closed spec fn parts(&self) -> (Map<int, Span>, Map<int, Span>) {
        (self.pages@, self.bodies@)
    }

    /// Whether the root's token is held where the root is, of authority `id`.
    closed spec fn root_ok(&self, id: Loc) -> bool {
        self.root != 0 ==> {
            &&& self.pages@.contains_key(-1)
            &&& self.pages@[-1].id() == id
            &&& self.pages@[-1].start() == self.root
            &&& self.pages@[-1].bytes().len() == PAGE
            &&& self.root % PAGE == 0
            &&& self.root < 0x10_0000_0000_0000
        }
    }

    /// Whether directory `d`'s token is held, if the root names it.
    closed spec fn dir_ok(&self, id: Loc, d: int) -> bool {
        self.dir_id(d) != 0 ==> self.pages@.contains_key(d) && page_at(self.pages@[d], id, self.dir_id(d))
    }

    /// Whether column `c`'s width is one a column has, and its top page's token is held, if
    /// its cell names one: only a declared column has one, or a first index page.
    closed spec fn index_ok(&self, id: Loc, c: int) -> bool {
        &&& self.width_of(c) <= 32
        &&& self.index_of(c) != 0 ==> self.width_of(c) != 0
        &&& self.top_of(c) != 0 ==> {
            &&& self.width_of(c) != 0
            &&& self.pages@.contains_key(top_key(c))
            &&& page_at(self.pages@[top_key(c)], id, self.top_of(c))
        }
    }

    /// Whether column `c`'s index page `i`'s token is held, if it has one.
    closed spec fn index_page_ok(&self, id: Loc, c: int, i: int) -> bool {
        self.index_at(c, i) != 0 ==> self.pages@.contains_key(index_key(c, i))
            && page_at(self.pages@[index_key(c, i)], id, self.index_at(c, i))
    }

    /// Whether column `c`'s table page `t`'s token is held, if its index page names it.
    closed spec fn table_ok(&self, id: Loc, c: int, t: int) -> bool {
        self.table_of(c, t) != 0 ==> self.pages@.contains_key(table_key(c, t))
            && page_at(self.pages@[table_key(c, t)], id, self.table_of(c, t))
    }

    /// Whether every page the columns name is held, of authority `id`.
    pub(crate) closed spec fn pages_ok(&self, id: Loc) -> bool {
        &&& self.slot_ok(id)
        &&& self.root_ok(id)
        &&& forall|d: int| 0 <= d < 256 ==> #[trigger] self.dir_ok(id, d)
        &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] self.index_ok(id, c)
        &&& forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 ==> #[trigger] self.index_page_ok(id, c, i)
        &&& forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] self.table_ok(id, c, t)
    }

    /// Whether column `c`'s second extent of the values, `w` wide, of block `b` is held where
    /// the block's head says.
    pub(crate) closed spec fn second_ok(&self, id: Loc, c: int, b: int, w: int) -> bool {
        &&& self.bodies@.contains_key(seconds_key(c, b))
        &&& self.bodies@[seconds_key(c, b)].id() == id
        &&& self.bodies@[seconds_key(c, b)].start() == at_of(self.second_entry(c, b))
        &&& values_as(self.second_entry(c, b), w, self.second(c, b))
    }

    /// Whether column `c`'s head of block `b` is held where its entry says, and its values
    /// where the head says.
    pub(crate) closed spec fn body_ok(&self, id: Loc, c: int, b: int) -> bool {
        let e = self.entry(c, b);
        e != 0 ==> {
            &&& self.width_of(c) != 0
            &&& self.bodies@.contains_key(body_key(c, b))
            &&& self.bodies@[body_key(c, b)].id() == id
            &&& self.bodies@[body_key(c, b)].start() == at_of(e)
            &&& body_as(e, self.width_of(c) as int, self.body(c, b))
            &&& self.bodies@.contains_key(values_key(c, b))
            &&& self.bodies@[values_key(c, b)].id() == id
            &&& self.bodies@[values_key(c, b)].start() == at_of(self.vals_entry(c, b))
            &&& values_as(self.vals_entry(c, b), self.width_of(c) as int, self.first(c, b))
            &&& halved(self.width_of(c) as int) ==> self.second_ok(id, c, b, self.width_of(c) as int)
            &&& bounded(self.body(c, b), self.vals(c, b), self.width_of(c) as int)
        }
    }

    /// One past the last column declared, as the root page keeps it: 0 without a root.
    pub(crate) closed spec fn declared_to(&self) -> u32 {
        if self.root == 0 { 0 } else { u32_in(self.root_bytes(), 256) }
    }

    /// No column from [`Self::declared_to`] on is declared.
    pub(crate) closed spec fn top_ok(&self) -> bool {
        forall|c: int| self.declared_to() <= c < 65536 ==> #[trigger] self.width_of(c) == 0
    }

    /// Every page and body the columns name is held, of authority `id`, and no column past the
    /// last the root page names declared is.
    pub(crate) closed spec fn held(&self, id: Loc) -> bool {
        &&& self.pages_ok(id)
        &&& forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] self.body_ok(id, c, b)
        &&& self.top_ok()
    }

    /// What the heap's copy says of column `c`'s cell, if it has it, is what the pages say.
    pub(crate) closed spec fn cell_right(&self, c: int) -> bool {
        self.copies.cell_of(c) matches Some(cell) ==> {
            &&& cell.dir != 0
            &&& cell.dir == self.dir_id(c / 256)
            &&& cell.width == self.width_of(c)
            &&& cell.index == self.index_of(c)
            &&& cell.top == self.top_of(c)
            &&& cell.kind == self.kind_of(c)
        }
    }

    /// What the heap's copy says of column `c`'s block `b`, if it has it, is what the pages say.
    pub(crate) closed spec fn block_right(&self, c: int, b: int) -> bool {
        self.copies.block_of(c, b) matches Some(kept) ==> {
            &&& kept.head != 0
            &&& kept.head == self.entry(c, b)
            &&& 1 <= self.width_of(c) <= 16
            &&& kept.values == at_of(self.vals_entry(c, b))
            &&& kept.bitmap@ == self.body(c, b).subrange(0, 32)
        }
    }

    /// The heap's copy is right in all that it has but maybe column `c0`'s cell and block `b0`.
    pub(crate) closed spec fn copied_but(&self, c0: int, b0: int) -> bool {
        &&& forall|c: int| 0 <= c < 65536 && c != c0 ==> #[trigger] self.cell_right(c)
        &&& forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 && (c != c0 || b != b0)
            ==> #[trigger] self.block_right(c, b)
    }

    /// The heap's copy is right in all that it has.
    pub(crate) closed spec fn copied(&self) -> bool {
        &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] self.cell_right(c)
        &&& forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] self.block_right(c, b)
    }

    /// The heap's copy has nothing.
    pub(crate) closed spec fn uncopied(&self) -> bool {
        &&& forall|c: int| #[trigger] self.copies.cell_of(c) is None
        &&& forall|c: int, b: int| #[trigger] self.copies.block_of(c, b) is None
    }

    /// A copy that has nothing is right.
    pub(crate) proof fn lemma_uncopied(&self)
        requires
            self.uncopied(),
        ensures
            self.copied(),
    {
    }

    /// Column `c`'s cell says what `before`'s does, in the same directory page.
    closed spec fn cell_as(&self, before: &Self, c: int) -> bool {
        &&& self.dir_id(c / 256) == before.dir_id(c / 256)
        &&& self.width_of(c) == before.width_of(c)
        &&& self.index_of(c) == before.index_of(c)
        &&& self.top_of(c) == before.top_of(c)
        &&& self.kind_of(c) == before.kind_of(c)
    }

    /// The columns are `before` in all that the heap's copy may have, and in the copy, but for
    /// what the pages say of the pages column `c0` starts at and of its block `b0`.
    pub(crate) closed spec fn beside(&self, before: &Self, c0: int, b0: int) -> bool {
        &&& self.copies == before.copies
        &&& forall|c: int| 0 <= c < 65536 && before.width_of(c) != 0 ==> #[trigger] self.width_of(c) == before.width_of(c)
        &&& forall|c: int| 0 <= c < 65536 && before.width_of(c) != 0 ==> #[trigger] self.kind_of(c) == before.kind_of(c)
        &&& forall|c: int| 0 <= c < 65536 && c != c0 ==> #[trigger] self.index_of(c) == before.index_of(c)
        &&& forall|c: int| 0 <= c < 65536 && c != c0 ==> #[trigger] self.top_of(c) == before.top_of(c)
        &&& forall|d: int| 0 <= d < 256 && before.dir_id(d) != 0 ==> #[trigger] self.dir_id(d) == before.dir_id(d)
        &&& forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 && (c != c0 || b != b0)
            ==> #[trigger] self.entry(c, b) == before.entry(c, b)
        &&& forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 && (c != c0 || b != b0)
            ==> #[trigger] self.body(c, b) == before.body(c, b)
    }

    /// A copy right in all it had is right still in all but what changed.
    proof fn lemma_beside(&self, before: &Self, c0: int, b0: int)
        requires
            before.copied(),
            self.beside(before, c0, b0),
        ensures
            self.copied_but(c0, b0),
    {
        assert forall|c: int| 0 <= c < 65536 && c != c0 implies #[trigger] self.cell_right(c) by {
            assert(before.cell_right(c));
            assert(before.copies.cell_of(c) is Some ==> before.width_of(c) != 0) by {
                before.copies.lemma_declared(c);
            }
            assert(before.dir_id(c / 256) != 0 ==> self.dir_id(c / 256) == before.dir_id(c / 256));
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 && (c != c0 || b != b0)
            implies #[trigger] self.block_right(c, b) by {
            assert(before.block_right(c, b));
            assert(self.entry(c, b) == before.entry(c, b));
            assert(self.body(c, b) == before.body(c, b));
        }
    }

    /// The heap's copy is right once it took what the pages say of column `c0`'s cell and block
    /// `b0`, or lacks them, having been right in all else.
    proof fn lemma_copied(&self, before: &Self, c0: int, b0: int)
        requires
            before.copied_but(c0, b0),
            self.root == before.root,
            self.pages@ == before.pages@,
            self.bodies@ == before.bodies@,
            self.copies.cells_but(&before.copies, c0),
            self.copies.blocks_but(&before.copies, c0, b0),
            self.cell_right(c0),
            self.block_right(c0, b0),
        ensures
            self.copied(),
    {
        self.lemma_same_pages(before, arbitrary());
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.cell_right(c) by {
            if c != c0 {
                assert(before.cell_right(c));
                assert(self.copies.cell_of(c) == before.copies.cell_of(c));
            }
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.block_right(c, b) by {
            if c != c0 || b != b0 {
                assert(before.block_right(c, b));
                assert(self.copies.block_of(c, b) == before.copies.block_of(c, b));
                assert(self.body(c, b) == before.body(c, b));
            }
        }
    }

    /// The copy that is right in all it has is so but for any of it.
    proof fn lemma_beside_self(&self, c0: int, b0: int)
        requires
            self.copied(),
        ensures
            self.copied_but(c0, b0),
    {
    }

    /// The copy has no block numbered -1.
    proof fn lemma_block_none(&self, c: int)
        ensures
            self.block_right(c, -1),
    {
        self.copies.lemma_none_below(c);
    }

    /// The columns are `before` but for what the heap's copy has.
    pub(crate) closed spec fn same_but_copy(&self, before: &Self) -> bool {
        &&& self.root == before.root
        &&& self.pages@ == before.pages@
        &&& self.bodies@ == before.bodies@
        &&& forall|c: int| #[trigger] self.width_of(c) == before.width_of(c)
        &&& forall|c: int| #[trigger] self.index_of(c) == before.index_of(c)
        &&& forall|c: int| #[trigger] self.top_of(c) == before.top_of(c)
        &&& forall|c: int, t: int| #[trigger] self.table_of(c, t) == before.table_of(c, t)
        &&& forall|c: int, b: int| #[trigger] self.entry(c, b) == before.entry(c, b)
    }

    /// Changes beside each other are one.
    proof fn lemma_beside_all(&self, mid: &Self, before: &Self, c0: int, b0: int)
        requires
            mid.beside(before, c0, b0),
            self.beside(mid, c0, b0),
        ensures
            self.beside(before, c0, b0),
    {
        assert forall|d: int| 0 <= d < 256 && before.dir_id(d) != 0 implies #[trigger] self.dir_id(d) == before.dir_id(d) by {
            assert(mid.dir_id(d) == before.dir_id(d));
        }
    }

    /// Columns of the same root and tokens say the same, whatever the heap's copy of them has.
    proof fn lemma_same_pages(&self, other: &Self, id: Loc)
        requires
            self.root == other.root,
            self.pages@ == other.pages@,
            self.bodies@ == other.bodies@,
        ensures
            self.held(id) == other.held(id),
            forall|d: int| #[trigger] self.dir_id(d) == other.dir_id(d),
            forall|c: int| #[trigger] self.width_of(c) == other.width_of(c),
            forall|c: int| #[trigger] self.kind_of(c) == other.kind_of(c),
            forall|c: int| #[trigger] self.index_of(c) == other.index_of(c),
            forall|c: int| #[trigger] self.top_of(c) == other.top_of(c),
            forall|c: int, i: int| #[trigger] self.index_at(c, i) == other.index_at(c, i),
            forall|c: int, t: int| #[trigger] self.table_of(c, t) == other.table_of(c, t),
            forall|c: int, b: int| #[trigger] self.entry(c, b) == other.entry(c, b),
            forall|c: int, b: int| #[trigger] self.body(c, b) == other.body(c, b),
            forall|c: int, n: int| #[trigger] self.value(c, n) == other.value(c, n),
            self.declared_to() == other.declared_to(),
    {
        assert forall|d: int| #[trigger] self.dir_id(d) == other.dir_id(d) by {}
        assert forall|c: int, k: int| #[trigger] self.cell(c, k) == other.cell(c, k) by {
            assert(self.dir_id(c / 256) == other.dir_id(c / 256));
        }
        assert forall|c: int, i: int| #[trigger] self.index_at(c, i) == other.index_at(c, i) by {
            assert(self.cell(c, 1) == other.cell(c, 1) && self.cell(c, 2) == other.cell(c, 2));
        }
        assert forall|c: int, t: int| #[trigger] self.table_of(c, t) == other.table_of(c, t) by {
            assert(self.index_at(c, t / 1024) == other.index_at(c, t / 1024));
        }
        assert forall|c: int, b: int| #[trigger] self.entry(c, b) == other.entry(c, b) by {
            assert(self.table_of(c, b / 512) == other.table_of(c, b / 512));
        }
        assert forall|c: int| #[trigger] self.width_of(c) == other.width_of(c) by {
            assert(self.cell(c, 0) == other.cell(c, 0));
        }
        assert forall|c: int, n: int| #[trigger] self.value(c, n) == other.value(c, n) by {
            assert(self.width_of(c) == other.width_of(c));
            assert(self.entry(c, n / 256) == other.entry(c, n / 256));
        }
        assert forall|d: int| #[trigger] self.dir_ok(id, d) == other.dir_ok(id, d) by {
            assert(self.dir_id(d) == other.dir_id(d));
        }
        assert forall|c: int| #[trigger] self.index_ok(id, c) == other.index_ok(id, c) by {
            assert(self.cell(c, 0) == other.cell(c, 0));
            assert(self.cell(c, 1) == other.cell(c, 1));
            assert(self.cell(c, 2) == other.cell(c, 2));
        }
        assert forall|c: int, i: int| #[trigger] self.index_page_ok(id, c, i) == other.index_page_ok(id, c, i) by {
            assert(self.index_at(c, i) == other.index_at(c, i));
        }
        assert forall|c: int, t: int| #[trigger] self.table_ok(id, c, t) == other.table_ok(id, c, t) by {
            assert(self.table_of(c, t) == other.table_of(c, t));
        }
        assert forall|c: int, b: int| #[trigger] self.body_ok(id, c, b) == other.body_ok(id, c, b) by {
            assert(self.entry(c, b) == other.entry(c, b));
            assert(self.width_of(c) == other.width_of(c));
        }
        assert(self.root_bytes() == other.root_bytes());
        assert(self.top_ok() == other.top_ok()) by {
            assert(forall|c: int| #[trigger] other.width_of(c) == self.width_of(c));
        }
        assert(self.pages_ok(id) == other.pages_ok(id)) by {
            assert(forall|d: int| #[trigger] other.dir_ok(id, d) == self.dir_ok(id, d));
            assert(forall|c: int| #[trigger] other.index_ok(id, c) == self.index_ok(id, c));
            assert(forall|c: int, i: int| #[trigger] other.index_page_ok(id, c, i) == self.index_page_ok(id, c, i));
            assert(forall|c: int, t: int| #[trigger] other.table_ok(id, c, t) == self.table_ok(id, c, t));
        }
        assert(forall|c: int, b: int| #[trigger] other.body_ok(id, c, b) == self.body_ok(id, c, b));
    }

    /// Every page and body the columns name is held, of the store's authority.
    pub(crate) open spec fn wf<M: Memory>(&self, store: &Store<M>) -> bool {
        self.held(store.id())
    }

    /// The columns say what `other`'s do: the same widths, and the same values of nodes a
    /// column reaches.
    pub(crate) open spec fn same_view(&self, other: &Self) -> bool {
        &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] self.width_of(c) == other.width_of(c)
        &&& forall|c: int| 0 <= c < 65536 ==> #[trigger] self.kind_of(c) == other.kind_of(c)
        &&& forall|c: int, n: int| 0 <= c < 65536 && 0 <= n < 0x1_0000_0000 ==> #[trigger] self.value(c, n) == other.value(c, n)
    }

    /// `self` holds what `before` does past the cells, which are as they were but for widths
    /// given to columns that had none: the same pages past the directories and the same bodies.
    proof fn lemma_above(&self, before: &Self, id: Loc)
        requires
            before.held(id),
            forall|c: int, k: int| 0 <= c < 65536 && 1 <= k < 3 ==> #[trigger] self.cell(c, k) == before.cell(c, k),
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.cell(c, 0) == before.cell(c, 0)
                || (before.cell(c, 0) == 0 && self.cell(c, 0) <= 32),
            forall|k: int| k >= 256 ==> #[trigger] self.pages@.contains_key(k) == before.pages@.contains_key(k)
                && self.pages@[k] == before.pages@[k],
            self.bodies@ == before.bodies@,
        ensures
            forall|c: int| 0 <= c < 65536 ==> #[trigger] self.index_ok(id, c),
            forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 ==> #[trigger] self.index_page_ok(id, c, i),
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] self.table_ok(id, c, t),
            forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 ==> #[trigger] self.table_of(c, t) == before.table_of(c, t),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] self.body_ok(id, c, b),
            forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 ==> #[trigger] self.entry(c, b) == before.entry(c, b),
            forall|c: int, n: int| 0 <= c < 65536 && 0 <= n < 0x1_0000_0000 ==> #[trigger] self.value(c, n) == before.value(c, n),
    {
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
            assert(before.index_ok(id, c));
            assert(self.cell(c, 1) == before.cell(c, 1));
            assert(self.cell(c, 2) == before.cell(c, 2));
            assert(self.pages@.contains_key(top_key(c)) == before.pages@.contains_key(top_key(c)));
            assert(self.pages@[top_key(c)] == before.pages@[top_key(c)]);
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_at(c, i) == before.index_at(c, i) by {
            assert(self.cell(c, 1) == before.cell(c, 1));
            assert(self.cell(c, 2) == before.cell(c, 2));
            assert(self.pages@.contains_key(top_key(c)) == before.pages@.contains_key(top_key(c)));
            assert(self.pages@[top_key(c)] == before.pages@[top_key(c)]);
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_page_ok(id, c, i) by {
            assert(self.index_at(c, i) == before.index_at(c, i));
            assert(before.index_page_ok(id, c, i));
            assert(self.pages@.contains_key(index_key(c, i)) == before.pages@.contains_key(index_key(c, i)));
            assert(self.pages@[index_key(c, i)] == before.pages@[index_key(c, i)]);
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_of(c, t) == before.table_of(c, t) by {
            let i = t / 1024;
            assert(self.index_at(c, i) == before.index_at(c, i));
            assert(self.pages@.contains_key(index_key(c, i)) == before.pages@.contains_key(index_key(c, i)));
            assert(self.pages@[index_key(c, i)] == before.pages@[index_key(c, i)]);
        }
        assert forall|c: int, t: int| 0 <= c < 65536 && 0 <= t < 32768 implies #[trigger] self.table_ok(id, c, t) by {
            assert(self.table_of(c, t) == before.table_of(c, t));
            assert(before.table_ok(id, c, t));
            assert(self.pages@.contains_key(table_key(c, t)) == before.pages@.contains_key(table_key(c, t)));
            assert(self.pages@[table_key(c, t)] == before.pages@[table_key(c, t)]);
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.entry(c, b) == before.entry(c, b) by {
            assert(self.table_of(c, b / 512) == before.table_of(c, b / 512));
            assert(self.pages@.contains_key(table_key(c, b / 512)) == before.pages@.contains_key(table_key(c, b / 512)));
            assert(self.pages@[table_key(c, b / 512)] == before.pages@[table_key(c, b / 512)]);
        }
        assert forall|c: int, b: int| 0 <= c < 65536 && 0 <= b < 0x100_0000 implies #[trigger] self.body_ok(id, c, b) by {
            assert(self.entry(c, b) == before.entry(c, b));
            assert(before.body_ok(id, c, b));
            if before.entry(c, b) != 0 {
                assert(self.cell(c, 0) == before.cell(c, 0));
            }
        }
        assert forall|c: int, n: int| 0 <= c < 65536 && 0 <= n < 0x1_0000_0000 implies #[trigger] self.value(c, n) == before.value(c, n) by {
            let b = n / 256;
            assert(self.entry(c, b) == before.entry(c, b));
            assert(self.body(c, b) == before.body(c, b));
            assert(before.body_ok(id, c, b));
        }
    }

    /// Columns with no root hold nothing.
    pub(crate) proof fn lemma_none<M: Memory>(&self, store: &Store<M>)
        requires
            self.root_of() == 0,
            self.slot_ok(store.id()),
        ensures
            self.wf(store),
            forall|c: int| #[trigger] self.width_of(c) == 0,
            forall|c: int, n: int| #[trigger] self.value(c, n) is None,
    {
        assert forall|c: int, k: int| #[trigger] self.cell(c, k) == 0 by {}
        assert forall|c: int, i: int| #[trigger] self.index_at(c, i) == 0 by {
            assert(self.cell(c, 1) == 0 && self.cell(c, 2) == 0);
        }
        assert forall|c: int, t: int| #[trigger] self.table_of(c, t) == 0 by {
            assert(self.index_at(c, t / 1024) == 0);
        }
        assert forall|c: int, b: int| #[trigger] self.entry(c, b) == 0 by {
            assert(self.table_of(c, b / 512) == 0);
        }
        assert forall|c: int| #[trigger] self.width_of(c) == 0 by {
            assert(self.cell(c, 0) == 0);
        }
        assert forall|c: int, n: int| #[trigger] self.value(c, n) is None by {
            assert(self.width_of(c) == 0);
        }
        let id = store.id();
        assert forall|c: int| 0 <= c < 65536 implies #[trigger] self.index_ok(id, c) by {
            assert(self.cell(c, 0) == 0);
            assert(self.cell(c, 1) == 0);
            assert(self.cell(c, 2) == 0);
        }
        assert forall|c: int, i: int| 0 <= c < 65536 && 0 <= i < 32 implies #[trigger] self.index_page_ok(id, c, i) by {
            assert(self.index_at(c, i) == 0);
        }
    }

    /// Columns of the same root and tokens hold the same kinds.
    pub(crate) proof fn lemma_same_kinds(&self, other: &Self)
        requires
            self.root_of() == other.root_of(),
            self.parts() == other.parts(),
        ensures
            forall|c: int| #[trigger] self.kind_of(c) == other.kind_of(c),
    {
        assert(self.pages@ == other.pages@);
        assert forall|d: int| #[trigger] self.dir_id(d) == other.dir_id(d) by {}
        assert forall|c: int| #[trigger] self.kind_of(c) == other.kind_of(c) by {
            assert(self.dir_id(c / 256) == other.dir_id(c / 256));
        }
    }

    /// Columns of the same root and tokens are the same columns.
    pub(crate) proof fn lemma_same_parts<M: Memory>(&self, other: &Self, store: &Store<M>)
        requires
            self.root_of() == other.root_of(),
            self.parts() == other.parts(),
        ensures
            self.wf(store) == other.wf(store),
            forall|c: int| #[trigger] self.width_of(c) == other.width_of(c),
            forall|c: int, n: int| #[trigger] self.value(c, n) == other.value(c, n),
    {
        self.lemma_same_pages(other, store.id());
    }

    /// Word `16 g + j` of column `c`'s index page `i`, read among the 16 words from `16 g`, names
    /// its table page `1024 i + 16 g + j`.
    proof fn lemma_table_word(&self, c: int, i: int, page: Seq<u8>, words: Seq<u8>, g: int, j: int)
        requires
            0 <= i < 32,
            0 <= g < 64,
            0 <= j < 16,
            self.index_at(c, i) != 0,
            page == self.pages@[index_key(c, i)].bytes(),
            page.len() == 4096,
            words == page.subrange(64 * g, 64 * g + 64),
        ensures
            self.table_of(c, i * 1024 + 16 * g + j) == u32_of(window(words, 4 * j, 4)),
    {
        let u = i * 1024 + 16 * g + j;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(u, 1024, i, 16 * g + j);
        assert(window(words, 4 * j, 4) =~= page.subrange(4 * (16 * g + j), 4 * (16 * g + j) + 4));
    }

    /// The value of node offset `x` of column `c`'s block `b` lies whole in the extent
    /// [`Self::extent_key`] names, held, `y` past its start.
    proof fn lemma_extent(&self, id: Loc, c: int, b: int, x: int) -> (y: int)
        requires
            self.held(id),
            0 <= c < 65536,
            0 <= b < 0x100_0000,
            0 <= x < 256,
            self.entry(c, b) != 0,
        ensures
            y == self.value_start(c, b, x) - self.bodies@[self.extent_key(c, b, x)].start(),
            self.bodies@.contains_key(self.extent_key(c, b, x)),
            self.bodies@[self.extent_key(c, b, x)].id() == id,
            0 <= y,
            y + self.width_of(c) <= self.bodies@[self.extent_key(c, b, x)].bytes().len(),
            0 <= value_at(self.width_of(c) as int, x),
            value_at(self.width_of(c) as int, x) + self.width_of(c) <= self.vals(c, b).len(),
            self.vals(c, b).subrange(value_at(self.width_of(c) as int, x), value_at(self.width_of(c) as int, x) + self.width_of(c))
                == self.bodies@[self.extent_key(c, b, x)].bytes().subrange(y, y + self.width_of(c)),
    {
        let w = self.width_of(c) as int;
        assert(self.body_ok(id, c, b));
        let q = if x < stretch(w) { x } else { x - 128 };
        assert(0 <= q * w && q * w + w <= stretch(w) * w) by (nonlinear_arith)
            requires 0 <= q < stretch(w), 1 <= w;
        assert(x * w == q * w + if x < stretch(w) { 0 } else { 128 * w }) by (nonlinear_arith)
            requires q == if x < stretch(w) { x } else { x - 128 };
        assert(self.vals(c, b).subrange(x * w, x * w + w)
            =~= self.bodies@[self.extent_key(c, b, x)].bytes().subrange(q * w, q * w + w));
        q * w
    }

    /// `slot` is where node `n`'s value in `column` would sit, and the column is declared.
    pub(crate) closed spec fn at(&self, slot: &Slot, column: u16, n: u64) -> bool {
        &&& slot.column == column
        &&& slot.dir != 0
        &&& slot.dir == self.dir_id(column as int / 256)
        &&& slot.width == self.width_of(column as int)
        &&& 1 <= slot.width <= 32
        &&& slot.index == self.index_of(column as int)
        &&& slot.top == self.top_of(column as int)
        &&& slot.kind == self.kind_of(column as int)
        &&& slot.block == n / 256
        &&& slot.offset == n % 256
        &&& n < 0x1_0000_0000
    }
}

impl Slot {
    /// The width of the column's values.
    pub(crate) closed spec fn width_is(&self) -> u64 {
        self.width
    }

    /// The number of the kind of the column's values.
    pub(crate) closed spec fn kind_is(&self) -> u32 {
        self.kind
    }
}

} // verus!

held_aside!(
    Columns,
    bodies,
    256,
    crate::store::GRAPH_ROOTS + 8,
    "Columns of none declared.",
    "columns",
    copies: Copies::new(),
    uncopied
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// The directory page of `column`, or 0.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.pages_ok(store.id()),
        ensures
            r == self.dir_id(column as int / 256),
    ))]
    fn dir<M: Memory>(&self, store: &Store<M>, column: u16) -> u32 {
        if self.root == 0 {
            return 0;
        }
        let d = u64::from(column) / CELLS;
        let mut four = [0; 4];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(-1)));
        store.read_aside(self.root + 4 * d, &mut four);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(four@ =~= self.root_bytes().subrange(4 * d as int, 4 * d + 4));
            assert(window(four@, 0, 4) =~= four@);
        }
        le::u32_at(&four, 0)
    }

    /// Whether `column` and those beside it in its directory page have no such page: none of them
    /// is declared then.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
        ensures
            r ==> forall|c: int| #![trigger self.width_of(c)]
                0 <= c < 65536 && c / 256 == column as int / 256 ==> self.width_of(c) == 0,
    ))]
    pub(crate) fn none_beside<M: Memory>(&self, store: &Store<M>, column: u16) -> bool {
        self.dir(store, column) == 0
    }

    /// `column`'s cell in its directory page: in one read past the page's.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.pages_ok(store.id()),
        ensures
            r.dir == self.dir_id(column as int / 256),
            r.width != 0 ==> r.dir != 0,
            r.width == self.width_of(column as int),
            r.index == self.index_of(column as int),
            r.top == self.top_of(column as int),
            r.kind == self.kind_of(column as int),
    ))]
    #[inline]
    fn read_cell<M: Memory>(&self, store: &Store<M>, column: u16) -> Cell {
        let dir = self.dir(store, column);
        if dir == 0 {
            return Cell::none();
        }
        let x = u64::from(column) % CELLS;
        let mut cell = [0; 16];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked page = self.dir_page(store.id(), column as int / 256);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(page));
        store.read_aside(u64::from(dir) * 4096 + 16 * x, &mut cell);
        #[cfg(verus_keep_ghost)]
        proof! {
            let bytes = page.bytes();
            assert(cell@ =~= bytes.subrange(16 * x, 16 * x + 16));
            assert(window(cell@, 0, 4) =~= bytes.subrange(4 * (4 * x), 4 * (4 * x) + 4));
            assert(window(cell@, 4, 4) =~= bytes.subrange(4 * (4 * x + 1), 4 * (4 * x + 1) + 4));
            assert(window(cell@, 8, 4) =~= bytes.subrange(4 * (4 * x + 2), 4 * (4 * x + 2) + 4));
            assert(window(cell@, 12, 4) =~= bytes.subrange(4 * (4 * x + 3), 4 * (4 * x + 3) + 4));
        }
        Cell {
            dir,
            width: le::u32_at(&cell, 0),
            index: le::u32_at(&cell, 4),
            top: le::u32_at(&cell, 8),
            kind: le::u32_at(&cell, 12),
        }
    }

    /// `column`'s width, or 0 while it is undeclared.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
        ensures
            r as u32 == self.width_of(column as int),
            r <= 32,
    ))]
    #[inline]
    pub(crate) fn width<M: Memory>(&self, store: &Store<M>, column: u16) -> u8 {
        self.shape(store, column).0
    }

    /// `column`'s width, 0 while it is undeclared, and the number of its values' kind, 0 for raw
    /// bytes: in one read of its cell.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
        ensures
            r.0 as u32 == self.width_of(column as int),
            r.0 <= 32,
            r.0 != 0 ==> r.1 == self.kind_of(column as int),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a width of at most 32; Verus has no `u8::try_from`"
    )]
    pub(crate) fn shape<M: Memory>(&self, store: &Store<M>, column: u16) -> (u8, u32) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_ok(store.id(), column as int));
        }
        let cell = self.read_cell(store, column);
        (cell.width as u8, cell.kind)
    }

    /// Where node `n`'s value in `column` would sit, if the column is declared.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
            self.copied(),
            n < 0x1_0000_0000,
        ensures
            r is None <==> self.width_of(column as int) == 0,
            r matches Some(s) ==> {
                &&& self.at(&s, column, n)
                &&& s.width_is() == self.width_of(column as int)
                &&& s.kind_is() == self.kind_of(column as int)
            },
    ))]
    #[inline]
    pub(crate) fn slot<M: Memory>(&self, store: &Store<M>, column: u16, n: u64) -> Option<Slot> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_ok(store.id(), column as int));
            assert(self.cell_right(column as int));
        }
        let cell = match self.copies.cell(column) {
            Some(cell) => cell,
            None => self.read_cell(store, column),
        };
        if cell.width == 0 {
            return None;
        }
        Some(Slot {
            column,
            dir: cell.dir,
            width: u64::from(cell.width),
            kind: cell.kind,
            index: cell.index,
            top: cell.top,
            block: n / BLOCK,
            offset: n % BLOCK,
        })
    }

    /// Index page `i` of the column whose top page is `top`, past the first, or 0.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(column): Ghost<u16>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            top == self.top_of(column as int),
            1 <= i < 32,
        ensures
            r == self.index_at(column as int, i as int),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the page's token from `self`"
    )]
    fn index_in<M: Memory>(&self, store: &Store<M>, top: u32, i: u64) -> u32 {
        if top == 0 {
            return 0;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_ok(store.id(), column as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.pages.borrow().tracked_borrow(top_key(column as int))
        ));
        aside::page_word(store, top, i)
    }

    /// Index page `i` of `slot`'s column, or 0.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            self.at(slot, slot.column, n),
            i < 32,
        ensures
            r == self.index_at(slot.column as int, i as int),
    ))]
    fn index<M: Memory>(&self, store: &Store<M>, slot: &Slot, i: u64) -> u32 {
        if i == 0 {
            return slot.index;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column));
        self.index_in(store, slot.top, i)
    }

    /// Table page `t` of a column whose index page `t / 1024` is `index`, or 0.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(column): Ghost<u16>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            index == self.index_at(column as int, t as int / 1024),
            t < 32768,
        ensures
            r == self.table_of(column as int, t as int),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the page's token from `self`"
    )]
    fn table<M: Memory>(&self, store: &Store<M>, index: u32, t: u64) -> u32 {
        if index == 0 {
            return 0;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_page_ok(store.id(), column as int, t as int / 1024));
        }
        let mut four = [0; 4];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.pages
                .borrow()
                .tracked_borrow(index_key(column as int, t as int / 1024))
        ));
        store.read_aside(u64::from(index) * 4096 + 4 * (t % TABLES), &mut four);
        #[cfg(verus_keep_ghost)]
        proof! {
            let bytes = self.pages@[index_key(column as int, t as int / 1024)].bytes();
            let k = t % 1024;
            assert(four@ =~= bytes.subrange(4 * k as int, 4 * k + 4));
            assert(window(four@, 0, 4) =~= four@);
        }
        le::u32_at(&four, 0)
    }

    /// As [`Self::find_table`], with `known`, a table page and its page if that is not 0, taken
    /// as it is where it is the one at `t`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            self.at(slot, slot.column, n),
            t < 32768,
            known.1 != 0 ==> known.0 < 32768 && known.1 == self.table_of(slot.column as int, known.0 as int),
        ensures
            t <= r.0 <= (t / 1024 + 1) * 1024,
            forall|u: int| t <= u < r.0 ==> #[trigger] self.table_of(slot.column as int, u) == 0,
            r.1 == 0 ==> r.0 == (t / 1024 + 1) * 1024,
            r.1 != 0 ==> r.0 < (t / 1024 + 1) * 1024 && r.1 == self.table_of(slot.column as int, r.0 as int),
    ))]
    fn table_from<M: Memory>(
        &self,
        store: &Store<M>,
        slot: &Slot,
        t: u64,
        known: (u64, u32),
    ) -> (u64, u32) {
        if known.1 != 0 && known.0 == t {
            return known;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        self.find_table(store, slot, t)
    }

    /// The first of `slot`'s column's table pages from `t` on, within the same index page, that
    /// is one, and its page; the end of that index page and 0 where none is. An index page's
    /// words are read 16 at a time.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            self.at(slot, slot.column, n),
            t < 32768,
        ensures
            t <= r.0 <= (t / 1024 + 1) * 1024,
            forall|u: int| t <= u < r.0 ==> #[trigger] self.table_of(slot.column as int, u) == 0,
            r.1 == 0 ==> r.0 == (t / 1024 + 1) * 1024,
            r.1 != 0 ==> r.0 < (t / 1024 + 1) * 1024 && r.1 == self.table_of(slot.column as int, r.0 as int),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below 64; Verus has no `usize::try_from`"
    )]
    fn find_table<M: Memory>(&self, store: &Store<M>, slot: &Slot, t: u64) -> (u64, u32) {
        let i = t / TABLES;
        let end = (i + 1) * TABLES;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let index = self.index(store, slot, i);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost c = slot.column as int;
        }
        if index == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|u: int| t <= u < end implies #[trigger] self.table_of(c, u) == 0 by {
                    assert(u / 1024 == i);
                }
            }
            return (end, 0);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            assert(self.index_page_ok(store.id(), c, i as int));
            let ghost page = self.pages@[index_key(c, i as int)].bytes();
        }
        let mut u = t;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf() && self.pages_ok(store.id()),
            c == slot.column as int,
            i == t / 1024 && end == (i + 1) * 1024 && end <= 32768,
            index != 0 && index == self.index_at(c, i as int),
            page == self.pages@[index_key(c, i as int)].bytes() && page.len() == 4096,
            self.pages@.contains_key(index_key(c, i as int)),
            page_at(self.pages@[index_key(c, i as int)], store.id(), index),
            t <= u <= end,
            forall|v: int| t <= v < u ==> #[trigger] self.table_of(c, v) == 0,
        decreases end - u,
        ))]
        while u < end {
            let within = u % TABLES;
            let mut words = [0; 64];
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(
                self.pages.borrow().tracked_borrow(index_key(c, i as int))
            ));
            store.read_aside(u64::from(index) * 4096 + 64 * (within / 16), &mut words);
            let mut j = within % 16;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(u == i * 1024 + (within / 16) * 16 + j);
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                store.wf() && self.pages_ok(store.id()),
                c == slot.column as int,
                i == t / 1024 && end == (i + 1) * 1024 && end <= 32768,
                index != 0 && index == self.index_at(c, i as int),
                page == self.pages@[index_key(c, i as int)].bytes() && page.len() == 4096,
                self.pages@.contains_key(index_key(c, i as int)),
                page_at(self.pages@[index_key(c, i as int)], store.id(), index),
                words@ == page.subrange(64 * (within / 16) as int, 64 * (within / 16) + 64),
                within < 1024 && within / 16 < 64 && j <= 16,
                u == i * 1024 + (within / 16) * 16 + j,
                t <= u <= end,
                forall|v: int| t <= v < u ==> #[trigger] self.table_of(c, v) == 0,
            decreases 16 - j,
            ))]
            while j < 16 {
                let word = le::u32_at(&words, (4 * j) as usize);
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_table_word(c, i as int, page, words@, (within / 16) as int, j as int);
                }
                if word != 0 {
                    return (u, word);
                }
                u += 1;
                j += 1;
            }
        }
        (end, 0)
    }

    /// Entry `e` of a column's table page `table`, its page `t`: block `512 t + e`'s.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(column): Ghost<u16>, Ghost(t): Ghost<int>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            0 <= t < 32768,
            table != 0,
            table == self.table_of(column as int, t),
            e < 512,
        ensures
            r == self.entry(column as int, 512 * t + e),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the page's token from `self`"
    )]
    fn read_entry<M: Memory>(&self, store: &Store<M>, table: u32, e: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.table_ok(store.id(), column as int, t));
        }
        let mut eight = [0; 8];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.pages
                .borrow()
                .tracked_borrow(table_key(column as int, t))
        ));
        store.read_aside(u64::from(table) * 4096 + 8 * e, &mut eight);
        #[cfg(verus_keep_ghost)]
        proof! {
            let bytes = self.pages@[table_key(column as int, t)].bytes();
            assert(eight@ =~= bytes.subrange(8 * e as int, 8 * e + 8));
            assert(window(eight@, 0, 8) =~= eight@);
            assert((512 * t + e) / 512 == t);
            assert((512 * t + e) % 512 == e);
        }
        le::u64_at(&eight, 0)
    }

    /// The entry of `slot`'s block.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            self.at(slot, slot.column, n),
        ensures
            r == self.entry(slot.column as int, slot.block as int),
    ))]
    #[inline]
    fn entry_of<M: Memory>(&self, store: &Store<M>, slot: &Slot) -> u64 {
        let t = slot.block / ENTRIES;
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let index = self.index(store, slot, t / TABLES);
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column));
        let table = self.table(store, index, t);
        if table == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.table_of(slot.column as int, slot.block as int / 512) == 0);
            }
            return 0;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(slot.column), Ghost((slot.block / 512) as int));
        self.read_entry(store, table, slot.block % ENTRIES)
    }

    /// The entry of column `c`'s values of block `b`, whose head is at `at`, with the head's
    /// bitmap bytes from `first` on put in `bits`: all in one read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(c): Ghost<int>, Ghost(b): Ghost<int>
        requires
            store.wf(),
            self.wf(store),
            0 <= c < 65536,
            0 <= b < 0x100_0000,
            self.entry(c, b) != 0,
            at == at_of(self.entry(c, b)),
            first + old(bits)@.len() <= BITMAP,
        ensures
            r == self.vals_entry(c, b),
            final(bits)@.len() == old(bits)@.len(),
            forall|k: int| 0 <= k < final(bits)@.len() ==> #[trigger] final(bits)@[k] == self.body(c, b)[first + k],
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below 40; Verus has no `usize::try_from`"
    )]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the head's token from `self`"
    )]
    fn head_at<M: Memory>(&self, store: &Store<M>, at: u64, first: u64, bits: &mut [u8]) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_ok(store.id(), c));
            assert(self.body_ok(store.id(), c, b));
        }
        let mut room = [0; 40];
        let (head, _) = room.split_at_mut((FLOOR - first) as usize);
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(body_key(c, b))));
        store.read_aside(at + first, head);
        let (front, entry) = head.split_at((BITMAP - first) as usize);
        let (front, _) = front.split_at(bits.len());
        bits.copy_from_slice(front);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(head@ =~= self.body(c, b).subrange(first as int, 40));
            assert(window(entry@, 0, 8) =~= self.body(c, b).subrange(32, 40));
        }
        le::u64_at(entry, 0)
    }

    /// The entry column `c`'s head of block `b`, at `at`, holds `place` bytes past it: that of its
    /// values at [`BITMAP`], and that of their second extent, where they take two, at [`SECOND`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(c): Ghost<int>, Ghost(b): Ghost<int>
        requires
            store.wf(),
            self.wf(store),
            0 <= c < 65536,
            0 <= b < 0x100_0000,
            self.entry(c, b) != 0,
            at == at_of(self.entry(c, b)),
            place == BITMAP || place == SECOND && halved(self.width_of(c) as int),
        ensures
            place == BITMAP ==> r == self.vals_entry(c, b),
            place == SECOND ==> r == self.second_entry(c, b),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the head's token from `self`"
    )]
    fn values_of<M: Memory>(&self, store: &Store<M>, at: u64, place: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_ok(store.id(), c));
            assert(self.body_ok(store.id(), c, b));
        }
        let mut entry = [0; 8];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(body_key(c, b))));
        store.read_aside(at + place, &mut entry);
        #[cfg(verus_keep_ghost)]
        proof! { assert(entry@ =~= self.body(c, b).subrange(place as int, place + 8)); }
        le::u64_from(entry)
    }

    /// Where the value of node offset `slot.offset` of `slot`'s block starts, whose head is at
    /// `at`, where the block's values take two extents.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            store.wf(),
            self.wf(store),
            self.at(slot, slot.column, n),
            halved(slot.width as int),
            self.entry(slot.column as int, slot.block as int) != 0,
            at == at_of(self.entry(slot.column as int, slot.block as int)),
        ensures
            r == self.value_start(slot.column as int, slot.block as int, slot.offset as int),
    ))]
    #[cold]
    #[inline(never)]
    fn wide_value<M: Memory>(&self, store: &Store<M>, slot: &Slot, at: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b) = (slot.column as int, slot.block as int);
            assert(self.index_ok(store.id(), c) && self.body_ok(store.id(), c, b));
            let ghost (w, y) = (slot.width as int, slot.offset as int % 128);
            assert(0 <= y * w && y * w <= 128 * w) by (nonlinear_arith)
                requires 0 <= y < 128, 1 <= w <= 32;
        }
        if slot.offset < HALF {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(c), Ghost(b));
            let v = self.values_of(store, at, BITMAP);
            v - v % 16 + slot.offset * slot.width
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(c), Ghost(b));
            let v = self.values_of(store, at, SECOND);
            v - v % 16 + (slot.offset - HALF) * slot.width
        }
    }

    /// Fills `out` with node `n`'s value in `column`; whether it has one. `out` is unchanged when
    /// it has none.
    ///
    /// # Errors
    ///
    /// [`Error::UndeclaredColumn`]; [`Error::WrongWidth`] when `out` is not as wide as the column.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
            self.copied(),
            n < 0x1_0000_0000,
        ensures
            r is Ok <==> self.width_of(column as int) != 0 && old(out)@.len() == self.width_of(column as int),
            r matches Ok(has) ==> has == self.value(column as int, n as int) is Some
                && (has ==> Some(final(out)@) == self.value(column as int, n as int)),
            !(r matches Ok(true)) ==> final(out)@ == old(out)@,
            r matches Err(e) ==> e == if self.width_of(column as int) == 0 { Error::UndeclaredColumn } else { Error::WrongWidth },
    ))]
    pub(crate) fn read<M: Memory>(
        &self,
        store: &Store<M>,
        column: u16,
        n: u64,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        let Some(slot) = self.slot(store, column, n) else {
            return Err(Error::UndeclaredColumn);
        };
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(column), Ghost(n));
        self.read_slot(store, &slot, out)
    }

    /// Fills `out` with the value `slot` is of; whether there is one. `out` is unchanged when
    /// there is none.
    ///
    /// # Errors
    ///
    /// [`Error::WrongWidth`] when `out` is not as wide as the column.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(column): Ghost<u16>, Ghost(n): Ghost<u64>
        requires
            store.wf(),
            self.wf(store),
            self.copied(),
            self.at(slot, column, n),
        ensures
            r is Ok <==> old(out)@.len() == self.width_of(column as int),
            r matches Ok(has) ==> has == self.value(column as int, n as int) is Some
                && (has ==> Some(final(out)@) == self.value(column as int, n as int)),
            !(r matches Ok(true)) ==> final(out)@ == old(out)@,
            r matches Err(e) ==> e == Error::WrongWidth,
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::indexing_slicing,
        reason = "Verus has no `u64::try_from`, and proves the byte within the bitmap"
    )]
    #[inline]
    pub(crate) fn read_slot<M: Memory>(
        &self,
        store: &Store<M>,
        slot: &Slot,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        if out.len() as u64 != slot.width {
            return Err(Error::WrongWidth);
        }
        if let Some(kept) = self.copies.block(slot.column, slot.block) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost (c, b, w, x) = (column as int, slot.block as int, slot.width as int, slot.offset as int);
                assert(self.block_right(c, b));
                assert(self.body_ok(store.id(), c, b));
                assert(kept.bitmap@[x / 8] == self.body(c, b)[x / 8]);
                assert(0 <= x * w <= 256 * w) by (nonlinear_arith)
                    requires 0 <= x < 256, 1 <= w <= 16;
                self.lemma_extent(store.id(), c, b, x);
            }
            if (kept.bitmap[(slot.offset / 8) as usize] >> (slot.offset % 8)) & 1 != 1 {
                return Ok(false);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Tracked(
                self.bodies
                    .borrow()
                    .tracked_borrow(self.extent_key(c, b, x))
            ));
            store.read_aside(kept.values + slot.offset * slot.width, out);
            return Ok(true);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        self.read_paged(store, slot, out)
    }

    /// As [`Self::read_slot`], where the heap's copy lacks the block: by the pages that lead to it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(n): Ghost<u64>
        requires
            store.wf(),
            self.wf(store),
            self.at(slot, slot.column, n),
            old(out)@.len() == slot.width,
        ensures
            r is Ok,
            r matches Ok(has) ==> has == self.value(slot.column as int, n as int) is Some
                && (has ==> Some(final(out)@) == self.value(slot.column as int, n as int)),
            !(r matches Ok(true)) ==> final(out)@ == old(out)@,
    ))]
    #[expect(
        clippy::unnecessary_wraps,
        reason = "with a bare `bool` the compiler takes a value read by way of the copy apart into \
                  bytes and together again, which made such a read half as slow again"
    )]
    #[cold]
    #[inline(never)]
    fn read_paged<M: Memory>(
        &self,
        store: &Store<M>,
        slot: &Slot,
        out: &mut [u8],
    ) -> Result<bool, Error> {
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(n));
        let e = self.entry_of(store, slot);
        if e == 0 {
            return Ok(false);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, b, w, x) = (slot.column as int, slot.block as int, slot.width as int, slot.offset as int);
            let ghost key = body_key(c, b);
            assert(self.body_ok(store.id(), c, b));
        }
        let at = e - e % 16;
        let mut one = [0; 1];
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.bodies.borrow().tracked_borrow(key)));
        store.read_aside(at + slot.offset / 8, &mut one);
        let [byte] = one;
        #[cfg(verus_keep_ghost)]
        proof! { assert(at == at_of(e) && byte == self.body(c, b)[x / 8]); }
        if (byte >> (slot.offset % 8)) & 1 != 1 {
            return Ok(false);
        }
        let from = if slot.width > ONE_PAGE {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(n));
            self.wide_value(store, slot, at)
        } else {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(c), Ghost(b));
            let v = self.values_of(store, at, BITMAP);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(0 <= x * w <= 256 * w) by (nonlinear_arith)
                    requires 0 <= x < 256, 1 <= w <= 16;
            }
            v - v % 16 + slot.offset * slot.width
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_extent(store.id(), c, b, x);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.bodies
                .borrow()
                .tracked_borrow(self.extent_key(c, b, x))
        ));
        store.read_aside(from, out);
        Ok(true)
    }
}
