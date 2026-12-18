//! Label postings: for each node label, the nodes that have it, rising.
//!
//! Node ids, below 2^32, are cut into chunks of 32,768 (`n / 32768`); a label keeps, for each
//! chunk that has any of its nodes, a rising list of their offsets in the chunk
//! ([`listed`](super::listed)), or, past 2048 of them, a bitmap of the chunk. Every page and
//! extent is held aside, outside the bytes the graph's records own; the store's header names the
//! root. A table page covers 2^24 nodes; the cell names the first [`DIRECT`] and an index page
//! the rest, so that a label of nodes below 14 × 2^24 reads no index page.
//!
//! ```text
//! root page        1024 directory page ids (u32), one per 64 labels; 0 where none is
//! directory page   64 cells of 64 bytes: nodes with the label (u32), 14 table page ids (u32),
//!                  the index page id (u32)
//! index page       table page ids (u32) for tables 14 to 255
//! table page       512 entries (u64), one per chunk: count (16 bits), class (4), offset / 16
//! list             a rising list of `count` u16 in an extent of the entry's class (0 to 8)
//! bitmap           a page, bit `x % 8` of byte `x / 8` set where offset `x` is (class 15)
//! ```

#[cfg(verus_keep_ghost)]
use crate::node::label::rising;
#[cfg(verus_keep_ghost)]
use crate::node::listed::listed;
mod add;
mod bits;
pub(crate) mod check;
mod find;
mod grow;
mod remove;
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
pub(crate) use crate::node::aside::aside_kept;
#[cfg(verus_keep_ghost)]
pub(crate) use crate::node::aside::{bit_in, u32_in, u64_in};
mod visit;
pub(crate) use visit::Among;
#[cfg(verus_keep_ghost)]
pub use visit::visited;
#[cfg(verus_keep_ghost)]
pub(crate) use visit::{lemma_broke, lemma_broke_within, lemma_none, lemma_push, lemma_skip};
#[cfg(verus_keep_ghost)]
mod named;
mod write;

use crate::node::aside;
use crate::store::Store;
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u32_of, u64_of, window};
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use crate::store::{PAGE, SLAB_CLASSES, Span, size_of};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::set_int_range;

/// Labels per directory page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const CELLS: u64 = 64;

/// Nodes per chunk.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const CHUNK: u64 = 32768;

/// The class of an entry whose chunk is a bitmap, a page of one bit per node.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const BITMAP: u64 = 15;

/// Chunks per table page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const ENTRIES: u64 = 512;

/// Table pages a cell names; the index page names the rest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const DIRECT: u64 = 14;

/// The slot of a cell that names its index page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const INDEX: u64 = 15;

/// Where an offset sits: a label's chunk and the offset within it, and the directory and table
/// pages that lead there.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct At {
    /// The label.
    label: u16,
    /// The chunk.
    chunk: u64,
    /// The offset within the chunk.
    offset: u16,
    /// The label's directory page.
    dir: u32,
    /// The chunk's table page.
    table: u32,
}

/// The postings of every node label.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub(crate) struct Postings {
    /// The root page's offset, or 0 while no label has a node.
    root: u64,
    /// The root (key -1), directory (`d`) and table (`1024 + 8 l + t`) pages' tokens.
    #[cfg(verus_keep_ghost)]
    pages: Tracked<Map<int, Span>>,
    /// Each list's token, by `4096 l + c`.
    #[cfg(verus_keep_ghost)]
    lists: Tracked<Map<int, Span>>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// How many values an entry's list holds.
pub(crate) open spec fn count_of(e: u64) -> nat {
    (e % 65536) as nat
}

/// The class of an entry's extent.
pub(crate) open spec fn class_of(e: u64) -> int {
    ((e / 65536) % 16) as int
}

/// The offset of an entry's extent.
pub(crate) open spec fn at_of(e: u64) -> int {
    (e / 0x10_0000) as int * 16
}

/// The key of label `l`'s table page `t`.
pub(crate) open spec fn table_key(l: int, t: int) -> int {
    1024 + 256 * l + t
}

/// The key of label `l`'s index page.
pub(crate) open spec fn index_key(l: int) -> int {
    1024 + 256 * 65536 + l
}

/// The key of label `l`'s list of chunk `c`.
pub(crate) open spec fn list_key(l: int, c: int) -> int {
    131072 * l + c
}

/// Whether the list or bitmap of entry `e`, of `bytes`, holds offset `x`.
pub(crate) open spec fn held(e: u64, bytes: Seq<u8>, x: int) -> bool {
    if class_of(e) == BITMAP { bit_in(bytes, x) } else { listed(bytes, count_of(e)).contains(x as u16) }
}

/// The offsets the list or bitmap of entry `e`, of `bytes`, holds.
pub(crate) open spec fn held_set(e: u64, bytes: Seq<u8>) -> Set<int> {
    set_int_range(0, CHUNK as int).filter(|x: int| held(e, bytes, x))
}

/// Whether `bytes`, at the offset entry `e` names, are a list or bitmap as `e` says: a bitmap
/// is a page; a list fills an extent of its class from the front, rising, each below a chunk.
pub(crate) open spec fn kept_as(e: u64, bytes: Seq<u8>) -> bool {
    if class_of(e) == BITMAP {
        &&& bytes.len() == PAGE
        &&& at_of(e) % (PAGE as int) == 0
    } else {
        let ls = listed(bytes, count_of(e));
        &&& 0 <= class_of(e) <= SLAB_CLASSES
        &&& bytes.len() == size_of(class_of(e))
        &&& count_of(e) <= 2048
        &&& 2 * count_of(e) <= size_of(class_of(e))
        &&& at_of(e) % 16 == 0
        &&& class_of(e) == SLAB_CLASSES ==> at_of(e) % (PAGE as int) == 0
        &&& rising(ls)
        &&& forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]) < CHUNK
    }
}

/// Whether `span` is a page of authority `id` at page `page`.
pub(crate) open spec fn page_at(span: Span, id: Loc, page: u32) -> bool {
    &&& span.id() == id
    &&& span.start() == page * PAGE
    &&& span.bytes().len() == PAGE
}

impl Postings {
    /// The root page's bytes.
    pub(crate) closed spec fn root_bytes(&self) -> Seq<u8> {
        self.pages@[-1].bytes()
    }

    /// The page of directory `d`, or 0.
    pub(crate) closed spec fn dir_id(&self, d: int) -> u32 {
        if self.root == 0 { 0 } else { u32_in(self.root_bytes(), d) }
    }

    /// Label `l`'s directory cell's slot `k`: its count (0), a table page (1 to 14) or its index
    /// page (15).
    pub(crate) closed spec fn cell(&self, l: int, k: int) -> u32 {
        if self.dir_id(l / CELLS as int) == 0 { 0 } else { u32_in(self.pages@[l / CELLS as int].bytes(), 16 * (l % CELLS as int) + k) }
    }

    /// The page of label `l`'s table `t`, or 0: named by its cell, or past [`DIRECT`] by its index
    /// page.
    pub(crate) closed spec fn table_id(&self, l: int, t: int) -> u32 {
        if t < DIRECT {
            self.cell(l, 1 + t)
        } else if self.cell(l, INDEX as int) == 0 {
            0
        } else {
            u32_in(self.pages@[index_key(l)].bytes(), t - DIRECT)
        }
    }

    /// How many nodes have label `l`, as its cell says.
    pub(crate) closed spec fn spec_count(&self, l: int) -> u32 {
        self.cell(l, 0)
    }

    /// Label `l`'s entry for chunk `c`.
    pub(crate) closed spec fn entry(&self, l: int, c: int) -> u64 {
        let t = c / ENTRIES as int;
        if self.table_id(l, t) == 0 { 0 } else { u64_in(self.pages@[table_key(l, t)].bytes(), c % ENTRIES as int) }
    }

    /// Whether label `l`'s list or bitmap of chunk `c` holds offset `x`.
    pub(crate) closed spec fn holds(&self, l: int, c: int, x: int) -> bool {
        let e = self.entry(l, c);
        count_of(e) != 0 && held(e, self.lists@[list_key(l, c)].bytes(), x)
    }

    /// The offsets of label `l`'s nodes in chunk `c`.
    pub(crate) open spec fn members(&self, l: int, c: int) -> Set<int> {
        set_int_range(0, CHUNK as int).filter(|x: int| self.holds(l, c, x))
    }

    /// Whether node `n` has label `l`, as the postings say.
    pub(crate) open spec fn has(&self, l: int, n: int) -> bool {
        self.holds(l, n / CHUNK as int, n % CHUNK as int)
    }

    /// The postings say what `other` says: the same entries, lists and counts.
    pub(crate) closed spec fn same_view(&self, other: &Self) -> bool {
        &&& forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] self.entry(l, c) == other.entry(l, c)
        &&& forall|l: int| 0 <= l < 65536 ==> #[trigger] self.spec_count(l) == other.spec_count(l)
        &&& self.lists@ == other.lists@
    }

    /// `at` names its label's directory page and its chunk's table page.
    spec fn locates(&self, at: &At) -> bool {
        &&& at.chunk < 131072
        &&& at.offset < 32768
        &&& at.dir != 0
        &&& at.dir == self.dir_id(at.label as int / CELLS as int)
        &&& at.table != 0
        &&& at.table == self.table_id(at.label as int, (at.chunk / 512) as int)
    }

    /// The root page's offset, or 0.
    pub(crate) closed spec fn root_of(&self) -> u64 {
        self.root
    }

    /// The tokens of the pages, and of the lists and bitmaps.
    pub(crate) closed spec fn parts(&self) -> (Map<int, Span>, Map<int, Span>) {
        (self.pages@, self.lists@)
    }

    /// Postings of the same root and tokens are the same postings.
    pub(crate) proof fn lemma_same_parts<M: Memory>(&self, other: &Self, store: &Store<M>)
        requires
            self.root_of() == other.root_of(),
            self.parts() == other.parts(),
        ensures
            self.wf(store) == other.wf(store),
            forall|l: int, n: int| #[trigger] self.has(l, n) == other.has(l, n),
            forall|l: int| #[trigger] self.spec_count(l) == other.spec_count(l),
    {
        assert(self.pages@ == other.pages@);
        assert(self.lists@ == other.lists@);
        assert(self.root_bytes() == other.root_bytes());
        assert forall|d: int| #[trigger] self.dir_id(d) == other.dir_id(d) by {}
        assert forall|l: int, k: int| #[trigger] self.cell(l, k) == other.cell(l, k) by {
            assert(self.dir_id(l / 64) == other.dir_id(l / 64));
        }
        assert forall|l: int, c: int| #[trigger] self.entry(l, c) == other.entry(l, c) by {
            assert(self.pages@[index_key(l)] == other.pages@[index_key(l)]);
            assert(self.cell(l, INDEX as int) == other.cell(l, INDEX as int));
            assert(self.table_id(l, c / 512) == other.table_id(l, c / 512));
        }
        assert forall|l: int, n: int| #[trigger] self.has(l, n) == other.has(l, n) by {
            assert(self.entry(l, n / 32768) == other.entry(l, n / 32768));
        }
        assert forall|l: int| #[trigger] self.spec_count(l) == other.spec_count(l) by {
            assert(self.cell(l, 0) == other.cell(l, 0));
        }
        let id = store.id();
        assert forall|d: int| #[trigger] self.dir_ok(id, d) == other.dir_ok(id, d) by {
            assert(self.dir_id(d) == other.dir_id(d));
        }
        assert forall|l: int| #[trigger] self.index_ok(id, l) == other.index_ok(id, l) by {
            assert(self.cell(l, INDEX as int) == other.cell(l, INDEX as int));
        }
        assert forall|l: int, t: int| #[trigger] self.table_ok(id, l, t) == other.table_ok(id, l, t) by {
            assert(self.pages@[index_key(l)] == other.pages@[index_key(l)]);
            assert(self.cell(l, INDEX as int) == other.cell(l, INDEX as int));
            assert(self.table_id(l, t) == other.table_id(l, t));
        }
        assert forall|l: int, c: int| #[trigger] self.list_ok(id, l, c) == other.list_ok(id, l, c) by {
            assert(self.entry(l, c) == other.entry(l, c));
        }
    }

    /// The postings are held over any store of the same authority.
    pub(crate) proof fn lemma_wf_moved<M: Memory>(&self, after: &Store<M>, before: &Store<M>)
        requires
            self.wf(before),
            after.id() == before.id(),
        ensures
            self.wf(after),
    {
    }

    /// Postings with no root hold nothing, and no node has any label.
    pub(crate) proof fn lemma_none<M: Memory>(&self, store: &Store<M>)
        requires
            self.root_of() == 0,
            self.slot_ok(store.id()),
        ensures
            self.wf(store),
            forall|l: int, n: int| !#[trigger] self.has(l, n),
            forall|l: int| #[trigger] self.spec_count(l) == 0,
    {
        assert forall|l: int, k: int| #[trigger] self.cell(l, k) == 0 by {}
        assert forall|l: int, c: int| #[trigger] self.entry(l, c) == 0 by {
            assert(self.table_id(l, c / 512) == 0);
        }
        assert forall|l: int, n: int| !#[trigger] self.has(l, n) by {
            assert(self.entry(l, n / 32768) == 0);
        }
        assert forall|l: int| #[trigger] self.spec_count(l) == 0 by {
            assert(self.cell(l, 0) == 0);
        }
        let id = store.id();
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] self.table_ok(id, l, t) by {
            assert(self.table_id(l, t) == 0);
        }
        assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] self.list_ok(id, l, c) by {
            assert(self.entry(l, c) == 0);
        }
    }

    /// Postings that say the same say whether each node has each label, and how many do.
    pub(crate) proof fn lemma_same(&self, other: &Self)
        requires
            self.same_view(other),
        ensures
            forall|l: int, n: int| 0 <= l < 65536 && 0 <= n < 0x1_0000_0000 ==> #[trigger] self.has(l, n) == other.has(l, n),
            forall|l: int| 0 <= l < 65536 ==> #[trigger] self.spec_count(l) == other.spec_count(l),
    {
        assert forall|l: int, n: int| 0 <= l < 65536 && 0 <= n < 0x1_0000_0000 implies #[trigger] self.has(l, n) == other.has(l, n) by {
            assert(self.entry(l, n / 32768) == other.entry(l, n / 32768));
        }
    }

    /// Saying the same is passed on.
    pub(crate) proof fn lemma_same_trans(&self, mid: &Self, first: &Self)
        requires
            self.same_view(mid),
            mid.same_view(first),
        ensures
            self.same_view(first),
    {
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

    /// Whether label `l`'s index page's token is held, if its cell names it.
    closed spec fn index_ok(&self, id: Loc, l: int) -> bool {
        self.cell(l, INDEX as int) != 0 ==> self.pages@.contains_key(index_key(l))
            && page_at(self.pages@[index_key(l)], id, self.cell(l, INDEX as int))
    }

    /// Whether label `l`'s table `t`'s token is held, if its cell or index page names it.
    closed spec fn table_ok(&self, id: Loc, l: int, t: int) -> bool {
        self.table_id(l, t) != 0 ==> self.pages@.contains_key(table_key(l, t))
            && page_at(self.pages@[table_key(l, t)], id, self.table_id(l, t))
    }

    /// Whether every page the postings name is held, of authority `id`.
    pub(crate) closed spec fn pages_ok(&self, id: Loc) -> bool {
        &&& self.slot_ok(id)
        &&& self.root_ok(id)
        &&& forall|d: int| 0 <= d < 1024 ==> #[trigger] self.dir_ok(id, d)
        &&& forall|l: int| 0 <= l < 65536 ==> #[trigger] self.index_ok(id, l)
        &&& forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t)
    }

    /// Whether label `l`'s list or bitmap of chunk `c` is held where its entry says, as many
    /// offsets as it counts.
    pub(crate) closed spec fn list_ok(&self, id: Loc, l: int, c: int) -> bool {
        let e = self.entry(l, c);
        let k = list_key(l, c);
        count_of(e) != 0 ==> {
            &&& self.lists@.contains_key(k)
            &&& self.lists@[k].id() == id
            &&& self.lists@[k].start() == at_of(e)
            &&& kept_as(e, self.lists@[k].bytes())
            &&& held_set(e, self.lists@[k].bytes()).len() == count_of(e)
        }
    }

    /// Every list but label `l`'s of chunk `c` is as its entry says.
    pub(crate) closed spec fn lists_ok_but(&self, id: Loc, l: int, c: int) -> bool {
        forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c) ==> #[trigger] self.list_ok(id, m, k)
    }

    /// Every page and list the postings name is held, of the store's authority.
    pub(crate) closed spec fn wf<M: Memory>(&self, store: &Store<M>) -> bool {
        &&& self.pages_ok(store.id())
        &&& forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] self.list_ok(store.id(), l, c)
    }

    /// Label `l`'s chunk `c` holds what `other`'s does where their entries and tokens agree.
    proof fn lemma_chunk_kept(&self, other: &Self, id: Loc, l: int, c: int)
        requires
            self.entry(l, c) == other.entry(l, c),
            self.lists@.contains_key(list_key(l, c)) == other.lists@.contains_key(list_key(l, c)),
            self.lists@[list_key(l, c)] == other.lists@[list_key(l, c)],
        ensures
            forall|x: int| #[trigger] self.holds(l, c, x) == other.holds(l, c, x),
            self.members(l, c) == other.members(l, c),
            other.list_ok(id, l, c) ==> self.list_ok(id, l, c),
    {
        assert(self.members(l, c) =~= other.members(l, c));
    }

    /// Every list is as its entry says where every entry and token is as `other`'s.
    proof fn lemma_lists_kept(&self, other: &Self, id: Loc)
        requires
            forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] self.entry(l, c) == other.entry(l, c),
            self.lists@ == other.lists@,
            forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] other.list_ok(id, l, c),
        ensures
            forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] self.list_ok(id, l, c),
    {
        assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] self.list_ok(id, l, c) by {
            self.lemma_chunk_kept(other, id, l, c);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// How many nodes have label `label`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.wf(store),
        ensures
            r == self.spec_count(label as int),
    ))]
    pub(crate) fn count<M: Memory>(&self, store: &Store<M>, label: u16) -> u32 {
        self.read_cell(store, label, 0)
    }

    /// Slot `k` of `label`'s directory cell: its count (0) or a table page (1 to 8).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            k < 16,
        ensures
            r == self.cell(label as int, k as int),
    ))]
    fn read_cell<M: Memory>(&self, store: &Store<M>, label: u16, k: u64) -> u32 {
        let dir = self.dir(store, u64::from(label) / CELLS);
        if dir == 0 {
            return 0;
        }
        self.read_slot(store, dir, label, k)
    }

    /// Slot `k` of `label`'s directory cell, in its directory page `dir`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            k < 16,
            dir != 0,
            dir == self.dir_id(label as int / CELLS as int),
        ensures
            r == self.cell(label as int, k as int),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the page's token from `self`"
    )]
    fn read_slot<M: Memory>(&self, store: &Store<M>, dir: u32, label: u16, k: u64) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.dir_page(store.id(), label as int / 64)));
        aside::page_word(store, dir, 16 * (u64::from(label) % CELLS) + k)
    }

    /// The page of `label`'s table `t`, whose directory page is `dir`, or 0 where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            t < 256,
            dir != 0,
            dir == self.dir_id(label as int / CELLS as int),
        ensures
            r == self.table_id(label as int, t as int),
    ))]
    fn read_table<M: Memory>(&self, store: &Store<M>, dir: u32, label: u16, t: u64) -> u32 {
        if t < DIRECT {
            return self.read_slot(store, dir, label, 1 + t);
        }
        let index = self.read_slot(store, dir, label, INDEX);
        if index == 0 {
            return 0;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_ok(store.id(), label as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.pages.borrow().tracked_borrow(index_key(label as int))
        ));
        aside::page_word(store, index, t - DIRECT)
    }

    /// The page of directory `d`, or 0 where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            d < 1024,
        ensures
            r == self.dir_id(d as int),
    ))]
    fn dir<M: Memory>(&self, store: &Store<M>, d: u64) -> u32 {
        if self.root == 0 {
            return 0;
        }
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
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Label `label`'s entry for chunk `c`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            c < 131072,
        ensures
            r == self.entry(label as int, c as int),
    ))]
    fn read_entry<M: Memory>(&self, store: &Store<M>, label: u16, c: u64) -> u64 {
        let dir = self.dir(store, u64::from(label) / CELLS);
        if dir == 0 {
            return 0;
        }
        let table = self.read_table(store, dir, label, c / ENTRIES);
        if table == 0 {
            return 0;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(label));
        self.read_entry_in(store, table, c)
    }

    /// Label `label`'s entry for chunk `c`, in its table page `table`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(label): Ghost<u16>
        requires
            store.wf(),
            self.pages_ok(store.id()),
            c < 131072,
            table != 0,
            table == self.table_id(label as int, (c / 512) as int),
        ensures
            r == self.entry(label as int, c as int),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the page's token from `self`"
    )]
    fn read_entry_in<M: Memory>(&self, store: &Store<M>, table: u32, c: u64) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost t = c / 512;
        }
        let mut eight = [0; 8];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.table_ok(store.id(), label as int, t as int));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.pages
                .borrow()
                .tracked_borrow(table_key(label as int, t as int))
        ));
        store.read_aside(u64::from(table) * 4096 + 8 * (c % ENTRIES), &mut eight);
        #[cfg(verus_keep_ghost)]
        proof! {
            let bytes = self.pages@[table_key(label as int, t as int)].bytes();
            let i = (c % 512) as int;
            assert(eight@ =~= bytes.subrange(8 * i, 8 * i + 8));
            assert(window(eight@, 0, 8) =~= eight@);
        }
        le::u64_at(&eight, 0)
    }
}

held_aside!(
    Postings,
    lists,
    1024,
    crate::store::GRAPH_ROOTS,
    "Postings of no label, until a node is given one.",
    "postings"
);
