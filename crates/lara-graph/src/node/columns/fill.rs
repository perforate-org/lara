//! The heap's copy of the columns ([`super::copies`]) read from the pages, when a graph is
//! opened.

use super::copies::{Block, SEATED};
use super::{CELLS, Columns, ENTRIES, FLOOR, ONE_PAGE, TABLES};
#[cfg(verus_keep_ghost)]
use super::{at_of, index_key, table_key};
use crate::node::aside;
#[cfg(verus_keep_ghost)]
use crate::node::aside::{u32_in, u64_in};
#[cfg(verus_keep_ghost)]
use crate::store::le::window;
use crate::store::memory::Memory;
use crate::store::{Store, le};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How far the copy may read: past neither in a graph, but on bytes opened on trust what a page
/// names may lie outside the memory, or be named over and over.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
struct Reach {
    /// The bytes the memory holds.
    bytes: u64,
    /// The index and table pages still to read: no more than the memory has pages.
    pages: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Reach {
    /// Whether the page numbered `page` is one, and lies in the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r ==> page != 0,
    ))]
    fn holds(self, page: u32) -> bool {
        page != 0 && u64::from(page) < self.bytes / 4096
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Columns {
    /// Takes into the heap's copy what the pages of `store` say of each column and block it can
    /// have. It says what it said.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            store.wf(),
            old(self).wf(store),
            old(self).uncopied(),
        ensures
            final(self).root_of() == old(self).root_of(),
            final(self).parts() == old(self).parts(),
            final(self).wf(store),
            final(self).copied(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "a column below 65536; Verus has no `u16::try_from`"
    )]
    pub(crate) fn fill<M: Memory>(&mut self, store: &Store<M>) {
        let bytes = store.backed_len();
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_uncopied();
        }
        let mut reach = Reach {
            bytes,
            pages: bytes / 4096,
        };
        if self.root / 4096 >= reach.pages {
            return;
        }
        let top = self.read_top(store);
        let mut c: u64 = 0;
        // Bound: constant: the copy keeps the first `SEATED` columns.
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            self.wf(store),
            self.copied(),
            self.same_but_copy(old(self)),
            top <= 65536,
        decreases 4096 + 256 - c,
        ))]
        while c < top && c < SEATED as u64 {
            let column = c as u16;
            let dir = self.dir(store, column);
            if reach.holds(dir) {
                reach.pages = self.fill_column(store, column, reach);
                c += 1;
            } else {
                c = (c / CELLS + 1) * CELLS;
            }
        }
    }

    /// As [`Self::fill`], for `column`, whose directory page is one; how many pages are left to
    /// read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            store.wf(),
            old(self).wf(store),
            old(self).copied(),
        ensures
            final(self).same_but_copy(old(self)),
            final(self).wf(store),
            final(self).copied(),
    ))]
    fn fill_column<M: Memory>(&mut self, store: &Store<M>, column: u16, reach: Reach) -> u64 {
        let cell = self.read_cell(store, column);
        if cell.width == 0 {
            return reach.pages;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            before.lemma_beside_self(column as int, -1);
        }
        self.copies.seat(column, cell);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_same_pages(&before, store.id());
            assert(self.copies.blocks_but(&before.copies, column as int, -1));
            self.lemma_block_none(column as int);
            self.lemma_copied(&before, column as int, -1);
        }
        let mut reach = reach;
        if u64::from(cell.width) > ONE_PAGE {
            return reach.pages;
        }
        let mut i: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            self.wf(store),
            self.copied(),
            self.same_but_copy(old(self)),
            i <= 32,
            cell.index == self.index_of(column as int),
            cell.top == self.top_of(column as int),
            1 <= self.width_of(column as int) <= 16,
        decreases 32 - i,
        ))]
        while i < 32 {
            let index = if i == 0 {
                cell.index
            } else if reach.holds(cell.top) {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(column));
                self.index_in(store, cell.top, i)
            } else {
                0
            };
            if reach.holds(index) && reach.pages > 0 {
                reach.pages -= 1;
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(i as int));
                let left = self.fill_index(store, column, (i * TABLES, index), reach);
                reach.pages = left;
            }
            i += 1;
        }
        reach.pages
    }

    /// As [`Self::fill`], for the blocks of `column` that its index page `index.1` leads to,
    /// whose first table page is the column's `index.0`; how many pages are left to read.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(i): Ghost<int>
        requires
            store.wf(),
            old(self).wf(store),
            old(self).copied(),
            0 <= i < 32,
            index.0 == i * 1024,
            index.1 != 0,
            index.1 == old(self).index_at(column as int, i),
            1 <= old(self).width_of(column as int) <= 16,
        ensures
            final(self).same_but_copy(old(self)),
            final(self).wf(store),
            final(self).copied(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below 4096; Verus has no `usize::try_from`"
    )]
    fn fill_index<M: Memory>(
        &mut self,
        store: &Store<M>,
        column: u16,
        index: (u64, u32),
        reach: Reach,
    ) -> u64 {
        let mut reach = reach;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.index_page_ok(store.id(), column as int, i));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.pages
                .borrow()
                .tracked_borrow(index_key(column as int, i))
        ));
        let listed = aside::page_bytes(store, u64::from(index.1) * 4096);
        let mut t: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            self.wf(store),
            self.copied(),
            self.same_but_copy(old(self)),
            t <= 1024,
            0 <= i < 32,
            index.0 == i * 1024,
            index.1 != 0,
            index.1 == old(self).index_at(column as int, i),
            listed@ == old(self).pages@[index_key(column as int, i)].bytes(),
            listed@.len() == 4096,
            1 <= self.width_of(column as int) <= 16,
        decreases 1024 - t,
        ))]
        while t < TABLES {
            let table = le::u32_at(&listed, 4 * t as usize);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(window(listed@, 4 * t as int, 4) =~= listed@.subrange(4 * t as int, 4 * t + 4));
                assert((i * 1024 + t) / 1024 == i && (i * 1024 + t) % 1024 == t);
                assert(table == old(self).table_of(column as int, i * 1024 + t));
                assert(table == self.table_of(column as int, i * 1024 + t));
            }
            if reach.holds(table) && reach.pages > 0 {
                reach.pages -= 1;
                self.fill_table(store, column, (index.0 + t, table), reach.bytes);
            }
            t += 1;
        }
        reach.pages
    }

    /// As [`Self::fill`], for the blocks of `column` that its table page `table.1`, the column's
    /// `table.0`, leads to, whose heads lie within the first `bytes` of the memory.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            store.wf(),
            old(self).wf(store),
            old(self).copied(),
            table.0 < 32768,
            table.1 != 0,
            table.1 == old(self).table_of(column as int, table.0 as int),
            1 <= old(self).width_of(column as int) <= 16,
        ensures
            final(self).same_but_copy(old(self)),
            final(self).wf(store),
            final(self).copied(),
    ))]
    #[expect(
        clippy::as_conversions,
        clippy::cast_possible_truncation,
        reason = "below 4096; Verus has no `usize::try_from`"
    )]
    fn fill_table<M: Memory>(
        &mut self,
        store: &Store<M>,
        column: u16,
        table: (u64, u32),
        bytes: u64,
    ) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost (c, t) = (column as int, table.0 as int);
            assert(self.table_ok(store.id(), c, t));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(table_key(c, t))));
        let listed = aside::page_bytes(store, u64::from(table.1) * 4096);
        let mut k: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            store.wf(),
            self.wf(store),
            self.copied(),
            self.same_but_copy(old(self)),
            k <= 512,
            c == column,
            t == table.0,
            table.0 < 32768,
            table.1 != 0,
            table.1 == old(self).table_of(c, t),
            listed@ == old(self).pages@[table_key(c, t)].bytes(),
            listed@.len() == 4096,
            1 <= self.width_of(c) <= 16,
        decreases 512 - k,
        ))]
        while k < ENTRIES {
            let head = le::u64_at(&listed, 8 * k as usize);
            let block = table.0 * ENTRIES + k;
            let at = head - head % 16;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(window(listed@, 8 * k as int, 8) =~= listed@.subrange(8 * k as int, 8 * k + 8));
                assert(block / 512 == t && block % 512 == k);
                assert(head == old(self).entry(c, block as int));
                assert(head == self.entry(c, block as int));
            }
            if head != 0 && at < bytes && bytes - at >= FLOOR {
                let mut bitmap = [0; 32];
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(c), Ghost(block as int));
                let v = self.head_at(store, at, 0, &mut bitmap);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost before = *self;
                    assert(self.body_ok(store.id(), c, block as int));
                    assert(bitmap@ =~= self.body(c, block as int).subrange(0, 32));
                    before.lemma_beside_self(c, block as int);
                }
                self.copies.put(
                    column,
                    block,
                    Block {
                        head,
                        values: v - v % 16,
                        bitmap,
                    },
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_same_pages(&before, store.id());
                    assert(before.cell_right(c));
                    self.lemma_copied(&before, c, block as int);
                }
            }
            k += 1;
        }
    }
}
