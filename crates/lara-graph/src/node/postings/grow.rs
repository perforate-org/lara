//! Growing the postings' pages: a root, a directory, a label's index or table page, taken aside
//! and zeroed where none is yet. None changes what the postings say.

use super::{CELLS, DIRECT, INDEX, Postings};
#[cfg(verus_keep_ghost)]
use super::{index_key, list_key, page_at, table_key, u32_in, u64_in};
use crate::node::aside::{self, Word};
#[cfg(verus_keep_ghost)]
use crate::node::aside::{aside_kept, lemma_zeroed};
#[cfg(verus_keep_ghost)]
use crate::store::PAGE;
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Takes a root page where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(store).spare() >= 1,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root != 0,
    ))]
    pub(super) fn ensure_root<M: Memory>(&mut self, store: &mut Store<M>) {
        if self.root != 0 {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        self.root = page.offset();
        // Named at once, so that a graph kept in place (and synced) opens with its postings.
        store.write_aside_root(self.root);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(-1, token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == token.bytes());
            assert forall|d: int| 0 <= d < 1024 implies #[trigger] self.dir_id(d) == 0 by {
                assert(u32_in(token.bytes(), d) == 0);
            }
            assert forall|l: int, k: int| 0 <= l < 65536 implies #[trigger] self.cell(l, k) == before.cell(l, k) by {
                assert(self.dir_id(l / 64) == 0);
            }
            assert forall|l: int| 0 <= l < 65536 implies #[trigger] self.spec_count(l) == before.spec_count(l) by {
                assert(self.cell(l, 0) == before.cell(l, 0));
            }
            assert forall|d: int| 0 <= d < 1024 implies #[trigger] self.dir_ok(store.id(), d) by {}
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(store.id(), m) by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(before.index_ok(store.id(), m));
            }
            assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] self.table_ok(store.id(), l, t) by {
                assert(self.pages@[index_key(l)] == before.pages@[index_key(l)]);
                assert(self.cell(l, INDEX as int) == before.cell(l, INDEX as int));
                assert(self.table_id(l, t) == before.table_id(l, t));
            }
            assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] self.entry(l, c) == before.entry(l, c) by {
                assert(self.pages@[index_key(l)] == before.pages@[index_key(l)]);
                assert(self.cell(l, INDEX as int) == before.cell(l, INDEX as int));
                assert(self.table_id(l, c / 512) == before.table_id(l, c / 512));
                assert(self.pages@[table_key(l, c / 512)] == before.pages@[table_key(l, c / 512)]);
            }
            self.lemma_lists_kept(&before, store.id());
        }
    }

    /// Takes directory `d`'s page where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).root != 0,
            old(store).spare() >= 1,
            d < 1024,
        ensures
            r == final(self).dir_id(d as int),
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root == old(self).root,
            final(self).dir_id(d as int) != 0,
            forall|e: int| 0 <= e < 1024 && old(self).dir_id(e) != 0 ==> #[trigger] final(self).dir_id(e) == old(self).dir_id(e),
    ))]
    pub(super) fn ensure_dir<M: Memory>(&mut self, store: &mut Store<M>, d: u64) -> u32 {
        let dir = self.dir(store, d);
        if dir != 0 {
            return dir;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost s0 = *store;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut root = self.pages.borrow_mut().tracked_remove(-1);
            let ghost was = root.bytes();
        }
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut root));
        aside::put(store, self.root, d, Word::Narrow(number));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(-1, root);
            self.pages.borrow_mut().tracked_insert(d as int, token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == root.bytes());
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_id(e)
                == if e == d { number } else { before.dir_id(e) } by {
                assert(u32_in(root.bytes(), e) == if e == d { number } else { u32_in(was, e) });
            }
            assert forall|l: int, k: int| 0 <= l < 65536 && 0 <= k < 16 implies #[trigger] self.cell(l, k) == before.cell(l, k) by {
                if l / 64 == d {
                    assert(u32_in(token.bytes(), 16 * (l % 64) + k) == 0);
                } else {
                    assert(self.pages@[l / 64] == before.pages@[l / 64]);
                }
            }
            assert forall|l: int| 0 <= l < 65536 implies #[trigger] self.spec_count(l) == before.spec_count(l) by {
                assert(self.cell(l, 0) == before.cell(l, 0));
            }
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(s0.id(), e));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(store.id(), m) by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(before.index_ok(s0.id(), m));
            }
            assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] self.table_ok(store.id(), l, t) by {
                assert(self.pages@[index_key(l)] == before.pages@[index_key(l)]);
                assert(self.cell(l, INDEX as int) == before.cell(l, INDEX as int));
                assert(self.table_id(l, t) == before.table_id(l, t));
                assert(before.table_ok(s0.id(), l, t));
            }
            assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] self.entry(l, c) == before.entry(l, c) by {
                assert(self.pages@[index_key(l)] == before.pages@[index_key(l)]);
                assert(self.cell(l, INDEX as int) == before.cell(l, INDEX as int));
                assert(self.table_id(l, c / 512) == before.table_id(l, c / 512));
                assert(self.pages@[table_key(l, c / 512)] == before.pages@[table_key(l, c / 512)]);
            }
            self.lemma_lists_kept(&before, store.id());
        }
        number
    }

    /// Takes label `label`'s table page `t`, one its cell names, where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            dir != 0,
            dir == old(self).dir_id(label as int / 64),
            old(store).spare() >= 1,
            t < DIRECT,
        ensures
            r == final(self).table_id(label as int, t as int),
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root == old(self).root,
            final(self).table_id(label as int, t as int) != 0,
            forall|e: int| 0 <= e < 1024 ==> #[trigger] final(self).dir_id(e) == old(self).dir_id(e),
    ))]
    fn ensure_direct<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: u16,
        t: u64,
        dir: u32,
    ) -> u32 {
        let table = self.read_slot(store, dir, label, 1 + t);
        if table != 0 {
            return table;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost d = label / 64;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost s0 = *store;
            let ghost l = label as int;
            assert(self.dir_ok(store.id(), d as int));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut dir_page = self.pages.borrow_mut().tracked_remove(d as int);
            let ghost was = dir_page.bytes();
            let ghost k = 16 * (l % 64) + 1 + t;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut dir_page));
        aside::put(
            store,
            u64::from(dir) * 4096,
            16 * (u64::from(label) % CELLS) + 1 + t,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(d as int, dir_page);
            self.pages.borrow_mut().tracked_insert(table_key(l, t as int), token);
            lemma_zeroed(token.bytes());
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {
                assert(self.root_bytes() == before.root_bytes());
            }
            assert(self.pages@[d as int] == dir_page && was == before.pages@[d as int].bytes());
            self.lemma_cell_put(&before, l, 1 + t as int, number);
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(store.id(), m) by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(before.index_ok(s0.id(), m));
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_id(m, u)
                == if m == l && u == t { number } else { before.table_id(m, u) } by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                if u < DIRECT {
                    assert(self.cell(m, 1 + u) == if m == l && u == t { number } else { before.cell(m, 1 + u) });
                }
            }
            assert forall|m: int, c: int| 0 <= m < 65536 && 0 <= c < 131072 implies #[trigger] self.entry(m, c) == before.entry(m, c) by {
                let u = c / 512;
                assert(self.table_id(m, u) == if m == l && u == t { number } else { before.table_id(m, u) });
                if m == l && u == t {
                    assert(u64_in(token.bytes(), c % 512) == 0);
                } else {
                    assert(self.pages@[table_key(m, u)] == before.pages@[table_key(m, u)]);
                }
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.spec_count(m) == before.spec_count(m) by {
                assert(self.cell(m, 0) == before.cell(m, 0));
            }
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(s0.id(), e));
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_ok(store.id(), m, u) by {
                assert(self.table_id(m, u) == if m == l && u == t { number } else { before.table_id(m, u) });
                assert(before.table_ok(s0.id(), m, u));
            }
            self.lemma_lists_kept(&before, store.id());
        }
        number
    }

    /// Takes label `label`'s table page `t` where none is: one its cell names, or past
    /// [`DIRECT`] one its index page names, taking that too where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            dir != 0,
            dir == old(self).dir_id(label as int / 64),
            old(store).spare() >= 2,
            t < 256,
        ensures
            r == final(self).table_id(label as int, t as int),
            aside_kept(final(store), old(store)),
            final(store).spare() + 2 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root == old(self).root,
            final(self).table_id(label as int, t as int) != 0,
            forall|e: int| 0 <= e < 1024 ==> #[trigger] final(self).dir_id(e) == old(self).dir_id(e),
    ))]
    pub(super) fn ensure_table<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: u16,
        t: u64,
        dir: u32,
    ) -> u32 {
        if t < DIRECT {
            return self.ensure_direct(store, label, t, dir);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
        }
        let index = self.ensure_index(store, label, dir);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mid = *self;
        }
        let table = self.ensure_listed(store, label, t, index);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.lemma_same_trans(&mid, &before);
        }
        table
    }

    /// Takes label `label`'s index page where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            dir != 0,
            dir == old(self).dir_id(label as int / 64),
            old(store).spare() >= 1,
        ensures
            r == final(self).cell(label as int, INDEX as int),
            r != 0,
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root == old(self).root,
            forall|e: int| 0 <= e < 1024 ==> #[trigger] final(self).dir_id(e) == old(self).dir_id(e),
            forall|u: int| 0 <= u < 256 ==> #[trigger] final(self).table_id(label as int, u) == old(self).table_id(label as int, u),
    ))]
    fn ensure_index<M: Memory>(&mut self, store: &mut Store<M>, label: u16, dir: u32) -> u32 {
        let index = self.read_slot(store, dir, label, INDEX);
        if index != 0 {
            return index;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost d = label / 64;
            let ghost before = *self;
            let ghost s0 = *store;
            let ghost l = label as int;
            assert(self.dir_ok(store.id(), d as int));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut dir_page = self.pages.borrow_mut().tracked_remove(d as int);
            let ghost was = dir_page.bytes();
            let ghost k = 16 * (l % 64) + INDEX;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut dir_page));
        aside::put(
            store,
            u64::from(dir) * 4096,
            16 * (u64::from(label) % CELLS) + INDEX,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(d as int, dir_page);
            self.pages.borrow_mut().tracked_insert(index_key(l), token);
            lemma_zeroed(token.bytes());
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {
                assert(self.root_bytes() == before.root_bytes());
            }
            assert(self.pages@[d as int] == dir_page && was == before.pages@[d as int].bytes());
            self.lemma_cell_put(&before, l, INDEX as int, number);
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_id(m, u)
                == before.table_id(m, u) by {
                assert(self.cell(m, INDEX as int) == if m == l { number } else { before.cell(m, INDEX as int) });
                if u < DIRECT {
                    assert(self.cell(m, 1 + u) == before.cell(m, 1 + u));
                } else if m == l {
                    assert(u32_in(token.bytes(), u - DIRECT) == 0);
                } else {
                    assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                }
            }
            assert forall|m: int, c: int| 0 <= m < 65536 && 0 <= c < 131072 implies #[trigger] self.entry(m, c) == before.entry(m, c) by {
                let u = c / 512;
                assert(self.table_id(m, u) == before.table_id(m, u));
                assert(self.pages@[table_key(m, u)] == before.pages@[table_key(m, u)]);
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.spec_count(m) == before.spec_count(m) by {
                assert(self.cell(m, 0) == before.cell(m, 0));
            }
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(s0.id(), e));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(store.id(), m) by {
                assert(before.index_ok(s0.id(), m));
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_ok(store.id(), m, u) by {
                assert(self.table_id(m, u) == before.table_id(m, u));
                assert(before.table_ok(s0.id(), m, u));
            }
            self.lemma_lists_kept(&before, store.id());
        }
        number
    }

    /// Takes label `label`'s table page `t`, past [`DIRECT`], where its index page `index`
    /// names none.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            index != 0,
            index == old(self).cell(label as int, INDEX as int),
            old(store).spare() >= 1,
            DIRECT <= t < 256,
        ensures
            r == final(self).table_id(label as int, t as int),
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root == old(self).root,
            final(self).table_id(label as int, t as int) != 0,
            forall|e: int| 0 <= e < 1024 ==> #[trigger] final(self).dir_id(e) == old(self).dir_id(e),
    ))]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the proofs name the label and take the index page's token from `self`"
        )
    )]
    fn ensure_listed<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        label: u16,
        t: u64,
        index: u32,
    ) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost s0 = *store;
            let ghost l = label as int;
            assert(self.index_ok(store.id(), l));
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(
            self.pages.borrow().tracked_borrow(index_key(label as int))
        ));
        let table = aside::page_word(store, index, t - DIRECT);
        if table != 0 {
            return table;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = aside::fresh_page(store);
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut index_page = self.pages.borrow_mut().tracked_remove(index_key(l));
            let ghost was = index_page.bytes();
            let ghost k = (t - DIRECT) as int;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut index_page));
        aside::put(
            store,
            u64::from(index) * 4096,
            t - DIRECT,
            Word::Narrow(number),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(index_key(l), index_page);
            self.pages.borrow_mut().tracked_insert(table_key(l, t as int), token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == before.root_bytes());
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {}
            assert forall|m: int, j: int| 0 <= m < 65536 && 0 <= j < 16 implies #[trigger] self.cell(m, j) == before.cell(m, j) by {
                assert(self.dir_id(m / 64) == before.dir_id(m / 64));
                assert(self.pages@[m / 64] == before.pages@[m / 64]);
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_id(m, u)
                == if m == l && u == t { number } else { before.table_id(m, u) } by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                if u >= DIRECT && m == l {
                    assert(u32_in(index_page.bytes(), u - DIRECT) == if u - DIRECT == k { number } else { u32_in(was, u - DIRECT) });
                } else if u < DIRECT {
                    assert(self.cell(m, 1 + u) == before.cell(m, 1 + u));
                } else {
                    assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                }
            }
            assert forall|m: int, c: int| 0 <= m < 65536 && 0 <= c < 131072 implies #[trigger] self.entry(m, c) == before.entry(m, c) by {
                let u = c / 512;
                assert(self.table_id(m, u) == if m == l && u == t { number } else { before.table_id(m, u) });
                if m == l && u == t {
                    assert(u64_in(token.bytes(), c % 512) == 0);
                } else {
                    assert(self.pages@[table_key(m, u)] == before.pages@[table_key(m, u)]);
                }
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.spec_count(m) == before.spec_count(m) by {
                assert(self.cell(m, 0) == before.cell(m, 0));
            }
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(s0.id(), e));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(store.id(), m) by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(before.index_ok(s0.id(), m));
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_ok(store.id(), m, u) by {
                assert(self.table_id(m, u) == if m == l && u == t { number } else { before.table_id(m, u) });
                assert(before.table_ok(s0.id(), m, u));
            }
            self.lemma_lists_kept(&before, store.id());
        }
        number
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl Postings {
    /// Where only label `l`'s directory page changed, its cell's slot `j0` to `number`, every
    /// cell is as in `before` but that slot.
    proof fn lemma_cell_put(&self, before: &Self, l: int, j0: int, number: u32)
        requires
            0 <= l < 65536,
            0 <= j0 < 16,
            self.root == before.root,
            self.root_bytes() == before.root_bytes(),
            before.dir_id(l / 64) != 0,
            forall|e: int| 0 <= e < 1024 && e != l / 64 ==> #[trigger] self.pages@[e] == before.pages@[e],
            forall|i: int| 0 <= i < 1024 ==> #[trigger] u32_in(self.pages@[l / 64].bytes(), i)
                == if i == 16 * (l % 64) + j0 { number } else { u32_in(before.pages@[l / 64].bytes(), i) },
        ensures
            forall|m: int, j: int| 0 <= m < 65536 && 0 <= j < 16 ==> #[trigger] self.cell(m, j)
                == if m == l && j == j0 { number } else { before.cell(m, j) },
    {
        assert forall|m: int, j: int| 0 <= m < 65536 && 0 <= j < 16 implies #[trigger] self.cell(m, j)
            == if m == l && j == j0 { number } else { before.cell(m, j) } by {
            assert(self.dir_id(m / 64) == before.dir_id(m / 64));
            if m / 64 == l / 64 {
                let i = 16 * (m % 64) + j;
                assert(u32_in(self.pages@[l / 64].bytes(), i) == if i == 16 * (l % 64) + j0 { number } else { u32_in(before.pages@[l / 64].bytes(), i) });
                if i == 16 * (l % 64) + j0 {
                    assert(m % 64 == l % 64 && j == j0);
                }
            }
        }
    }
}

} // verus!
