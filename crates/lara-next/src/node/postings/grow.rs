//! Growing the postings' pages: a root, a directory, a label's table page, taken aside and
//! zeroed where none is yet. None changes what the postings say.

use super::slots;
use super::{CELLS, Postings};
#[cfg(verus_keep_ghost)]
use super::slots::{aside_kept, lemma_zeroed};
#[cfg(verus_keep_ghost)]
use super::{list_key, page_at, table_key, u32_in, u64_in};
use crate::store::Store;
#[cfg(verus_keep_ghost)]
use crate::store::PAGE;
use lara_graph::Memory;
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
        let page = slots::fresh_page(store);
        self.root = page.offset();
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(-1, token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == token.bytes());
            assert forall|d: int| 0 <= d < 512 implies #[trigger] self.dir_id(d) == 0 by {
                assert(u32_in(token.bytes(), d) == 0);
            }
            assert forall|l: int, k: int| 0 <= l < 65536 implies #[trigger] self.cell(l, k) == before.cell(l, k) by {
                assert(self.dir_id(l / 128) == 0);
            }
            assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 2048 implies #[trigger] self.chunk(l, c) == before.chunk(l, c) by {
                assert(self.cell(l, 1 + c / 512) == before.cell(l, 1 + c / 512));
                assert(self.entry(l, c) == before.entry(l, c));
            }
            assert forall|l: int| 0 <= l < 65536 implies #[trigger] self.spec_count(l) == before.spec_count(l) by {
                assert(self.cell(l, 0) == before.cell(l, 0));
            }
            assert forall|d: int| 0 <= d < 512 implies #[trigger] self.dir_ok(store.id(), d) by {}
            assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 4 implies #[trigger] self.table_ok(store.id(), l, t) by {
                assert(self.cell(l, 1 + t) == before.cell(l, 1 + t));
            }
            assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 2048 implies #[trigger] self.list_ok(store.id(), l, c) by {
                assert(self.cell(l, 1 + c / 512) == before.cell(l, 1 + c / 512));
                assert(self.entry(l, c) == before.entry(l, c));
                assert(self.chunk(l, c) == before.chunk(l, c));
                assert(before.list_ok(old(store).id(), l, c));
            }
        }
    }

    /// Takes directory `d`'s page where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).root != 0,
            old(store).spare() >= 1,
            d < 512,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root == old(self).root,
            final(self).dir_id(d as int) != 0,
            forall|e: int| 0 <= e < 512 && old(self).dir_id(e) != 0 ==> #[trigger] final(self).dir_id(e) == old(self).dir_id(e),
    ))]
    pub(super) fn ensure_dir<M: Memory>(&mut self, store: &mut Store<M>, d: u64) {
        if self.dir(store, d) != 0 {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost s0 = *store;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = slots::fresh_page(store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut root = self.pages.borrow_mut().tracked_remove(-1);
            let ghost was = root.bytes();
        }
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut root));
        slots::put_u32(store, self.root, d, number);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(-1, root);
            self.pages.borrow_mut().tracked_insert(d as int, token);
            lemma_zeroed(token.bytes());
            assert(self.root_bytes() == root.bytes());
            assert forall|e: int| 0 <= e < 512 implies #[trigger] self.dir_id(e)
                == if e == d { number } else { before.dir_id(e) } by {
                assert(u32_in(root.bytes(), e) == if e == d { number } else { u32_in(was, e) });
            }
            assert forall|l: int, k: int| 0 <= l < 65536 && 0 <= k < 8 implies #[trigger] self.cell(l, k) == before.cell(l, k) by {
                if l / 128 == d {
                    assert(u32_in(token.bytes(), 8 * (l % 128) + k) == 0);
                } else {
                    assert(self.pages@[l / 128] == before.pages@[l / 128]);
                }
            }
            assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 2048 implies #[trigger] self.chunk(l, c) == before.chunk(l, c) by {
                assert(self.cell(l, 1 + c / 512) == before.cell(l, 1 + c / 512));
                assert(self.pages@[table_key(l, c / 512)] == before.pages@[table_key(l, c / 512)]);
                assert(self.entry(l, c) == before.entry(l, c));
            }
            assert forall|l: int| 0 <= l < 65536 implies #[trigger] self.spec_count(l) == before.spec_count(l) by {
                assert(self.cell(l, 0) == before.cell(l, 0));
            }
            assert forall|e: int| 0 <= e < 512 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(s0.id(), e));
            }
            assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 4 implies #[trigger] self.table_ok(store.id(), l, t) by {
                assert(self.cell(l, 1 + t) == before.cell(l, 1 + t));
                assert(before.table_ok(s0.id(), l, t));
            }
            assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 2048 implies #[trigger] self.list_ok(store.id(), l, c) by {
                assert(self.cell(l, 1 + c / 512) == before.cell(l, 1 + c / 512));
                assert(self.pages@[table_key(l, c / 512)] == before.pages@[table_key(l, c / 512)]);
                assert(self.entry(l, c) == before.entry(l, c));
                assert(self.chunk(l, c) == before.chunk(l, c));
                assert(before.list_ok(s0.id(), l, c));
            }
        }
    }

    /// Takes label `label`'s table page `t` where none is.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).wf(old(store)),
            old(self).dir_id(label as int / 128) != 0,
            old(store).spare() >= 1,
            t < 4,
        ensures
            aside_kept(final(store), old(store)),
            final(store).spare() + 1 >= old(store).spare(),
            final(self).wf(final(store)),
            final(self).same_view(old(self)),
            final(self).root == old(self).root,
            final(self).cell(label as int, 1 + t) != 0,
            forall|e: int| 0 <= e < 512 ==> #[trigger] final(self).dir_id(e) == old(self).dir_id(e),
    ))]
    pub(super) fn ensure_table<M: Memory>(&mut self, store: &mut Store<M>, label: u16, t: u64) {
        if self.read_cell(store, label, 1 + t) != 0 {
            return;
        }
        let d = u64::from(label) / CELLS;
        let dir = self.dir(store, d);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost s0 = *store;
            let ghost l = label as int;
            assert(self.dir_ok(store.id(), d as int));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(with => Tracked(token)))]
        let page = slots::fresh_page(store);
        let number = page.get();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let tracked mut dir_page = self.pages.borrow_mut().tracked_remove(d as int);
            let ghost was = dir_page.bytes();
            let ghost k = 8 * (l % 128) + 1 + t;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut dir_page));
        slots::put_u32(store, u64::from(dir) * 4096, 8 * (u64::from(label) % CELLS) + 1 + t, number);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(d as int, dir_page);
            self.pages.borrow_mut().tracked_insert(table_key(l, t as int), token);
            lemma_zeroed(token.bytes());
            assert forall|e: int| 0 <= e < 512 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {
                assert(self.root_bytes() == before.root_bytes());
            }
            assert forall|m: int, j: int| 0 <= m < 65536 && 0 <= j < 8 implies #[trigger] self.cell(m, j)
                == if m == l && j == 1 + t { number } else { before.cell(m, j) } by {
                assert(self.dir_id(m / 128) == before.dir_id(m / 128));
                if m / 128 == d {
                    let i = 8 * (m % 128) + j;
                    assert(u32_in(dir_page.bytes(), i) == if i == k { number } else { u32_in(was, i) });
                    if i == k {
                        assert(m % 128 == l % 128);
                    }
                } else {
                    assert(self.pages@[m / 128] == before.pages@[m / 128]);
                }
            }
            assert forall|m: int, c: int| 0 <= m < 65536 && 0 <= c < 2048 implies #[trigger] self.entry(m, c) == before.entry(m, c) by {
                let u = c / 512;
                assert(self.cell(m, 1 + u) == if m == l && u == t { number } else { before.cell(m, 1 + u) });
                if m == l && u == t {
                    assert(u64_in(token.bytes(), c % 512) == 0);
                } else {
                    assert(self.pages@[table_key(m, u)] == before.pages@[table_key(m, u)]);
                }
            }
            assert forall|m: int, c: int| 0 <= m < 65536 && 0 <= c < 2048 implies #[trigger] self.chunk(m, c) == before.chunk(m, c) by {
                assert(self.entry(m, c) == before.entry(m, c));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.spec_count(m) == before.spec_count(m) by {
                assert(self.cell(m, 0) == before.cell(m, 0));
            }
            assert forall|e: int| 0 <= e < 512 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(s0.id(), e));
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 4 implies #[trigger] self.table_ok(store.id(), m, u) by {
                assert(self.cell(m, 1 + u) == if m == l && u == t { number } else { before.cell(m, 1 + u) });
                assert(before.table_ok(s0.id(), m, u));
            }
            assert forall|m: int, c: int| 0 <= m < 65536 && 0 <= c < 2048 implies #[trigger] self.list_ok(store.id(), m, c) by {
                assert(self.entry(m, c) == before.entry(m, c));
                assert(self.chunk(m, c) == before.chunk(m, c));
                assert(before.list_ok(s0.id(), m, c));
            }
        }
    }
}
