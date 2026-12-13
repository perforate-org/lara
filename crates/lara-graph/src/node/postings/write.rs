//! Writing one entry or one count of the postings in place, and what such writes keep.

use super::{At, CELLS, ENTRIES, Postings};
#[cfg(verus_keep_ghost)]
use super::{INDEX, index_key, list_key, table_key, u32_in, u64_in};
#[cfg(verus_keep_ghost)]
use super::{at_of, class_of, count_of};
use crate::node::aside::{self, Word};
#[cfg(verus_keep_ghost)]
use crate::node::listed::aside_written;
use crate::store::Store;
use crate::store::memory::Memory;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
verus! {

impl Postings {
    /// The same root, directories and cells as `before`: the same counts and table pages.
    pub(super) open spec fn framed(&self, before: &Self) -> bool {
        &&& self.root == before.root
        &&& forall|d: int| 0 <= d < 1024 ==> #[trigger] self.dir_id(d) == before.dir_id(d)
        &&& forall|l: int, j: int| 0 <= l < 65536 && 0 <= j < 16 ==> #[trigger] self.cell(l, j) == before.cell(l, j)
        &&& forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 ==> #[trigger] self.table_id(l, t) == before.table_id(l, t)
    }

    /// Every list but label `l`'s of chunk `c` is as its entry says, and holds what it held in
    /// `before`, where only that entry and token changed.
    pub(super) proof fn lemma_one_chunk(&self, before: &Self, id: Loc, l: int, c: int)
        requires
            0 <= l < 65536,
            0 <= c < 131072,
            before.lists_ok_but(id, l, c),
            forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c)
                ==> #[trigger] self.entry(m, k) == before.entry(m, k),
            self.lists@.remove(list_key(l, c)) == before.lists@.remove(list_key(l, c)),
        ensures
            self.lists_ok_but(id, l, c),
            forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c)
                ==> #[trigger] self.holds(m, k, y) == before.holds(m, k, y),
    {
        let key = list_key(l, c);
        assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c) implies
            #[trigger] self.list_ok(id, m, k) by {
            self.lemma_other_chunk(before, id, l, c, m, k);
        }
        assert forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c) implies
            #[trigger] self.holds(m, k, y) == before.holds(m, k, y) by {
            self.lemma_other_chunk(before, id, l, c, m, k);
        }
    }

    /// Postings with the same root and pages as `other` say the same of each directory, cell and
    /// entry, and hold every page `other` does.
    pub(super) proof fn lemma_same_pages(&self, other: &Self, id: Loc)
        requires
            self.root == other.root,
            self.pages@ == other.pages@,
        ensures
            self.framed(other),
            forall|m: int, k: int| #[trigger] self.entry(m, k) == other.entry(m, k),
            other.pages_ok(id) ==> self.pages_ok(id),
    {
        assert(self.root_bytes() == other.root_bytes());
        assert forall|m: int, j: int| #[trigger] self.cell(m, j) == other.cell(m, j) by {
            assert(self.dir_id(m / 64) == other.dir_id(m / 64));
        }
        assert forall|m: int, t: int| #[trigger] self.table_id(m, t) == other.table_id(m, t) by {
            assert(self.cell(m, INDEX as int) == other.cell(m, INDEX as int));
            assert(self.cell(m, 1 + t) == other.cell(m, 1 + t));
        }
        assert forall|m: int, k: int| #[trigger] self.entry(m, k) == other.entry(m, k) by {
            assert(self.pages@[index_key(m)] == other.pages@[index_key(m)]);
            assert(self.cell(m, INDEX as int) == other.cell(m, INDEX as int));
            assert(self.table_id(m, k / 512) == other.table_id(m, k / 512));
        }
        if other.pages_ok(id) {
            assert forall|d: int| 0 <= d < 1024 implies #[trigger] self.dir_ok(id, d) by {
                assert(other.dir_ok(id, d));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(id, m) by {
                assert(self.cell(m, INDEX as int) == other.cell(m, INDEX as int));
                assert(self.pages@[index_key(m)] == other.pages@[index_key(m)]);
                assert(other.index_ok(id, m));
            }
            assert forall|m: int, t: int| 0 <= m < 65536 && 0 <= t < 256 implies #[trigger] self.table_ok(id, m, t) by {
                assert(self.pages@[index_key(m)] == other.pages@[index_key(m)]);
                assert(self.pages@[index_key(m)] == other.pages@[index_key(m)]);
                assert(self.cell(m, INDEX as int) == other.cell(m, INDEX as int));
                assert(self.table_id(m, t) == other.table_id(m, t));
                assert(other.table_ok(id, m, t));
            }
        }
    }

    /// Every list but label `l`'s of chunk `c` is as its entry says, where only its token was
    /// taken from postings whose every list was.
    pub(super) proof fn lemma_taken(&self, before: &Self, id: Loc, l: int, c: int)
        requires
            0 <= l < 65536,
            0 <= c < 131072,
            forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 ==> #[trigger] before.list_ok(id, m, k),
            forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 ==> #[trigger] self.entry(m, k) == before.entry(m, k),
            self.lists@.remove(list_key(l, c)) == before.lists@.remove(list_key(l, c)),
        ensures
            self.lists_ok_but(id, l, c),
            forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c)
                ==> #[trigger] self.holds(m, k, y) == before.holds(m, k, y),
    {
        assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c) implies
            #[trigger] self.list_ok(id, m, k) by {
            self.lemma_other_chunk(before, id, l, c, m, k);
        }
        assert forall|m: int, k: int, y: int| 0 <= m < 65536 && 0 <= k < 131072 && (m != l || k != c) implies
            #[trigger] self.holds(m, k, y) == before.holds(m, k, y) by {
            self.lemma_other_chunk(before, id, l, c, m, k);
        }
    }

    /// Label `m`'s chunk `k`, another than `l`'s `c`, is as it was where only that changed.
    pub(super) proof fn lemma_other_chunk(&self, before: &Self, id: Loc, l: int, c: int, m: int, k: int)
        requires
            0 <= l < 65536,
            0 <= c < 131072,
            0 <= m < 65536,
            0 <= k < 131072,
            m != l || k != c,
            before.list_ok(id, m, k),
            self.entry(m, k) == before.entry(m, k),
            self.lists@.remove(list_key(l, c)) == before.lists@.remove(list_key(l, c)),
        ensures
            self.list_ok(id, m, k),
            forall|y: int| #[trigger] self.holds(m, k, y) == before.holds(m, k, y),
    {
        let key = list_key(l, c);
        let other = list_key(m, k);
        assert(other != key);
        if count_of(before.entry(m, k)) != 0 {
            assert(before.lists@.remove(key).contains_key(other));
            assert(self.lists@.remove(key).contains_key(other));
            assert(self.lists@.remove(key)[other] == self.lists@[other]);
            assert(before.lists@.remove(key)[other] == before.lists@[other]);
            self.lemma_chunk_kept(before, id, m, k);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// Writes `e` as the entry of `at`'s label for its chunk, in its table page.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).pages_ok(old(store).id()),
            old(self).locates(at),
        ensures
            aside_written(final(store), old(store)),
            final(self).pages_ok(final(store).id()),
            final(self).framed(old(self)),
            forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 ==> #[trigger] final(self).entry(m, k)
                == if m == at.label && k == at.chunk { e } else { old(self).entry(m, k) },
            final(self).lists@ == old(self).lists@,
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the page's token from `self`"
    )]
    pub(super) fn write_entry<M: Memory>(&mut self, store: &mut Store<M>, at: &At, e: u64) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost label = at.label;
        }
        let c = at.chunk;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost t = c / ENTRIES;
        }
        let table = at.table;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost l = label as int;
            let ghost key = table_key(l, t as int);
            assert(self.table_ok(store.id(), l, t as int));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(key);
            let ghost was = page.bytes();
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut page));
        aside::put(store, u64::from(table) * 4096, c % ENTRIES, Word::Wide(e));
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(key, page);
            assert(self.pages@ =~= before.pages@.insert(key, page));
            assert(self.root_bytes() == before.root_bytes());
            assert forall|d: int| 0 <= d < 1024 implies #[trigger] self.dir_id(d) == before.dir_id(d) by {}
            assert forall|m: int, j: int| 0 <= m < 65536 && 0 <= j < 16 implies #[trigger] self.cell(m, j) == before.cell(m, j) by {
                assert(self.pages@[m / 64] == before.pages@[m / 64]);
            }
            assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 implies #[trigger] self.entry(m, k)
                == if m == l && k == c { e } else { before.entry(m, k) } by {
                let u = k / 512;
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.table_id(m, u) == before.table_id(m, u));
                if m == l && u == t {
                    assert(u64_in(page.bytes(), k % 512) == if k % 512 == c % 512 { e } else { u64_in(was, k % 512) });
                } else {
                    assert(self.pages@[table_key(m, u)] == before.pages@[table_key(m, u)]);
                }
            }
            assert forall|d: int| 0 <= d < 1024 implies #[trigger] self.dir_ok(store.id(), d) by {
                assert(before.dir_ok(store.id(), d));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(store.id(), m) by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(before.index_ok(store.id(), m));
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_id(m, u) == before.table_id(m, u) by {
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                if u < 14 {
                    assert(self.cell(m, 1 + u) == before.cell(m, 1 + u));
                }
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_ok(store.id(), m, u) by {
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.table_id(m, u) == before.table_id(m, u));
                assert(before.table_ok(store.id(), m, u));
            }
        }
    }

    /// Writes `count` as how many nodes have `at`'s label, in its directory page.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(store).wf(),
            old(self).pages_ok(old(store).id()),
            old(self).locates(at),
        ensures
            aside_written(final(store), old(store)),
            final(self).pages_ok(final(store).id()),
            final(self).root == old(self).root,
            forall|d: int| 0 <= d < 1024 ==> #[trigger] final(self).dir_id(d) == old(self).dir_id(d),
            forall|m: int, j: int| 0 <= m < 65536 && 0 <= j < 16 ==> #[trigger] final(self).cell(m, j)
                == if m == at.label && j == 0 { count } else { old(self).cell(m, j) },
            forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 ==> #[trigger] final(self).entry(m, k) == old(self).entry(m, k),
            final(self).lists@ == old(self).lists@,
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs take the page's token from `self`"
    )]
    pub(super) fn write_count<M: Memory>(&mut self, store: &mut Store<M>, at: &At, count: u32) {
        let label = at.label;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost d = label / 64;
        }
        let dir = at.dir;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = *self;
            let ghost l = label as int;
            assert(self.dir_ok(store.id(), d as int));
            let tracked mut page = self.pages.borrow_mut().tracked_remove(d as int);
            let ghost was = page.bytes();
            let ghost k = 16 * (l % 64);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(&mut page));
        aside::put(
            store,
            u64::from(dir) * 4096,
            16 * (u64::from(label) % CELLS),
            Word::Narrow(count),
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            self.pages.borrow_mut().tracked_insert(d as int, page);
            assert(self.root_bytes() == before.root_bytes());
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_id(e) == before.dir_id(e) by {}
            assert forall|m: int, j: int| 0 <= m < 65536 && 0 <= j < 16 implies #[trigger] self.cell(m, j)
                == if m == l && j == 0 { count } else { before.cell(m, j) } by {
                if m / 64 == d {
                    let i = 16 * (m % 64) + j;
                    assert(u32_in(page.bytes(), i) == if i == k { count } else { u32_in(was, i) });
                    if i == k {
                        assert(m % 64 == l % 64);
                    }
                } else {
                    assert(self.pages@[m / 64] == before.pages@[m / 64]);
                }
            }
            assert forall|m: int, k: int| 0 <= m < 65536 && 0 <= k < 131072 implies #[trigger] self.entry(m, k) == before.entry(m, k) by {
                let u = k / 512;
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.table_id(m, u) == before.table_id(m, u));
                assert(self.pages@[table_key(m, u)] == before.pages@[table_key(m, u)]);
            }
            assert forall|e: int| 0 <= e < 1024 implies #[trigger] self.dir_ok(store.id(), e) by {
                assert(before.dir_ok(store.id(), e));
            }
            assert forall|m: int| 0 <= m < 65536 implies #[trigger] self.index_ok(store.id(), m) by {
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(before.index_ok(store.id(), m));
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_id(m, u) == before.table_id(m, u) by {
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                if u < 14 {
                    assert(self.cell(m, 1 + u) == before.cell(m, 1 + u));
                }
            }
            assert forall|m: int, u: int| 0 <= m < 65536 && 0 <= u < 256 implies #[trigger] self.table_ok(store.id(), m, u) by {
                assert(self.pages@[index_key(m)] == before.pages@[index_key(m)]);
                assert(self.cell(m, INDEX as int) == before.cell(m, INDEX as int));
                assert(self.table_id(m, u) == before.table_id(m, u));
                assert(before.table_ok(store.id(), m, u));
            }
        }
    }
}

/// The entry of a list or bitmap of `count` offsets, of `class`, at `at`; none where `at` is past
/// what an entry can name.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        count < 65536,
        class < 16,
        at % 16 == 0,
    ensures
        r matches Some(e) ==> count_of(e) == count && class_of(e) == class && at_of(e) == at,
))]
pub(super) fn entry_of(count: u64, class: u64, at: u64) -> Option<u64> {
    if at >= 0x8000_0000_0000 {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(at / 16 < 0x800_0000_0000) by (nonlinear_arith)
            requires at < 0x8000_0000_0000u64;
        assert(0x10_0000 * (at / 16) < 0x8000_0000_0000_0000) by (nonlinear_arith)
            requires at / 16 < 0x800_0000_0000;
    }
    let e = count + 65536 * class + 0x10_0000 * (at / 16);
    #[cfg(verus_keep_ghost)]
    proof! {
        let q = at / 16;
        assert(e % 65536 == count) by (nonlinear_arith)
            requires e == count + 65536 * class + 0x10_0000 * q, count < 65536;
        assert(e / 65536 == class + 16 * q) by (nonlinear_arith)
            requires e == count + 65536 * class + 0x10_0000 * q, count < 65536;
        assert((class + 16 * q) % 16 == class) by (nonlinear_arith)
            requires class < 16;
        assert(e / 0x10_0000 == q) by (nonlinear_arith)
            requires e == count + 65536 * class + 0x10_0000 * q, count < 65536, class < 16;
    }
    Some(e)
}
