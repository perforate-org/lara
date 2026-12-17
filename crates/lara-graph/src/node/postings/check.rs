//! Checking the postings of a store opened with nothing saved: every page, list and bitmap they
//! name is taken from the store's own bytes and held aside, each list rises within its chunk and
//! fills an extent of its class, each list or bitmap holds as many offsets as its entry counts,
//! and each label's cell counts the nodes its chunks hold.

#[cfg(verus_keep_ghost)]
use super::INDEX;
#[cfg(verus_keep_ghost)]
use super::{BITMAP, CHUNK, ENTRIES};
use super::{CELLS, DIRECT, Postings};
#[cfg(verus_keep_ghost)]
use super::{
    at_of, class_of, count_of, held, held_set, index_key, kept_as, list_key, page_at, table_key,
};
use crate::node::aside;
#[cfg(verus_keep_ghost)]
use crate::node::aside::{
    apart, bit_in, free_of, free_token, in_token, lemma_take, lemma_took_bytes, lemma_took_trans,
    took_within, within,
};
#[cfg(verus_keep_ghost)]
use crate::node::label::rising;
#[cfg(verus_keep_ghost)]
use crate::node::listed::{lemma_listed_prefix, listed};
use crate::store::le;
#[cfg(verus_keep_ghost)]
use crate::store::le::{u16_of, window};
use crate::store::memory::Memory;
use crate::store::{Marks, PAGE, Store};
#[cfg(verus_keep_ghost)]
use crate::store::{
    Span, agrees, bytes_of, lemma_narrowed, lemma_narrowed_same, narrowed, size_of,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

mod lists;

#[cfg(verus_keep_ghost)]
verus! {

/// The numbers from 0 below `n` that `f` marks.
pub(crate) open spec fn marked_below(f: spec_fn(int) -> bool, n: int) -> Set<int> {
    set_int_range(0, n).filter(f)
}

/// The nodes below `n` that the postings say have label `l`.
pub(crate) open spec fn held_below(p: &Postings, l: int, n: int) -> Set<int> {
    marked_below(|m: int| p.has(l, m), n)
}

/// No more are marked below `n` than there are numbers.
proof fn lemma_at_most(f: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        marked_below(f, n).len() <= n,
{
    lemma_int_range(0, n);
    lemma_len_subset(marked_below(f, n), set_int_range(0, n));
}

/// One number further, one more where it is marked.
proof fn lemma_next(f: spec_fn(int) -> bool, a: int)
    requires
        0 <= a,
    ensures
        marked_below(f, a + 1).len() == marked_below(f, a).len() + if f(a) { 1int } else { 0 },
{
    if f(a) {
        assert(marked_below(f, a + 1) =~= marked_below(f, a).insert(a));
        assert(!marked_below(f, a).contains(a));
    } else {
        assert(marked_below(f, a + 1) =~= marked_below(f, a));
    }
}

/// Past numbers none of which is marked, the same are.
proof fn lemma_gap(f: spec_fn(int) -> bool, a: int, b: int)
    requires
        0 <= a <= b,
        forall|x: int| a <= x < b ==> !#[trigger] f(x),
    ensures
        marked_below(f, b) == marked_below(f, a),
{
    assert(marked_below(f, b) =~= marked_below(f, a));
}

/// Where `g` from `base` on marks what `f` does from 0, it marks as many more.
proof fn lemma_shift(g: spec_fn(int) -> bool, f: spec_fn(int) -> bool, base: int, x: int)
    requires
        0 <= base,
        0 <= x,
        forall|y: int| 0 <= y < x ==> #[trigger] f(y) == g(base + y),
    ensures
        marked_below(g, base + x).len() == marked_below(g, base).len() + marked_below(f, x).len(),
    decreases x,
{
    if x == 0 {
        assert(marked_below(f, 0) =~= Set::<int>::empty());
    } else {
        lemma_shift(g, f, base, x - 1);
        assert(f(x - 1) == g(base + x - 1));
        lemma_next(g, base + x - 1);
        lemma_next(f, x - 1);
    }
}

/// A rising list holds as many numbers up to its `i`-th as `i`.
proof fn lemma_list_card(ls: Seq<u16>, i: int)
    requires
        rising(ls),
        0 <= i <= ls.len(),
    ensures
        marked_below(|x: int| 0 <= x < 65536 && ls.contains(x as u16), if i == 0 { 0 } else { ls[i - 1] + 1 }).len() == i,
    decreases i,
{
    let f = |x: int| 0 <= x < 65536 && ls.contains(x as u16);
    if i == 0 {
        assert(marked_below(f, 0) =~= Set::<int>::empty());
    } else {
        lemma_list_card(ls, i - 1);
        let a = if i == 1 { 0 } else { ls[i - 2] + 1 };
        let b = ls[i - 1] as int;
        assert forall|x: int| a <= x < b implies !#[trigger] f(x) by {
            if f(x) {
                let j = choose|j: int| 0 <= j < ls.len() && ls[j] == x as u16;
                assert(ls[j] as int == x);
                if j < i - 1 {
                    assert(ls[j] <= ls[i - 2]);
                } else if j > i - 1 {
                    assert(ls[i - 1] < ls[j]);
                }
            }
        }
        if i > 1 {
            assert(ls[i - 2] < ls[i - 1]);
        }
        lemma_gap(f, a, b);
        assert(f(b));
        lemma_next(f, b);
    }
}

/// A rising list of numbers below a chunk holds as many offsets as it is long.
proof fn lemma_list_held(e: u64, bytes: Seq<u8>)
    requires
        class_of(e) != BITMAP,
        rising(listed(bytes, count_of(e))),
        forall|j: int| 0 <= j < count_of(e) ==> (#[trigger] listed(bytes, count_of(e))[j]) < CHUNK,
    ensures
        held_set(e, bytes).len() == count_of(e),
        held_set(e, bytes) == marked_below(|y: int| held(e, bytes, y), CHUNK as int),
{
    let ls = listed(bytes, count_of(e));
    let f = |x: int| 0 <= x < 65536 && ls.contains(x as u16);
    let n = ls.len() as int;
    lemma_list_card(ls, n);
    let last = if n == 0 { 0 } else { ls[n - 1] + 1 };
    assert forall|x: int| last <= x < CHUNK implies !#[trigger] f(x) by {
        if f(x) {
            let j = choose|j: int| 0 <= j < ls.len() && ls[j] == x as u16;
            assert(ls[j] as int == x);
            assert(ls[j] <= ls[n - 1]);
        }
    }
    lemma_gap(f, last, CHUNK as int);
    assert(marked_below(f, CHUNK as int) =~= held_set(e, bytes));
    assert(held_set(e, bytes) =~= marked_below(|y: int| held(e, bytes, y), CHUNK as int));
}

/// The tokens of postings' pages, but their root's slot in page 0, under `(0, key)`, and of their
/// lists and bitmaps under `(1, key)`.
pub(crate) closed spec fn joined(pages: Map<int, Span>, lists: Map<int, Span>) -> Map<(int, int), Span> {
    Map::new(
        pages.dom().remove(-2).map(|k: int| (0int, k)).union(lists.dom().map(|k: int| (1int, k))),
        |k: (int, int)| if k.0 == 0 { pages[k.1] } else { lists[k.1] },
    )
}

/// What [`joined`] holds: each page's token but the slot's, and each list's.
pub(crate) proof fn lemma_joined(pages: Map<int, Span>, lists: Map<int, Span>)
    ensures
        forall|k: (int, int)| #[trigger] joined(pages, lists).contains_key(k)
            <==> (k.0 == 0 && k.1 != -2 && pages.contains_key(k.1)) || (k.0 == 1 && lists.contains_key(k.1)),
        forall|k: int| k != -2 && pages.contains_key(k) ==> #[trigger] joined(pages, lists)[(0int, k)] == pages[k],
        forall|k: int| lists.contains_key(k) ==> #[trigger] joined(pages, lists)[(1int, k)] == lists[k],
{
    broadcast use Set::lemma_map_contains;
    let (f, g) = (|k: int| (0int, k), |k: int| (1int, k));
    assert forall|k: (int, int)| #[trigger] joined(pages, lists).contains_key(k)
        <==> (k.0 == 0 && k.1 != -2 && pages.contains_key(k.1)) || (k.0 == 1 && lists.contains_key(k.1)) by {
        if k.0 == 0 && k.1 != -2 && pages.contains_key(k.1) {
            assert(pages.dom().remove(-2).contains(k.1) && k == f(k.1));
        }
        if k.0 == 1 && lists.contains_key(k.1) {
            assert(lists.dom().contains(k.1) && k == g(k.1));
        }
    }
    assert forall|k: int| k != -2 && pages.contains_key(k) implies #[trigger] joined(pages, lists)[(0int, k)] == pages[k] by {
        assert(pages.dom().remove(-2).contains(k) && (0int, k) == f(k));
    }
    assert forall|k: int| lists.contains_key(k) implies #[trigger] joined(pages, lists)[(1int, k)] == lists[k] by {
        assert(lists.dom().contains(k) && (1int, k) == g(k));
    }
}

impl Postings {
    /// The tokens the postings hold but their root's slot's, as [`joined`] keys them.
    pub(crate) closed spec fn held_tokens(&self) -> Map<(int, int), Span> {
        joined(self.pages@, self.lists@)
    }

    /// Whether postings checked so far, with marks `marks`, can take what the postings `kept`
    /// hold: the same root; what they hold is where and what `kept`'s is; `kept`'s tokens share
    /// no unit, and each not yet taken lies in units untaken holding what memory bytes `contents`
    /// do; `kept` names, of authority `id`, every page and list it holds, as many as it counts.
    pub(crate) closed spec fn left_of(&self, kept: &Self, id: Loc, marks: Marks, contents: Seq<u8>) -> bool {
        &&& self.root == kept.root
        &&& within(self.pages@, kept.pages@)
        &&& within(self.lists@, kept.lists@)
        &&& apart(kept.held_tokens())
        &&& free_of(kept.held_tokens(), self.held_tokens().dom(), marks, contents)
        &&& kept.pages_ok(id)
        &&& forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] kept.list_ok(id, l, c)
        &&& forall|l: int| 0 <= l < 65536 ==> #[trigger] held_below(kept, l, 0x1_0000_0000).len() == kept.spec_count(l)
    }

    /// Postings that hold, where `kept` does, what it does, and hold each list of label `l`, say
    /// what `kept` says of it: the same nodes and count.
    proof fn lemma_label_alike(&self, kept: &Self, id: Loc, l: int)
        requires
            self.root == kept.root,
            within(self.pages@, kept.pages@),
            within(self.lists@, kept.lists@),
            self.pages_ok(id),
            0 <= l < 65536,
            forall|c: int| 0 <= c < 131072 ==> #[trigger] self.list_ok(id, l, c),
        ensures
            held_below(self, l, 0x1_0000_0000) == held_below(kept, l, 0x1_0000_0000),
            self.spec_count(l) == kept.spec_count(l),
    {
        self.lemma_read_alike(kept, id);
        assert forall|n: int| 0 <= n < 0x1_0000_0000 implies #[trigger] self.has(l, n) == kept.has(l, n) by {
            let c = n / CHUNK as int;
            assert(self.entry(l, c) == kept.entry(l, c));
            assert(self.list_ok(id, l, c));
            if count_of(self.entry(l, c)) != 0 {
                assert(self.lists@.contains_key(list_key(l, c)));
            }
        }
        assert(held_below(self, l, 0x1_0000_0000) =~= held_below(kept, l, 0x1_0000_0000));
        assert(self.cell(l, 0) == kept.cell(l, 0));
    }

    /// Postings of `kept`'s root that hold the root page where `kept` does name the same
    /// directories.
    proof fn lemma_dirs_alike(&self, kept: &Self)
        requires
            self.root == kept.root,
            within(self.pages@, kept.pages@),
            self.root != 0 ==> self.pages@.contains_key(-1),
        ensures
            forall|d: int| #[trigger] self.dir_id(d) == kept.dir_id(d),
    {
        if self.root != 0 {
            assert(self.root_bytes() == kept.root_bytes());
        }
    }

    /// ... and, holding label `l`'s directory page where `kept` does, the same cell; holding its
    /// index page too, the same tables.
    proof fn lemma_cells_alike(&self, kept: &Self, l: int)
        requires
            self.root == kept.root,
            within(self.pages@, kept.pages@),
            self.root != 0 ==> self.pages@.contains_key(-1),
            self.dir_id(l / CELLS as int) != 0 ==> self.pages@.contains_key(l / CELLS as int),
        ensures
            forall|k: int| #[trigger] self.cell(l, k) == kept.cell(l, k),
            self.cell(l, INDEX as int) != 0 ==> self.pages@.contains_key(index_key(l))
                ==> forall|t: int| #[trigger] self.table_id(l, t) == kept.table_id(l, t),
    {
        self.lemma_dirs_alike(kept);
        assert forall|k: int| #[trigger] self.cell(l, k) == kept.cell(l, k) by {
            assert(self.dir_id(l / CELLS as int) == kept.dir_id(l / CELLS as int));
        }
        assert forall|t: int| (self.cell(l, INDEX as int) != 0 ==> self.pages@.contains_key(index_key(l)))
            implies #[trigger] self.table_id(l, t) == kept.table_id(l, t) by {
            assert(self.cell(l, 1 + t) == kept.cell(l, 1 + t));
            assert(self.cell(l, INDEX as int) == kept.cell(l, INDEX as int));
        }
    }

    /// The postings hold none of the pages [`touched`] names.
    spec fn fresh(&self, dlo: int, dhi: int, lo: int, hi: int) -> bool {
        forall|k: int| #[trigger] touched(k, dlo, dhi, lo, hi) ==> !self.pages@.contains_key(k)
    }

    /// Postings left to take what `kept` holds, yet to take the page under `key`, find it where
    /// `kept` holds it, page `page`, if `kept` holds there a page of authority `id`: in units
    /// untaken.
    proof fn lemma_kept_page(&self, kept: &Self, id: Loc, key: int, at: int, marks: Marks, contents: Seq<u8>)
        requires
            self.left_of(kept, id, marks, contents),
            !self.pages@.contains_key(key),
            key != -2,
            kept.pages@.contains_key(key),
            kept.pages@[key].id() == id,
            kept.pages@[key].start() == at,
            kept.pages@[key].bytes().len() == PAGE,
        ensures
            marks.fits(at, PAGE as int),
    {
        lemma_joined(self.pages@, self.lists@);
        lemma_joined(kept.pages@, kept.lists@);
        let k = (0int, key);
        assert(!self.held_tokens().dom().contains(k));
        assert(free_token(kept.held_tokens()[k], marks, contents));
    }

    /// Whether postings `kept` could be taken by postings checked from nothing, with marks
    /// `marks`, given the token `slot` of their root's slot: `kept` holds the slot's token where
    /// and as `slot` is, and every other where [`Self::left_of`] says.
    pub(crate) closed spec fn left_for(kept: &Self, slot: Span, id: Loc, marks: Marks, contents: Seq<u8>) -> bool {
        &&& kept.pages@.contains_key(-2)
        &&& slot.id() == kept.pages@[-2].id()
        &&& slot.start() == kept.pages@[-2].start()
        &&& slot.bytes() == kept.pages@[-2].bytes()
        &&& apart(kept.held_tokens())
        &&& free_of(kept.held_tokens(), Set::empty(), marks, contents)
        &&& kept.pages_ok(id)
        &&& forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] kept.list_ok(id, l, c)
        &&& forall|l: int| 0 <= l < 65536 ==> #[trigger] held_below(kept, l, 0x1_0000_0000).len() == kept.spec_count(l)
    }

    /// Postings just loaded from the slot's token, holding nothing else, can take what `kept`
    /// holds when `kept` could be.
    proof fn lemma_left_loaded(&self, kept: &Self, id: Loc, marks: Marks, contents: Seq<u8>)
        requires
            Self::left_for(kept, self.pages@[-2], id, marks, contents),
            self.root == le::u64_of(self.pages@[-2].bytes()),
            self.pages@.dom() =~= Set::empty().insert(-2),
            self.lists@.dom() =~= Set::<int>::empty(),
        ensures
            self.left_of(kept, id, marks, contents),
            self.lists_below(0),
            forall|k: int| #[trigger] self.pages@.contains_key(k) ==> k == -2,
    {
        assert(kept.slot_ok(id));
        lemma_joined(self.pages@, self.lists@);
        assert(self.held_tokens().dom() =~= Set::empty());
    }

    /// Every list the postings hold is keyed below `k`.
    spec fn lists_below(&self, k: int) -> bool {
        forall|j: int| #[trigger] self.lists@.contains_key(j) ==> j < k
    }

    /// Postings left to take what `kept` holds, whose pages are all held, find label `l`'s list of
    /// chunk `c`, which they have yet to take, where `kept` holds it: as their entry says, in units
    /// untaken.
    proof fn lemma_kept_list(&self, kept: &Self, id: Loc, l: int, c: int, marks: Marks, contents: Seq<u8>)
        requires
            self.left_of(kept, id, marks, contents),
            !self.lists@.contains_key(list_key(l, c)),
            self.pages_ok(id),
            0 <= l < 65536,
            0 <= c < 131072,
            count_of(self.entry(l, c)) != 0,
        ensures
            kept.entry(l, c) == self.entry(l, c),
            kept.lists@.contains_key(list_key(l, c)),
            kept.lists@[list_key(l, c)].id() == id,
            kept.lists@[list_key(l, c)].start() == at_of(self.entry(l, c)),
            kept_as(self.entry(l, c), kept.lists@[list_key(l, c)].bytes()),
            held_set(self.entry(l, c), kept.lists@[list_key(l, c)].bytes()).len() == count_of(self.entry(l, c)),
            marks.fits(at_of(self.entry(l, c)), kept.lists@[list_key(l, c)].bytes().len() as int),
    {
        self.lemma_read_alike(kept, id);
        assert(kept.list_ok(id, l, c));
        lemma_joined(self.pages@, self.lists@);
        lemma_joined(kept.pages@, kept.lists@);
        let key = (1int, list_key(l, c));
        assert(!self.held_tokens().dom().contains(key));
        assert(free_token(kept.held_tokens()[key], marks, contents));
    }

    /// Taking `kept`'s token under `key` into `self`, set aside from bytes `owned` that agree with
    /// memory bytes `contents` as marks went from `marks.0` to `marks.1`, leaves what is left.
    proof fn lemma_took(&self, old: &Self, kept: &Self, id: Loc, marks: (Marks, Marks), contents: Seq<u8>, owned: Map<nat, u8>, key: (int, int))
        requires
            old.left_of(kept, id, marks.0, contents),
            self.root == old.root,
            key.0 == 0 || key.0 == 1,
            key.0 == 0 ==> key.1 != -2 && !old.pages@.contains_key(key.1) && self.lists == old.lists
                && self.pages@ == old.pages@.insert(key.1, self.pages@[key.1]),
            key.0 == 1 ==> !old.lists@.contains_key(key.1) && self.pages == old.pages
                && self.lists@ == old.lists@.insert(key.1, self.lists@[key.1]),
            kept.held_tokens().contains_key(key),
            kept.held_tokens()[key].id() == id,
            self.held_tokens()[key].id() == id,
            self.held_tokens()[key].start() == kept.held_tokens()[key].start(),
            self.held_tokens()[key].bytes() == bytes_of(owned, kept.held_tokens()[key].start(), kept.held_tokens()[key].bytes().len()),
            kept.held_tokens()[key].bytes().len() > 0,
            agrees(owned, contents),
            crate::store::owned(owned, kept.held_tokens()[key].start() as int, kept.held_tokens()[key].bytes().len() as int),
            marks.1.len() == marks.0.len(),
            forall|u: int| 0 <= u < marks.0.len() / 16 ==> #[trigger] marks.1.taken(u)
                == (marks.0.taken(u) || in_token(kept.held_tokens()[key], u)),
        ensures
            self.left_of(kept, id, marks.1, contents),
            took_within(marks.0, marks.1, kept.held_tokens()),
    {
        lemma_joined(self.pages@, self.lists@);
        lemma_joined(old.pages@, old.lists@);
        lemma_joined(kept.pages@, kept.lists@);
        let t = kept.held_tokens()[key];
        assert(self.held_tokens().dom() =~= old.held_tokens().dom().insert(key));
        lemma_took_bytes(owned, contents, t.start(), t.bytes().len());
        assert(!old.held_tokens().dom().contains(key));
        assert(free_token(t, marks.0, contents));
        lemma_take(kept.held_tokens(), old.held_tokens().dom(), marks.0, marks.1, contents, key);
        if key.0 == 0 {
            assert forall|k: int| #[trigger] self.pages@.contains_key(k) implies {
                &&& kept.pages@.contains_key(k)
                &&& self.pages@[k].id() == kept.pages@[k].id()
                &&& self.pages@[k].start() == kept.pages@[k].start()
                &&& self.pages@[k].bytes() == kept.pages@[k].bytes()
            } by {
                if k != key.1 {
                    assert(old.pages@.contains_key(k));
                }
            }
        } else {
            assert forall|k: int| #[trigger] self.lists@.contains_key(k) implies {
                &&& kept.lists@.contains_key(k)
                &&& self.lists@[k].id() == kept.lists@[k].id()
                &&& self.lists@[k].start() == kept.lists@[k].start()
                &&& self.lists@[k].bytes() == kept.lists@[k].bytes()
            } by {
                if k != key.1 {
                    assert(old.lists@.contains_key(k));
                }
            }
        }
    }
}

impl Postings {
    /// Postings of `kept`'s root whose pages, where held, are where and what `kept`'s are, read
    /// what `kept` does: the same directories, cells, tables and entries.
    proof fn lemma_read_alike(&self, kept: &Self, id: Loc)
        requires
            self.root == kept.root,
            within(self.pages@, kept.pages@),
            self.pages_ok(id),
        ensures
            forall|d: int| 0 <= d < 1024 ==> #[trigger] self.dir_id(d) == kept.dir_id(d),
            forall|l: int, k: int| 0 <= l < 65536 ==> #[trigger] self.cell(l, k) == kept.cell(l, k),
            forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 ==> #[trigger] self.table_id(l, t) == kept.table_id(l, t),
            forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 ==> #[trigger] self.entry(l, c) == kept.entry(l, c),
    {
        if self.root != 0 {
            assert(self.pages@.contains_key(-1));
            assert(self.root_bytes() == kept.root_bytes());
        }
        assert forall|l: int, k: int| 0 <= l < 65536 implies #[trigger] self.cell(l, k) == kept.cell(l, k) by {
            let d = l / CELLS as int;
            assert(self.dir_id(d) == kept.dir_id(d));
            if self.dir_id(d) != 0 {
                assert(self.dir_ok(id, d));
                assert(self.pages@.contains_key(d));
            }
        }
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 implies #[trigger] self.table_id(l, t) == kept.table_id(l, t) by {
            assert(self.cell(l, 1 + t) == kept.cell(l, 1 + t));
            assert(self.cell(l, INDEX as int) == kept.cell(l, INDEX as int));
            if t >= DIRECT && self.cell(l, INDEX as int) != 0 {
                assert(self.index_ok(id, l));
                assert(self.pages@.contains_key(index_key(l)));
            }
        }
        assert forall|l: int, c: int| 0 <= l < 65536 && 0 <= c < 131072 implies #[trigger] self.entry(l, c) == kept.entry(l, c) by {
            let t = c / ENTRIES as int;
            assert(self.table_id(l, t) == kept.table_id(l, t));
            if self.table_id(l, t) != 0 {
                assert(self.table_ok(id, l, t));
                assert(self.pages@.contains_key(table_key(l, t)));
            }
        }
    }

    /// Label `l`'s chunk `c` holds, of the nodes in it, what its list or bitmap does.
    proof fn lemma_chunk_held(&self, l: int, c: int)
        requires
            0 <= c < 131072,
            count_of(self.entry(l, c)) != 0,
        ensures
            forall|y: int| 0 <= y < CHUNK ==> #[trigger] held(self.entry(l, c), self.lists@[list_key(l, c)].bytes(), y)
                == self.has(l, CHUNK * c + y),
    {
        assert forall|y: int| 0 <= y < CHUNK implies #[trigger] held(self.entry(l, c), self.lists@[list_key(l, c)].bytes(), y)
            == self.has(l, CHUNK * c + y) by {
            super::visit::lemma_in_chunk(CHUNK * c + y, c);
        }
    }

    /// Postings that differ from `old` only in the token of label `l`'s list of chunk `c` say
    /// the same of every other chunk.
    proof fn lemma_one_list(&self, old: &Self, id: Loc, l: int, c: int)
        requires
            self.root == old.root,
            self.pages == old.pages,
            0 <= c < 131072,
            self.lists@ == old.lists@.insert(list_key(l, c), self.lists@[list_key(l, c)]),
        ensures
            forall|m: int, k: int| 0 <= k < 131072 && (m != l || k != c)
                ==> #[trigger] self.list_ok(id, m, k) == old.list_ok(id, m, k),
            forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && (m != l || n / CHUNK as int != c)
                ==> #[trigger] self.has(m, n) == old.has(m, n),
            forall|l: int| #[trigger] self.spec_count(l) == old.spec_count(l),
            forall|l: int, k: int| #[trigger] self.entry(l, k) == old.entry(l, k),
    {
        self.lemma_same_pages(old, id);
        assert forall|m: int, k: int| 0 <= k < 131072 && (m != l || k != c)
            implies #[trigger] self.list_ok(id, m, k) == old.list_ok(id, m, k) by {
            assert(list_key(m, k) != list_key(l, c));
            assert(self.lists@[list_key(m, k)] == old.lists@[list_key(m, k)]);
        }
        assert forall|m: int, n: int| 0 <= n < 0x1_0000_0000 && (m != l || n / CHUNK as int != c)
            implies #[trigger] self.has(m, n) == old.has(m, n) by {
            let k = n / CHUNK as int;
            assert(0 <= k < 131072);
            assert(list_key(m, k) != list_key(l, c));
            assert(self.lists@[list_key(m, k)] == old.lists@[list_key(m, k)]);
        }
        assert forall|l: int| #[trigger] self.spec_count(l) == old.spec_count(l) by {
            assert(self.cell(l, 0) == old.cell(l, 0));
        }
    }

    /// No node of label `l`'s table `t`'s chunks has the label while it has no table page.
    proof fn lemma_table_empty(&self, l: int, t: int)
        requires
            0 <= t < 256,
            self.table_id(l, t) == 0,
        ensures
            held_below(self, l, CHUNK * 512 * (t + 1)) == held_below(self, l, CHUNK * 512 * t),
    {
        assert forall|m: int| CHUNK * 512 * t <= m < CHUNK * 512 * (t + 1) implies !#[trigger] self.has(l, m) by {
            let c = m / CHUNK as int;
            lemma_fundamental_div_mod_converse(m / CHUNK as int, 512, t, m / CHUNK as int - 512 * t);
            assert(c / 512 == t);
            assert(self.entry(l, c) == 0);
        }
        lemma_gap(|m: int| self.has(l, m), CHUNK * 512 * t, CHUNK * 512 * (t + 1));
    }

    /// Label `l`'s tables up to `t` are held once table `t`'s page is put among `old`'s pages,
    /// where those before it were.
    proof fn lemma_table_taken(&self, old: &Self, first: &Self, id: Loc, l: int, t: int)
        requires
            0 <= l < 65536,
            0 <= t < 256,
            self.root == old.root,
            self.lists == old.lists,
            self.pages@ == old.pages@.insert(table_key(l, t), self.pages@[table_key(l, t)]),
            page_at(self.pages@[table_key(l, t)], id, old.table_id(l, t)),
            old.pages_kept(first, l / CELLS as int, l / CELLS as int, l, l + 1),
            old.pages@[l / CELLS as int] == first.pages@[l / CELLS as int],
            old.index_ok(id, l),
            forall|k: int| 0 <= k < 16 ==> #[trigger] old.cell(l, k) == first.cell(l, k),
            forall|u: int| 0 <= u < t ==> #[trigger] old.table_ok(id, l, u),
        ensures
            self.pages_kept(first, l / CELLS as int, l / CELLS as int, l, l + 1),
            self.pages@[l / CELLS as int] == first.pages@[l / CELLS as int],
            self.dir_id(l / CELLS as int) == first.dir_id(l / CELLS as int),
            self.index_ok(id, l),
            forall|k: int| 0 <= k < 16 ==> #[trigger] self.cell(l, k) == first.cell(l, k),
            forall|u: int| 0 <= u < t + 1 ==> #[trigger] self.table_ok(id, l, u),
            self.cell(l, INDEX as int) == old.cell(l, INDEX as int),
            old.pages@.contains_key(index_key(l)) ==> self.pages@[index_key(l)] == old.pages@[index_key(l)],
    {
        let d = l / CELLS as int;
        assert(self.pages@[d] == old.pages@[d]);
        assert(self.pages@[-1] == old.pages@[-1]);
        assert(self.pages@[index_key(l)] == old.pages@[index_key(l)]);
        assert(self.root_bytes() == old.root_bytes());
        assert(old.root_bytes() == first.root_bytes()) by {
            assert(old.pages@[-1] == first.pages@[-1]);
        }
        assert forall|k: int| 0 <= k < 16 implies #[trigger] self.cell(l, k) == first.cell(l, k) by {
            assert(old.cell(l, k) == first.cell(l, k));
        }
        assert(self.cell(l, INDEX as int) == old.cell(l, INDEX as int));
        assert forall|u: int| 0 <= u < t + 1 implies #[trigger] self.table_ok(id, l, u) by {
            assert(self.cell(l, 1 + u) == old.cell(l, 1 + u));
            assert(self.table_id(l, u) == old.table_id(l, u));
            if u < t {
                assert(old.table_ok(id, l, u));
                assert(self.pages@[table_key(l, u)] == old.pages@[table_key(l, u)]);
            }
        }
        assert(self.pages_kept(first, d, d, l, l + 1)) by {
            assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, d, d, l, l + 1)
                implies self.pages@.contains_key(k) == first.pages@.contains_key(k) && self.pages@[k] == first.pages@[k] by {
                assert(old.pages@.contains_key(k) == first.pages@.contains_key(k));
                assert(old.pages@[k] == first.pages@[k]);
            }
        }
    }

    /// Directories up to `d`, and their labels' pages, are held once directory `d`'s are,
    /// where those before it were.
    proof fn lemma_dir_taken(&self, old: &Self, first: &Self, id: Loc, d: int)
        requires
            0 <= d < 1024,
            self.pages_kept(old, d, d + 1, 64 * d, 64 * d + 64),
            old.pages_kept(first, 0, d, 0, 64 * d),
            self.dir_ok(id, d),
            forall|l: int| 64 * d <= l < 64 * d + 64 ==> #[trigger] self.index_ok(id, l),
            forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
            forall|e: int| 0 <= e < d ==> #[trigger] old.dir_ok(id, e),
            forall|l: int| 0 <= l < 64 * d ==> #[trigger] old.index_ok(id, l),
            forall|l: int, t: int| 0 <= l < 64 * d && 0 <= t < 256 ==> #[trigger] old.table_ok(id, l, t),
        ensures
            self.pages_kept(first, 0, d + 1, 0, 64 * d + 64),
            self.slot_ok(id) == old.slot_ok(id),
            self.root_ok(id) == old.root_ok(id),
            self.pages@[-1] == old.pages@[-1],
            forall|e: int| 0 <= e < d + 1 ==> #[trigger] self.dir_ok(id, e),
            forall|l: int| 0 <= l < 64 * d + 64 ==> #[trigger] self.index_ok(id, l),
            forall|l: int, t: int| 0 <= l < 64 * d + 64 && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
    {
        self.lemma_kept(old, id, d, d + 1, 64 * d, 64 * d + 64);
        self.lemma_kept_trans(old, first, (d, d + 1, 64 * d, 64 * d + 64), (0, d + 1, 0, 64 * d + 64));
        assert(!touched(-1, d, d + 1, 64 * d, 64 * d + 64));
        assert(self.pages@[-1] == old.pages@[-1]);
        assert forall|e: int| 0 <= e < d + 1 implies #[trigger] self.dir_ok(id, e) by {
            if e < d {
                assert(old.dir_ok(id, e));
            }
        }
        assert forall|l: int| 0 <= l < 64 * d + 64 implies #[trigger] self.index_ok(id, l) by {
            if l < 64 * d {
                assert(old.index_ok(id, l));
            }
        }
        assert forall|l: int, t: int| 0 <= l < 64 * d + 64 && 0 <= t < 256 implies #[trigger] self.table_ok(id, l, t) by {
            if l < 64 * d {
                assert(old.table_ok(id, l, t));
            }
        }
    }

    /// The labels of a directory the root does not name have no index or table pages.
    proof fn lemma_dir_none(&self, id: Loc, d: int)
        requires
            0 <= d < 1024,
            self.dir_id(d) == 0,
        ensures
            forall|l: int| 64 * d <= l < 64 * d + 64 ==> #[trigger] self.index_ok(id, l),
            forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
    {
        assert forall|l: int| 64 * d <= l < 64 * d + 64 implies #[trigger] self.index_ok(id, l) by {
            assert(l / 64 == d);
            assert(self.cell(l, INDEX as int) == 0);
        }
        assert forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256 implies #[trigger] self.table_ok(id, l, t) by {
            assert(l / 64 == d);
            assert(self.cell(l, INDEX as int) == 0);
            assert(self.cell(l, 1 + t) == 0);
        }
    }

    /// Label `l`'s chunk `c` holds none of its nodes.
    proof fn lemma_chunk_empty(&self, l: int, c: int)
        requires
            0 <= c < 131072,
            count_of(self.entry(l, c)) == 0,
        ensures
            held_below(self, l, CHUNK * (c + 1)) == held_below(self, l, CHUNK * c),
    {
        assert forall|m: int| CHUNK * c <= m < CHUNK * (c + 1) implies !#[trigger] self.has(l, m) by {
            super::visit::lemma_in_chunk(m, c);
        }
        lemma_gap(|m: int| self.has(l, m), CHUNK * c, CHUNK * (c + 1));
    }
}


/// The keys of the pages of directories `dlo` to `dhi` and of the index and table pages of
/// labels `lo` to `hi`.
pub(crate) open spec fn touched(k: int, dlo: int, dhi: int, lo: int, hi: int) -> bool {
    ||| dlo <= k < dhi
    ||| index_key(lo) <= k < index_key(hi)
    ||| table_key(lo, 0) <= k < table_key(hi, 0)
}

impl Postings {
    /// `self` is `old` but for the pages [`touched`] names.
    spec fn pages_kept(&self, old: &Self, dlo: int, dhi: int, lo: int, hi: int) -> bool {
        &&& self.root == old.root
        &&& self.lists == old.lists
        &&& forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, dlo, dhi, lo, hi)
            ==> self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k]
    }

    /// Pages kept are kept over a wider stretch, and one after another.
    proof fn lemma_kept_trans(&self, mid: &Self, old: &Self, inner: (int, int, int, int), outer: (int, int, int, int))
        requires
            self.pages_kept(mid, inner.0, inner.1, inner.2, inner.3),
            mid.pages_kept(old, outer.0, outer.1, outer.2, outer.3),
            outer.0 <= inner.0,
            inner.1 <= outer.1,
            outer.2 <= inner.2,
            inner.3 <= outer.3,
        ensures
            self.pages_kept(old, outer.0, outer.1, outer.2, outer.3),
    {
        assert forall|k: int| !touched(k, outer.0, outer.1, outer.2, outer.3)
            implies #[trigger] self.pages@.contains_key(k) == old.pages@.contains_key(k) && self.pages@[k] == old.pages@[k] by {
            assert(!touched(k, inner.0, inner.1, inner.2, inner.3));
            assert(mid.pages@.contains_key(k) == old.pages@.contains_key(k));
        }
    }

    /// What pages kept keep: the slot, the root, every directory but those touched, and every
    /// label's cell, index and tables whose pages are not.
    proof fn lemma_kept(&self, old: &Self, id: Loc, dlo: int, dhi: int, lo: int, hi: int)
        requires
            self.pages_kept(old, dlo, dhi, lo, hi),
            0 <= dlo <= dhi <= 1024,
            0 <= lo <= hi <= 65536,
        ensures
            self.slot_ok(id) == old.slot_ok(id),
            self.root_ok(id) == old.root_ok(id),
            forall|d: int| #[trigger] self.dir_id(d) == old.dir_id(d),
            forall|d: int| 0 <= d < 1024 && !(dlo <= d < dhi) ==> #[trigger] self.dir_ok(id, d) == old.dir_ok(id, d),
            forall|l: int, j: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) ==> #[trigger] self.cell(l, j) == old.cell(l, j),
            forall|l: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
                ==> #[trigger] self.index_ok(id, l) == old.index_ok(id, l),
            forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
                ==> #[trigger] self.table_ok(id, l, t) == old.table_ok(id, l, t),
            forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
                ==> #[trigger] self.table_id(l, t) == old.table_id(l, t),
    {
        assert(self.pages@[-1] == old.pages@[-1]);
        assert(self.pages@[-2] == old.pages@[-2]);
        assert(self.root_bytes() == old.root_bytes());
        assert forall|d: int| 0 <= d < 1024 && !(dlo <= d < dhi) implies #[trigger] self.dir_ok(id, d) == old.dir_ok(id, d) by {
            assert(self.pages@[d] == old.pages@[d]);
        }
        assert forall|l: int, j: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) implies #[trigger] self.cell(l, j) == old.cell(l, j) by {
            assert(self.pages@[l / 64] == old.pages@[l / 64]);
        }
        assert forall|l: int| 0 <= l < 65536 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
            implies #[trigger] self.index_ok(id, l) == old.index_ok(id, l) by {
            assert(self.pages@[index_key(l)] == old.pages@[index_key(l)]);
            assert(self.cell(l, INDEX as int) == old.cell(l, INDEX as int));
        }
        assert forall|l: int, t: int| 0 <= l < 65536 && 0 <= t < 256 && !(dlo <= (l / CELLS as int) < dhi) && !(lo <= l < hi)
            implies #[trigger] self.table_id(l, t) == old.table_id(l, t) && self.table_ok(id, l, t) == old.table_ok(id, l, t) by {
            assert(self.pages@[index_key(l)] == old.pages@[index_key(l)]);
            assert(self.pages@[table_key(l, t)] == old.pages@[table_key(l, t)]);
            assert(self.cell(l, INDEX as int) == old.cell(l, INDEX as int));
            assert(self.cell(l, 1 + t) == old.cell(l, 1 + t));
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Postings {
    /// The page of label `label`'s table `t`, as its cell in `dir` names it, or past [`DIRECT`]
    /// its index page `list` does: `index` is the cell's index page.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.dir_id(cell.0 as int / CELLS as int) != 0,
            dir@ == self.pages@[cell.0 as int / CELLS as int].bytes(),
            dir@.len() == PAGE,
            cell.1 == self.cell(cell.0 as int, INDEX as int),
            cell.1 != 0 ==> list@ == self.pages@[index_key(cell.0 as int)].bytes(),
            cell.1 != 0 ==> list@.len() == PAGE,
            t < 256,
        ensures
            r == self.table_id(cell.0 as int, t as int),
    ))]
    #[expect(
        clippy::unused_self,
        reason = "the proofs read the cell through `self`"
    )]
    fn table_named(&self, dir: &[u8], list: &[u8], cell: (u16, u32), t: u64) -> u32 {
        let (label, index) = cell;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 4096; Verus has no `usize::try_from`"
        )]
        let base = (64 * (u64::from(label) % CELLS)) as usize;
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 4096; Verus has no `usize::try_from`"
        )]
        let table = if t < DIRECT {
            le::u32_at(dir, base + 4 + 4 * t as usize)
        } else if index != 0 {
            le::u32_at(list, 4 * (t - DIRECT) as usize)
        } else {
            0
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if t < DIRECT {
                assert(window(dir@, base + 4 + 4 * t, 4) =~= dir@.subrange(4 * (16 * (l % 64) + 1 + t), 4 * (16 * (l % 64) + 1 + t) + 4));
                assert(table == self.cell(l, 1 + t as int));
            } else if index != 0 {
                assert(window(list@, 4 * (t - DIRECT), 4) =~= list@.subrange(4 * (t - DIRECT), 4 * (t - DIRECT) + 4));
            }
        }
        table
    }

    /// Takes the index page and table pages label `label`'s cell, in its directory page `dir`,
    /// names from `store`'s own bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).dir_id(label as int / CELLS as int) != 0,
            dir@ == old(self).pages@[label as int / CELLS as int].bytes(),
            dir@.len() == PAGE,
            agrees(old(store).owned(), contents),
            old(self).pages@.contains_key(-1),
            old(self).pages@.contains_key(label as int / CELLS as int),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), label as int / CELLS as int, label as int / CELLS as int, label as int, label + 1),
            r ==> final(self).index_ok(final(store).id(), label as int),
            r ==> forall|t: int| 0 <= t < 256 ==> #[trigger] final(self).table_ok(final(store).id(), label as int, t),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).fresh(label as int / CELLS as int, label as int / CELLS as int, label as int, label + 1) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn cell_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        label: u16,
        dir: &[u8],
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost l = label as int;
            let ghost d = l / CELLS as int;
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            lemma_narrowed_same(store, marks);
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.fresh(d, d, l, l + 1);
            if left {
                p0.lemma_cells_alike(&kept, l);
            }
        }
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            reason = "below 4096; Verus has no `usize::try_from`"
        )]
        let base = (64 * (u64::from(label) % CELLS)) as usize;
        let index = le::u32_at(dir, base + 60);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(window(dir@, base + 60, 4) =~= dir@.subrange(4 * (16 * (l % 64) + 15), 4 * (16 * (l % 64) + 15) + 4));
            assert(index == self.cell(l, INDEX as int));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                assert(kept.index_ok(id, l));
                assert(touched(index_key(l), d, d, l, l + 1));
                assert forall|u: int| 0 <= u < 256 implies !#[trigger] p0.pages@.contains_key(table_key(l, u)) by {
                    assert(touched(table_key(l, u), d, d, l, l + 1));
                }
                if index != 0 {
                    p0.lemma_kept_page(&kept, id, index_key(l), index * PAGE, m0, contents);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(index_key(l)));
        let held = aside::page_aside(store, marks, index);
        let Some(list) = held else {
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if left && index != 0 {
                lemma_joined(self.pages@, self.lists@);
                lemma_joined(kept.pages@, kept.lists@);
                self.lemma_took(&p0, &kept, id, (m0, *marks), contents, s0.owned(), (0, index_key(l)));
            }
            if left {
                self.lemma_cells_alike(&kept, l);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.pages@[d] == p0.pages@[d]);
            assert(self.cell(l, INDEX as int) == index);
            assert(self.index_ok(id, l));
        }
        let mut t: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                t <= 256,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.pages_kept(&p0, d, d, l, l + 1),
                self.pages@[d] == p0.pages@[d],
                self.dir_id(d) == p0.dir_id(d),
                self.index_ok(id, l),
                self.cell(l, INDEX as int) == index,
                forall|k: int| 0 <= k < 16 ==> #[trigger] self.cell(l, k) == p0.cell(l, k),
                index != 0 ==> list@ == self.pages@[index_key(l)].bytes(),
                forall|u: int| 0 <= u < t ==> #[trigger] self.table_ok(id, l, u),
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> forall|u: int| t <= u < 256 ==> !#[trigger] self.pages@.contains_key(table_key(l, u)),
                left ==> forall|u: int| #[trigger] self.table_id(l, u) == kept.table_id(l, u),
            decreases 256 - t,
        ))]
        while t < 256 {
            let table = self.table_named(dir, &list, (label, index), t);
            if table != 0 {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost s1 = *store;
                    let ghost m1 = *marks;
                    let ghost p1 = *self;
                    if left {
                        assert(kept.table_ok(id, l, t as int));
                        self.lemma_kept_page(&kept, id, table_key(l, t as int), table * PAGE, *marks, contents);
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof_with!(
                    Tracked(self.pages.borrow_mut()),
                    Ghost(table_key(l, t as int))
                );
                let taken = store.set_aside(marks, u64::from(table) * PAGE, PAGE);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                }
                if !taken {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_table_taken(&p1, &p0, id, l, t as int);
                    if left {
                        lemma_joined(self.pages@, self.lists@);
                        lemma_joined(kept.pages@, kept.lists@);
                        self.lemma_took(&p1, &kept, id, (m1, *marks), contents, s1.owned(), (0, table_key(l, t as int)));
                        lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                        self.lemma_cells_alike(&kept, l);
                    }
                }
            }
            t += 1;
        }
        true
    }

    /// Takes directory `d`'s page, `dir`, and the pages its labels' cells name from `store`'s own
    /// bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            d < 1024,
            dir != 0,
            dir == old(self).dir_id(d as int),
            agrees(old(store).owned(), contents),
            old(self).pages@.contains_key(-1),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).pages_kept(old(self), d as int, d + 1, 64 * d, 64 * d + 64),
            r ==> final(self).dir_ok(final(store).id(), d as int),
            r ==> forall|l: int| 64 * d <= l < 64 * d + 64 ==> #[trigger] final(self).index_ok(final(store).id(), l),
            r ==> forall|l: int, t: int| 64 * d <= l < 64 * d + 64 && 0 <= t < 256
                ==> #[trigger] final(self).table_ok(final(store).id(), l, t),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && old(self).fresh(d as int, d + 1, 64 * d, 64 * d + 64) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn dir_checked<M: Memory>(
        &mut self,
        store: &mut Store<M>,
        marks: &mut Marks,
        d: u64,
        dir: u32,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost left = p0.left_of(&kept, id, m0, contents) && p0.fresh(d as int, d + 1, 64 * d, 64 * d + 64);
            if left {
                p0.lemma_dirs_alike(&kept);
                assert(kept.dir_ok(id, d as int));
                assert(touched(d as int, d as int, d + 1, 64 * d, 64 * d + 64));
                p0.lemma_kept_page(&kept, id, d as int, dir * PAGE, m0, contents);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(d as int));
        let taken = store.set_aside(marks, u64::from(dir) * PAGE, PAGE);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_joined(self.pages@, self.lists@);
                lemma_joined(kept.pages@, kept.lists@);
                self.lemma_took(&p0, &kept, id, (m0, *marks), contents, s0.owned(), (0, d as int));
                assert forall|k: int| #[trigger] touched(k, d as int, d as int, 64 * d, 64 * d + 64)
                    implies !self.pages@.contains_key(k) by {
                    assert(touched(k, d as int, d + 1, 64 * d, 64 * d + 64));
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(d as int)));
        let page = aside::page_bytes(&*store, u64::from(dir) * PAGE);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.pages@[-1] == p0.pages@[-1]);
            assert(self.root_bytes() == p0.root_bytes());
            assert(self.dir_id(d as int) == dir);
            assert(self.dir_ok(id, d as int));
            assert(self.pages_kept(&p0, d as int, d + 1, 64 * d, 64 * d)) by {
                assert forall|k: int| #![trigger self.pages@.contains_key(k)] #![trigger self.pages@[k]] !touched(k, d as int, d + 1, 64 * d, 64 * d)
                    implies self.pages@.contains_key(k) == p0.pages@.contains_key(k) && self.pages@[k] == p0.pages@[k] by {
                }
            }
        }
        let mut j: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= 64,
                narrowed(store, &s0, marks, &m0),
                store.id() == id,
                self.pages_kept(&p0, d as int, d + 1, 64 * d, 64 * d + j),
                self.dir_id(d as int) == dir,
                self.dir_ok(id, d as int),
                page@ == self.pages@[d as int].bytes(),
                page@.len() == PAGE,
                forall|l: int| 64 * d <= l < 64 * d + j ==> #[trigger] self.index_ok(id, l),
                forall|l: int, t: int| 64 * d <= l < 64 * d + j && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
                self.pages@.contains_key(-1),
                self.pages@.contains_key(d as int),
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.fresh(d as int, d as int, 64 * d + j, 64 * d + 64),
            decreases 64 - j,
        ))]
        while j < 64 {
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 65536; Verus has no `u16::try_from`"
            )]
            let label = (64 * d + j) as u16;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s1 = *store;
                let ghost m1 = *marks;
                let ghost p1 = *self;
                let ghost l = label as int;
                assert(l / 64 == d);
                if left {
                    assert forall|k: int| #[trigger] touched(k, d as int, d as int, l, l + 1)
                        implies !self.pages@.contains_key(k) by {
                        assert(touched(k, d as int, d as int, 64 * d + j, 64 * d + 64));
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(kept), Ghost(contents));
            let ok = self.cell_checked(store, marks, label, &page);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            }
            if !ok {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_kept_trans(&p1, &p0, (d as int, d as int, l, l + 1), (d as int, d + 1, 64 * d, 64 * d + 64));
                }
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                self.lemma_kept(&p1, id, d as int, d as int, l, l + 1);
                self.lemma_kept_trans(&p1, &p0, (d as int, d as int, l, l + 1), (d as int, d + 1, 64 * d, 64 * d + j + 1));
                assert(!touched(-1, d as int, d as int, l, l + 1));
                assert(!touched(d as int, d as int, d as int, l, l + 1));
                if left {
                    lemma_took_trans(m0, m1, *marks, kept.held_tokens());
                    assert forall|k: int| #[trigger] touched(k, d as int, d as int, l + 1, 64 * d + 64)
                        implies !self.pages@.contains_key(k) by {
                        assert(touched(k, d as int, d as int, 64 * d + j, 64 * d + 64));
                        assert(!touched(k, d as int, d as int, l, l + 1));
                    }
                }
                assert(self.pages@[d as int] == p1.pages@[d as int]);
                assert forall|m: int| 64 * d <= m < 64 * d + j + 1 implies #[trigger] self.index_ok(id, m) by {
                    if m < l {
                        assert(p1.index_ok(id, m));
                    }
                }
                assert forall|m: int, t: int| 64 * d <= m < 64 * d + j + 1 && 0 <= t < 256 implies #[trigger] self.table_ok(id, m, t) by {
                    if m < l {
                        assert(p1.table_ok(id, m, t));
                    }
                }
            }
            j += 1;
        }
        true
    }

    /// Takes the root page and every page it leads to from `store`'s own bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            old(self).slot_ok(old(store).id()),
            old(self).root != 0,
            agrees(old(store).owned(), contents),
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            final(self).root == old(self).root,
            final(self).lists == old(self).lists,
            r ==> final(self).pages_ok(final(store).id()),
            old(self).left_of(&kept, old(store).id(), *old(marks), contents)
                && (forall|k: int| #[trigger] old(self).pages@.contains_key(k) ==> k == -2) ==> {
                &&& r
                &&& final(self).left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    #[expect(
        clippy::manual_is_multiple_of,
        reason = "Verus has no `is_multiple_of`"
    )]
    fn pages_checked<M: Memory>(&mut self, store: &mut Store<M>, marks: &mut Marks) -> bool {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = store.id();
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost p0 = *self;
            let ghost left = p0.left_of(&kept, id, m0, contents) && forall|k: int| #[trigger] p0.pages@.contains_key(k) ==> k == -2;
            if left {
                assert(kept.root_ok(id));
                p0.lemma_kept_page(&kept, id, -1, self.root as int, m0, contents);
            }
        }
        let root = self.root;
        if root % PAGE != 0 || root >= 0x10_0000_0000_0000 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow_mut()), Ghost(-1int));
        let taken = store.set_aside(marks, root, PAGE);
        if !taken {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if left {
                lemma_joined(self.pages@, self.lists@);
                lemma_joined(kept.pages@, kept.lists@);
                self.lemma_took(&p0, &kept, id, (m0, *marks), contents, s0.owned(), (0, -1));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(self.pages.borrow().tracked_borrow(-1)));
        let top = aside::page_bytes(&*store, root);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost p1 = *self;
            assert(self.pages@[-2] == p0.pages@[-2]);
            assert(self.slot_ok(id));
            assert(self.root_ok(id));
            assert(self.pages_kept(&p1, 0, 0, 0, 0));
            lemma_narrowed_same(store, marks);
            let ghost s1 = *store;
            let ghost m1 = *marks;
            if left {
                assert forall|k: int| #[trigger] touched(k, 0, 1024, 0, 65536) implies !self.pages@.contains_key(k) by {
                    if self.pages@.contains_key(k) && k != -1 {
                        assert(p0.pages@.contains_key(k));
                    }
                }
            }
        }
        let mut d: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                d <= 1024,
                narrowed(store, &s1, marks, &m1),
                narrowed(&s1, &s0, &m1, &m0),
                store.id() == id,
                self.pages_kept(&p1, 0, d as int, 0, 64 * d),
                self.root == root,
                self.slot_ok(id),
                self.root_ok(id),
                top@ == self.pages@[-1].bytes(),
                top@.len() == PAGE,
                forall|e: int| 0 <= e < d ==> #[trigger] self.dir_ok(id, e),
                forall|l: int| 0 <= l < 64 * d ==> #[trigger] self.index_ok(id, l),
                forall|l: int, t: int| 0 <= l < 64 * d && 0 <= t < 256 ==> #[trigger] self.table_ok(id, l, t),
                left ==> self.left_of(&kept, id, *marks, contents),
                left ==> took_within(m0, *marks, kept.held_tokens()),
                left ==> self.fresh(d as int, 1024, 64 * d, 65536),
            decreases 1024 - d,
        ))]
        while d < 1024 {
            #[expect(
                clippy::as_conversions,
                clippy::cast_possible_truncation,
                reason = "below 4096; Verus has no `usize::try_from`"
            )]
            let dir = le::u32_at(&top, 4 * d as usize);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                assert(window(top@, 4 * d as int, 4) =~= top@.subrange(4 * d as int, 4 * d + 4));
                assert(dir == self.dir_id(d as int));
                let ghost s2 = *store;
                let ghost m2 = *marks;
                let ghost p2 = *self;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if left {
                    assert forall|k: int| #[trigger] touched(k, d as int, d + 1, 64 * d, 64 * d + 64)
                        implies !self.pages@.contains_key(k) by {
                        assert(touched(k, d as int, 1024, 64 * d, 65536));
                    }
                }
            }
            if dir != 0 {
                #[cfg(verus_keep_ghost)]
                proof_with!(Ghost(kept), Ghost(contents));
                let ok = self.dir_checked(store, marks, d, dir);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_narrowed(store, &s2, &s1, marks, &m2, &m1);
                }
                if !ok {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
                    }
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_dir_taken(&p2, &p1, id, d as int);
                    if left {
                        lemma_took_trans(m0, m2, *marks, kept.held_tokens());
                        assert forall|k: int| #[trigger] touched(k, d + 1, 1024, 64 * d + 64, 65536)
                            implies !self.pages@.contains_key(k) by {
                            assert(touched(k, d as int, 1024, 64 * d, 65536));
                            assert(!touched(k, d as int, d + 1, 64 * d, 64 * d + 64));
                        }
                    }
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.lemma_kept_trans(self, &p1, (0, d as int, 0, 64 * d), (0, d + 1, 0, 64 * d + 64));
                    self.lemma_dir_none(id, d as int);
                    if left {
                        assert forall|k: int| #[trigger] touched(k, d + 1, 1024, 64 * d + 64, 65536)
                            implies !self.pages@.contains_key(k) by {
                            assert(touched(k, d as int, 1024, 64 * d, 65536));
                        }
                    }
                }
            }
            d += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
        }
        true
    }

    /// The postings of a store opened with nothing saved, given the token of their root's slot
    /// in page 0, once every page, list and bitmap is taken from the store's own bytes and each
    /// label's cell counts the nodes it holds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => with Tracked(slot): Tracked<Span>, Ghost(kept): Ghost<Postings>, Ghost(contents): Ghost<Seq<u8>>
        requires
            old(store).wf(),
            old(marks).spares(old(store).owned()),
            agrees(old(store).owned(), contents),
            slot.id() == old(store).id(),
            slot.start() == crate::store::GRAPH_ROOTS,
            slot.bytes().len() == 8,
        ensures
            narrowed(final(store), old(store), final(marks), old(marks)),
            r matches Some(p) ==> p.wf(final(store)),
            r matches Some(p) ==> forall|l: int| 0 <= l < 65536
                ==> #[trigger] held_below(&p, l, 0x1_0000_0000).len() == p.spec_count(l),
            Self::left_for(&kept, slot, old(store).id(), *old(marks), contents) ==> {
                &&& r matches Some(p) && p.left_of(&kept, old(store).id(), *final(marks), contents)
                &&& took_within(*old(marks), *final(marks), kept.held_tokens())
            },
    ))]
    pub(crate) fn checked<M: Memory>(store: &mut Store<M>, marks: &mut Marks) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s0 = *store;
            let ghost m0 = *marks;
            let ghost given = slot;
            let tracked mut pages: Map<int, Span> = Map::tracked_empty();
            pages.tracked_insert(-2, slot);
            let tracked parts = (pages, Map::tracked_empty());
            lemma_narrowed_same(store, marks);
            assert(parts.0.dom() =~= Set::empty().insert(-2));
            assert(parts.1.dom() =~= Set::<int>::empty());
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Tracked(parts));
        let mut postings = Self::load(&*store);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost id = s0.id();
            let ghost left = Self::left_for(&kept, given, id, m0, contents);
            if left {
                postings.lemma_left_loaded(&kept, id, m0, contents);
            }
        }
        if postings.root == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                postings.lemma_none(store);
                assert forall|l: int| 0 <= l < 65536
                    implies #[trigger] held_below(&postings, l, 0x1_0000_0000).len() == postings.spec_count(l) by {
                    assert(held_below(&postings, l, 0x1_0000_0000) =~= Set::<int>::empty());
                }
            }
            return Some(postings);
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents));
        let taken = postings.pages_checked(store, marks);
        if !taken {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost s1 = *store;
            let ghost m1 = *marks;
        }
        #[cfg(verus_keep_ghost)]
        proof_with!(Ghost(kept), Ghost(contents));
        let ok = postings.lists_checked(store, marks);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_narrowed(store, &s1, &s0, marks, &m1, &m0);
            if left {
                lemma_took_trans(m0, m1, *marks, kept.held_tokens());
            }
        }
        if ok { Some(postings) } else { None }
    }
}
