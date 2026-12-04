//! What appending a data page leaves, for the proofs: an index that owns its nodes and is
//! sound, with the new page last.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). Appending writes the new page's path from the top down: a node
//! entry where the page's node is fresh, the page's own entry at the bottom. Every entry of the
//! old index stays where it was (`old_at`), but on a top that grew, where it was copied; a top
//! that deepened gets an entry for the old top first. The new page's node at each level
//! (`path_node`) is the top, the node it shares with the page before, or a fresh page.
//! `lemma_appended` shows that these bytes hold a sound index of one page more that owns its
//! nodes, its pages the old ones and the new page after them; `lemma_pages_appended` that it owns
//! those pages, the new one fresh; `lemma_same_q` carries both to every bucket with the same top
//! and pages.
//!
//! The steps `growth::append_page` takes keep these facts: before the top moves the store keeps
//! the old entries (`lemma_kept_before`), a grown top holds a copy of the old one's
//! (`lemma_kept_grown`), a deepened top's first entry lies apart from them (`lemma_top_apart`)
//! and reads a full old top's entries with their counts (`lemma_full_top`), and each path write
//! lies apart from everything kept or written before it (`lemma_linked_write`); a shared node is
//! the one its entry, kept, points to (`lemma_shared_step`). Each write lands on a node of the
//! index, the new page's path or a fresh node, so every extent held before that is no node of the
//! old index keeps its bytes (`untouched`, `keeps_untouched`, `lemma_write_untouched`).

use vstd::prelude::*;

use super::super::holes::{
    counted, entries_right, fillable_at, leaf_fillable, lemma_fillable_in_one,
    lemma_push_unfillable, on_path,
};
use super::super::model::*;
use super::super::shape::{
    MAX_DEPTH, MAX_PAGES, depth_spec, fan, fits, lemma_depth, lemma_fan_values, lemma_fresh_node,
    lemma_on_path_div, lemma_shared, lemma_top_entries, lemma_top_index, pages_spec, shared,
    top_entries,
};
use super::super::{ENTRY_BYTES, FANOUT, Leaf, NO_HOLE};
use crate::bucket::descriptor::Paged;
use crate::store::memory::Memory;
use crate::store::page_store::{
    Extent, PageId, PageStore, apart, bytes, extent_start, lemma_held_apart, lemma_kept_within,
    lemma_whole, lemma_window_kept, page_start, placed, whole_spec, window, within, written,
};
use crate::store::txn::{Token, contents, held, keeps_contents, sound, token};

verus! {

/// The new data page's entry.
pub(crate) open spec fn new_leaf(data: PageId) -> Leaf {
    Leaf { page: Some(data), tombstones: 0, first_hole: NO_HOLE }
}

/// A fresh node's entry: no page below it has a hole yet.
pub(crate) open spec fn fresh_leaf(page: PageId) -> Leaf {
    Leaf { page: Some(page), tombstones: 0, first_hole: NO_HOLE }
}

/// The name the store holds whole page `p` by.
pub(crate) open spec fn whole_token(p: PageId) -> Token {
    token(whole_spec(p))
}

/// `t` is held in `h1` and was not in `h0`.
pub(crate) open spec fn fresh_in(h0: ISet<Token>, h1: ISet<Token>, t: Token) -> bool {
    !h0.contains(t) && h1.contains(t)
}

/// The fresh node taken for `level`.
pub(crate) open spec fn fresh_at(fresh: Seq<(u32, PageId)>, level: nat) -> PageId {
    fresh[choose|i: int| 0 <= i < fresh.len() && (#[trigger] fresh[i]).0 == level].1
}

/// The new page's node at `level` of `q`, `p` with the page appended: the top, the node of `p`
/// it shares with the page before, or a fresh page.
pub(crate) open spec fn path_node(b0: spec_fn(int) -> u8, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, level: nat) -> Extent {
    let n = pages_of(p);
    if level >= depth_of(q) {
        q.index
    } else if shared(n, level) {
        node_extent(b0, p, n - 1, level)
    } else {
        whole_spec(fresh_at(fresh, level))
    }
}

/// Where the entry of `p` at data page `i`'s path at `level` lies once appended: where it was,
/// but copied to the new top where the top grew.
pub(crate) open spec fn old_at(b0: spec_fn(int) -> u8, p: Paged, q: Paged, i: int, level: nat) -> int {
    if level == depth_of(p) && depth_of(q) == depth_of(p) {
        extent_start(q.index) + slot(i, level)
    } else {
        entry_spec(b0, p, i, level)
    }
}

/// The extent the entry `old_at` names lies in.
pub(crate) open spec fn old_node(b0: spec_fn(int) -> u8, p: Paged, q: Paged, i: int, level: nat) -> Extent {
    if level == depth_of(p) && depth_of(q) == depth_of(p) {
        q.index
    } else {
        node_extent(b0, p, i, level)
    }
}

/// Appending a data page to `p` gives `q`: one page more, its depth the same or one more, a new
/// top when it deepens.
pub(crate) open spec fn grows_to(p: Paged, q: Paged) -> bool {
    &&& 1 <= pages_of(p)
    &&& pages_of(q) == pages_of(p) + 1
    &&& pages_of(q) <= MAX_PAGES
    &&& depth_of(q) > depth_of(p) ==> q.index != p.index
}

/// The fresh nodes `s` holds: one for each level below the top where the new page's node is not
/// shared, each new since `s0`, none another or the top.
pub(crate) open spec fn fresh_held<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>) -> bool {
    let n = pages_of(p);
    &&& forall|l: nat| 1 <= l < depth_of(q) && !shared(n, l) ==> {
        &&& exists|i: int| 0 <= i < fresh.len() && (#[trigger] fresh[i]).0 == l
        &&& fresh_in(held(s0), held(s), #[trigger] whole_token(fresh_at(fresh, l)))
        &&& whole_token(fresh_at(fresh, l)) != token(q.index)
    }
    &&& forall|l: nat, m: nat| 1 <= l < m < depth_of(q) && !shared(n, l) && !shared(n, m)
        ==> #[trigger] whole_token(fresh_at(fresh, l)) != #[trigger] whole_token(fresh_at(fresh, m))
}

/// What `s` holds of the new index's nodes: the top, new unless it is the old one, and every
/// node of `p` but a top that grew.
pub(crate) open spec fn nodes_held<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged) -> bool {
    &&& placed(q.index)
    &&& fits(q)
    &&& held(s).contains(token(q.index))
    &&& q.index != p.index ==> !held(s0).contains(token(q.index))
    &&& forall|t: Token| held(s0).contains(t) && t != token(p.index) ==> #[trigger] held(s).contains(t)
    &&& (q.index == p.index || depth_of(q) > depth_of(p)) ==> held(s).contains(token(p.index))
}

/// The old top as a deepened index's first child sees it: its page whole.
pub(crate) open spec fn top_whole(p: Paged) -> bool {
    &&& token(whole_spec(p.index.spec_page())) == token(p.index)
    &&& extent_start(p.index) == page_start(p.index.spec_page())
}

/// The bytes `b` hold `p`'s entries at their `old_at` places.
pub(crate) open spec fn old_kept(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, p: Paged, q: Paged) -> bool {
    forall|i: int, l: nat| in_index(p, i, l)
        ==> #[trigger] entry_in(b, old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l))
}

/// A deepened top's first entry points to the old top, with its count.
pub(crate) open spec fn deepened(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, p: Paged, q: Paged, data: PageId) -> bool {
    depth_of(q) > depth_of(p) ==> {
        &&& top_whole(p)
        &&& entry_in(b, extent_start(q.index)).page == Some(p.index.spec_page())
        &&& entry_in(b, extent_start(q.index)).tombstones
            == counted(leaves_spec(b0, p).push(new_leaf(data)), depth_of(q), 0)
    }
}

/// The new page's node entries, from the top's level down to the one above `from`: a fresh
/// node's entry where the node below is fresh.
pub(crate) open spec fn nodes_written(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, from: nat) -> bool {
    let n = pages_of(p);
    forall|l: nat| from <= l < depth_of(q) && !shared(n, l)
        ==> #[trigger] entry_in(b, extent_start(path_node(b0, p, q, fresh, l + 1)) + slot(n, l + 1)) == fresh_leaf(fresh_at(fresh, l))
}

/// The new page's path entries, from the top's level down to `from`: a fresh node's entry where
/// the node below is fresh, the new page's at the bottom.
pub(crate) open spec fn path_written(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, data: PageId, from: nat) -> bool {
    &&& nodes_written(b0, b, p, q, fresh, from)
    &&& from <= 1 ==> entry_in(b, extent_start(path_node(b0, p, q, fresh, 1)) + slot(pages_of(p), 1)) == new_leaf(data)
}

/// Appending a page that has no hole changes no count.
pub(crate) proof fn lemma_counted_push(leaves: Seq<Leaf>, x: Leaf, level: nat, i: int)
    requires
        !leaf_fillable(x),
        level >= 2,
    ensures
        counted(leaves.push(x), level, i) == counted(leaves, level, i),
{
    let lower = (level - 1) as nat;
    let (lo, hi) = (i * FANOUT, i * FANOUT + FANOUT);
    assert forall|k: int| lo <= k < hi && k != lo - 1 implies #[trigger] fillable_at(leaves.push(x), lower, k)
        == fillable_at(leaves, lower, k) by {
        lemma_push_unfillable(leaves, x, lower, k);
    }
    lemma_fillable_in_one(leaves, leaves.push(x), lower, lo, hi, lo - 1);
}

/// Data page `n - 1` shares every node of data page `n` that is shared, and the entry above it.
proof fn lemma_shared_prev(n: int, level: nat)
    requires
        n >= 1,
        level >= 1,
        shared(n, level),
    ensures
        on_path(n - 1, level + 1) == on_path(n, level + 1),
        shared(n, level + 1),
{
    let q = choose|q: int| 0 <= q < n && #[trigger] on_path(q, level + 1) == on_path(n, level + 1);
    lemma_on_path_div(q, level + 1);
    lemma_on_path_div(n - 1, level + 1);
    lemma_on_path_div(n, level + 1);
    let f = fan(level) as int;
    lemma_fan_values();
    assert(f > 0) by {
        lemma_fresh_positive(level);
    }
    vstd::arithmetic::div_mod::lemma_div_is_ordered(q, n - 1, f);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(n - 1, n, f);
    let up: nat = level + 1;
    assert(on_path(q, up + 1) == on_path(q, up) / FANOUT as int);
    assert(on_path(n, up + 1) == on_path(n, up) / FANOUT as int);
    assert(on_path(q, up + 1) == on_path(n, up + 1));
    assert(shared(n, up));
}

/// Where data page `i`'s node at `level` of the appended index starts: the new top, the old
/// top under a deepened one, or the node of `p` it crossed.
pub(crate) open spec fn old_node_start(b0: spec_fn(int) -> u8, p: Paged, q: Paged, i: int, level: nat) -> int {
    if level >= depth_of(q) {
        extent_start(q.index)
    } else if level >= depth_of(p) {
        extent_start(p.index)
    } else {
        node_spec(b0, p, i, level)
    }
}

/// The shape of appending: the depth stays or grows by one, and grows just when the old pages
/// fill the old top, the new page then the new top's second entry.
pub(crate) proof fn lemma_shape(p: Paged, q: Paged)
    requires
        grows_to(p, q),
    ensures
        depth_of(p) <= depth_of(q) <= depth_of(p) + 1,
        1 <= depth_of(p),
        depth_of(q) <= MAX_DEPTH,
        pages_of(p) <= fan(depth_of(p)),
        depth_of(q) > depth_of(p) ==> pages_of(p) == fan(depth_of(p)) && !shared(pages_of(p), depth_of(p)),
{
    lemma_fan_values();
    let (n, m) = (pages_spec(p.stored), pages_spec(q.stored));
    assert(m == n + 1);
    super::lemma_top_change(n);
    lemma_depth(n);
    lemma_depth(m);
    if depth_spec(m) > depth_spec(n) {
        lemma_shared(n as int, depth_spec(n));
        vstd::arithmetic::div_mod::lemma_mod_self_0(fan(depth_spec(n)) as int);
    }
}

/// Data page `i < n`'s path in `q` crosses the nodes it did in `p`, under the new top, and its
/// entries are the old ones where `old_at` places them.
proof fn lemma_old_path(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, p: Paged, q: Paged, data: PageId, i: int, l: nat)
    requires
        grows_to(p, q),
        old_kept(b0, b, p, q),
        deepened(b0, b, p, q, data),
        0 <= i < pages_of(p),
        1 <= l <= depth_of(q),
    ensures
        node_spec(b, q, i, l) == old_node_start(b0, p, q, i, l),
        l <= depth_of(p) ==> entry_spec(b, q, i, l) == old_at(b0, p, q, i, l),
        l <= depth_of(p) ==> entry_in(b, entry_spec(b, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)),
        l > depth_of(p) ==> entry_spec(b, q, i, l) == extent_start(q.index),
        l < depth_of(q) ==> node_extent(b, q, i, l) == if l < depth_of(p) {
            node_extent(b0, p, i, l)
        } else {
            whole_spec(p.index.spec_page())
        },
    decreases depth_of(q) - l,
{
    lemma_shape(p, q);
    let (d, d2) = (depth_of(p), depth_of(q));
    if l < d2 {
        lemma_old_path(b0, b, p, q, data, i, l + 1);
        if l + 1 > d {
            // The deepened top's first entry: the old top.
            lemma_on_path_div(i, d2);
            vstd::arithmetic::div_mod::lemma_basic_div(i, fan(d) as int);
            assert(slot(i, d2) == 0);
        } else {
            assert(in_index(p, i, l + 1));
        }
    }
    if l > d {
        lemma_on_path_div(i, d2);
        vstd::arithmetic::div_mod::lemma_basic_div(i, fan(d) as int);
        assert(slot(i, d2) == 0);
    } else {
        assert(in_index(p, i, l));
        assert(entry_spec(b, q, i, l) == old_at(b0, p, q, i, l));
        assert(entry_in(b, old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)));
    }
}

/// The new page's path in `q` crosses `path_node` at each level, its entries the shared ones of
/// `p` and the fresh ones written.
proof fn lemma_new_path(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, data: PageId, l: nat)
    requires
        linked(b0, p),
        fits(p),
        grows_to(p, q),
        old_kept(b0, b, p, q),
        path_written(b0, b, p, q, fresh, data, 1),
        1 <= l <= depth_of(q),
    ensures
        node_spec(b, q, pages_of(p), l) == extent_start(path_node(b0, p, q, fresh, l)),
        l < depth_of(q) ==> node_extent(b, q, pages_of(p), l) == path_node(b0, p, q, fresh, l),
        l < depth_of(q) && shared(pages_of(p), l) ==> {
            &&& l < depth_of(p)
            &&& entry_in(b, entry_spec(b, q, pages_of(p), l + 1)) == entry_in(b0, entry_spec(b0, p, pages_of(p) - 1, l + 1))
        },
        l < depth_of(q) && !shared(pages_of(p), l)
            ==> entry_in(b, entry_spec(b, q, pages_of(p), l + 1)) == fresh_leaf(fresh_at(fresh, l)),
    decreases depth_of(q) - l,
{
    lemma_shape(p, q);
    let (n, d, d2) = (pages_of(p), depth_of(p), depth_of(q));
    if l < d2 {
        lemma_new_path(b0, b, p, q, fresh, data, l + 1);
        if shared(n, l) {
            lemma_shared_prev(n, l);
            assert(l < d);
            assert(in_index(p, n - 1, l + 1));
            assert(in_index(p, n - 1, l));
            lemma_in_node(b0, p, n - 1, l);
            if l + 1 < d2 {
                lemma_in_node(b0, p, n - 1, l + 1);
            }
            assert(entry_spec(b, q, n, l + 1) == old_at(b0, p, q, n - 1, l + 1));
        } else {
            lemma_whole(fresh_at(fresh, l));
        }
    }
}

/// Which node of the appended index data page `i`'s path crosses at `level`, and what holds it:
/// a node of `p`, a fresh node, or the top.
/// Extent `e` the store held in `s0`, none of `p`'s nodes: a data page, say.
pub(crate) open spec fn untouched<M: Memory>(s0: &PageStore<M>, p: Paged, e: Extent) -> bool {
    &&& placed(e)
    &&& held(s0).contains(token(e))
    &&& forall|i: int, l: nat| in_index(p, i, l) ==> token(e) != token(#[trigger] node_extent(bytes(s0), p, i, l))
}

/// `s1` keeps the bytes `s` has of every extent untouched since `s0`.
pub(crate) open spec fn keeps_untouched<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, s1: &PageStore<M>, p: Paged) -> bool {
    forall|e: Extent| untouched(s0, p, e) ==> #[trigger] contents(s1, token(e)) == contents(s, token(e))
}

/// A write inside a held extent new since `s0`, or a node of `p` (node `ni` at level `nl`),
/// keeps every untouched extent.
pub(crate) proof fn lemma_write_untouched<M: Memory>(
    s0: &PageStore<M>,
    s: &PageStore<M>,
    s1: &PageStore<M>,
    p: Paged,
    w: Extent,
    at: int,
    len: nat,
    ni: int,
    nl: nat,
)
    requires
        owned(s0, p) && 1 <= pages_of(p),
        sound(s),
        forall|t: Token| held(s0).contains(t) && t != token(p.index) ==> #[trigger] held(s).contains(t),
        held(s).contains(token(w)) && within(w, at, len),
        forall|c: int, n: nat| #[trigger] apart(at, len as int, c, n as int) ==> window(bytes(s1), c, n) == window(bytes(s), c, n),
        !held(s0).contains(token(w)) || (in_index(p, ni, nl) && token(w) == token(node_extent(bytes(s0), p, ni, nl))),
    ensures
        keeps_untouched(s0, s, s1, p),
{
    let d = depth_of(p);
    assert(in_index(p, 0, d));
    assert(node_extent(bytes(s0), p, 0, d) == p.index);
    assert forall|e: Extent| untouched(s0, p, e) implies #[trigger] contents(s1, token(e)) == contents(s, token(e)) by {
        assert(token(e) != token(node_extent(bytes(s0), p, 0, d)));
        assert(held(s).contains(token(e)));
        if held(s0).contains(token(w)) {
            assert(token(e) != token(node_extent(bytes(s0), p, ni, nl)));
        }
        lemma_held_apart(s, w, e);
        assert(apart(at, len as int, extent_start(e), e.spec_len() as int));
        lemma_window_kept(s, s1, e);
    }
}

/// The node of `p` the new page's node at `level` is, where it is one: the old top, or the node
/// it shares with the page before.
pub(crate) open spec fn old_node_of(p: Paged, q: Paged, level: nat) -> (int, nat) {
    if level >= depth_of(q) {
        (0, depth_of(p))
    } else {
        (pages_of(p) - 1, level)
    }
}

/// The new page's node at a level is new since `s0`, or a node of `p`.
pub(crate) proof fn lemma_path_node_kind<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, level: nat)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        fresh_held(s0, s, p, q, fresh),
        1 <= level <= depth_of(q),
    ensures
        !held(s0).contains(token(path_node(bytes(s0), p, q, fresh, level))) || ({
            let w = old_node_of(p, q, level);
            in_index(p, w.0, w.1) && token(path_node(bytes(s0), p, q, fresh, level)) == token(node_extent(bytes(s0), p, w.0, w.1))
        }),
{
    lemma_path_node_held(s0, s, p, q, fresh, level);
    lemma_shape(p, q);
    let d = depth_of(p);
    if level >= depth_of(q) {
        assert(in_index(p, 0, d));
        assert(node_extent(bytes(s0), p, 0, d) == p.index);
    }
}

/// The bucket grown to `q` owns its data pages: the old ones, still held, none a node of `q`,
/// and the new one, new since `s0`, neither the top nor a fresh node.
pub(crate) proof fn lemma_pages_appended<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, data: PageId)
    requires
        owned(s0, p) && index_ok(bytes(s0), p) && pages_owned(s0, p),
        grows_to(p, q) && nodes_held(s0, s, p, q) && fresh_held(s0, s, p, q, fresh),
        old_kept(bytes(s0), bytes(s), p, q) && deepened(bytes(s0), bytes(s), p, q, data),
        path_written(bytes(s0), bytes(s), p, q, fresh, data, 1),
        fresh_in(held(s0), held(s), whole_token(data)),
        q.index != p.index ==> token(q.index) != whole_token(data),
        forall|j: int| 0 <= j < fresh.len() ==> whole_token((#[trigger] fresh[j]).1) != whole_token(data),
        leaves_spec(bytes(s), q) == leaves_spec(bytes(s0), p).push(new_leaf(data)),
    ensures
        pages_owned(s, q),
{
    let (b0, b, n, d) = (bytes(s0), bytes(s), pages_of(p), depth_of(p));
    let old = leaves_spec(b0, p);
    let leaves = leaves_spec(b, q);
    lemma_shape(p, q);
    assert(in_index(p, 0, d));
    assert(node_extent(b0, p, 0, d) == p.index);
    assert(held(s0).contains(token(p.index)));
    assert forall|k: int| 0 <= k < leaves.len() && (#[trigger] leaves[k]).page is Some implies held(s).contains(page_token(leaves[k])) by {
        if k < n {
            assert(leaves[k] == old[k]);
            assert(page_token(old[k]) != token(node_extent(b0, p, 0, d)));
        }
    }
    assert forall|k: int, i: int, l: nat| 0 <= k < leaves.len() && (#[trigger] leaves[k]).page is Some && in_index(q, i, l)
        implies page_token(leaves[k]) != token(#[trigger] node_extent(b, q, i, l)) by {
        lemma_node_kind(s0, s, p, q, fresh, data, i, l);
        let r = if i < n { i } else { n - 1 };
        if k < n {
            assert(leaves[k] == old[k]);
            assert(held(s0).contains(page_token(old[k])));
            if l >= depth_of(q) && q.index == p.index {
                assert(page_token(old[k]) != token(node_extent(b0, p, 0, d)));
            }
            if l < depth_of(q) && (i < n || shared(n, l)) {
                assert(page_token(old[k]) != token(node_extent(b0, p, r, l)));
            }
        } else {
            assert(leaves[k] == new_leaf(data));
            if l < depth_of(q) && (i < n || shared(n, l)) {
                assert(held(s0).contains(token(node_extent(b0, p, r, l))));
            }
            if l < depth_of(q) && i == n && !shared(n, l) {
                assert(1 <= l);
                assert(exists|j: int| 0 <= j < fresh.len() && (#[trigger] fresh[j]).0 == l);
                let j = choose|j: int| 0 <= j < fresh.len() && (#[trigger] fresh[j]).0 == l;
                assert(fresh[j].1 == fresh_at(fresh, l));
            }
        }
    }
    assert forall|k1: int, k2: int| 0 <= k1 < leaves.len() && 0 <= k2 < leaves.len() && k1 != k2
        && (#[trigger] leaves[k1]).page is Some && (#[trigger] leaves[k2]).page is Some
        implies page_token(leaves[k1]) != page_token(leaves[k2]) by {
        if k1 < n {
            assert(leaves[k1] == old[k1]);
            assert(held(s0).contains(page_token(old[k1])));
        }
        if k2 < n {
            assert(leaves[k2] == old[k2]);
            assert(held(s0).contains(page_token(old[k2])));
        }
    }
}

proof fn lemma_node_kind<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, data: PageId, i: int, l: nat)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        old_kept(bytes(s0), bytes(s), p, q),
        deepened(bytes(s0), bytes(s), p, q, data),
        path_written(bytes(s0), bytes(s), p, q, fresh, data, 1),
        in_index(q, i, l),
    ensures
        ({
            let (b0, b, n) = (bytes(s0), bytes(s), pages_of(p));
            let r = if i < n { i } else { n - 1 };
            let t = token(node_extent(b, q, i, l));
            &&& l >= depth_of(q) ==> t == token(q.index) && node_id(q, i, l) == (l, 0int)
            &&& l < depth_of(q) && (i < n || shared(n, l)) ==> {
                &&& in_index(p, r, l)
                &&& t == token(node_extent(b0, p, r, l))
                &&& node_id(q, i, l) == node_id(p, r, l)
            }
            &&& l < depth_of(q) && i == n && !shared(n, l) ==> {
                &&& t == whole_token(fresh_at(fresh, l))
                &&& node_id(q, i, l).0 == l
            }
        }),
{
    let (b0, b, n, d, d2) = (bytes(s0), bytes(s), pages_of(p), depth_of(p), depth_of(q));
    lemma_shape(p, q);
    if l < d2 {
        if i < n {
            lemma_old_path(b0, b, p, q, data, i, l);
            assert(in_index(p, i, l));
            if l == d {
                lemma_on_path_div(i, d2);
                vstd::arithmetic::div_mod::lemma_basic_div(i, fan(d) as int);
            }
        } else {
            lemma_new_path(b0, b, p, q, fresh, data, l);
            if shared(n, l) {
                lemma_shared_prev(n, l);
                assert(in_index(p, n - 1, l));
            }
        }
    }
}

/// The bytes appending leaves hold an index of one page more that owns its nodes and is sound,
/// its pages the old ones and the new page after them.
pub(crate) proof fn lemma_appended<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, data: PageId)
    requires
        sound(s0),
        owned(s0, p),
        index_ok(bytes(s0), p),
        sound(s),
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        fresh_held(s0, s, p, q, fresh),
        old_kept(bytes(s0), bytes(s), p, q),
        deepened(bytes(s0), bytes(s), p, q, data),
        path_written(bytes(s0), bytes(s), p, q, fresh, data, 1),
    ensures
        owned(s, q),
        index_ok(bytes(s), q),
        leaves_spec(bytes(s), q) == leaves_spec(bytes(s0), p).push(new_leaf(data)),
{
    let (b0, b, n, d, d2) = (bytes(s0), bytes(s), pages_of(p), depth_of(p), depth_of(q));
    let leaves = leaves_spec(b0, p).push(new_leaf(data));
    lemma_shape(p, q);
    lemma_fan_values();
    // The pages.
    assert forall|k: int| 0 <= k < n + 1 implies #[trigger] leaf_at(b, q, k) == leaves[k] by {
        if k < n {
            lemma_old_path(b0, b, p, q, data, k, 1);
        } else {
            lemma_new_path(b0, b, p, q, fresh, data, 1);
        }
    }
    assert(leaves_spec(b, q) =~= leaves);
    // Every node entry points to a page, with its count.
    assert forall|i: int, l: nat| in_index(q, i, l) && l >= 2 implies {
        &&& (#[trigger] entry_in(b, entry_spec(b, q, i, l))).page is Some
        &&& entry_in(b, entry_spec(b, q, i, l)).tombstones == counted(leaves, l, on_path(i, l))
    } by {
        if i < n {
            lemma_old_path(b0, b, p, q, data, i, l);
            if l <= d {
                assert(in_index(p, i, l));
                lemma_counted_push(leaves_spec(b0, p), new_leaf(data), l, on_path(i, l));
            } else {
                lemma_on_path_div(i, d2);
                vstd::arithmetic::div_mod::lemma_basic_div(i, fan(d) as int);
            }
        } else {
            let lower = (l - 1) as nat;
            lemma_new_path(b0, b, p, q, fresh, data, lower);
            if shared(n, lower) {
                lemma_shared_prev(n, lower);
                assert(in_index(p, n - 1, l));
                lemma_counted_push(leaves_spec(b0, p), new_leaf(data), l, on_path(n, l));
            } else {
                lemma_shared(n, lower);
                lemma_fresh_node(leaves, l, n);
            }
        }
    }
    assert(linked(b, q));
    assert(counts_hold(b, q));
    // The nodes: held, and different ones different extents.
    assert(in_index(p, 0, d));
    assert(node_extent(b0, p, 0, d) == p.index);
    assert(node_id(p, 0, d) == (d, 0int));
    assert forall|r: int, l: nat| in_index(p, r, l) && l < d
        implies token(#[trigger] node_extent(b0, p, r, l)) != token(p.index) && held(s).contains(token(node_extent(b0, p, r, l))) by {
        assert(node_id(p, r, l) != node_id(p, 0, d));
        assert(token(node_extent(b0, p, r, l)) != token(node_extent(b0, p, 0, d)));
    }
    assert forall|i: int, l: nat| in_index(q, i, l) implies held(s).contains(token(#[trigger] node_extent(b, q, i, l))) by {
        lemma_node_kind(s0, s, p, q, fresh, data, i, l);
        let r = if i < n { i } else { n - 1 };
        if l < d2 && (i < n || shared(n, l)) {
            if l < d {
                assert(token(node_extent(b0, p, r, l)) != token(p.index));
            } else {
                assert(node_extent(b0, p, r, l) == p.index);
            }
        }
    }
    assert forall|i1: int, l1: nat, i2: int, l2: nat| in_index(q, i1, l1) && in_index(q, i2, l2)
        && node_id(q, i1, l1) != node_id(q, i2, l2)
        implies token(#[trigger] node_extent(b, q, i1, l1)) != token(#[trigger] node_extent(b, q, i2, l2)) by {
        lemma_node_kind(s0, s, p, q, fresh, data, i1, l1);
        lemma_node_kind(s0, s, p, q, fresh, data, i2, l2);
        let r1 = if i1 < n { i1 } else { n - 1 };
        let r2 = if i2 < n { i2 } else { n - 1 };
        let old1 = l1 < d2 && (i1 < n || shared(n, l1));
        let old2 = l2 < d2 && (i2 < n || shared(n, l2));
        if old1 && old2 {
            assert(token(node_extent(b0, p, r1, l1)) != token(node_extent(b0, p, r2, l2)));
        }
        if old1 && l1 < d {
            assert(token(node_extent(b0, p, r1, l1)) != token(p.index));
        }
        if old2 && l2 < d {
            assert(token(node_extent(b0, p, r2, l2)) != token(p.index));
        }
        if l1 < d2 && i1 == n && !shared(n, l1) && l2 < d2 && i2 == n && !shared(n, l2) {
            if l1 < l2 {
                assert(whole_token(fresh_at(fresh, l1)) != whole_token(fresh_at(fresh, l2)));
            } else {
                assert(whole_token(fresh_at(fresh, l2)) != whole_token(fresh_at(fresh, l1)));
            }
        }
    }
    assert(owned(s, q));
    lemma_owned_placed(s, q);
}

/// Bytes inside two different extents the store holds lie apart.
pub(crate) proof fn lemma_within_apart<M: Memory>(s: &PageStore<M>, a: Extent, x: int, m: nat, c: Extent, y: int, k: nat)
    requires
        sound(s),
        placed(a),
        placed(c),
        held(s).contains(token(a)),
        held(s).contains(token(c)),
        token(a) != token(c),
        within(a, x, m),
        within(c, y, k),
    ensures
        apart(x, m as int, y, k as int),
{
    lemma_held_apart(s, a, c);
}

/// The node the new page's path crosses at `level` is held, placed, and holds its entry there.
pub(crate) proof fn lemma_path_node_held<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, level: nat)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        fresh_held(s0, s, p, q, fresh),
        1 <= level <= depth_of(q),
    ensures
        held(s).contains(token(path_node(bytes(s0), p, q, fresh, level))),
        placed(path_node(bytes(s0), p, q, fresh, level)),
        within(path_node(bytes(s0), p, q, fresh, level), extent_start(path_node(bytes(s0), p, q, fresh, level)) + slot(pages_of(p), level), 8),
        level < depth_of(q) && shared(pages_of(p), level) ==> held(s0).contains(token(path_node(bytes(s0), p, q, fresh, level)))
            && token(path_node(bytes(s0), p, q, fresh, level)) != token(p.index),
        level < depth_of(q) && !shared(pages_of(p), level) ==> !held(s0).contains(token(path_node(bytes(s0), p, q, fresh, level))),
        level < depth_of(q) ==> path_node(bytes(s0), p, q, fresh, level).spec_len() == 4096,
{
    let (b0, n, d, d2) = (bytes(s0), pages_of(p), depth_of(p), depth_of(q));
    lemma_shape(p, q);
    lemma_fan_values();
    let e = path_node(b0, p, q, fresh, level);
    if level >= d2 {
        lemma_top_index(n, (n + 1) as u32);
        lemma_top_entries(n, (n + 1) as u32);
    } else if shared(n, level) {
        lemma_shared_prev(n, level);
        assert(in_index(p, n - 1, level + 1));
        assert(in_index(p, n - 1, level));
        assert(in_index(p, 0, d));
        assert(node_extent(b0, p, 0, d) == p.index);
        assert(node_id(p, n - 1, level) != node_id(p, 0, d));
        lemma_whole(entry_in(b0, entry_spec(b0, p, n - 1, level + 1)).page->Some_0);
        assert(held(s).contains(token(e)));
    } else {
        lemma_whole(fresh_at(fresh, level));
        assert(fresh_in(held(s0), held(s), whole_token(fresh_at(fresh, level))));
    }
    if level < d2 {
        assert(0 <= slot(n, level) <= 4088);
    }
}

/// The new page's path crosses a different node at each level.
proof fn lemma_path_tokens<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, l1: nat, l2: nat)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        fresh_held(s0, s, p, q, fresh),
        1 <= l1 < l2 <= depth_of(q),
    ensures
        token(path_node(bytes(s0), p, q, fresh, l1)) != token(path_node(bytes(s0), p, q, fresh, l2)),
{
    let (b0, n, d, d2) = (bytes(s0), pages_of(p), depth_of(p), depth_of(q));
    lemma_shape(p, q);
    lemma_path_node_held(s0, s, p, q, fresh, l1);
    lemma_path_node_held(s0, s, p, q, fresh, l2);
    if l2 < d2 && shared(n, l1) && shared(n, l2) {
        lemma_shared_prev(n, l1);
        lemma_shared_prev(n, l2);
        assert(in_index(p, n - 1, l1));
        assert(in_index(p, n - 1, l2));
        assert(node_id(p, n - 1, l1) != node_id(p, n - 1, l2));
    }
    if l2 < d2 && !shared(n, l1) && !shared(n, l2) {
        assert(whole_token(fresh_at(fresh, l1)) != whole_token(fresh_at(fresh, l2)));
    }
    if !shared(n, l1) {
        assert(whole_token(fresh_at(fresh, l1)) != token(q.index));
    }
}

/// A write on the new page's path at `level`, where the node below is fresh or at the bottom,
/// lies apart from every old entry, from the deepened top's first entry, and from the path's
/// entries above it.
pub(crate) proof fn lemma_link_apart<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, level: nat)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        sound(s),
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        fresh_held(s0, s, p, q, fresh),
        1 <= level <= depth_of(q),
        level == 1 || !shared(pages_of(p), (level - 1) as nat),
    ensures
        ({
            let x = extent_start(path_node(bytes(s0), p, q, fresh, level)) + slot(pages_of(p), level);
            &&& forall|i: int, l: nat| in_index(p, i, l) ==> apart(x, 8, #[trigger] old_at(bytes(s0), p, q, i, l), 8)
            &&& depth_of(q) > depth_of(p) ==> apart(x, 8, extent_start(q.index), 8)
            &&& forall|l: nat| level <= l < depth_of(q)
                ==> apart(x, 8, #[trigger] (extent_start(path_node(bytes(s0), p, q, fresh, l + 1)) + slot(pages_of(p), l + 1)), 8)
        }),
{
    let (b0, n, d, d2) = (bytes(s0), pages_of(p), depth_of(p), depth_of(q));
    lemma_shape(p, q);
    lemma_fan_values();
    let e = path_node(b0, p, q, fresh, level);
    let x = extent_start(e) + slot(n, level);
    lemma_path_node_held(s0, s, p, q, fresh, level);
    assert(in_index(p, 0, d));
    assert(node_extent(b0, p, 0, d) == p.index);
    lemma_top_index(n, (n + 1) as u32);
    super::lemma_new_top(n as u32);
    super::lemma_top_change(n as u32);
    if level < d2 && shared(n, level) {
        lemma_shared_prev(n, level);
        assert(in_index(p, n - 1, level));
        lemma_in_node(b0, p, n - 1, level);
    }
    if level < d2 && !shared(n, level) {
        assert(whole_token(fresh_at(fresh, level)) != token(q.index));
    }
    let lm = (level - 1) as nat;
    if level > 1 {
        assert(lm + 1 == level);
        assert(!shared(n, lm));
    }
    assert forall|i: int, l: nat| in_index(p, i, l) implies apart(x, 8, #[trigger] old_at(b0, p, q, i, l), 8) by {
        let y = old_at(b0, p, q, i, l);
        let o = old_node(b0, p, q, i, l);
        lemma_top_index(i, n as u32);
        lemma_top_entries(i, n as u32);
        if l == d && d2 == d {
            assert(within(o, y, 8));
        } else {
            lemma_entry_held(s0, p, i, l);
            if l < d {
                assert(node_id(p, i, l) != node_id(p, 0, d));
                assert(token(o) != token(p.index));
            }
        }
        if token(e) != token(o) {
            lemma_within_apart(s, e, x, 8, o, y, 8);
        } else if level >= d2 {
            // The top: an old entry in it is at another place than the new page's.
            assert(l == d && d2 == d);
            if level > 1 {
                assert(on_path(i, lm + 1) != on_path(n, lm + 1));
            }
        } else {
            // A node shared with the page before: the old entry is another one of it.
            assert(shared(n, level));
            assert(l < d);
            assert(node_id(p, i, l) == node_id(p, n - 1, level));
            lemma_same_entry(b0, p, i, n - 1, level + 1);
            lemma_in_node(b0, p, i, l);
            super::super::shape::lemma_in_parent(i, level);
            super::super::shape::lemma_in_parent(n, level);
            if level == 1 {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, FANOUT as int);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, FANOUT as int);
            } else {
                assert(on_path(i, lm + 1) != on_path(n, lm + 1));
            }
        }
    }
    if d2 > d {
        let t = q.index;
        if level < d2 {
            lemma_within_apart(s, e, x, 8, t, extent_start(t), 8);
        }
    }
    assert forall|l: nat| level <= l < d2
        implies apart(x, 8, #[trigger] (extent_start(path_node(b0, p, q, fresh, l + 1)) + slot(n, l + 1)), 8) by {
        let up = path_node(b0, p, q, fresh, l + 1);
        lemma_path_node_held(s0, s, p, q, fresh, l + 1);
        lemma_path_tokens(s0, s, p, q, fresh, level, l + 1);
        lemma_within_apart(s, e, x, 8, up, extent_start(up) + slot(n, l + 1), 8);
    }
}

// --- the steps appending takes ------------------------------------------------------------------

/// Where the new page's node at `l` is shared, the entry above it on the path is the one data
/// page `n - 1`'s path crosses there, kept where `old_at` places it: it points to that node.
pub(crate) proof fn lemma_shared_step(b0: spec_fn(int) -> u8, b: spec_fn(int) -> u8, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, l: nat)
    requires
        linked(b0, p),
        fits(p),
        grows_to(p, q),
        old_kept(b0, b, p, q),
        1 <= l < depth_of(q),
        shared(pages_of(p), l),
    ensures
        ({
            let n = pages_of(p);
            let e = entry_in(b0, entry_spec(b0, p, n - 1, l + 1));
            &&& entry_in(b, extent_start(path_node(b0, p, q, fresh, l + 1)) + slot(n, l + 1)) == e
            &&& e.page is Some
            &&& path_node(b0, p, q, fresh, l) == whole_spec(e.page->Some_0)
        }),
{
    lemma_shape(p, q);
    let (n, d) = (pages_of(p), depth_of(p));
    lemma_shared_prev(n, l);
    assert(l < d);
    let up: nat = l + 1;
    assert(in_index(p, n - 1, up));
    assert(in_index(p, n - 1, l));
    lemma_in_node(b0, p, n - 1, up);
    assert(extent_start(path_node(b0, p, q, fresh, up)) + slot(n, up) == old_at(b0, p, q, n - 1, up));
    assert(entry_in(b, old_at(b0, p, q, n - 1, up)) == entry_in(b0, entry_spec(b0, p, n - 1, up)));
}

/// A write of `leaf` on the new page's path at `level`, where the node below is fresh or at the
/// bottom, keeps the old entries, a deepened top's first entry and the path written above it.
pub(crate) proof fn lemma_linked_write<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, b2: spec_fn(int) -> u8, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, data: PageId, level: nat, leaf: Leaf)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        sound(s1),
        grows_to(p, q),
        nodes_held(s0, s1, p, q),
        fresh_held(s0, s1, p, q, fresh),
        1 <= level <= depth_of(q),
        level == 1 || !shared(pages_of(p), (level - 1) as nat),
        old_kept(bytes(s0), bytes(s1), p, q),
        deepened(bytes(s0), bytes(s1), p, q, data),
        nodes_written(bytes(s0), bytes(s1), p, q, fresh, level),
        entry_in(b2, extent_start(path_node(bytes(s0), p, q, fresh, level)) + slot(pages_of(p), level)) == leaf,
        forall|c: int, m: nat| #[trigger] apart(extent_start(path_node(bytes(s0), p, q, fresh, level)) + slot(pages_of(p), level), ENTRY_BYTES as int, c, m as int)
            ==> window(b2, c, m) == window(bytes(s1), c, m),
    ensures
        old_kept(bytes(s0), b2, p, q),
        deepened(bytes(s0), b2, p, q, data),
        level >= 2 && leaf == fresh_leaf(fresh_at(fresh, (level - 1) as nat)) ==> nodes_written(bytes(s0), b2, p, q, fresh, (level - 1) as nat),
        level == 1 && leaf == new_leaf(data) ==> path_written(bytes(s0), b2, p, q, fresh, data, 1),
{
    let (b0, b1, n, d2) = (bytes(s0), bytes(s1), pages_of(p), depth_of(q));
    let x = extent_start(path_node(b0, p, q, fresh, level)) + slot(n, level);
    lemma_link_apart(s0, s1, p, q, fresh, level);
    assert forall|i: int, l: nat| in_index(p, i, l)
        implies #[trigger] entry_in(b2, old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)) by {
        assert(apart(x, ENTRY_BYTES as int, old_at(b0, p, q, i, l), 8));
        assert(entry_in(b1, old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)));
    }
    if d2 > depth_of(p) {
        assert(apart(x, ENTRY_BYTES as int, extent_start(q.index), 8));
    }
    assert forall|l: nat| level <= l < d2 && !shared(n, l)
        implies #[trigger] entry_in(b2, extent_start(path_node(b0, p, q, fresh, l + 1)) + slot(n, l + 1)) == fresh_leaf(fresh_at(fresh, l)) by {
        assert(apart(x, ENTRY_BYTES as int, extent_start(path_node(b0, p, q, fresh, l + 1)) + slot(n, l + 1), 8));
        assert(entry_in(b1, extent_start(path_node(b0, p, q, fresh, l + 1)) + slot(n, l + 1)) == fresh_leaf(fresh_at(fresh, l)));
    }
    if level >= 2 {
        let below = (level - 1) as nat;
        assert forall|l: nat| below <= l < d2 && !shared(n, l) && leaf == fresh_leaf(fresh_at(fresh, below))
            implies #[trigger] entry_in(b2, extent_start(path_node(b0, p, q, fresh, l + 1)) + slot(n, l + 1)) == fresh_leaf(fresh_at(fresh, l)) by {
            if l == below {
                assert(l + 1 == level);
            }
        }
    }
}

/// `node_spec` sees only an index's top and its depth.
proof fn lemma_same_nodes(b: spec_fn(int) -> u8, q0: Paged, q: Paged, i: int, l: nat)
    requires
        q.index == q0.index,
        pages_of(q) == pages_of(q0),
    ensures
        node_spec(b, q, i, l) == node_spec(b, q0, i, l),
    decreases depth_of(q) - l,
{
    if l < depth_of(q) {
        lemma_same_nodes(b, q0, q, i, l + 1);
    }
}

/// What the index of a bucket is depends on its top and its data pages alone.
pub(crate) proof fn lemma_same_q<M: Memory>(s: &PageStore<M>, q0: Paged, q: Paged)
    requires
        q.index == q0.index,
        pages_of(q) == pages_of(q0),
    ensures
        owned(s, q0) ==> owned(s, q),
        index_ok(bytes(s), q0) ==> index_ok(bytes(s), q),
        pages_owned(s, q0) ==> pages_owned(s, q),
        leaves_spec(bytes(s), q) == leaves_spec(bytes(s), q0),
{
    let b = bytes(s);
    assert forall|i: int, l: nat| #[trigger] entry_spec(b, q, i, l) == entry_spec(b, q0, i, l) by {
        lemma_same_nodes(b, q0, q, i, l);
    }
    assert forall|i: int, l: nat| #[trigger] node_extent(b, q, i, l) == node_extent(b, q0, i, l) by {
        assert(entry_spec(b, q, i, l + 1) == entry_spec(b, q0, i, l + 1));
    }
    assert forall|i: int, l: nat| #[trigger] in_index(q, i, l) == in_index(q0, i, l) && node_id(q, i, l) == node_id(q0, i, l) by {}
    assert(leaves_spec(b, q) =~= leaves_spec(b, q0)) by {
        assert forall|k: int| 0 <= k < pages_of(q) implies #[trigger] leaf_at(b, q, k) == leaf_at(b, q0, k) by {
            assert(entry_spec(b, q, k, 1) == entry_spec(b, q0, k, 1));
        }
    }
    if pages_owned(s, q0) {
        let leaves = leaves_spec(b, q);
        assert forall|k: int, i: int, l: nat| 0 <= k < leaves.len() && (#[trigger] leaves[k]).page is Some && in_index(q, i, l)
            implies page_token(leaves[k]) != token(#[trigger] node_extent(b, q, i, l)) by {
            assert(in_index(q0, i, l));
            assert(node_extent(b, q, i, l) == node_extent(b, q0, i, l));
        }
    }
    if owned(s, q0) {
        assert forall|i: int, l: nat| in_index(q, i, l) implies held(s).contains(token(#[trigger] node_extent(b, q, i, l))) by {
            assert(in_index(q0, i, l));
            assert(node_extent(b, q, i, l) == node_extent(b, q0, i, l));
        }
        assert forall|i1: int, l1: nat, i2: int, l2: nat| in_index(q, i1, l1) && in_index(q, i2, l2)
            && node_id(q, i1, l1) != node_id(q, i2, l2)
            implies token(#[trigger] node_extent(b, q, i1, l1)) != token(#[trigger] node_extent(b, q, i2, l2)) by {
            assert(in_index(q0, i1, l1) && in_index(q0, i2, l2));
            assert(node_id(q0, i1, l1) != node_id(q0, i2, l2));
            assert(node_extent(b, q, i1, l1) == node_extent(b, q0, i1, l1));
            assert(node_extent(b, q, i2, l2) == node_extent(b, q0, i2, l2));
        }
    }
    if index_ok(b, q0) {
        assert forall|i: int, l: nat| in_index(q, i, l) && l >= 2
            implies (#[trigger] entry_in(b, entry_spec(b, q, i, l))).page is Some by {
            assert(in_index(q0, i, l));
            assert(entry_spec(b, q, i, l) == entry_spec(b, q0, i, l));
        }
        assert forall|i1: int, l1: nat, i2: int, l2: nat| in_index(q, i1, l1) && in_index(q, i2, l2)
            implies (l1 == l2 && on_path(i1, l1) == on_path(i2, l2))
                || apart(#[trigger] entry_spec(b, q, i1, l1), 8, #[trigger] entry_spec(b, q, i2, l2), 8) by {
            assert(in_index(q0, i1, l1) && in_index(q0, i2, l2));
            assert(entry_spec(b, q, i1, l1) == entry_spec(b, q0, i1, l1));
            assert(entry_spec(b, q, i2, l2) == entry_spec(b, q0, i2, l2));
        }
        assert forall|i: int, l: nat| in_index(q, i, l) && l >= 2
            implies (#[trigger] entry_in(b, entry_spec(b, q, i, l))).tombstones
                == counted(leaves_spec(b, q), l, on_path(i, l)) by {
            assert(in_index(q0, i, l));
            assert(entry_spec(b, q, i, l) == entry_spec(b, q0, i, l));
        }
    }
}

/// Before the top moves, the store keeps every entry of the old index where it was, as `old_at`
/// places them when the top stays or deepens.
pub(crate) proof fn lemma_kept_before<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        keeps_contents(s0, s, held(s0)),
        grows_to(p, q),
        q.index == p.index || depth_of(q) > depth_of(p),
    ensures
        old_kept(bytes(s0), bytes(s), p, q),
{
    let b0 = bytes(s0);
    assert forall|i: int, l: nat| in_index(p, i, l)
        implies #[trigger] entry_in(bytes(s), old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)) by {
        lemma_entry_held(s0, p, i, l);
        let e = node_extent(b0, p, i, l);
        assert(contents(s, token(e)) == contents(s0, token(e)));
        lemma_kept_within(s0, s, e, entry_spec(b0, p, i, l), 8);
    }
}

/// The top's first entry lies apart from every old entry when the index deepens: the top is new.
pub(crate) proof fn lemma_top_apart<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        sound(s),
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        depth_of(q) > depth_of(p),
    ensures
        within(q.index, extent_start(q.index), 8),
        forall|i: int, l: nat| in_index(p, i, l) ==> apart(extent_start(q.index), 8, #[trigger] old_at(bytes(s0), p, q, i, l), 8),
{
    let b0 = bytes(s0);
    let m = pages_spec(q.stored);
    lemma_shape(p, q);
    lemma_fan_values();
    lemma_depth(m);
    lemma_fresh_positive((depth_spec(m) - 1) as nat);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(m - 1, fan((depth_spec(m) - 1) as nat) as int);
    assert(top_entries(m) >= 1);
    assert forall|i: int, l: nat| in_index(p, i, l) implies apart(extent_start(q.index), 8, #[trigger] old_at(b0, p, q, i, l), 8) by {
        lemma_entry_held(s0, p, i, l);
        let e = node_extent(b0, p, i, l);
        if token(e) != token(p.index) {
            assert(held(s).contains(token(e)));
        }
        lemma_within_apart(s, q.index, extent_start(q.index), 8, e, entry_spec(b0, p, i, l), 8);
    }
}

/// Copying the old top's entries into a grown top and releasing the old one keeps every old
/// entry where `old_at` places it.
pub(crate) proof fn lemma_kept_grown<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, s2: &PageStore<M>, s3: &PageStore<M>, p: Paged, q: Paged, kept: int)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        sound(s1),
        keeps_contents(s0, s1, held(s0)),
        forall|t: Token| held(s0).contains(t) ==> #[trigger] held(s1).contains(t),
        grows_to(p, q),
        depth_of(q) == depth_of(p),
        !held(s0).contains(token(q.index)),
        held(s1).contains(token(q.index)),
        placed(q.index),
        kept == top_entries(pages_spec(p.stored)),
        kept * 8 <= q.index.spec_len(),
        bytes(s2) == written(bytes(s1), extent_start(q.index), window(bytes(s1), extent_start(p.index), (kept * 8) as nat)),
        held(s2) == held(s1),
        held(s3) == held(s2).remove(token(p.index)),
        keeps_contents(s2, s3, held(s3)),
    ensures
        old_kept(bytes(s0), bytes(s3), p, q),
{
    let (b0, b1, b2, b3) = (bytes(s0), bytes(s1), bytes(s2), bytes(s3));
    let (n, d) = (pages_spec(p.stored), depth_of(p));
    let (ps, ts) = (extent_start(p.index), extent_start(q.index));
    lemma_shape(p, q);
    lemma_fan_values();
    assert(in_index(p, 0, d));
    assert(node_extent(b0, p, 0, d) == p.index);
    assert(held(s0).contains(token(p.index)));
    assert(token(q.index) != token(p.index));
    assert(held(s3).contains(token(q.index)));
    assert forall|i: int, l: nat| in_index(p, i, l)
        implies #[trigger] entry_in(b3, old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)) by {
        if l == d {
            lemma_top_entries(i, n);
            lemma_top_index(i, n);
            let x = slot(i, d);
            assert(0 <= x && x + 8 <= kept * 8);
            assert(contents(s3, token(q.index)) == contents(s2, token(q.index)));
            lemma_kept_within(s2, s3, q.index, ts + x, 8);
            assert(window(b2, ts + x, 8) =~= window(b1, ps + x, 8));
            assert(contents(s1, token(p.index)) == contents(s0, token(p.index)));
            lemma_kept_within(s0, s1, p.index, ps + x, 8);
        } else {
            lemma_entry_held(s0, p, i, l);
            let e = node_extent(b0, p, i, l);
            let at = entry_spec(b0, p, i, l);
            assert(node_id(p, i, l) != node_id(p, 0, d));
            assert(token(e) != token(p.index));
            assert(contents(s1, token(e)) == contents(s0, token(e)));
            lemma_kept_within(s0, s1, e, at, 8);
            lemma_within_apart(s1, q.index, ts, (kept * 8) as nat, e, at, 8);
            assert(window(b2, at, 8) =~= window(b1, at, 8));
            assert(held(s3).contains(token(e)));
            assert(contents(s3, token(e)) == contents(s2, token(e)));
            lemma_kept_within(s2, s3, e, at, 8);
        }
    }
}

/// Releasing a grown index's old top keeps what the new index needs held.
pub(crate) proof fn lemma_dropped<M: Memory>(s0: &PageStore<M>, s1: &PageStore<M>, s2: &PageStore<M>, p: Paged, q: Paged, fresh: Seq<(u32, PageId)>, data: PageId)
    requires
        owned(s0, p),
        grows_to(p, q),
        nodes_held(s0, s1, p, q),
        fresh_held(s0, s1, p, q, fresh),
        q.index != p.index,
        depth_of(q) == depth_of(p),
        fresh_in(held(s0), held(s1), whole_token(data)),
        held(s2) == held(s1).remove(token(p.index)),
    ensures
        nodes_held(s0, s2, p, q),
        fresh_held(s0, s2, p, q, fresh),
        held(s2).contains(whole_token(data)),
{
    let d = depth_of(p);
    lemma_shape(p, q);
    assert(in_index(p, 0, d));
    assert(node_extent(bytes(s0), p, 0, d) == p.index);
    assert(held(s0).contains(token(p.index)));
    let n = pages_of(p);
    assert forall|l: nat| 1 <= l < depth_of(q) && !shared(n, l) implies {
        &&& exists|i: int| 0 <= i < fresh.len() && (#[trigger] fresh[i]).0 == l
        &&& fresh_in(held(s0), held(s2), #[trigger] whole_token(fresh_at(fresh, l)))
        &&& whole_token(fresh_at(fresh, l)) != token(q.index)
    } by {
        assert(fresh_in(held(s0), held(s1), whole_token(fresh_at(fresh, l))));
    }
}

/// A full top's entries, read back from a store that kept them, are entries `0..FANOUT` of its
/// level with their counts: each lies on some data page's path.
pub(crate) proof fn lemma_full_top<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, entries: Seq<Leaf>)
    requires
        owned(s0, p),
        index_ok(bytes(s0), p),
        keeps_contents(s0, s, held(s0)),
        1 <= pages_of(p),
        1 <= depth_of(p),
        pages_of(p) == fan(depth_of(p)),
        p.index.spec_len() >= 4096,
        entries.len() == FANOUT,
        forall|k: int| 0 <= k < FANOUT ==> #[trigger] entries[k] == entry_in(bytes(s), extent_start(p.index) + 8 * k),
    ensures
        entries_right(leaves_spec(bytes(s0), p), depth_of(p), entries),
{
    let (b0, n, d) = (bytes(s0), pages_of(p), depth_of(p));
    let leaves = leaves_spec(b0, p);
    let ps = extent_start(p.index);
    lemma_fan_values();
    assert(in_index(p, 0, d));
    assert(node_extent(b0, p, 0, d) == p.index);
    assert(contents(s, token(p.index)) == contents(s0, token(p.index)));
    let f = fan((d - 1) as nat) as int;
    lemma_fresh_positive((d - 1) as nat);
    assert(fan(d) == FANOUT * fan((d - 1) as nat));
    assert forall|k: int| 0 <= k < entries.len() implies (if d <= 1 {
        k < leaves.len() && #[trigger] entries[k] == leaves[k]
    } else {
        #[trigger] entries[k].page is Some && entries[k].tombstones == counted(leaves, d, k)
    }) by {
        let i = k * f;
        assert(0 <= i < n && i == f * k) by (nonlinear_arith)
            requires
                0 <= k < 512,
                f > 0,
                n == 512 * f,
                i == k * f,
        ;
        lemma_on_path_div(i, d);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(k, f);
        assert(on_path(i, d) == k);
        vstd::arithmetic::div_mod::lemma_small_mod(k as nat, 512);
        assert(slot(i, d) == 8 * k);
        assert(entry_spec(b0, p, i, d) == ps + 8 * k);
        lemma_kept_within(s0, s, p.index, ps + 8 * k, 8);
        assert(in_index(p, i, d));
        assert(entries[k] == entry_in(b0, entry_spec(b0, p, i, d)));
        if d >= 2 {
            assert(entry_in(b0, entry_spec(b0, p, i, d)).page is Some);
            assert(entry_in(b0, entry_spec(b0, p, i, d)).tombstones == counted(leaves, d, on_path(i, d)));
        }
        if d <= 1 {
            assert(f == 1);
            assert(leaves[k] == leaf_at(b0, p, k));
        }
    }
}

/// Every span is positive.
proof fn lemma_fresh_positive(level: nat)
    ensures
        fan(level) > 0,
    decreases level,
{
    reveal_with_fuel(fan, 2);
    if level > 0 {
        lemma_fresh_positive((level - 1) as nat);
    }
}

} // verus!
