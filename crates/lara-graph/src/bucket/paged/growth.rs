//! Adding a data page to a paged bucket's index: the top grows by copying at most one page of
//! entries, a full one-page top becomes the first child of a new top without copying, and the
//! nodes on the new page's path are allocated with it, all or nothing.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). A node below the top exists while it holds a data page; the
//! new page's node at a level is new just when it holds no page before it (`shape::shared`).
//! Proved of [`plan`]:
//!
//! - its fresh levels are exactly the levels below the new top where the new page's node is new,
//!   ascending, fewer than the levels (`fresh_levels_are`);
//! - the top deepens just when the depth grows, by one level, the new page then the new top's
//!   second entry; otherwise the new page's top entry is within [`FANOUT`] and the top grows
//!   just when that entry lies past its bytes (`top_change_is`);
//! - the new top holds the new index's top entries, so the bucket keeps fitting (`shape::fits`),
//!   and the entries copied from the old top are all it holds: a full page when it deepens.
//!
//! Proved of [`allocate`]: the data page, each fresh node and a new top are extents new to the
//! store, no two the same, a new top of the class chosen; every extent held before stays held,
//! its bytes as they were (`txn::keeps_contents`).
//!
//! Proved of [`append_page`], for a bucket that owns its index, sound (`model::owned`,
//! `model::index_ok`): a top that stays or deepens leaves every old entry where it was, and one
//! that grows holds a copy of the old top's entries before the old top goes back; a deepened
//! top's first entry points to the old top, a full page, with the count its entries call for
//! (`holes::lemma_holed`); `link_path` then writes the new page's path, a fresh node's entry
//! where its node below is fresh and the new page's at the bottom, each write apart from every
//! entry kept or written before it. Any bucket of one page more, its top the one returned, then
//! owns its index, sound, its pages the old ones and the new page after them
//! (`appended::lemma_appended`), and owns those pages too (`appended::lemma_pages_appended`): the
//! new page is new to the store, neither the top nor a fresh node. Every extent held before that
//! is not a node of the index keeps its bytes (`appended::keeps_untouched`): the old data pages
//! stay as they were.
//!
//! `lemma_grown` runs in its own prover (`spinoff_prover`): the queries of this module alone are
//! enough to make it time out.
//!
//! Trusted, not proved: that the store is well formed between calls (`txn::sound`), and that
//! `append_page`'s caller holds a sound index of full pages (`model::index_held`) and grows the
//! bucket to the new page.

#[cfg(verus_keep_ghost)]
mod appended;

#[cfg(verus_keep_ghost)]
pub(super) use self::appended::{
    deepened, fresh_at, fresh_held, fresh_in, fresh_leaf, grows_to, keeps_untouched,
    lemma_appended, lemma_counted_push, lemma_dropped, lemma_full_top, lemma_kept_before,
    lemma_kept_grown, lemma_linked_write, lemma_pages_appended, lemma_path_node_held,
    lemma_path_node_kind, lemma_same_q, lemma_shape, lemma_shared_step, lemma_top_apart,
    lemma_write_untouched, new_leaf, nodes_held, nodes_written, old_at, old_kept, old_node_of,
    path_node, path_written, untouched, whole_token,
};
#[cfg(verus_keep_ghost)]
use super::holes::lemma_holed;
#[cfg(verus_keep_ghost)]
use super::model::{
    depth_of, entry_in, entry_spec, in_index, index_ok, leaves_spec, node_extent, owned, pages_of,
    pages_owned,
};
#[cfg(verus_keep_ghost)]
use super::shape::{
    MAX_DEPTH, MAX_PAGES, depth_spec, fan, lemma_depth, lemma_fan_values, lemma_on_path_div,
    lemma_shared, lemma_top_entries, lemma_top_index, pages_spec, shared, top_entries,
};
use super::{
    ENTRY_BYTES, FANOUT, Leaf, NO_HOLE, byte_len_of, data_pages, depth, entry_at, entry_index,
    holes, index_class, read_entry, span, write_entry,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::descriptor::PAGE_SLOTS;
use crate::bucket::descriptor::Paged;
#[cfg(verus_keep_ghost)]
use crate::bucket::paged::holes::on_path;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Extent, PageId, PageStore};
use crate::store::txn::SpanTxn;
#[cfg(verus_keep_ghost)]
use crate::store::{
    page_store::{
        apart, bytes, extent_start, lemma_held_page, lemma_held_whole, lemma_page_start_bound,
        lemma_served, lemma_whole, lemma_write, placed, whole_spec, window, within,
    },
    txn::{Token, contents, held, keeps_contents, sound, token},
};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// How adding a data page changes the index's top level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
enum TopChange {
    /// The top has room.
    Keep,
    /// The top moves to an extent for this many entries (copying at most one page).
    Grow { entries: u32 },
    /// The full one-page top becomes the first child of a new two-entry top.
    Deepen,
}

/// What adding data page `number` needs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Growth {
    number: u32,
    depth: u32,
    top: TopChange,
    /// The new top's class, when the top moves.
    top_class: Option<ByteClass>,
    /// Entries the old top holds.
    kept: u32,
    /// Levels below the top that need a new node, bottom first.
    fresh_levels: Vec<u32>,
}

/// The allocations a growth made.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Grown {
    data: PageId,
    top: Extent,
    fresh: Vec<(u32, PageId)>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.number == pages_spec(paged.stored),
        r.number <= MAX_PAGES,
        r.depth == depth_spec((r.number + 1) as u32),
        top_change_is(r.top, r.number, paged.index.spec_len()),
        fresh_levels_are(r.fresh_levels@, r.number),
        // The new top holds the new page's entries: a new extent's class does, or the old top.
        r.top_class matches Some(c) ==> c.spec_bytes() >= top_entries((r.number + 1) as u32) * ENTRY_BYTES,
        r.top_class is None <==> r.top == TopChange::Keep,
        r.top == TopChange::Keep ==> top_entries((r.number + 1) as u32) * ENTRY_BYTES <= paged.index.spec_len(),
        // What the old top holds, all of it copied into a grown top and a full page when it deepens.
        r.kept == top_entries(r.number),
        r.top != TopChange::Deepen ==> r.kept <= top_entries((r.number + 1) as u32),
        r.top == TopChange::Deepen ==> r.kept == FANOUT,
))]
fn plan(paged: &Paged) -> Growth {
    let number = data_pages(paged.stored);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fan_values();
        lemma_new_top(number);
    }
    let top = top_change(number, paged.index.len());
    let top_class = match top {
        TopChange::Keep => None,
        TopChange::Grow { entries } => Some(index_class(entries)),
        TopChange::Deepen => Some(index_class(2)),
    };
    Growth {
        number,
        depth: depth(number + 1),
        top,
        top_class,
        kept: kept_entries(number),
        fresh_levels: fresh_levels(number),
    }
}

/// Entries the top of an index of `number` data pages holds.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        number <= MAX_PAGES,
    ensures
        r == top_entries(number),
))]
fn kept_entries(number: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fan_values();
        lemma_depth(number);
    }
    if number == 0 {
        return 0;
    }
    let entries = u64::from(number - 1) / span(depth(number)) + 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_top_entries((number - 1) as int, number);
    }
    u32::try_from(entries).unwrap_or(FANOUT)
}

/// How the top changes for data page `number`, the top holding `top_bytes`: it deepens when the
/// depth grows, the new page becoming the new top's second entry; otherwise the new page's entry
/// in the top is its last, and the top grows when that entry lies past its bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        number <= MAX_PAGES,
    ensures
        top_change_is(r, number, top_bytes),
))]
fn top_change(number: u32, top_bytes: u32) -> TopChange {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fan_values();
        lemma_depth(number);
        lemma_depth((number + 1) as u32);
        lemma_top_change(number);
    }
    let (old_depth, depth) = (depth(number), depth(number + 1));
    if depth > old_depth {
        return TopChange::Deepen;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_on_path_div(number as int, old_depth as nat);
    }
    let entries = u64::from(number) / span(old_depth) + 1;
    let entries = u32::try_from(entries).unwrap_or(FANOUT);
    if entries * ENTRY_BYTES > top_bytes {
        TopChange::Grow { entries }
    } else {
        TopChange::Keep
    }
}

/// The levels below the top where data page `number`'s node holds no page before it, bottom
/// first: the nodes appending it makes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        number <= MAX_PAGES,
    ensures
        fresh_levels_are(r@, number),
))]
fn fresh_levels(number: u32) -> Vec<u32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fan_values();
        lemma_depth((number + 1) as u32);
    }
    let depth = depth(number + 1);
    let mut out: Vec<u32> = Vec::new();
    let mut level = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= level <= depth,
            depth == depth_spec((number + 1) as u32),
            depth <= MAX_DEPTH,
            out@.len() < level,
            forall|i: int, j: int| 0 <= i < j < out@.len() ==> out@[i] < out@[j],
            forall|i: int| 0 <= i < out@.len() ==> out@[i] < level,
            forall|l: u32| #[trigger] out@.contains(l) <==> (1 <= l < level && !shared(number as int, l as nat)),
        decreases depth - level,
    ))]
    while level < depth {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = out@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_shared(number as int, level as nat);
        }
        if u64::from(number) % span(level + 1) == 0 {
            out.push(level);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!shared(number as int, level as nat));
                assert(out@ == before.push(level));
                assert(out@[before.len() as int] == level);
                assert forall|l: u32| #[trigger] out@.contains(l) <==> (1 <= l < level + 1 && !shared(number as int, l as nat)) by {
                    if l == level {
                        assert(out@[before.len() as int] == l);
                    } else if out@.contains(l) {
                        let i = choose|i: int| 0 <= i < out@.len() && out@[i] == l;
                        assert(before[i] == l);
                        assert(before.contains(l));
                    } else if before.contains(l) {
                        let i = choose|i: int| 0 <= i < before.len() && before[i] == l;
                        assert(out@[i] == l);
                    }
                }
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(shared(number as int, level as nat));
                assert forall|l: u32| #[trigger] out@.contains(l) <==> (1 <= l < level + 1 && !shared(number as int, l as nat)) by {
                    if out@.contains(l) {
                        let i = choose|i: int| 0 <= i < out@.len() && out@[i] == l;
                        assert(l < level);
                    }
                }
            }
        }
        level += 1;
    }
    out
}

#[cfg(verus_keep_ghost)]
verus! {

/// `change` is how the top changes for data page `number`, the top holding `bytes`.
spec fn top_change_is(change: TopChange, number: u32, bytes: u32) -> bool {
    let (old, new) = (depth_spec(number), depth_spec((number + 1) as u32));
    &&& (change == TopChange::Deepen) == (new > old)
    &&& change == TopChange::Deepen ==> new == old + 1 && on_path(number as int, new) == 1
    &&& change != TopChange::Deepen ==> on_path(number as int, old) < FANOUT
    &&& change matches TopChange::Grow { entries } ==> {
        &&& entries == on_path(number as int, old) + 1
        &&& entries * ENTRY_BYTES > bytes
    }
    &&& change == TopChange::Keep ==> (on_path(number as int, old) + 1) * ENTRY_BYTES <= bytes
}

/// `levels` are the levels below the new top where data page `number`'s node holds no page
/// before it, ascending: at most one a level below the top.
spec fn fresh_levels_are(levels: Seq<u32>, number: u32) -> bool {
    let depth = depth_spec((number + 1) as u32);
    &&& levels.len() < depth
    &&& forall|i: int, j: int| 0 <= i < j < levels.len() ==> levels[i] < levels[j]
    &&& forall|l: u32| #[trigger] levels.contains(l) <==> (1 <= l < depth && !shared(number as int, l as nat))
}

/// The new top's entries after data page `number` is appended: one past the new page's entry,
/// two when the index deepens; the old top's are no more than the new top's, or a full page
/// when it deepens.
proof fn lemma_new_top(number: u32)
    requires
        number <= MAX_PAGES,
    ensures
        depth_spec((number + 1) as u32) == depth_spec(number)
            ==> top_entries((number + 1) as u32) == on_path(number as int, depth_spec(number)) + 1,
        depth_spec((number + 1) as u32) > depth_spec(number) ==> {
            &&& top_entries((number + 1) as u32) == 2
            &&& top_entries(number) == FANOUT
        },
        depth_spec((number + 1) as u32) == depth_spec(number)
            ==> top_entries(number) <= top_entries((number + 1) as u32),
{
    lemma_fan_values();
    lemma_top_change(number);
    let (old, new) = (depth_spec(number), depth_spec((number + 1) as u32));
    lemma_on_path_div(number as int, new);
    lemma_on_path_div(number as int, old);
    if number > 0 {
        lemma_top_entries((number - 1) as int, number);
    }
    if new == old {
        let s = fan((old - 1) as nat) as int;
        if number > 0 {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(number - 1, number as int, s);
        }
    } else if old == 1 {
        assert(number == 512);
        assert((number - 1) as int / 1 + 1 == 512);
        assert(number as int / 512 + 1 == 2);
    } else {
        assert(number == 262144);
        assert((number - 1) as int / 512 + 1 == 512);
        assert(number as int / 262144 + 1 == 2);
    }
}

/// Appending data page `number` deepens the index just when `number` fills the old top: the new
/// page then sits second under the new top. Otherwise its entry lies within the top.
proof fn lemma_top_change(number: u32)
    requires
        number <= MAX_PAGES,
    ensures
        depth_spec((number + 1) as u32) > depth_spec(number) ==> {
            &&& depth_spec((number + 1) as u32) == depth_spec(number) + 1
            &&& on_path(number as int, depth_spec((number + 1) as u32)) == 1
        },
        depth_spec((number + 1) as u32) == depth_spec(number) ==> on_path(number as int, depth_spec(number)) < FANOUT,
        depth_spec((number + 1) as u32) >= depth_spec(number),
{
    lemma_fan_values();
    let (old, new) = (depth_spec(number), depth_spec((number + 1) as u32));
    lemma_depth(number);
    lemma_depth((number + 1) as u32);
    if new == old {
        lemma_top_index(number as int, (number + 1) as u32);
    } else {
        lemma_on_path_div(number as int, new);
        if old == 1 {
            assert(number == 512);
            assert(number as int / 512 == 1);
        } else {
            assert(number == 262144);
            assert(number as int / 262144 == 1);
        }
    }
}

} // verus!

/// Adds a data page after the last (full) one. Returns the index's new top and the new page:
/// the bucket grown to it owns its index, sound, its pages the old ones and the new page.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
        owned(old(store), *paged),
        index_ok(bytes(old(store)), *paged),
        pages_owned(old(store), *paged),
        1 <= pages_of(*paged) < MAX_PAGES,
    ensures
        r matches Ok((top, data)) ==> sound(final(store)) && forall|q: Paged| q.index == top && pages_of(q) == pages_of(*paged) + 1
            ==> {
                &&& #[trigger] owned(final(store), q)
                &&& index_ok(bytes(final(store)), q)
                &&& pages_owned(final(store), q)
                &&& leaves_spec(bytes(final(store)), q) == leaves_spec(bytes(old(store)), *paged).push(new_leaf(data))
            } && keeps_untouched(old(store), old(store), final(store), *paged),
))]
pub(crate) fn append_page<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
) -> Result<(Extent, PageId), WriteError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s0 = *store;
        let ghost p = *paged;
    }
    let growth = plan(paged);
    let grown = allocate(store, &growth, paged.index)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = growth.number;
        let ghost q = Paged { index: grown.top, stored: (n * PAGE_SLOTS + 1) as u32, live: 0 };
        let ghost fresh = grown.fresh@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_stored(n);
        lemma_grown(&s0, store, p, q, growth, grown);
        lemma_fan_values();
        assert(q.index != p.index ==> token(q.index) != whole_token(grown.data));
        assert(forall|j: int| 0 <= j < fresh.len() ==> whole_token((#[trigger] fresh[j]).1) != whole_token(grown.data));
        assert forall|e: Extent| untouched(&s0, p, e) implies #[trigger] contents(store, token(e)) == contents(&s0, token(e)) by {}
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost sa = *store;
    }
    // Everything below writes into existing or newly allocated space: nothing fails.
    match growth.top {
        TopChange::Keep => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept_before(&s0, store, p, q);
            }
        }
        TopChange::Deepen => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_kept_before(&s0, store, p, q);
            }
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(s0), Ghost(q), Ghost(grown.data));
            deepen(store, paged, grown.top, depth(growth.number));
        }
        TopChange::Grow { .. } => {
            #[cfg(verus_keep_ghost)]
            proof_with!(Ghost(s0), Ghost(q), Ghost(fresh), Ghost(grown.data));
            grow_top(store, paged, grown.top, growth.kept);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost sl = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof_with!(Ghost(s0), Ghost(p), Ghost(q));
    link_path(store, &growth, &grown);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|e: Extent| untouched(&s0, p, e) implies #[trigger] contents(store, token(e)) == contents(&s0, token(e)) by {
            assert(contents(store, token(e)) == contents(&sl, token(e)));
            assert(contents(&sl, token(e)) == contents(&sa, token(e)));
        }
        lemma_appended(&s0, store, p, q, fresh, grown.data);
        lemma_pages_appended(&s0, store, p, q, fresh, grown.data);
        assert forall|q2: Paged| q2.index == grown.top && pages_of(q2) == pages_of(p) + 1 implies {
            &&& #[trigger] owned(store, q2)
            &&& index_ok(bytes(store), q2)
            &&& pages_owned(store, q2)
            &&& leaves_spec(bytes(store), q2) == leaves_spec(bytes(&s0), p).push(new_leaf(grown.data))
        } by {
            lemma_same_q(store, q, q2);
        }
    }
    Ok((grown.top, grown.data))
}

/// Allocates the data page, fresh nodes and new top together: all or nothing. A new top is of
/// the class `growth` chose. Each extent is new to the store, no two the same, and the extents
/// held before keep their bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
    ensures
        r matches Ok(grown) ==> {
            &&& sound(final(store))
            &&& keeps_contents(old(store), final(store), held(old(store)))
            &&& forall|t: Token| held(old(store)).contains(t) ==> #[trigger] held(final(store)).contains(t)
            &&& grown_ok(held(old(store)), held(final(store)), *growth, grown, old_top)
        },
))]
fn allocate<M: Memory>(
    store: &mut PageStore<M>,
    growth: &Growth,
    old_top: Extent,
) -> Result<Grown, WriteError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost h0 = held(&*store);
    }
    let page_class = ByteClass::page();
    let mut txn = SpanTxn::begin(store);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost fin = *final(txn.lent());
    }
    let data_extent = txn.allocate(page_class)?;
    let data = data_extent.page();
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_served(page_class, data_extent);
        lemma_held_whole(&*txn.lent(), data_extent);
    }
    let mut fresh: Vec<(u32, PageId)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            txn.keeps(),
            sound(&*txn.lent()),
            *final(txn.lent()) == fin,
            page_class.spec_id() == 13,
            keeps_contents(old(store), &*txn.lent(), h0),
            h0 == held(old(store)),
            forall|t: Token| h0.contains(t) ==> #[trigger] held(&*txn.lent()).contains(t),
            i <= growth.fresh_levels@.len(),
            fresh_ok(h0, held(&*txn.lent()), growth.fresh_levels@, fresh@, data, i as int),
        decreases growth.fresh_levels@.len() - i,
    ))]
    while i < growth.fresh_levels.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost h1 = held(&*txn.lent());
            let ghost before = fresh@;
        }
        let extent = txn.allocate(page_class)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_served(page_class, extent);
            lemma_held_whole(&*txn.lent(), extent);
        }
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves every index in bounds"
        )]
        fresh.push((growth.fresh_levels[i], extent.page()));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fresh@[i as int] == (growth.fresh_levels@[i as int], extent.spec_page()));
            assert forall|j: int| 0 <= j < i implies #[trigger] fresh@[j] == before[j] by {}
        }
        i += 1;
    }
    let top = match growth.top_class {
        None => old_top,
        Some(class) => {
            let top = txn.allocate(class)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_served(class, top);
            }
            top
        }
    };
    txn.commit();
    Ok(Grown { data, top, fresh })
}

#[cfg(verus_keep_ghost)]
verus! {

/// The first `i` fresh nodes are taken for `levels`: whole pages new to `h1`, none the data page
/// or another.
spec fn fresh_ok(h0: ISet<Token>, h1: ISet<Token>, levels: Seq<u32>, fresh: Seq<(u32, PageId)>, data: PageId, i: int) -> bool {
    &&& fresh_in(h0, h1, whole_token(data))
    &&& fresh.len() == i
    &&& forall|j: int| 0 <= j < i ==> (#[trigger] fresh[j]).0 == levels[j]
    &&& forall|j: int| 0 <= j < i ==> fresh_in(h0, h1, whole_token((#[trigger] fresh[j]).1))
        && whole_token(fresh[j].1) != whole_token(data)
    &&& forall|j: int, k: int| 0 <= j < k < i ==> whole_token((#[trigger] fresh[j]).1) != whole_token((#[trigger] fresh[k]).1)
}

/// What `allocate` took for `growth`: a data page, the fresh nodes and a new top, each new to
/// `h1`, no two the same.
spec fn grown_ok(h0: ISet<Token>, h1: ISet<Token>, growth: Growth, grown: Grown, old_top: Extent) -> bool {
    let n = growth.fresh_levels@.len() as int;
    &&& fresh_ok(h0, h1, growth.fresh_levels@, grown.fresh@, grown.data, n)
    &&& match growth.top_class {
        Some(class) => {
            &&& grown.top.spec_len() == class.spec_bytes()
            &&& placed(grown.top)
            &&& fresh_in(h0, h1, token(grown.top))
            &&& token(grown.top) != whole_token(grown.data)
            &&& forall|j: int| 0 <= j < n ==> token(grown.top) != whole_token((#[trigger] grown.fresh@[j]).1)
        },
        None => grown.top == old_top,
    }
}

/// A path write in the new page's node at `level`, at `at`, keeps every untouched extent as `s`
/// had it.
proof fn lemma_written_untouched<M: Memory>(
    s0: &PageStore<M>,
    s: &PageStore<M>,
    s1: &PageStore<M>,
    s2: &PageStore<M>,
    p: Paged,
    q: Paged,
    fresh: Seq<(u32, PageId)>,
    level: nat,
    at: int,
)
    requires
        owned(s0, p) && index_ok(bytes(s0), p) && grows_to(p, q),
        sound(s1) && nodes_held(s0, s1, p, q) && fresh_held(s0, s1, p, q, fresh),
        1 <= level <= depth_of(q),
        within(path_node(bytes(s0), p, q, fresh, level), at, 8),
        forall|c: int, n: nat| #[trigger] apart(at, ENTRY_BYTES as int, c, n as int) ==> window(bytes(s2), c, n) == window(bytes(s1), c, n),
        keeps_untouched(s0, s, s1, p),
    ensures
        keeps_untouched(s0, s, s2, p),
{
    let w = path_node(bytes(s0), p, q, fresh, level);
    let k = old_node_of(p, q, level);
    lemma_path_node_held(s0, s1, p, q, fresh, level);
    lemma_path_node_kind(s0, s1, p, q, fresh, level);
    lemma_write_untouched(s0, s1, s2, p, w, at, 8, k.0, k.1);
}

/// A bucket of `n` full data pages and one more position holds `n + 1` pages.
proof fn lemma_stored(n: u32)
    requires
        n < MAX_PAGES,
    ensures
        pages_spec((n * PAGE_SLOTS + 1) as u32) == n + 1,
{
    assert(n * 1024 + 1 < 0x1_0000_0000) by (nonlinear_arith)
        requires
            n < 4194304,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((n * 1024 + 1) as int, 1024, n as int, 1);
}

/// What `plan` and `allocate` leave, as the appended index `q` sees it: it grows the bucket by a
/// page, its top and fresh nodes held and new, the old nodes still held. Checked in a prover of
/// its own: the module's other queries leave the shared one unable to close it.
#[verifier::spinoff_prover]
proof fn lemma_grown<M: Memory>(s0: &PageStore<M>, s: &PageStore<M>, p: Paged, q: Paged, growth: Growth, grown: Grown)
    requires
        owned(s0, p),
        1 <= pages_of(p) < MAX_PAGES,
        forall|t: Token| held(s0).contains(t) ==> #[trigger] held(s).contains(t),
        grown_ok(held(s0), held(s), growth, grown, p.index),
        growth.number == pages_spec(p.stored),
        growth.depth == depth_spec((growth.number + 1) as u32),
        top_change_is(growth.top, growth.number, p.index.spec_len()),
        fresh_levels_are(growth.fresh_levels@, growth.number),
        growth.top_class matches Some(c) ==> c.spec_bytes() >= top_entries((growth.number + 1) as u32) * ENTRY_BYTES,
        growth.top_class is None <==> growth.top == TopChange::Keep,
        growth.top == TopChange::Keep ==> top_entries((growth.number + 1) as u32) * ENTRY_BYTES <= p.index.spec_len(),
        q.index == grown.top,
        pages_spec(q.stored) == growth.number + 1,
    ensures
        grows_to(p, q),
        nodes_held(s0, s, p, q),
        fresh_held(s0, s, p, q, grown.fresh@),
        fresh_in(held(s0), held(s), whole_token(grown.data)),
        growth.depth == depth_of(q),
        (growth.top == TopChange::Deepen) == (depth_of(q) > depth_of(p)),
        growth.top == TopChange::Keep ==> q.index == p.index,
        growth.top != TopChange::Keep ==> q.index != p.index,
        q.index.spec_len() >= top_entries(pages_spec(q.stored)) * 8,
        forall|i: int, j: int| 0 <= i < j < grown.fresh@.len() ==> grown.fresh@[i].0 < grown.fresh@[j].0,
        forall|i: int| 0 <= i < grown.fresh@.len() ==> !shared(pages_of(p), (#[trigger] grown.fresh@[i]).0 as nat),
{
    let (n, h0, h1) = (growth.number, held(s0), held(s));
    let fresh = grown.fresh@;
    let levels = growth.fresh_levels@;
    let d = depth_of(p);
    lemma_fan_values();
    lemma_depth(n);
    lemma_depth((n + 1) as u32);
    assert(in_index(p, 0, d));
    assert(node_extent(bytes(s0), p, 0, d) == p.index);
    assert(h0.contains(token(p.index)));
    assert forall|i: int| 0 <= i < fresh.len() implies !shared(pages_of(p), (#[trigger] fresh[i]).0 as nat) by {
        assert(fresh[i].0 == levels[i]);
        assert(levels.contains(levels[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < fresh.len() implies fresh[i].0 < fresh[j].0 by {
        assert(fresh[i].0 == levels[i]);
        assert(fresh[j].0 == levels[j]);
    }
    assert forall|l: nat| 1 <= l < depth_of(q) && !shared(pages_of(p), l) implies {
        &&& exists|i: int| 0 <= i < fresh.len() && (#[trigger] fresh[i]).0 == l
        &&& fresh_in(h0, h1, #[trigger] whole_token(fresh_at(fresh, l)))
        &&& whole_token(fresh_at(fresh, l)) != token(q.index)
    } by {
        let lu = l as u32;
        assert(levels.contains(lu));
        let i = choose|i: int| 0 <= i < levels.len() && levels[i] == lu;
        assert(fresh[i].0 == l);
        let j = choose|j: int| 0 <= j < fresh.len() && (#[trigger] fresh[j]).0 == l;
        assert(fresh_at(fresh, l) == fresh[j].1);
        assert(fresh_in(h0, h1, whole_token(fresh[j].1)));
    }
    assert forall|l: nat, m: nat| 1 <= l < m < depth_of(q) && !shared(pages_of(p), l) && !shared(pages_of(p), m)
        implies #[trigger] whole_token(fresh_at(fresh, l)) != #[trigger] whole_token(fresh_at(fresh, m)) by {
        assert(levels.contains(l as u32));
        assert(levels.contains(m as u32));
        let il = choose|i: int| 0 <= i < levels.len() && levels[i] == l as u32;
        let im = choose|i: int| 0 <= i < levels.len() && levels[i] == m as u32;
        assert(fresh[il].0 == l && fresh[im].0 == m);
        let jl = choose|j: int| 0 <= j < fresh.len() && (#[trigger] fresh[j]).0 == l;
        let jm = choose|j: int| 0 <= j < fresh.len() && (#[trigger] fresh[j]).0 == m;
        if jl < jm {
            assert(whole_token(fresh[jl].1) != whole_token(fresh[jm].1));
        } else {
            assert(whole_token(fresh[jm].1) != whole_token(fresh[jl].1));
        }
    }
    assert(fresh_held(s0, s, p, q, fresh));
}

} // verus!

/// The fresh node taken for `level`, if any.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        forall|i: int, j: int| 0 <= i < j < fresh@.len() ==> fresh@[i].0 < fresh@[j].0,
    ensures
        r is Some <==> exists|i: int| 0 <= i < fresh@.len() && (#[trigger] fresh@[i]).0 == level,
        r matches Some(page) ==> page == fresh_at(fresh@, level as nat),
))]
fn fresh_page(fresh: &[(u32, PageId)], level: u32) -> Option<PageId> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fresh.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] fresh@[j]).0 != level,
            forall|a: int, b: int| 0 <= a < b < fresh@.len() ==> fresh@[a].0 < fresh@[b].0,
        decreases fresh.len() - i,
    ))]
    while i < fresh.len() {
        #[expect(
            clippy::indexing_slicing,
            reason = "Verus proves every index in bounds"
        )]
        let (l, page) = fresh[i];
        if l == level {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(fresh@[i as int].0 == level as nat);
                let j = choose|j: int| 0 <= j < fresh@.len() && (#[trigger] fresh@[j]).0 == level as nat;
                assert(j == i);
            }
            return Some(page);
        }
        i += 1;
    }
    None
}

/// Points a deepened top's first entry to the old top, a full page, with how many of the old
/// top's entries have a fillable hole below them.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with
        Ghost(s0): Ghost<PageStore<M>>,
        Ghost(q): Ghost<Paged>,
        Ghost(data): Ghost<PageId>
    requires
        sound(&s0),
        owned(&s0, *paged),
        index_ok(bytes(&s0), *paged),
        sound(old(store)),
        keeps_contents(&s0, old(store), held(&s0)),
        grows_to(*paged, q),
        nodes_held(&s0, old(store), *paged, q),
        depth_of(q) > depth_of(*paged),
        top == q.index,
        level == depth_of(*paged),
        paged.index.spec_len() >= 4096,
        old_kept(bytes(&s0), bytes(old(store)), *paged, q),
    ensures
        sound(final(store)),
        held(final(store)) == held(old(store)),
        old_kept(bytes(&s0), bytes(final(store)), *paged, q),
        deepened(bytes(&s0), bytes(final(store)), *paged, q, data),
        keeps_untouched(&s0, old(store), final(store), *paged),
))]
fn deepen<M: Memory>(store: &mut PageStore<M>, paged: &Paged, top: Extent, level: u32) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost p = *paged;
        let ghost b0 = bytes(&s0);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_shape(p, q);
        lemma_fan_values();
        assert(in_index(p, 0, depth_of(p)));
        assert(node_extent(b0, p, 0, depth_of(p)) == p.index);
        lemma_held_whole(&s0, p.index);
        lemma_page_start_bound(p.index.spec_page());
        lemma_held_page(store, p.index);
    }
    let start = paged.index.offset();
    let mut entries: Vec<Leaf> = Vec::new();
    let mut k: u64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= FANOUT,
            entries@.len() == k,
            start.spec_get() == extent_start(p.index),
            extent_start(p.index) < 0x2000_0001_0000,
            *store == *old(store),
            forall|j: int| 0 <= j < k ==> #[trigger] entries@[j] == entry_in(bytes(store), extent_start(p.index) + 8 * j),
        decreases FANOUT - k,
    ))]
    while k < u64::from(FANOUT) {
        entries.push(read_entry(&store.pages(), entry_at(start, k)));
        k += 1;
    }
    let holed = holes::holed(entries.as_slice(), level);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_full_top(&s0, store, p, entries@);
        lemma_holed(leaves_spec(b0, p), level as nat, entries@);
        lemma_counted_push(leaves_spec(b0, p), new_leaf(data), (level + 1) as nat, 0);
        lemma_top_apart(&s0, store, p, q);
        lemma_page_start_bound(top.spec_page());
    }
    let at = entry_at(top.offset(), 0);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    write_entry(store, at, Leaf::node(paged.index.page(), holed));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(within(top, at.spec_get() as int, 8));
        lemma_write_untouched(&s0, &s1, store, p, top, at.spec_get() as int, 8, 0, 0);
        assert forall|i: int, l: nat| in_index(p, i, l)
            implies #[trigger] entry_in(bytes(store), old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)) by {
            assert(apart(at.spec_get() as int, ENTRY_BYTES as int, old_at(b0, p, q, i, l), 8));
            assert(entry_in(bytes(old(store)), old_at(b0, p, q, i, l)) == entry_in(b0, entry_spec(b0, p, i, l)));
        }
    }
}

/// Moves the top to a grown extent: copies the old top's entries there and returns the old top.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with
        Ghost(s0): Ghost<PageStore<M>>,
        Ghost(q): Ghost<Paged>,
        Ghost(fresh): Ghost<Seq<(u32, PageId)>>,
        Ghost(data): Ghost<PageId>
    requires
        owned(&s0, *paged),
        index_ok(bytes(&s0), *paged),
        sound(old(store)),
        keeps_contents(&s0, old(store), held(&s0)),
        forall|t: Token| held(&s0).contains(t) ==> #[trigger] held(old(store)).contains(t),
        grows_to(*paged, q),
        nodes_held(&s0, old(store), *paged, q),
        fresh_held(&s0, old(store), *paged, q, fresh),
        fresh_in(held(&s0), held(old(store)), whole_token(data)),
        depth_of(q) == depth_of(*paged),
        top == q.index,
        q.index != paged.index,
        kept == top_entries(pages_spec(paged.stored)),
        kept * 8 <= top.spec_len(),
    ensures
        sound(final(store)),
        nodes_held(&s0, final(store), *paged, q),
        fresh_held(&s0, final(store), *paged, q, fresh),
        held(final(store)).contains(whole_token(data)),
        old_kept(bytes(&s0), bytes(final(store)), *paged, q),
        keeps_untouched(&s0, old(store), final(store), *paged),
))]
fn grow_top<M: Memory>(store: &mut PageStore<M>, paged: &Paged, top: Extent, kept: u32) {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_shape(*paged, q);
        lemma_fan_values();
        lemma_top_entries(0, pages_spec(paged.stored));
        assert(in_index(*paged, 0, depth_of(*paged)));
        assert(node_extent(bytes(&s0), *paged, 0, depth_of(*paged)) == paged.index);
    }
    let len = byte_len_of(kept);
    let copied = store.pages().read(paged.index.offset(), len);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(held(store).contains(token(top)) && within(top, extent_start(top), copied@.len()));
    }
    store.write(top.offset(), copied.as_slice());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s2 = *store;
    }
    store.release(paged.index);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_kept_grown(&s0, &s1, &s2, store, *paged, q, kept as int);
        lemma_dropped(&s0, &s1, store, *paged, q, fresh, data);
        lemma_write(bytes(&s1), extent_start(top), copied@);
        lemma_write_untouched(&s0, &s1, &s2, *paged, top, extent_start(top), copied@.len(), 0, 0);
        assert(in_index(*paged, 0, depth_of(*paged)));
        assert forall|e: Extent| untouched(&s0, *paged, e) implies #[trigger] contents(store, token(e)) == contents(old(store), token(e)) by {
            assert(token(e) != token(node_extent(bytes(&s0), *paged, 0, depth_of(*paged))));
            assert(held(&s2).contains(token(e)));
            assert(contents(&s2, token(e)) == contents(&s1, token(e)));
        }
    }
}

/// Walks the new page's path from the top, linking fresh nodes and writing its entry.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with
        Ghost(s0): Ghost<PageStore<M>>,
        Ghost(p): Ghost<Paged>,
        Ghost(q): Ghost<Paged>
    requires
        owned(&s0, p),
        index_ok(bytes(&s0), p),
        sound(old(store)),
        grows_to(p, q),
        nodes_held(&s0, old(store), p, q),
        fresh_held(&s0, old(store), p, q, grown.fresh@),
        held(old(store)).contains(whole_token(grown.data)),
        old_kept(bytes(&s0), bytes(old(store)), p, q),
        deepened(bytes(&s0), bytes(old(store)), p, q, grown.data),
        growth.number == pages_of(p),
        growth.depth == depth_of(q),
        grown.top == q.index,
        forall|i: int, j: int| 0 <= i < j < grown.fresh@.len() ==> grown.fresh@[i].0 < grown.fresh@[j].0,
        forall|i: int| 0 <= i < grown.fresh@.len() ==> !shared(pages_of(p), (#[trigger] grown.fresh@[i]).0 as nat),
    ensures
        sound(final(store)),
        held(final(store)) == held(old(store)),
        nodes_held(&s0, final(store), p, q),
        fresh_held(&s0, final(store), p, q, grown.fresh@),
        old_kept(bytes(&s0), bytes(final(store)), p, q),
        deepened(bytes(&s0), bytes(final(store)), p, q, grown.data),
        path_written(bytes(&s0), bytes(final(store)), p, q, grown.fresh@, grown.data, 1),
        keeps_untouched(&s0, old(store), final(store), p),
))]
fn link_path<M: Memory>(store: &mut PageStore<M>, growth: &Growth, grown: &Grown) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b0 = bytes(&s0);
        let ghost fresh = grown.fresh@;
        let ghost n = pages_of(p);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_shape(p, q);
        lemma_fan_values();
    }
    let mut node = grown.top.offset();
    let mut level = growth.depth;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b0 == bytes(&s0) && fresh == grown.fresh@ && n == pages_of(p) && growth.number == n,
            owned(&s0, p) && index_ok(b0, p) && grows_to(p, q) && depth_of(q) <= MAX_DEPTH,
            forall|i: int, j: int| 0 <= i < j < fresh.len() ==> fresh[i].0 < fresh[j].0,
            forall|i: int| 0 <= i < fresh.len() ==> !shared(n, (#[trigger] fresh[i]).0 as nat),
            1 <= level <= depth_of(q),
            node.spec_get() == extent_start(path_node(b0, p, q, fresh, level as nat)),
            sound(store),
            held(store) == held(old(store)),
            held(store).contains(whole_token(grown.data)),
            nodes_held(&s0, store, p, q),
            fresh_held(&s0, store, p, q, fresh),
            old_kept(b0, bytes(store), p, q),
            deepened(b0, bytes(store), p, q, grown.data),
            nodes_written(b0, bytes(store), p, q, fresh, level as nat),
            keeps_untouched(&s0, old(store), store, p),
        decreases level,
    ))]
    while level > 1 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_path_node_held(&s0, store, p, q, fresh, level as nat);
            lemma_page_start_bound(path_node(b0, p, q, fresh, level as nat).spec_page());
        }
        let at = entry_at(node, entry_index(growth.number, level));
        let below = level - 1;
        if let Some(page) = fresh_page(grown.fresh.as_slice(), below) {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost s1 = *store;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!shared(n, below as nat));
                assert(fresh_in(held(&s0), held(store), whole_token(fresh_at(fresh, below as nat))));
                lemma_whole(page);
                lemma_held_page(store, whole_spec(page));
            }
            write_entry(store, at, Leaf::node(page, 0));
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_linked_write(&s0, &s1, bytes(store), p, q, fresh, grown.data, level as nat, fresh_leaf(page));
                lemma_written_untouched(&s0, old(store), &s1, store, p, q, fresh, level as nat, at.spec_get() as int);
            }
            node = page.offset();
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if !shared(n, below as nat) {
                    assert(fresh_in(held(&s0), held(store), whole_token(fresh_at(fresh, below as nat))));
                    assert(exists|i: int| 0 <= i < fresh.len() && (#[trigger] fresh[i]).0 == below as nat);
                }
                lemma_shared_step(b0, bytes(store), p, q, fresh, below as nat);
            }
            let child = read_entry(&store.pages(), at).present();
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_whole(child);
            }
            node = child.offset();
        }
        level = below;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost s1 = *store;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_path_node_held(&s0, store, p, q, fresh, 1);
        lemma_page_start_bound(path_node(b0, p, q, fresh, 1).spec_page());
        lemma_whole(grown.data);
        lemma_held_page(store, whole_spec(grown.data));
    }
    let at = entry_at(node, entry_index(growth.number, 1));
    write_entry(store, at, Leaf::data(grown.data, 0, NO_HOLE));
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_linked_write(&s0, &s1, bytes(store), p, q, fresh, grown.data, 1, new_leaf(grown.data));
        lemma_written_untouched(&s0, old(store), &s1, store, p, q, fresh, 1, at.spec_get() as int);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bucket::descriptor::PAGE_SLOTS;
    use crate::bucket::slots::PAGES_PER_INSERT;

    /// Pages appending data page `number` (after full pages `0..number`) takes.
    fn pages_taken(number: u32) -> u32 {
        // A one-page top: `Grow` never applies, `Keep` and `Deepen` are decided by depth.
        let paged = Paged {
            index: Extent::whole(PageId::new(0)),
            stored: number * PAGE_SLOTS,
            live: number * PAGE_SLOTS,
        };
        let growth = plan(&paged);
        let top = match growth.top {
            TopChange::Keep => 0,
            TopChange::Grow { .. } | TopChange::Deepen => 1,
        };
        1 + top + u32::try_from(growth.fresh_levels.len()).unwrap()
    }

    #[test]
    fn deepening_to_three_levels_takes_the_most_pages_an_insert_reserves() {
        let two_levels = FANOUT;
        let three_levels = FANOUT * FANOUT;
        assert_eq!(pages_taken(two_levels), 3, "data, top, one fresh node");
        assert_eq!(
            pages_taken(three_levels),
            PAGES_PER_INSERT,
            "data, top, two fresh nodes"
        );
        let last = u32::MAX / PAGE_SLOTS;
        assert_eq!(depth(last + 1), 3, "three levels cover every u32 position");
        for number in [1, two_levels - 1, two_levels + 1, three_levels + 1, last] {
            assert!(pages_taken(number) <= PAGES_PER_INSERT, "page {number}");
        }
    }
}
