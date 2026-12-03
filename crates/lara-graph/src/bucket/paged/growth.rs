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
//! - the allocations (`prepare`): a new top is of the class chosen, so it holds the new index's
//!   top entries.
//!
//! Trusted, not proved: that the store is well formed between calls (`txn::sound`), that
//! `append_page`'s caller grows the bucket to the new page, and what `holes` lists of reads and
//! writes.

#[cfg(verus_keep_ghost)]
use super::shape::{
    MAX_DEPTH, MAX_PAGES, depth_spec, fan, lemma_depth, lemma_fan_values, lemma_on_path_div,
    lemma_shared, lemma_top_entries, lemma_top_index, pages_spec, shared, top_entries,
};
use super::{
    ENTRY, ENTRY_BYTES, FANOUT, Leaf, NO_HOLE, Node, byte_len_of, data_pages, decode, depth,
    entry_at, entry_index, holes, index_class, read_entry, span, write_entry,
};
use crate::bucket::descriptor::Paged;
#[cfg(verus_keep_ghost)]
use crate::bucket::paged::holes::on_path;
use crate::store::memory::{Memory, WriteError};
use crate::store::page_store::{ByteClass, Extent, PageId, PageStore};
use crate::store::txn::SpanTxn;
#[cfg(verus_keep_ghost)]
use crate::store::{page_store::lemma_served, txn::sound};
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

/// Adds a data page after the last (full) one. Returns the index's new top and the new page.
pub(crate) fn append_page<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
) -> Result<(Extent, PageId), WriteError> {
    let (growth, grown) = prepare(store, paged)?;
    // Everything below writes into existing or newly allocated space: nothing fails.
    match growth.top {
        TopChange::Keep => {}
        TopChange::Deepen => {
            // The old top becomes the new top's first child: count its entries with holes.
            let old = Node::top(paged);
            let bytes = store
                .pages()
                .read(paged.index.offset(), byte_len_of(FANOUT));
            let entries: Vec<Leaf> = bytes
                .as_chunks::<ENTRY>()
                .0
                .iter()
                .map(|&raw| decode(raw))
                .collect();
            let holed = holes::holed(&entries, old.level);
            let first = Leaf::node(paged.index.page(), holed);
            write_entry(store, entry_at(grown.top.offset(), 0), first);
        }
        TopChange::Grow { .. } => {
            let len = byte_len_of(growth.kept);
            let bytes = store.pages().read(paged.index.offset(), len);
            store.write(grown.top.offset(), &bytes);
            store.release(paged.index);
        }
    }
    link_path(store, &growth, &grown);
    Ok((grown.top, grown.data))
}

/// What adding a data page needs, allocated: its new top holds the top entries of the index with
/// the new page, so the bucket, grown to it, keeps fitting (`shape::fits`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
    ensures
        r matches Ok((growth, grown)) ==> {
            &&& growth.number == pages_spec(paged.stored)
            &&& grown.top.spec_len() >= top_entries((growth.number + 1) as u32) * ENTRY_BYTES
        },
))]
fn prepare<M: Memory>(
    store: &mut PageStore<M>,
    paged: &Paged,
) -> Result<(Growth, Grown), WriteError> {
    let growth = plan(paged);
    let grown = allocate(store, &growth, paged.index)?;
    Ok((growth, grown))
}

/// Allocates the data page, fresh nodes and new top together: all or nothing. A new top is of
/// the class `growth` chose.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(old(store)),
    ensures
        r matches Ok(grown) ==> match growth.top_class {
            Some(class) => grown.top.spec_len() == class.spec_bytes(),
            None => grown.top == old_top,
        },
))]
fn allocate<M: Memory>(
    store: &mut PageStore<M>,
    growth: &Growth,
    old_top: Extent,
) -> Result<Grown, WriteError> {
    let mut txn = SpanTxn::begin(store);
    let data = txn.allocate(ByteClass::page())?.page();
    let mut fresh = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            txn.keeps(),
    ))]
    for &level in &growth.fresh_levels {
        fresh.push((level, txn.allocate(ByteClass::page())?.page()));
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

/// Walks the new page's path from the top, linking fresh nodes and writing its entry.
fn link_path<M: Memory>(store: &mut PageStore<M>, growth: &Growth, grown: &Grown) {
    let mut node = grown.top.offset();
    for level in (2..=growth.depth).rev() {
        let at = entry_at(node, entry_index(growth.number, level));
        let child = match grown.fresh.iter().find(|(l, _)| *l == level - 1) {
            Some(&(_, page)) => {
                write_entry(store, at, Leaf::node(page, 0));
                page
            }
            None => read_entry(&store.pages(), at).present(),
        };
        node = child.offset();
    }
    let at = entry_at(node, entry_index(growth.number, 1));
    write_entry(store, at, Leaf::data(grown.data, 0, NO_HOLE));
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
