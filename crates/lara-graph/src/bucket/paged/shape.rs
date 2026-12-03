//! The page index's shape: how many data pages a bucket uses, how many levels index them, and
//! which entry of each node lies on a data page's path.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). Proved:
//!
//! - [`data_pages`] is the number of 1024-slot pages `stored` positions fill, at most
//!   2^22 for any `u32`.
//! - [`depth`] is the fewest levels whose top fits in one node: `pages` fit under it, and not
//!   under one level less. For every bucket it is at most [`MAX_DEPTH`] (`lemma_max_depth`).
//! - [`span`] is how many data pages one entry at a level covers, [`FANOUT`] to the power of the
//!   levels below it.
//! - [`entry_index`] is where a data page's path crosses a node: the path entry at each level is
//!   the one `holes` counts on (`holes::on_path`), sitting in the node its parent entry points to
//!   (`lemma_in_parent`), and the top's is within the top (`lemma_top_index`).
//! - A data page's node at a level holds a page before it unless the page starts it, its number
//!   a multiple of the node's span (`lemma_shared`), which is how `growth` finds the nodes to
//!   make.
//! - The top holds [`FANOUT`] entries at most, one per data page's path there
//!   (`lemma_top_entries`): so while a bucket's top extent holds that many (`fits`), every path
//!   entry lies inside its node, the top or a page. Shortening a one-level index, as compaction
//!   does, keeps it so (`lemma_fits_shorter`).
//! - A node `growth` makes fresh for a new last data page, which has no hole, is right to start
//!   with a count of zero (`lemma_fresh_node`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bucket::descriptor::PAGE_SLOTS;
use crate::bucket::paged::FANOUT;
#[cfg(verus_keep_ghost)]
use crate::bucket::paged::holes::{
    counted, fillable_at, leaf_fillable, lemma_count_says_fillable, lemma_none_fillable, on_path,
};
#[cfg(verus_keep_ghost)]
use crate::bucket::{
    descriptor::Paged,
    paged::{ENTRY_BYTES, Leaf},
};

/// Levels the index of any bucket can have: three cover every `u32` position.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const MAX_DEPTH: usize = 3;

/// Data pages a bucket can use: every `u32` position, 1024 a page.
#[cfg(verus_keep_ghost)]
#[verus_verify]
pub(crate) const MAX_PAGES: u32 = 4_194_304;

#[cfg(verus_keep_ghost)]
verus! {

/// [`FANOUT`] to the power `n`.
pub(crate) open spec fn fan(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        (FANOUT * fan((n - 1) as nat)) as nat
    }
}

pub(crate) proof fn lemma_fan_values()
    ensures
        fan(0) == 1,
        fan(1) == 512,
        fan(2) == 262144,
        fan(3) == 134217728,
{
    reveal_with_fuel(fan, 4);
}

proof fn lemma_fan_positive(n: nat)
    ensures
        fan(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_fan_positive((n - 1) as nat);
    }
}

/// `on_path` divides by the span: the path entry at `level` is data page `p` over `fan(level - 1)`.
pub(crate) proof fn lemma_on_path_div(p: int, level: nat)
    requires
        p >= 0,
        level >= 1,
    ensures
        on_path(p, level) == p / fan((level - 1) as nat) as int,
    decreases level,
{
    if level == 1 {
        assert(fan(0) == 1);
        assert(p / 1 == p);
    } else {
        let lower = (level - 1) as nat;
        lemma_on_path_div(p, lower);
        lemma_fan_positive((lower - 1) as nat);
        vstd::arithmetic::div_mod::lemma_div_denominator(
            p,
            fan((lower - 1) as nat) as int,
            FANOUT as int,
        );
        assert(fan(lower) == FANOUT * fan((lower - 1) as nat));
        assert(fan((lower - 1) as nat) * FANOUT == fan(lower)) by (nonlinear_arith)
            requires
                fan(lower) == FANOUT * fan((lower - 1) as nat),
        ;
    }
}

/// The path entry at `level` is entry `on_path(p, level) % FANOUT` of the node its parent entry,
/// `on_path(p, level + 1)`, points to: that node holds the parent's [`FANOUT`] children.
pub(crate) proof fn lemma_in_parent(p: int, level: nat)
    requires
        p >= 0,
        level >= 1,
    ensures
        on_path(p, level) == on_path(p, level + 1) * FANOUT + on_path(p, level) % FANOUT as int,
{
    assert(on_path(p, level + 1) == on_path(p, level) / FANOUT as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(on_path(p, level), FANOUT as int);
}

/// Every data page of a bucket of `pages` lies under the top: its path entry there is less
/// than [`FANOUT`], so its index within the top is the entry itself.
pub(crate) proof fn lemma_top_index(p: int, pages: u32)
    requires
        0 <= p < pages,
        pages <= fan(3),
    ensures
        on_path(p, depth_spec(pages)) < FANOUT,
        on_path(p, depth_spec(pages)) % FANOUT as int == on_path(p, depth_spec(pages)),
{
    let d = depth_spec(pages);
    lemma_depth(pages);
    lemma_on_path_div(p, d);
    lemma_fan_positive((d - 1) as nat);
    let s = fan((d - 1) as nat) as int;
    assert(fan(d) == FANOUT * fan((d - 1) as nat));
    assert(p / s < FANOUT) by (nonlinear_arith)
        requires
            0 <= p < pages,
            pages <= FANOUT * s,
            s > 0,
    ;
}

/// Whether data page `number`'s node at `level` (below the top) holds a data page before it:
/// whether it already exists when `number` is appended.
pub(crate) open spec fn shared(number: int, level: nat) -> bool {
    exists|q: int| 0 <= q < number && #[trigger] on_path(q, level + 1) == on_path(number, level + 1)
}

/// A node holds a page before data page `number` unless `number` starts it.
pub(crate) proof fn lemma_shared(number: int, level: nat)
    requires
        number >= 0,
        level >= 1,
    ensures
        shared(number, level) <==> number % fan(level) as int != 0,
{
    let f = fan(level) as int;
    lemma_fan_positive(level);
    lemma_on_path_div(number, level + 1);
    let k = number / f;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(number, f);
    if number % f != 0 {
        let q = number - 1;
        lemma_on_path_div(q, level + 1);
        assert(q == k * f + (number % f - 1)) by (nonlinear_arith)
            requires
                number == f * k + number % f,
                q == number - 1,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(q, f, k, number % f - 1);
        assert(on_path(q, level + 1) == on_path(number, level + 1));
    } else {
        assert forall|q: int| 0 <= q < number implies #[trigger] on_path(q, level + 1) != on_path(
            number,
            level + 1,
        ) by {
            lemma_on_path_div(q, level + 1);
            assert(number - 1 == (k - 1) * f + (f - 1)) by (nonlinear_arith)
                requires
                    number == f * k + number % f,
                    number % f == 0,
            ;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(number - 1, f, k - 1, f - 1);
            vstd::arithmetic::div_mod::lemma_div_is_ordered(q, number - 1, f);
        }
    }
}

/// Entries the top of an index of `pages` data pages holds: the pages over what one top entry
/// covers, rounded up.
pub(crate) open spec fn top_entries(pages: u32) -> int {
    if pages == 0 {
        0
    } else {
        (pages - 1) as int / fan((depth_spec(pages) - 1) as nat) as int + 1
    }
}

/// The top's entries are at most a node's, and each data page's path entry at the top is one of
/// them.
pub(crate) proof fn lemma_top_entries(p: int, pages: u32)
    requires
        0 <= p < pages,
        pages <= fan(3),
    ensures
        on_path(p, depth_spec(pages)) < top_entries(pages) <= FANOUT,
{
    let d = depth_spec(pages);
    lemma_depth(pages);
    lemma_on_path_div(p, d);
    lemma_fan_positive((d - 1) as nat);
    let s = fan((d - 1) as nat) as int;
    assert(fan(d) == FANOUT * fan((d - 1) as nat));
    vstd::arithmetic::div_mod::lemma_div_is_ordered(p, pages - 1, s);
    assert((pages - 1) / s < FANOUT) by (nonlinear_arith)
        requires
            0 < pages <= FANOUT * s,
            s > 0,
    ;
}

/// A paged bucket's top holds its index's top entries, as every walk and path reads them:
/// `start` and `append_page` leave it so, and compaction shortens only a one-level index
/// (`lemma_fits_shorter`).
pub(crate) open spec fn fits(paged: Paged) -> bool {
    top_entries(pages_spec(paged.stored)) * ENTRY_BYTES <= paged.index.spec_len()
}

/// Shortening a one-level index keeps its top fitting: it holds fewer entries.
pub(crate) proof fn lemma_fits_shorter(paged: Paged, stored: u32)
    requires
        fits(paged),
        0 < pages_spec(stored) <= pages_spec(paged.stored) <= FANOUT,
    ensures
        fits(Paged { stored, ..paged }),
{
    lemma_fan_values();
    let (before, after) = (pages_spec(paged.stored), pages_spec(stored));
    assert((before - 1) as int / 1 == before - 1);
    assert((after - 1) as int / 1 == after - 1);
    assert(top_entries(before) == before);
    assert(top_entries(after) == after);
}

/// Fewest levels with `pages` under one top node.
pub(crate) open spec fn depth_spec(pages: u32) -> nat {
    if pages <= fan(1) {
        1
    } else if pages <= fan(2) {
        2
    } else {
        3
    }
}

/// The depth fits `pages` and is the least that does; never more than [`MAX_DEPTH`].
pub(crate) proof fn lemma_depth(pages: u32)
    requires
        pages <= fan(3),
    ensures
        1 <= depth_spec(pages) <= MAX_DEPTH,
        pages <= fan(depth_spec(pages)),
        depth_spec(pages) == 1 || pages > fan((depth_spec(pages) - 1) as nat),
{
    lemma_fan_values();
}

/// Every bucket's index fits [`MAX_DEPTH`] levels.
pub(crate) proof fn lemma_max_depth(stored: u32)
    ensures
        depth_spec(pages_spec(stored)) <= MAX_DEPTH,
{
    lemma_fan_values();
}

/// Data pages `stored` positions fill.
pub(crate) open spec fn pages_spec(stored: u32) -> u32 {
    if stored % PAGE_SLOTS == 0 { stored / PAGE_SLOTS } else { (stored / PAGE_SLOTS + 1) as u32 }
}


/// An entry at `level` covering only data pages from `n` on has no fillable hole below it when
/// none of those pages has one.
pub(crate) proof fn lemma_beyond(leaves: Seq<Leaf>, level: nat, i: int, n: int)
    requires
        level >= 1,
        i >= 0,
        n >= 0,
        i * fan((level - 1) as nat) >= n,
        forall|j: int| n <= j < leaves.len() ==> !leaf_fillable(#[trigger] leaves[j]),
    ensures
        !fillable_at(leaves, level, i),
    decreases level,
{
    if level == 1 {
        assert(fan(0) == 1);
        assert(i * 1 == i);
        if 0 <= i < leaves.len() {
            assert(!leaf_fillable(leaves[i]));
        }
    } else {
        let lower = (level - 1) as nat;
        let s = fan((lower - 1) as nat);
        lemma_fan_positive((lower - 1) as nat);
        assert(fan(lower) == FANOUT * s);
        assert forall|k: int| i * FANOUT <= k < i * FANOUT + FANOUT implies !#[trigger] fillable_at(
            leaves,
            lower,
            k,
        ) by {
            assert(k * s >= n) by (nonlinear_arith)
                requires
                    k >= i * FANOUT,
                    i * (FANOUT * s) >= n,
                    s > 0,
                    i >= 0,
            ;
            lemma_beyond(leaves, lower, k, n);
        }
        lemma_none_fillable(leaves, lower, i * FANOUT, i * FANOUT + FANOUT);
    }
}

/// A node made fresh for data page `number`, the last, starts with a count of zero, as
/// `growth` writes it: the entry pointing to it at `level` covers no page before `number`, and
/// the new page has no hole yet.
pub(crate) proof fn lemma_fresh_node(leaves: Seq<Leaf>, level: nat, number: int)
    requires
        2 <= level <= MAX_DEPTH,
        number >= 0,
        number % fan((level - 1) as nat) as int == 0,
        forall|j: int| number <= j < leaves.len() ==> !leaf_fillable(#[trigger] leaves[j]),
    ensures
        counted(leaves, level, on_path(number, level)) == 0,
{
    let s = fan((level - 1) as nat) as int;
    lemma_fan_positive((level - 1) as nat);
    lemma_on_path_div(number, level);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(number, s);
    lemma_beyond(leaves, level, on_path(number, level), number);
    lemma_count_says_fillable(leaves, level, on_path(number, level));
}

} // verus!

/// Data pages a bucket of `stored` positions uses.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == pages_spec(stored),
        r <= MAX_PAGES,
        r * PAGE_SLOTS >= stored,
        r == 0 || (r - 1) * PAGE_SLOTS < stored,
))]
pub(crate) fn data_pages(stored: u32) -> u32 {
    let whole = stored / PAGE_SLOTS;
    if whole * PAGE_SLOTS == stored {
        whole
    } else {
        whole + 1
    }
}

/// Index levels needed for `pages` data pages.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        pages <= fan(3),
    ensures
        r == depth_spec(pages),
))]
pub(super) fn depth(pages: u32) -> u32 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fan_values();
    }
    let mut depth = 1;
    let mut reach = u64::from(FANOUT);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= depth <= 3,
            reach == fan(depth as nat),
            pages <= fan(3),
            fan(1) == 512,
            fan(2) == 262144,
            fan(3) == 134217728,
            depth == 1 || pages > fan((depth - 1) as nat),
        decreases
            3 - depth,
    ))]
    while u64::from(pages) > reach {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fan((depth + 1) as nat) == FANOUT * fan(depth as nat));
        }
        depth += 1;
        reach *= u64::from(FANOUT);
    }
    depth
}

/// Data pages one entry at `level` covers (level 1 is the bottom).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= level <= MAX_DEPTH,
    ensures
        r == fan((level - 1) as nat),
        r > 0,
))]
pub(super) fn span(level: u32) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fan_values();
    }
    let mut span = 1;
    let mut below = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= below <= level <= MAX_DEPTH,
            span == fan((below - 1) as nat),
            fan(0) == 1,
            fan(1) == 512,
            fan(2) == 262144,
        decreases
            level - below,
    ))]
    while below < level {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fan(below as nat) == FANOUT * fan((below - 1) as nat));
        }
        span *= u64::from(FANOUT);
        below += 1;
    }
    span
}

/// Where data page `number`'s path crosses its node at `level`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= level <= MAX_DEPTH,
    ensures
        r == on_path(number as int, level as nat) % FANOUT as int,
        r < FANOUT,
))]
pub(super) fn entry_index(number: u32, level: u32) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_on_path_div(number as int, level as nat);
    }
    (u64::from(number) / span(level)) % u64::from(FANOUT)
}
