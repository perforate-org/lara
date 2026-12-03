//! Where pages and their records lie in the memory.
//!
//! # Proof
//!
//! Checked by Verus (`just verus`). Past the header, the memory is a row of 4096-byte slots:
//! group `g`'s directory page is slot `129 × g`, its data pages the 128 after it. Proved, for
//! every page id:
//!
//! - [`data_start`] puts a data page in a slot no directory page takes, past the header
//!   (`lemma_data_not_directory`), and two data pages in different slots (`lemma_data_apart`), so
//!   a read or write inside a data page never reaches the header, a directory page or another
//!   data page.
//! - [`record_start`] puts a page's 32-byte record inside its group's directory page, apart from
//!   every other page's record (`lemma_records_apart`).
//! - Neither overflows.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes the header takes before the first group: the counts, the free list and the partial list
/// heads of both pools.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const HEADER_BYTES: u64 = 128;
/// Bytes per page.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PAGE_BYTES: u32 = 4096;
/// Data pages per group, after the group's directory page: as many as one page of records.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const PAGES_PER_GROUP: u32 = 128;
/// Physical pages a group takes: its directory page, then its data pages.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const GROUP_SLOTS: u64 = 129;
/// Bytes per directory record.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const RECORD_BYTES: u64 = 32;

#[cfg(verus_keep_ghost)]
verus! {

/// The slot data page `p` takes: past its group's directory page and those before.
pub(crate) open spec fn data_slot(p: u32) -> int {
    p + p / 128 + 1
}

/// Where slot `s` starts.
pub(crate) open spec fn slot_start(s: int) -> int {
    HEADER_BYTES + s * PAGE_BYTES
}

/// The slot of group `g`'s directory page.
pub(crate) open spec fn directory_slot(g: int) -> int {
    g * GROUP_SLOTS
}

/// A data page's slot is never a directory page's, and lies past the first one.
pub(crate) proof fn lemma_data_not_directory(p: u32, g: int)
    ensures
        data_slot(p) != directory_slot(g),
        data_slot(p) >= 1,
{
    let (q, r) = (p as int / 128, p as int % 128);
    assert(p == 128 * q + r && 0 <= r < 128) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p as int, 128);
    }
    assert(data_slot(p) == 129 * q + r + 1);
    assert(data_slot(p) != g * 129) by (nonlinear_arith)
        requires
            data_slot(p) == 129 * q + r + 1,
            0 <= r < 128,
    {
        if g * 129 == 129 * q + r + 1 {
            assert(129 * (g - q) == r + 1);
            if g - q <= 0 {
                assert(129 * (g - q) <= 0);
            } else {
                assert(129 * (g - q) >= 129);
            }
        }
    }
}

/// Different data pages take different slots: the slot grows with the page id.
pub(crate) proof fn lemma_data_apart(p: u32, q: u32)
    requires
        p < q,
    ensures
        data_slot(p) < data_slot(q),
{
    vstd::arithmetic::div_mod::lemma_div_is_ordered(p as int, q as int, 128);
}

/// Different slots never overlap: each holds [`PAGE_BYTES`] bytes from its start.
pub(crate) proof fn lemma_slots_apart(s: int, t: int)
    requires
        0 <= s < t,
    ensures
        slot_start(s) + PAGE_BYTES <= slot_start(t),
{
    assert(s * 4096 + 4096 <= t * 4096) by (nonlinear_arith)
        requires
            s < t,
    ;
}

/// A page's record lies inside its group's directory page.
pub(crate) open spec fn record_spec(p: u32) -> int {
    slot_start(directory_slot((p / 128) as int)) + (p % 128) * RECORD_BYTES
}

/// Records of different pages never overlap, and each lies inside its group's directory page.
pub(crate) proof fn lemma_records_apart(p: u32, q: u32)
    requires
        p < q,
    ensures
        record_spec(p) + RECORD_BYTES <= record_spec(q),
        slot_start(directory_slot((p / 128) as int)) <= record_spec(p),
        record_spec(p) + RECORD_BYTES <= slot_start(directory_slot((p / 128) as int)) + PAGE_BYTES,
{
    let (a, b) = (p as int / 128, q as int / 128);
    let (r, s) = (p as int % 128, q as int % 128);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p as int, 128);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q as int, 128);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(p as int, q as int, 128);
    assert(record_spec(p) == 128 + a * 528384 + r * 32);
    assert(record_spec(q) == 128 + b * 528384 + s * 32);
    assert(a * 528384 + r * 32 + 32 <= b * 528384 + s * 32) by (nonlinear_arith)
        requires
            128 * a + r < 128 * b + s,
            a <= b,
            0 <= r < 128,
            0 <= s < 128,
    {
        if a < b {
            assert(a * 528384 + 528384 <= b * 528384);
        }
    }
}

} // verus!

/// Where data page `page`'s data starts: past the directory pages of its group and those before
/// it, a shift and two adds.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == slot_start(data_slot(page)),
))]
pub(super) fn data_start(page: u32) -> u64 {
    let slot = u64::from(page) + u64::from(page / PAGES_PER_GROUP) + 1;
    HEADER_BYTES + slot * u64::from(PAGE_BYTES)
}

/// Where page `page`'s directory record is.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == record_spec(page),
))]
pub(super) fn record_start(page: u32) -> u64 {
    let group = u64::from(page / PAGES_PER_GROUP);
    let index = u64::from(page % PAGES_PER_GROUP);
    HEADER_BYTES + group * GROUP_SLOTS * u64::from(PAGE_BYTES) + index * RECORD_BYTES
}
