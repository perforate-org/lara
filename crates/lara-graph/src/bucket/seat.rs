//! Where a hub's directory lies, and how its head names the place.
//!
//! A directory is a page of its own, the nook at the end of its first leaf's page, or a slab
//! extent of 128 to 2048 bytes. Its address names which: a page's is a multiple of the page, a
//! nook's [`BODY`] past one, and one in an extent lies 1 to 5 bytes past the extent's start,
//! as many as name the extent's size (`extent_len`). The head records the place's kind (its
//! room code: 0 a page, 1 a nook, 2 to 6 an extent) and the page, or the extent counted in its
//! own size.

use super::BODY;
#[cfg(verus_keep_ghost)]
use crate::store::size_of;
use crate::store::{Class, PAGE};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Whether the directory at `d` is in a slab extent: it starts 1 to 5 bytes past the extent,
/// as many as name the extent's size ([`extent_len`]), and the extent is aligned to its size.
pub(crate) open spec fn in_extent(d: int) -> bool {
    &&& 1 <= d % 16 <= 5
    &&& (d - d % 16) % extent_len(d % 16) == 0
}

/// The bytes of the slab extent a directory starts `tag` bytes past: 2048 down to 128, so that
/// of two directories at the start of one extent, the later names the smaller.
pub(crate) open spec fn extent_len(tag: int) -> int {
    if tag == 1 {
        2048
    } else if tag == 2 {
        1024
    } else if tag == 3 {
        512
    } else if tag == 4 {
        256
    } else {
        128
    }
}

/// Whether a head can name the directory at `d`: a page or nook below 2^32 pages, or an extent
/// below 2^32 extents of its size.
pub(in crate::bucket) open spec fn hub_fits(d: u64) -> bool {
    ||| (d % PAGE == 0 || d % PAGE == BODY) && d / PAGE <= u32::MAX as u64
    ||| in_extent(d as int) && (d - d % 16) as int / extent_len(d as int % 16) <= u32::MAX as int
}

/// The kind of place of the directory at `d`, as its head's flags record it: 0 a page, 1 a
/// nook, 2 to 6 an extent (its tag, plus one). Only the tag tells an extent, so that a head
/// that can name the place ([`hub_fits`]) names it without checking that the extent is
/// aligned.
pub(in crate::bucket) open spec fn room_code(d: u64) -> u8 {
    if d % PAGE == 0 {
        0
    } else if 1 <= d % 16 <= 5 {
        (d % 16 + 1) as u8
    } else {
        1
    }
}

/// The page holding the directory at `d`, or its extent counted in the extent's size, as its
/// head records it: `u32::MAX` past those a `u32` names.
pub(in crate::bucket) open spec fn spot_spec(d: u64) -> u32 {
    let n = if 1 <= d % 16 <= 5 && d % PAGE != 0 {
        (d - d % 16) as int / extent_len(d as int % 16)
    } else {
        d as int / PAGE as int
    };
    if n <= u32::MAX as int { n as u32 } else { u32::MAX }
}

/// The directory a head of room code `room` and spot `spot` names.
pub(in crate::bucket) open spec fn seat_at(room: int, spot: int) -> int {
    if room == 0 {
        spot * PAGE as int
    } else if room == 1 {
        spot * PAGE as int + BODY
    } else {
        spot * extent_len(room - 1) + (room - 1)
    }
}

/// A place a head can name is the one its room code and spot name, and its room code is at
/// most 6.
pub(in crate::bucket) proof fn lemma_seat(d: u64)
    requires
        hub_fits(d),
    ensures
        seat_at(room_code(d) as int, spot_spec(d) as int) == d,
        room_code(d) <= 6,
{
    let t = d as int % 16;
    if d % PAGE == 0 || d % PAGE == BODY {
        lemma_not_extent(d as int);
        let p = d as int / 4096;
        assert(d == p * 4096 + d % 4096) by (nonlinear_arith)
            requires p == d as int / 4096;
    } else {
        let s = d as int - t;
        let l = extent_len(t);
        let q = s / l;
        assert(s == q * l) by (nonlinear_arith)
            requires s % l == 0, q == s / l, l > 0;
    }
}

/// The place a room code and spot name is one a head can name, of that room code and spot.
pub(in crate::bucket) proof fn lemma_seat_read(room: int, spot: int)
    requires
        0 <= room <= 6,
        0 <= spot <= u32::MAX,
    ensures
        0 <= seat_at(room, spot) < 0x1000_0000_0000,
        hub_fits(seat_at(room, spot) as u64),
        room_code(seat_at(room, spot) as u64) == room,
        spot_spec(seat_at(room, spot) as u64) == spot,
{
    let d = seat_at(room, spot);
    if room == 0 {
        assert(d == spot * 4096);
        assert(d % 4096 == 0 && d / 4096 == spot && d < 0x1000_0000_0000) by (nonlinear_arith)
            requires d == spot * 4096, 0 <= spot <= u32::MAX;
        lemma_not_extent(d);
    } else if room == 1 {
        assert(d == spot * 4096 + 4032);
        assert(d % 4096 == 4032 && d / 4096 == spot && d < 0x1000_0000_0000) by (nonlinear_arith)
            requires d == spot * 4096 + 4032, 0 <= spot <= u32::MAX;
        lemma_not_extent(d);
    } else if room == 2 {
        assert(extent_len(room - 1) == 2048);
        assert(d == spot * extent_len(room - 1) + 1);
        assert(d == spot * 2048 + 1);
        assert(d % 16 == 1 && (d - 1) % 2048 == 0 && (d - 1) / 2048 == spot && d < 0x1000_0000_0000 && d % 4096 != 0)
            by (nonlinear_arith)
            requires d == spot * 2048 + 1, 0 <= spot <= u32::MAX;
    } else if room == 3 {
        assert(extent_len(room - 1) == 1024);
        assert(d == spot * extent_len(room - 1) + 2);
        assert(d == spot * 1024 + 2);
        assert(d % 16 == 2 && (d - 2) % 1024 == 0 && (d - 2) / 1024 == spot && d < 0x1000_0000_0000 && d % 4096 != 0)
            by (nonlinear_arith)
            requires d == spot * 1024 + 2, 0 <= spot <= u32::MAX;
    } else if room == 4 {
        assert(extent_len(room - 1) == 512);
        assert(d == spot * extent_len(room - 1) + 3);
        assert(d == spot * 512 + 3);
        assert(d % 16 == 3 && (d - 3) % 512 == 0 && (d - 3) / 512 == spot && d < 0x1000_0000_0000 && d % 4096 != 0)
            by (nonlinear_arith)
            requires d == spot * 512 + 3, 0 <= spot <= u32::MAX;
    } else if room == 5 {
        assert(extent_len(room - 1) == 256);
        assert(d == spot * extent_len(room - 1) + 4);
        assert(d == spot * 256 + 4);
        assert(d % 16 == 4 && (d - 4) % 256 == 0 && (d - 4) / 256 == spot && d < 0x1000_0000_0000 && d % 4096 != 0)
            by (nonlinear_arith)
            requires d == spot * 256 + 4, 0 <= spot <= u32::MAX;
    } else if room == 6 {
        assert(extent_len(room - 1) == 128);
        assert(d == spot * extent_len(room - 1) + 5);
        assert(d == spot * 128 + 5);
        assert(d % 16 == 5 && (d - 5) % 128 == 0 && (d - 5) / 128 == spot && d < 0x1000_0000_0000 && d % 4096 != 0)
            by (nonlinear_arith)
            requires d == spot * 128 + 5, 0 <= spot <= u32::MAX;
    }
}

/// The directory `tag` bytes past an extent of that tag's size, aligned to it, is in the
/// extent, which starts where it does and is a whole number of 16-byte steps.
pub(in crate::bucket) proof fn lemma_extent_at(at: int, tag: int)
    requires
        1 <= tag <= 5,
        0 <= at,
        at % extent_len(tag) == 0,
    ensures
        (at + tag) % 16 == tag,
        in_extent(at + tag),
        at + tag - (at + tag) % 16 == at,
        at % 16 == 0,
{
    let l = extent_len(tag);
    assert(at % 16 == 0) by (nonlinear_arith)
        requires at % l == 0, l == 128 || l == 256 || l == 512 || l == 1024 || l == 2048, 0 <= at;
    assert((at + tag) % 16 == tag) by (nonlinear_arith)
        requires at % 16 == 0, 1 <= tag <= 5, 0 <= at;
}

/// An aligned page or a nook is not in an extent.
pub(in crate::bucket) proof fn lemma_not_extent(p: int)
    requires
        p % PAGE as int == 0 || p % PAGE as int == BODY,
    ensures
        !in_extent(p),
        p % 16 == 0,
{
    assert(p % 16 == 0) by (nonlinear_arith)
        requires p % 4096 == 0 || p % 4096 == 4032;
}

} // verus!

/// The bytes of the slab extent a hub's directory starts `tag` bytes past (`extent_len`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r as int == extent_len(tag as int),
))]
pub(super) const fn extent_size(tag: u64) -> u64 {
    match tag {
        1 => 2048,
        2 => 1024,
        3 => 512,
        4 => 256,
        _ => 128,
    }
}

/// Whether the directory at `d` is in a slab extent (`in_extent`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == in_extent(d as int),
))]
#[expect(
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains,
    reason = "Verus has no specification of `is_multiple_of` or `RangeInclusive::contains`"
)]
pub(super) fn is_extent(d: u64) -> bool {
    let tag = d % 16;
    1 <= tag && tag <= 5 && (d - tag) % extent_size(tag) == 0
}

/// How many entries a directory `tag` bytes past an extent of that tag's size lists at most:
/// 170, 84, 42, 20 or 9.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        1 <= tag <= 5,
    ensures
        r as int == (extent_len(tag as int) - tag - 4) / 12,
))]
#[expect(
    clippy::as_conversions,
    clippy::cast_possible_truncation,
    reason = "Verus has no specification of `u32::try_from(u64)`; the room is at most 170"
)]
pub(in crate::bucket) fn extent_room(tag: u64) -> u32 {
    ((extent_size(tag) - tag - 4) / 12) as u32
}

/// The room code and spot a head records for the directory at `d`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (room_code(d), spot_spec(d)),
))]
#[expect(
    clippy::manual_unwrap_or,
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `Result::unwrap_or` or `is_multiple_of`"
)]
pub(super) fn seat_of(d: u64) -> (u8, u32) {
    // Each extent's size spelled out, so that the divisions are by constants.
    let (room, n) = if d % PAGE == 0 {
        (0, d / PAGE)
    } else {
        match d % 16 {
            1 => (2, (d - 1) / 2048),
            2 => (3, (d - 2) / 1024),
            3 => (4, (d - 3) / 512),
            4 => (5, (d - 4) / 256),
            5 => (6, (d - 5) / 128),
            _ => (1, d / PAGE),
        }
    };
    let spot = match u32::try_from(n) {
        Ok(spot) => spot,
        Err(_) => u32::MAX,
    };
    (room, spot)
}

/// The directory a head of room code `room` and spot `spot` names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        room <= 6,
    ensures
        r as int == seat_at(room as int, spot as int),
))]
pub(super) fn seat(room: u8, spot: u32) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_seat_read(room as int, spot as int);
    }
    let spot = u64::from(spot);
    match room {
        0 => spot * PAGE,
        1 => spot * PAGE + BODY,
        2 => spot * 2048 + 1,
        3 => spot * 1024 + 2,
        4 => spot * 512 + 3,
        5 => spot * 256 + 4,
        _ => spot * 128 + 5,
    }
}

/// The slab class of the extent a hub's directory starts `tag` bytes past.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.valid(),
        size_of(r.id()) == extent_len(tag as int),
        r.id() < 14,
))]
pub(super) fn extent_class(tag: u64) -> Class {
    let index = match tag {
        1 => 13,
        2 => 11,
        3 => 9,
        4 => 7,
        _ => 5,
    };
    match Class::of(index) {
        Some(class) => class,
        None => Class::page(),
    }
}
