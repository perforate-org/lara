//! Raising counts in a segment's code: a held posting's count is rewritten, a new posting is
//! coded where it goes, and the bits after it move along.

use super::super::{
    Coded, Entry, Head, MAX_CODE_BITS, Read, SEGMENT_MAX, bits_of, block_code, block_of, count_bits,
};
use super::{Patched, head_marked, recounted, spliced};
use crate::bucket::target_index::Change;
use crate::bucket::target_index::bits::{PADDING, Reader, rice_len};
use alloc::vec::Vec;
use core::cmp::Ordering;

/// Raises the count of the posting at `key` by one in its own slot, without re-coding the
/// segment: a posting it holds gets its count bits rewritten; a new one is coded after the
/// postings before it, the next posting's gap is coded again, and the bits after that move
/// along unchanged. `None` when that does not fit: a count or block past its width, a full
/// segment, a slot too small, or a new first posting (the table and the parent list the old
/// one).
pub(in crate::bucket::target_index::leaf) fn raise(
    e: &Entry,
    read: Read<'_>,
    key: (u32, u32),
) -> Option<Patched> {
    raise_in(e, e.padded(read), key, 1).filter(|patched| patched.entry.len() <= e.cap)
}

/// Changes [`raise_each`] makes one at a time: each scans the code up to its posting and moves
/// the bits after it, so more of them cost more than coding the segment afresh.
const RAISED_AT_MOST: usize = 4;

/// Raises the counts of the postings at `changes`' keys (sorted, each a rise) one after another
/// as [`raise`] does, and returns the segment as it then is, which may have outgrown its slot.
/// `None` when one does not fit the segment's widths or length: it is then coded afresh.
pub(in crate::bucket::target_index::leaf) fn raise_each(
    e: &Entry,
    read: Read<'_>,
    changes: &[Change],
) -> Option<Coded> {
    if changes.len() > RAISED_AT_MOST || changes.iter().any(|c| c.delta <= 0) {
        return None;
    }
    let mut entry = *e;
    let mut code = e.padded(read);
    for c in changes {
        let by = u32::try_from(c.delta).ok()?;
        let patched = raise_in(&entry, code, c.key, by)?;
        entry = patched.entry;
        code = patched.code;
        // A reader loads whole words past the code's end.
        code.resize(entry.len() + PADDING, 0);
    }
    code.truncate(entry.len());
    Some(entry.coded(code))
}

/// [`raise`] by `by` on `code` (padded).
fn raise_in(e: &Entry, code: Vec<u8>, key: (u32, u32), by: u32) -> Option<Patched> {
    // A block wider than the segment codes is in no posting of it, and cannot be added: known
    // before scanning the code.
    if bits_of(block_code(key.1, e.first.1)) > e.w {
        return None;
    }
    let spot = spot_of(e, &code, key)?;
    let total = e.total.checked_add(by)?;
    match spot {
        // Without count bits, only a first posting at zero can go up, to one, by its mark.
        Spot::Held { count: 0, .. } if e.c == 0 && by == 1 => {
            Some(head_marked(e, code, total, Head::Counted))
        }
        Spot::Held { .. } if e.c == 0 => None,
        Spot::Held { count_at, count } => {
            recounted(e, code, total, (count_at, count.checked_add(by)?))
        }
        Spot::Before { at, previous, next } => {
            inserted(e, code, total, (key, by), (at, previous, next))
        }
    }
}

/// The patch that codes a posting for `key` with `count` at bit `at`, after one to `previous`,
/// then the gap of the posting to `next`'s target, and moves the bits after that gap along.
fn inserted(
    e: &Entry,
    code: Vec<u8>,
    total: u32,
    (key, count): ((u32, u32), u32),
    (at, previous, next): (usize, u32, Option<(u32, usize)>),
) -> Option<Patched> {
    let block = block_code(key.1, e.first.1);
    let counted = if e.c == 0 {
        count == 1
    } else {
        count_bits(count) <= e.c
    };
    // The block's width was checked by `raise_in`.
    if e.n >= SEGMENT_MAX || !counted {
        return None;
    }
    let rest = next.map_or(e.bits, |(_, gap_end)| gap_end);
    // A gap far past the segment's Rice parameter codes long: such a posting goes to a segment
    // coded afresh, which picks the parameter again, rather than into a code no leaf holds.
    let width = |bits: u32| usize::try_from(bits).unwrap_or(usize::MAX);
    let grown = rice_len(key.0 - previous, e.k)
        + width(e.c)
        + width(e.w)
        + next.map_or(0, |(target, _)| rice_len(target - key.0, e.k));
    if at + grown + (e.bits - rest) > MAX_CODE_BITS {
        return None;
    }
    let (code, bits, byte) = spliced(e, code, at, rest, |out| {
        out.rice(key.0 - previous, e.k);
        out.fixed(count, e.c);
        out.fixed(block, e.w);
        if let Some((target, _)) = next {
            out.rice(target - key.0, e.k);
        }
    })?;
    Some(Patched {
        changed: byte..code.len(),
        code,
        entry: Entry {
            total,
            bits,
            n: e.n + 1,
            ..*e
        },
    })
}

/// Where `key` is in `code`: the posting that holds it, or where a new posting for it goes.
/// `None` for a key before the first posting.
fn spot_of(e: &Entry, code: &[u8], key: (u32, u32)) -> Option<Spot> {
    let mut reader = Reader::new(code);
    let mut target = e.first.0;
    let mut previous = None;
    for i in 0..e.n {
        let start = reader.position();
        if i > 0 {
            target += reader.rice(e.k);
        }
        let gap_end = reader.position();
        let count = e.count(i, reader.fixed(e.c));
        let block = block_of(reader.fixed(e.w), e.first.1);
        match (target, block).cmp(&key) {
            Ordering::Less => previous = Some(target),
            Ordering::Equal => {
                return Some(Spot::Held {
                    count_at: gap_end,
                    count,
                });
            }
            Ordering::Greater => {
                return Some(Spot::Before {
                    at: start,
                    previous: previous?,
                    next: Some((target, gap_end)),
                });
            }
        }
    }
    Some(Spot::Before {
        at: e.bits,
        previous: previous?,
        next: None,
    })
}

/// Where a key is in a segment's code.
enum Spot {
    /// In the posting whose count field starts at bit `count_at`.
    Held { count_at: usize, count: u32 },
    /// Not there: a posting for it goes at bit `at`, after a posting to `previous`, and before
    /// the one to `next`'s target, whose gap ends at its bit (none at the end).
    Before {
        at: usize,
        previous: u32,
        next: Option<(u32, usize)>,
    },
}
