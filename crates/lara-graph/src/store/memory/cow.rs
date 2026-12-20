//! A memory over bytes it borrows, copying a page out only when a write first changes it.

use super::{Memory, PAGE_BYTES, PAGE_SIZE, Prefetch, prefetch_in};
use crate::error::GrowFailed;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

/// A memory over bytes held elsewhere (a slice, an `Arc<[u8]>`, a read-only file mapping such as
/// memmap2's `Mmap`): opening a graph on it copies nothing, and reads lend the bytes where they
/// lie ([`Memory::slice`]).
///
/// The bytes are never changed. A write copies the page it lands on out first, once, and
/// later reads of that page see the copy; pages grown past the bytes are made the same way, and
/// read as zeros until written. So a graph opened on bytes it may not change, or that others
/// read too, can still be written, and keeps what it wrote until it is dropped.
///
/// ```
/// use lara_graph::memory::CowMemory;
/// use lara_graph::{EdgeLabel, Graph, NodeId};
///
/// const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
/// let mut graph = Graph::new();
/// graph.add_nodes(2).unwrap();
/// graph.add_edge(NodeId::new(0), NodeId::new(1), FOLLOWS).unwrap();
/// let bytes = graph.into_memory().into_bytes();
///
/// // Opens the graph where the bytes lie, checking them, and copies none of them.
/// let opened = Graph::open_checked(CowMemory::new(&bytes[..]).unwrap()).unwrap();
/// assert_eq!(opened.edge_count(), 1);
/// ```
pub struct CowMemory<B> {
    base: B,
    /// The pages copied out of the bytes or grown past them, by index, one for each page.
    own: Vec<Option<Box<[u8]>>>,
    /// How many of `own` are copies: with none, every read lies in the bytes.
    copied: usize,
}

impl<B: AsRef<[u8]>> CowMemory<B> {
    /// The memory over `base`, if it is whole pages of [`PAGE_SIZE`] bytes.
    #[must_use]
    pub fn new(base: B) -> Option<Self> {
        let len = base.as_ref().len();
        if len % PAGE_BYTES != 0 {
            return None;
        }
        Some(Self {
            base,
            own: vec![None; len / PAGE_BYTES],
            copied: 0,
        })
    }

    /// How many pages the memory has copied out of the bytes or grown past them.
    #[must_use]
    pub const fn copied_pages(&self) -> usize {
        self.copied
    }

    /// The bytes the memory was made over, as they were: none of its writes.
    #[must_use]
    pub fn into_base(self) -> B {
        self.base
    }

    /// The bytes of page `page`, its copy if there is one; `None` past the bytes, where an
    /// uncopied page reads as zeros.
    fn page(&self, page: usize) -> Option<&[u8]> {
        if let Some(Some(copy)) = self.own.get(page) {
            return Some(copy);
        }
        let start = page.checked_mul(PAGE_BYTES)?;
        self.base
            .as_ref()
            .get(start..start.checked_add(PAGE_BYTES)?)
    }

    /// The copy of page `page`, made from the bytes (or zeros past them) if there is none yet.
    fn page_mut(&mut self, page: usize) -> Option<&mut [u8]> {
        if matches!(self.own.get(page), Some(None)) {
            let copy: Box<[u8]> = self
                .page(page)
                .map_or_else(|| vec![0; PAGE_BYTES].into_boxed_slice(), Box::from);
            if let Some(slot) = self.own.get_mut(page) {
                *slot = Some(copy);
                self.copied = self.copied.saturating_add(1);
            }
        }
        self.own.get_mut(page)?.as_deref_mut()
    }
}

impl<B> fmt::Debug for CowMemory<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CowMemory")
            .field("pages", &self.own.len())
            .field("copied", &self.copied)
            .finish_non_exhaustive()
    }
}

/// The pieces of the `len` bytes at `offset`, one for each page they touch: the page, where in
/// it the piece starts, and where in the `len` bytes. `None` when the range overflows.
fn pieces(offset: u64, len: usize) -> Option<impl Iterator<Item = (usize, usize, usize)>> {
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(len)?;
    let mut at = start;
    Some(core::iter::from_fn(move || {
        // Bound: argument: each piece moves `at` up by a byte at least, to `end`.
        if at >= end {
            return None;
        }
        let within = at % PAGE_BYTES;
        let piece = (at / PAGE_BYTES, within, at - start);
        at = at.saturating_add(PAGE_BYTES - within).min(end);
        Some(piece)
    }))
}

impl<B: AsRef<[u8]>> Memory for CowMemory<B> {
    fn size(&self) -> u64 {
        u64::try_from(self.own.len()).unwrap_or(0)
    }

    fn grow(&mut self, pages: u64) -> Result<u64, GrowFailed> {
        let previous = self.size();
        let failed = GrowFailed::new(previous, pages);
        let more = usize::try_from(pages).map_err(|_| failed)?;
        let total = self.own.len().checked_add(more).ok_or(failed)?;
        total.checked_mul(PAGE_BYTES).ok_or(failed)?;
        u64::try_from(total)
            .ok()
            .and_then(|total| total.checked_mul(PAGE_SIZE))
            .ok_or(failed)?;
        self.own.try_reserve(more).map_err(|_| failed)?;
        self.own.resize(total, None);
        Ok(previous)
    }

    fn read(&self, offset: u64, buf: &mut [u8]) {
        let Some(pieces) = pieces(offset, buf.len()) else {
            buf.fill(0);
            return;
        };
        let mut rest: &mut [u8] = buf;
        // Bound: argument: one piece for each page the buffer's length touches.
        for (page, within, _) in pieces {
            let n = (PAGE_BYTES - within).min(rest.len());
            let (head, tail) = rest.split_at_mut(n);
            match self
                .page(page)
                .and_then(|bytes| bytes.get(within..within + n))
            {
                Some(source) => head.copy_from_slice(source),
                None => head.fill(0),
            }
            rest = tail;
        }
    }

    fn write(&mut self, offset: u64, buf: &[u8]) {
        let Some(pieces) = pieces(offset, buf.len()) else {
            return;
        };
        // Bound: argument: one piece for each page the buffer's length touches.
        for (page, within, from) in pieces {
            let n = (PAGE_BYTES - within).min(buf.len() - from);
            let source = buf.get(from..from + n);
            let target = self
                .page_mut(page)
                .and_then(|bytes| bytes.get_mut(within..within + n));
            if let (Some(source), Some(target)) = (source, target) {
                target.copy_from_slice(source);
            }
        }
    }

    fn slice(&self, offset: u64, len: usize) -> Option<&[u8]> {
        let start = usize::try_from(offset).ok()?;
        let end = start.checked_add(len)?;
        if self.copied == 0 {
            return self.base.as_ref().get(start..end);
        }
        let first = start / PAGE_BYTES;
        let last = end.saturating_sub(1) / PAGE_BYTES;
        if first == last || len == 0 {
            let within = start % PAGE_BYTES;
            return self.page(first)?.get(within..within + len);
        }
        // Across pages: in the bytes only if none of them is a copy.
        let untouched = self.own.get(first..=last)?.iter().all(Option::is_none);
        if untouched {
            self.base.as_ref().get(start..end)
        } else {
            None
        }
    }

    fn prefetch(&self, offset: u64) -> Prefetch {
        let Ok(at) = usize::try_from(offset) else {
            return Prefetch::Ignored;
        };
        match self.own.get(at / PAGE_BYTES) {
            Some(Some(copy)) => prefetch_in(copy, offset % PAGE_SIZE),
            _ => prefetch_in(self.base.as_ref(), offset),
        }
    }
}

#[cfg(test)]
mod tests;
