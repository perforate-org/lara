//! A batch's node-record and flat-list page reads: dense batches read through the shared
//! buffers, sparse ones directly.

use super::view::BatchView;
use crate::bucket::LabelBucketKey;
use crate::bucket::stored::Stored;
use crate::graph::Graph;
use crate::graph::GraphMemories;
use crate::id::{NodeId, NodeState};
use crate::node::label_bucket_list::{self, LabelBucketList, Listed, Probe};
use crate::node::labels::CellLines;
use crate::node::labels::set::LabelSet;
use crate::node::layout::Layout;
use crate::node::record::{self, Lookup, RECORD_BYTES};
use crate::node::store::RecordLines;
use crate::store::corrupt::corrupt;
use crate::store::page_store::{Extent, PAGE_BYTES};
use alloc::vec::Vec;
use core::ops::ControlFlow;

const LIST_PAGE_BYTES: usize = 4096;
const _: () = assert!(PAGE_BYTES == 4096);

/// A flat label bucket list's current page, kept for one batch. A page is loaded only once a run
/// of three consecutive lists lands in it, so a shuffled or scattered order never pays a 4 KiB
/// read for a single 19-byte list.
pub(super) struct ListPageCache {
    page: Option<u32>,
    bytes: Vec<u8>,
    last_page: u32,
    run: u32,
}

impl ListPageCache {
    pub(super) fn new() -> Self {
        Self {
            page: None,
            bytes: Vec::new(),
            last_page: u32::MAX,
            run: 0,
        }
    }

    /// The page slice at `extent`, loaded once a run of three lists lands in its page. Always
    /// inlined: left a call, it cost a batch of label reads 6 %.
    #[expect(clippy::inline_always, reason = "measured: see the doc")]
    #[inline(always)]
    fn page<'a, S: GraphMemories>(
        &'a mut self,
        view: &BatchView<'_, S>,
        extent: Extent,
    ) -> Option<&'a [u8]> {
        let page = extent.page().get();
        if page == self.last_page {
            self.run += 1;
        } else {
            self.last_page = page;
            self.run = 1;
        }
        if self.run < 3 {
            return None;
        }
        if self.page != Some(page) {
            self.bytes.resize(LIST_PAGE_BYTES, 0);
            view.read_list_page(extent.page(), &mut self.bytes);
            self.page = Some(page);
        }
        let at = usize::try_from(extent.offset().get() - extent.page().offset().get())
            .unwrap_or_else(|_| corrupt("list page offset"));
        self.bytes.get(at..)
    }

    #[inline]
    fn stored<S: GraphMemories, L: Layout>(
        &mut self,
        view: &BatchView<'_, S>,
        list: LabelBucketList<L>,
        key: LabelBucketKey,
        extent: Extent,
        count: usize,
    ) -> Option<Stored> {
        let page = extent.page().get();
        if page == self.last_page {
            self.run += 1;
        } else {
            self.last_page = page;
            self.run = 1;
        }
        if self.run >= 3 {
            if self.page != Some(page) {
                self.bytes.resize(LIST_PAGE_BYTES, 0);
                view.read_list_page(extent.page(), &mut self.bytes);
                self.page = Some(page);
            }
            let at = usize::try_from(extent.offset().get() - extent.page().offset().get())
                .unwrap_or_else(|_| corrupt("list page offset"));
            return label_bucket_list::lookup_stored_in(&self.bytes, at, count, key);
        }
        view.lookup(Some(list), key)
    }

    #[inline]
    fn for_each<S: GraphMemories, L: Layout, B>(
        &mut self,
        view: &BatchView<'_, S>,
        list: LabelBucketList<L>,
        f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
    ) -> Option<B> {
        if let Some((extent, count)) = list.flat()
            && let Some(bytes) = self.page(view, extent)
        {
            return label_bucket_list::for_each_bytes(bytes, 0, count, f);
        }
        view.walk(list, f)
    }
}

/// Whether a batch of ids is dense enough for a line of eight node records (64 bytes, or 192 in
/// the default layout). A false positive still reads the right line, only without a gain.
#[derive(Clone, Copy)]
pub(super) enum Mode {
    Dense,
    Sparse,
}

fn dense(nodes: &[NodeId]) -> bool {
    nodes.len() >= 8
        && nodes
            .first()
            .map(|v| v.index())
            .zip(nodes.get(7).map(|v| v.index()))
            .is_some_and(|(first, eighth)| first.checked_add(7) == Some(eighth))
}

pub(super) fn mode(nodes: &[NodeId]) -> Mode {
    if dense(nodes) {
        Mode::Dense
    } else {
        Mode::Sparse
    }
}

/// `v`'s label bucket list, as [`record_bytes`] reads the record: the rest of it not decoded.
#[expect(clippy::inline_always, reason = "as record_bytes")]
#[inline(always)]
pub(super) fn bucket_list<S: GraphMemories, L: Layout>(
    graph: &Graph<S, L>,
    records: &mut RecordLines,
    v: NodeId,
    mode: Mode,
) -> Option<LabelBucketList<L>> {
    record::list_of(record_bytes(graph, records, v, mode))
}

/// Where a lookup of `key` in `v`'s list reads, as [`record_bytes`] reads the record: the rest of it
/// not decoded.
#[expect(clippy::inline_always, reason = "as record_bytes")]
#[inline(always)]
pub(super) fn probe<S: GraphMemories, L: Layout>(
    graph: &Graph<S, L>,
    records: &mut RecordLines,
    v: NodeId,
    (mode, key): (Mode, LabelBucketKey),
) -> Option<Probe<L>> {
    record::probe_of(record_bytes(graph, records, v, mode), key)
}

/// `key`'s bucket in `v`'s record, or where in its list to look ([`record::lookup`]), as
/// [`record_bytes`] reads the record.
#[expect(clippy::inline_always, reason = "as record_bytes")]
#[inline(always)]
pub(super) fn lookup<S: GraphMemories, L: Layout>(
    graph: &Graph<S, L>,
    records: &mut RecordLines,
    v: NodeId,
    (mode, key): (Mode, LabelBucketKey),
) -> Lookup<L> {
    record::lookup(record_bytes(graph, records, v, mode), key)
}

/// `v`'s state alone, as [`record_bytes`] reads the record: no extent decoded.
#[expect(clippy::inline_always, reason = "as record_bytes")]
#[inline(always)]
pub(super) fn state<S: GraphMemories, L: Layout>(
    graph: &Graph<S, L>,
    records: &mut RecordLines,
    v: NodeId,
    mode: Mode,
) -> NodeState {
    record::state_of(record_bytes(graph, records, v, mode))
}

/// `v`'s record bytes, through the batch's line in `Dense` mode. Always inlined, as are its
/// readers: left a call, decoding a record cost a batch of node states 15 %.
#[expect(clippy::inline_always, reason = "measured: see the doc")]
#[inline(always)]
fn record_bytes<S: GraphMemories, L: Layout>(
    graph: &Graph<S, L>,
    records: &mut RecordLines,
    v: NodeId,
    mode: Mode,
) -> [u8; RECORD_BYTES] {
    match mode {
        Mode::Dense => graph.line_record_bytes(records, v),
        Mode::Sparse => graph.record_bytes(v),
    }
}

#[inline]
pub(super) fn stored<S: GraphMemories, L: Layout>(
    view: &BatchView<'_, S>,
    list_page: &mut ListPageCache,
    probe: Probe<L>,
    key: LabelBucketKey,
    mode: Mode,
) -> Option<Stored> {
    let list = match probe {
        Probe::Entry(at) => return Some(view.entry(at, key)),
        Probe::List(list) => list,
    };
    match mode {
        Mode::Dense => match list.flat() {
            Some((extent, count)) => list_page.stored(view, list, key, extent, count),
            None => view.lookup(Some(list), key),
        },
        Mode::Sparse => view.lookup(Some(list), key),
    }
}

#[inline]
pub(super) fn for_each_list<S: GraphMemories, L: Layout, B>(
    view: &BatchView<'_, S>,
    list_page: &mut ListPageCache,
    list: LabelBucketList<L>,
    mode: Mode,
    f: &mut impl FnMut(LabelBucketKey, Listed) -> ControlFlow<B>,
) -> Option<B> {
    match mode {
        Mode::Dense => list_page.for_each(view, list, f),
        Mode::Sparse => view.walk(list, f),
    }
}

/// `v`'s label cell, through the batch's line in `Dense` mode.
#[inline]
pub(super) fn label_cell<S: GraphMemories, L: Layout>(
    graph: &Graph<S, L>,
    lines: &mut CellLines,
    v: NodeId,
    mode: Mode,
) -> LabelSet {
    match mode {
        Mode::Dense => graph.label_cell_in(lines, v),
        Mode::Sparse => graph.label_cell(v),
    }
}
