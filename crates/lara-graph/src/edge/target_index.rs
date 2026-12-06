//! A paged bucket's target index in the edge store: keeping it in step with the slots, and the
//! lookups by target it makes logarithmic.
//!
//! The index covers a paged bucket's complete blocks (`Descriptor::indexed_end`); its last, partial block
//! is scanned instead. Appends then reach the index once per block, as a batch of the block's
//! live entries, and a lookup scans at most one block beside the index. A deleting node's
//! buckets drop their indexes, as all their edges are going: their lookups scan.

use crate::bucket::descriptor::{self, Descriptor, Slot};
use crate::bucket::reserved;
use crate::bucket::slots::{self, Spot};
use crate::bucket::stored::Stored;
use crate::bucket::target_index::young::{self, Removed};
use crate::bucket::target_index::{self, BLOCK, Change, InPlace, Nth, Root};
use crate::bucket::{Index, LabelBucket};
use crate::edge::{EdgeStore, EdgeView};
use crate::id::{NodeId, Position};
use crate::input::Placement;
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;
use alloc::vec::Vec;

mod sweep;

use sweep::STEP_KEYS;

/// What an insert knows of the edges already between a half's two ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Between {
    /// There are none: the other end's bucket shows it.
    Nothing,
    /// Not known without looking.
    Unknown,
}

impl Between {
    /// What the other end's bucket entry, `None` for no bucket, shows of edges to `target`: a
    /// tiny bucket is read whole, a larger one is not.
    pub(crate) fn of(other: Option<Stored>, target: NodeId) -> Self {
        match other {
            None => Self::Nothing,
            Some(Stored::Plain(Descriptor::Tiny(tiny)))
                if !tiny.slots().contains(&Slot::Live(target)) =>
            {
                Self::Nothing
            }
            Some(_) => Self::Unknown,
        }
    }
}

/// A block batch planned before the insert that completes the block; it holds when the insert
/// appends at `at`.
pub(crate) struct Batch {
    /// Boxed: the insert path passes batches by value and is usually without one.
    work: alloc::boxed::Box<Work>,
    at: Position,
}

/// Where a completed block's entries go.
enum Work {
    /// Into the tree, with the young part's, if any: planned, its pages counted.
    Fold(target_index::Plan),
    /// Into the young part, sorted, taking `pages` with the sweep step, if any, that comes with
    /// it: the step's keys go from the young part into the tree, planned.
    Young {
        keys: Vec<u64>,
        pages: u32,
        step: Option<(young::Step, target_index::Plan)>,
    },
    /// No block completes: a sweep step alone, planned.
    Step(young::Step, target_index::Plan),
}

impl Batch {
    /// The pages committing it takes.
    pub(crate) fn pages(&self) -> u32 {
        match &*self.work {
            Work::Fold(plan) | Work::Step(_, plan) => plan.pages(),
            Work::Young { pages, .. } => *pages,
        }
    }
}

impl<M: Memory> EdgeStore<M> {
    /// The bucket's index after an edge to `target` went in at `at`, the slots having been
    /// `was` before: a bucket that just became paged gets one built from its slots; an append
    /// that completes a block brings the block's live entries in. Within reserved memory.
    pub(crate) fn index_inserted(
        &mut self,
        bucket: LabelBucket,
        was: &Descriptor,
        (target, at): (NodeId, Position),
        batch: Option<Batch>,
    ) -> LabelBucket {
        let Some(end) = bucket.indexed() else {
            return bucket;
        };
        let root = bucket.index.tree();
        let index = match bucket.indexed_with(was) {
            // The append that brings the bucket to the threshold indexes its blocks so far, as
            // planned with its pages reserved.
            None => {
                let b = batch
                    .filter(|b| b.at == at)
                    .unwrap_or_else(|| corrupt("a bucket indexed without its planned batch"));
                self.complete_block(&bucket, 0, *b.work)
            }
            Some(before) if before < end => {
                // Only an append completes a block, and its batch was planned before the insert
                // with its pages reserved.
                let b = batch
                    .filter(|b| b.at == at)
                    .unwrap_or_else(|| corrupt("a completed block without its planned batch"));
                self.complete_block(&bucket, before / BLOCK, *b.work)
            }
            // A filled hole: in the young part when its block is there, else in the tree, in place
            // when its posting's segment can take it.
            Some(_) if at.index() < end => {
                let key = target_index::key_at(target, at);
                match (root, bucket.index.young()) {
                    (Some(root), Some(young))
                        if young::side(&self.store.pages(), young, key) == young::Side::Young =>
                    {
                        let added = reserved(young::add(
                            &mut self.store,
                            Some(young),
                            0,
                            &[young::key(key.0, key.1)],
                        ));
                        Index::with_young(root, Some(added))
                    }
                    (Some(root), _)
                        if target_index::raise(&mut self.store, root, key) == InPlace::Done =>
                    {
                        bucket.index
                    }
                    (_, young) => match self.index_apply(root, &[Change::at(target, at, 1)]) {
                        Index::Tree { page, depth, .. } => {
                            Index::with_young(Root { page, depth }, young)
                        }
                        other @ (Index::Empty | Index::Dropped | Index::Scanned(_)) => other,
                    },
                }
            }
            // An append within a block: a sweep step, when one was planned for it.
            Some(before) => match batch.filter(|b| b.at == at) {
                Some(b) => self.complete_block(&bucket, before / BLOCK, *b.work),
                None => bucket.index,
            },
        };
        LabelBucket { index, ..bucket }
    }

    /// The index after block `block` completed, with `work` planned for it. Within reserved
    /// memory.
    fn complete_block(&mut self, bucket: &LabelBucket, block: u32, work: Work) -> Index {
        match work {
            Work::Fold(plan) => {
                let root = reserved(target_index::commit(&mut self.store, plan));
                if let Some(young) = bucket.index.young() {
                    young::release(&mut self.store, young);
                }
                Index::of(root)
            }
            Work::Young { keys, step, .. } => {
                let Some(root) = bucket.index.tree() else {
                    corrupt("a young index without a tree");
                };
                let young = reserved(young::add(
                    &mut self.store,
                    bucket.index.young(),
                    block,
                    &keys,
                ));
                let root = match step {
                    Some((step, plan)) => self.take_step(young, &step, plan),
                    None => root,
                };
                Index::with_young(root, Some(young))
            }
            Work::Step(step, plan) => {
                let Some(young) = bucket.index.young() else {
                    corrupt("a sweep step without a young part");
                };
                Index::with_young(self.take_step(young, &step, plan), Some(young))
            }
        }
    }

    /// The block batch an insert of an edge to `target` into `bucket` brings into its index when
    /// it appends and so completes a block, planned before the insert: its pages are reserved
    /// with the insert's, and it is committed after.
    pub(crate) fn batch_for(&self, bucket: &LabelBucket, target: NodeId) -> Option<Batch> {
        let next = bucket.slots.stored();
        if !(next + 1).is_multiple_of(BLOCK) {
            return self.step_within(bucket, next);
        }
        // An append that brings a paged bucket to the threshold builds its index.
        let end = match bucket.indexed() {
            Some(end) => end,
            None if matches!(bucket.slots, Descriptor::Paged(_))
                && descriptor::indexed_end(next + 1).is_some()
                && matches!(bucket.index, Index::Empty | Index::Scanned(_)) =>
            {
                0
            }
            None => return None,
        };
        let mut changes = self.block_changes(&bucket.slots, end..next);
        changes.push(Change::at(target, Position::new(next), 1));
        let view = self.store.pages();
        let block = end / BLOCK;
        let young = bucket.index.young();
        // The young part takes the block, and a sweep moves its keys on into the tree a leaf at a
        // time; a bucket with no tree yet, or with no room left in the young part's directory,
        // goes into the tree at once, as does a first block that would outgrow the tree.
        let kept = bucket.index.tree().and_then(|root| {
            if young.is_none() && young::due(block, block + 1) {
                return None;
            }
            let mut keys: Vec<u64> = changes
                .iter()
                .map(|c| young::key(c.key.0, c.key.1))
                .collect();
            keys.sort_unstable();
            let pages = young::pages_to_add(&view, young, &keys)?;
            let step = young
                .and_then(|y| young::step(&view, y, (block, young::Moment::Completes), STEP_KEYS))
                .map(|step| {
                    let plan = target_index::plan(&view, Some(root), step.changes());
                    (step, plan)
                });
            let pages = pages + step.as_ref().map_or(0, |(_, plan)| plan.pages());
            Some(Work::Young { keys, pages, step })
        });
        let work = kept.unwrap_or_else(|| {
            if let Some(young) = young {
                // The young part's keys come sorted: merged with the block's, sorted alone, the
                // plan finds them all in order and sorts nothing again.
                changes.sort_unstable_by_key(|c| c.key);
                changes = merge_sorted(changes, young::changes(&view, young));
            }
            Work::Fold(target_index::plan(&view, bucket.index.tree(), &changes))
        });
        Some(Batch {
            work: alloc::boxed::Box::new(work),
            at: Position::new(next),
        })
    }

    /// Where an insert of an edge to `t` into `b` goes under `placement`: the first safe hole
    /// when it reuses holes and there is one, else the end. With no edges `between` the two ends,
    /// any hole is safe and the target index is not consulted.
    pub(crate) fn spot_for(
        &self,
        b: &LabelBucket,
        t: NodeId,
        placement: Placement,
        between: Between,
    ) -> Spot {
        let last = || match between {
            Between::Nothing => None,
            Between::Unknown => self.last_to(b, t),
        };
        match placement {
            Placement::Append => Spot::End,
            Placement::ReuseHoles => {
                slots::hole(&b.slots, t, &self.store.pages(), last).map_or(Spot::End, Spot::Hole)
            }
        }
    }

    /// The position of the last live edge to `t` in a paged bucket: in the unindexed last block,
    /// else in the last indexed block that holds one.
    fn last_to(&self, b: &LabelBucket, t: NodeId) -> Option<Position> {
        let view = self.store.pages();
        let last_in = |span: (u32, u32)| {
            let mut last = None;
            slots::find_in(&b.slots, &view, span, |e| {
                if e.node() == t {
                    last = Some(e.position());
                }
                false
            });
            last
        };
        let end = b.indexed().unwrap_or(0);
        last_in((end, b.slots.stored())).or_else(|| {
            let block = b
                .index
                .young()
                .and_then(|young| young::last_block(&view, young, t.index()))
                .or_else(|| target_index::last_block(&view, b.index.tree()?, t.index()))?;
            last_in((block * BLOCK, (block + 1) * BLOCK))
        })
    }

    /// One posting's worth of change for each live entry in `range`.
    fn block_changes(&self, slots: &Descriptor, range: core::ops::Range<u32>) -> Vec<Change> {
        let mut changes = Vec::new();
        slots::find_in(slots, &self.store.pages(), (range.start, range.end), |e| {
            changes.push(Change::at(e.node(), e.position(), 1));
            false
        });
        changes
    }

    /// Takes the edge to `target` at `at`, just removed, out of the bucket's index: in place, so
    /// the index stays where it is and no memory is taken.
    pub(crate) fn index_removed(&mut self, bucket: &LabelBucket, target: NodeId, at: Position) {
        match (bucket.indexed(), bucket.index.tree()) {
            (Some(end), Some(root)) if at.index() < end => {
                let key = target_index::key_at(target, at);
                let removed = bucket.index.young().map_or(Removed::Below, |young| {
                    young::remove(&mut self.store, young, key)
                });
                match removed {
                    Removed::Taken => {}
                    Removed::Below => target_index::lower(&mut self.store, root, key),
                    Removed::Missing => corrupt("a young index without a removed edge"),
                }
            }
            (Some(end), None) if at.index() < end => corrupt("an indexed edge without an index"),
            (Some(_) | None, _) => {}
        }
    }

    /// Applies changes within reserved memory.
    pub(crate) fn index_apply(&mut self, root: Option<Root>, changes: &[Change]) -> Index {
        Index::of(reserved(target_index::apply_reserved(
            &mut self.store,
            root,
            changes,
        )))
    }

    /// How many live entries to `t` precede position `p`.
    pub(crate) fn rank_to(&self, b: &LabelBucket, t: NodeId, p: Position) -> u32 {
        let view = self.store.pages();
        let (low, before) = match b.indexed() {
            Some(_) => {
                // The index counts the whole blocks before `p`'s, which all lie below the
                // indexed end (`p` is below the bucket's end, so its block is at most the last);
                // the rest of `p`'s block is scanned.
                let block = p.index() / BLOCK;
                let in_tree = b
                    .index
                    .tree()
                    .map_or(0, |root| target_index::rank(&view, root, t.index(), block));
                let in_young = b
                    .index
                    .young()
                    .map_or(0, |young| young::rank(&view, young, t.index(), block));
                let before = in_tree + in_young;
                (block * BLOCK, before)
            }
            None => (0, 0),
        };
        before + slots::count_to(&b.slots, &view, (low, p.index()), t)
    }

    /// The position of the `k`-th (0-based) live entry to `t`, if there is one.
    pub(crate) fn select_to(&self, b: &LabelBucket, t: NodeId, k: u32) -> Option<Position> {
        let view = self.store.pages();
        let stored = b.slots.stored();
        let (span, skip) = match (b.indexed(), b.index.tree()) {
            (Some(end), Some(root)) => match target_index::nth(&view, root, t.index(), k) {
                Nth::At(posting, within) => {
                    let low = posting.block * BLOCK;
                    ((low, low + BLOCK), within)
                }
                // Past the tree's entries to the target: the young part's, then the last block.
                Nth::Past(indexed) => {
                    let left = k - indexed;
                    match b
                        .index
                        .young()
                        .map(|y| young::nth(&view, y, t.index(), left))
                    {
                        Some(Ok((block, within))) => {
                            let low = block * BLOCK;
                            ((low, low + BLOCK), within)
                        }
                        Some(Err(young)) => ((end, stored), left - young),
                        None => ((end, stored), left),
                    }
                }
            },
            (Some(end), None) => ((end, stored), k),
            (None, _) => ((0, stored), k),
        };
        slots::nth_to(&b.slots, &view, span, t, skip)
    }

    /// `bucket` with a target index built over its complete blocks, for lookups by target that
    /// would otherwise scan it: a paged bucket below the threshold, when memory allows; `None`
    /// when it keeps its form.
    #[cold]
    #[inline(never)]
    pub(crate) fn index_for_lookups(&mut self, bucket: &LabelBucket) -> Option<LabelBucket> {
        let end = bucket.unindexed_blocks()?;
        let changes = self.block_changes(&bucket.slots, 0..end);
        if changes.is_empty() {
            return None;
        }
        let plan = target_index::plan(&self.store.pages(), None, &changes);
        self.store.reserve(plan.pages()).ok()?;
        let index = Index::of(reserved(target_index::commit(&mut self.store, plan)));
        Some(LabelBucket { index, ..*bucket })
    }

    /// Releases a bucket's index, leaving `to` in its place: [`Index::Empty`] when it stops being
    /// paged, [`Index::Dropped`] when its node starts removing its edges.
    pub(crate) fn drop_index(&mut self, bucket: LabelBucket, to: Index) -> LabelBucket {
        if let Some(root) = bucket.index.tree() {
            target_index::release(&mut self.store, root);
        }
        if let Some(young) = bucket.index.young() {
            young::release(&mut self.store, young);
        }
        LabelBucket {
            index: to,
            ..bucket
        }
    }
}

impl<M: Memory> EdgeView<'_, M> {
    /// The position ranges of an indexed bucket that can hold entries to `t`, ascending: the
    /// blocks its index lists for `t`, adjacent ones merged so that each range is read in one
    /// pass, and the unindexed last block; `None` for a bucket without an index.
    pub(crate) fn indexed_spans_to(
        &self,
        bucket: &LabelBucket,
        t: NodeId,
    ) -> Option<Vec<(u32, u32)>> {
        let stored = bucket.slots.stored();
        let (Some(end), Some(root)) = (bucket.indexed(), bucket.index.tree()) else {
            return None;
        };
        let mut spans: Vec<(u32, u32)> = Vec::new();
        let mut add = |low: u32, high: u32| match spans.last_mut() {
            Some(last) if last.1 == low => last.1 = high,
            Some(_) | None => spans.push((low, high)),
        };
        target_index::visit_blocks(&self.pages(), root, t.index(), |block| {
            add(block * BLOCK, (block + 1) * BLOCK);
        });
        if let Some(young) = bucket.index.young() {
            young::visit_blocks(&self.pages(), young, t.index(), |block| {
                add(block * BLOCK, (block + 1) * BLOCK);
            });
        }
        if end < stored {
            add(end, stored);
        }
        Some(spans)
    }
}

/// `a` and `b`, each sorted by key, as one list sorted by key.
fn merge_sorted(a: Vec<Change>, b: Vec<Change>) -> Vec<Change> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut a, mut b) = (a.into_iter().peekable(), b.into_iter().peekable());
    while let (Some(x), Some(y)) = (a.peek(), b.peek()) {
        let next = if x.key <= y.key { a.next() } else { b.next() };
        out.extend(next);
    }
    out.extend(a);
    out.extend(b);
    out
}
