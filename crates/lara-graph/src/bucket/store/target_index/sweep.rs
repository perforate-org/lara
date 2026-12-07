//! A sweep of a hub's young index part into its tree, a few keys every few appends.

use super::{Batch, Work};
use crate::bucket::LabelBucket;
use crate::bucket::reserved;
use crate::bucket::store::{BucketReads, BucketStore};
use crate::bucket::target_index::young;
use crate::bucket::target_index::{self, BLOCK, Root};
use crate::id::Position;
use crate::store::corrupt::corrupt;
use crate::store::memory::Memory;

/// Appends between a sweep's steps: a step every few appends, of some keys each, rather than
/// many keys once a block, keeps any one insert's share of a sweep small. Against 32 keys every
/// 4 appends, power-law inserts cost 6 % fewer instructions (re-coding a tree leaf costs much
/// the same for few keys as for many) at a like 99.99th percentile.
const STEP_EVERY: u32 = 16;
/// Keys a sweep step moves: `BLOCK / STEP_EVERY` steps a block move 1024, several times the
/// block's own keys, so that a sweep ends well before the young part doubles.
pub(super) const STEP_KEYS: usize = 128;

impl<M: Memory> BucketStore<'_, M> {
    /// Moves a sweep step's keys from `young` into the tree, as `plan` planned them: the tree's
    /// root after. Within reserved memory.
    pub(super) fn take_step(
        &mut self,
        young: young::Young,
        step: &young::Step,
        plan: target_index::Plan,
    ) -> Root {
        let Some(root) = reserved(target_index::commit(self.store, plan)) else {
            corrupt("a sweep step that emptied the tree");
        };
        young::swept(self.store, young, step);
        root
    }
}

impl<M: Memory> BucketReads<'_, M> {
    /// The sweep step an append at `next`, within a block, takes: every [`STEP_EVERY`] appends
    /// while a sweep is under way.
    pub(super) fn step_within(&self, bucket: &LabelBucket, next: u32) -> Option<Batch> {
        if !(next + 1).is_multiple_of(STEP_EVERY) {
            return None;
        }
        let (Some(end), Some(root), Some(young)) =
            (bucket.indexed(), bucket.index.tree(), bucket.index.young())
        else {
            return None;
        };
        let view = self.store.pages();
        let step = young::step(
            &view,
            young,
            (end / BLOCK, young::Moment::Within),
            STEP_KEYS,
        )?;
        let plan = target_index::plan(&view, Some(root), step.changes());
        Some(Batch {
            work: alloc::boxed::Box::new(Work::Step(step, plan)),
            at: Position::new(next),
        })
    }
}
