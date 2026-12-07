//! Making the plans of a parallel load's target indexes beforehand, on several threads: they
//! read nothing, and in a graph of hubs they are much of building the buckets.

use super::halves::Half;
use crate::bucket::store::{has_index, index_plan};
use crate::bucket::target_index::Plan;
use alloc::vec::Vec;
use core::num::NonZeroUsize;

/// The plan of each bucket's index in `runs`, in the order a load builds them, made on `threads`
/// threads.
pub(super) fn index_plans(runs: &[Vec<Half>], threads: NonZeroUsize) -> Vec<Plan> {
    let per_thread = runs.len().div_ceil(threads.get()).max(1);
    let mut found: Vec<Vec<&[Half]>> = runs.chunks(per_thread).map(|_| Vec::new()).collect();
    std::thread::scope(|scope| {
        for (group, part) in runs.chunks(per_thread).zip(&mut found) {
            scope.spawn(move || part.extend(group.iter().flat_map(|run| indexed_buckets(run))));
        }
    });
    let buckets = found.concat();
    let groups = balanced(&buckets, threads);
    let mut plans: Vec<Vec<Plan>> = groups.iter().map(|_| Vec::new()).collect();
    std::thread::scope(|scope| {
        for (group, part) in groups.into_iter().zip(&mut plans) {
            scope.spawn(move || part.extend(group.iter().filter_map(|bucket| index_plan(bucket))));
        }
    });
    plans.into_iter().flatten().collect()
}

/// The buckets of `run` that have an index, in order.
fn indexed_buckets(run: &[Half]) -> impl Iterator<Item = &[Half]> {
    run.chunk_by(|a, b| a.node == b.node)
        .flat_map(|node| node.chunk_by(|a, b| a.key == b.key))
        .filter(|bucket| has_index(bucket))
}

/// `buckets` in at most `threads` runs of about as many halves each, in order.
fn balanced<'h>(buckets: &'h [&'h [Half]], threads: NonZeroUsize) -> Vec<&'h [&'h [Half]]> {
    let total: usize = buckets.iter().map(|bucket| bucket.len()).sum();
    let share = total.div_ceil(threads.get()).max(1);
    let mut groups = Vec::with_capacity(threads.get());
    let (mut start, mut halves) = (0, 0);
    for (index, bucket) in buckets.iter().enumerate() {
        halves += bucket.len();
        if halves >= share {
            groups.push(buckets.get(start..=index).unwrap_or_default());
            (start, halves) = (index + 1, 0);
        }
    }
    groups.push(buckets.get(start..).unwrap_or_default());
    groups
}
