//! What a node's label buckets look like: their forms as they grow, an inline record's packed
//! bucket and filter, mixed buckets, the target index of pages, and compaction.

use super::*;

mod bucket_forms;
mod compaction;
mod index_pages;
mod inline_record;
mod mixed;
