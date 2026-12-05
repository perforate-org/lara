//! Per-node structures over the bucket layer: the nodes memory and each node's record, its label
//! bucket list, its labels and each label's nodes, and its values in node columns.

pub(crate) mod columns;
pub(crate) mod label_bucket_list;
pub(crate) mod labels;
pub(crate) mod layout;
pub(crate) mod record;
pub(crate) mod store;
