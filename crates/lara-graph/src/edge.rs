//! Edges over their two halves: pairing one half with the other by rank, and the label width table
//! that says how wide each label's values are. Over the bucket layer (`crate::bucket`), whose
//! store holds each half's bucket; beside the node layer.

mod halves;
mod widths;

pub(crate) use halves::{first_half_to, other_half, remove_pair};
pub(crate) use widths::Widths;
