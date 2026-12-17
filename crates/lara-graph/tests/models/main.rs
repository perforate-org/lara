//! The graph against models of what it holds: random writes, the reads of a node's edges by a
//! range or in ascending order of the other end, and the lower layer's every read and write.

mod ascending;
mod draws;
mod low_level;
mod model;
mod ranges;
