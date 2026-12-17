//! Damaged bytes opened checked through: whatever opens is a right graph, so no read or write of
//! it panics, overflows or hangs.
#![no_main]

use lara_graph::Graph;
use lara_graph_fuzz::{Input, run};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|input: Input| run(&input, |memory| Graph::open_checked(memory).ok()));
