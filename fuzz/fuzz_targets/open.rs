//! Damaged bytes opened on trust ([`Graph::open`], as a canister reopens its stable memory). Its
//! contract is bytes the graph wrote itself: on others a read may panic, which this target lets
//! pass. What it looks for is worse: a hang, memory without end, or a fault.
#![no_main]

use lara_graph::Graph;
use lara_graph_fuzz::{Input, run};
use libfuzzer_sys::fuzz_target;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Once;

fuzz_target!(|input: Input| {
    static QUIET: Once = Once::new();
    // libFuzzer's hook aborts on a panic; this target lets a panic unwind and passes it.
    QUIET.call_once(|| panic::set_hook(Box::new(|_| {})));
    let _ = panic::catch_unwind(AssertUnwindSafe(|| {
        run(&input, |memory| Graph::open(memory).ok());
    }));
});
