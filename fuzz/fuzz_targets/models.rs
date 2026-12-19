//! A graph written and read as the input says, every answer checked against a plain model of
//! what it holds: no answer may differ, and no write that fails may change anything.
#![no_main]

use lara_graph_fuzz::against_models;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|bytes: &[u8]| against_models(bytes));
