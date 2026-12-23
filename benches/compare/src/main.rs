//! lara-graph against other Rust graph libraries, one library and one graph per process, so
//! that each starts from a fresh heap and its memory is measured alone.
//!
//! ```text
//! lara-graph-compare ops     <library> <graph> [nodes] [edges]   build one by one, read, remove
//! lara-graph-compare bulk    <library> <graph> [nodes] [edges]   build from the whole edge list
//! lara-graph-compare latency <library> <graph> [nodes] [edges]   time every insert
//! lara-graph-compare undirected <edges.bin> [weighted]           the research driver (../research)
//! lara-graph-compare threads    <edges.bin> [weighted]           its reads over several threads
//! ```
//!
//! `run.sh` runs the whole comparison and `table.py` turns its output into tables.

mod graphs;
mod libs;
mod measure;
mod reads;
mod research;

use graphs::{Shape, Workload};
use libs::Library;

/// What a run does.
#[derive(Clone, Copy)]
enum Mode {
    Ops,
    Bulk,
    Latency,
}

fn usage() -> ! {
    eprintln!(
        "usage: lara-graph-compare (ops|bulk|latency) <library> <graph> [nodes] [edges]\n       \
         lara-graph-compare (undirected|threads) <edges.bin> [weighted]\n\
         libraries: {}\ngraphs: {}",
        Library::NAMES.join(", "),
        Shape::NAMES.join(", ")
    );
    std::process::exit(2)
}

fn count<T: std::str::FromStr>(arg: Option<&String>, default: T) -> T {
    arg.map_or(Some(default), |s| s.parse().ok())
        .unwrap_or_else(|| usage())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mode = match args.first().map(String::as_str) {
        Some("ops") => Mode::Ops,
        Some("bulk") => Mode::Bulk,
        Some("latency") => Mode::Latency,
        Some(command @ ("undirected" | "threads")) => {
            let path = args.get(1).unwrap_or_else(|| usage());
            let measure = if command == "threads" {
                research::Measure::Threads
            } else {
                research::Measure::Alone
            };
            return match args.get(2).map(String::as_str) {
                None => research::run::<()>(path, measure),
                Some("weighted") => research::run::<f32>(path, measure),
                Some(_) => usage(),
            };
        }
        _ => usage(),
    };
    let library = args
        .get(1)
        .and_then(|s| Library::parse(s))
        .unwrap_or_else(|| usage());
    let shape = args
        .get(2)
        .and_then(|s| Shape::parse(s))
        .unwrap_or_else(|| usage());
    let nodes = count(args.get(3), 1_000_000u32);
    let edges = count(args.get(4), 10_000_000usize);
    let workload = Workload::new(shape, nodes, edges);
    println!(
        "== {} {}: {nodes} nodes, {} edges, {} ==",
        args.first().map_or("", String::as_str),
        library.name(),
        workload.edges.len(),
        shape.name()
    );
    match mode {
        Mode::Ops => library.ops(&workload),
        Mode::Bulk => library.bulk(&workload),
        Mode::Latency => library.latency(&workload),
    }
}
