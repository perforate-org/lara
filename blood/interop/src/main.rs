//! The twin of `../../src/tool.blood`, on the Rust crate: `dump` and `churn` do and print the same.
#![allow(clippy::unwrap_used)]

mod churn;
mod dice;
mod dump;

use churn::churn;
use dump::dump;
use lara_graph::{Graph, NodeId};

const PROPERTIES: [(u16, u8); 8] = [
    (0, 8),
    (1, 8),
    (2, 3),
    (3, 16),
    (4, 32),
    (7, 1),
    (300, 17),
    (900, 1),
];
const NODE_LABELS: [u16; 8] = [0, 1, 63, 64, 90, 127, 4000, 65535];

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["dump", file] => dump(&Graph::load(file).unwrap()),
        ["churn", file, out, seed, steps] => {
            let mut graph = if file == "-" {
                Graph::new()
            } else {
                Graph::load(file).unwrap()
            };
            churn(&mut graph, seed.parse().unwrap(), steps.parse().unwrap());
            graph.save(out).unwrap();
        }
        _ => panic!("usage: lara-interop dump FILE | churn FILE OUT SEED STEPS"),
    }
}

fn node(id: u64) -> NodeId {
    NodeId::from(u32::try_from(id).unwrap())
}
