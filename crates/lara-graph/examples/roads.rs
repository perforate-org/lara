//! Shortest roads with petgraph's Dijkstra over a view of one label's edges.
//!
//! Run with `cargo run --example roads --features petgraph`.

use lara_graph::petgraph::View;
use lara_graph::{EdgeLabel, Error, Graph};
use petgraph::algo::dijkstra;
use petgraph::visit::EdgeRef;

const ROAD: EdgeLabel<u32> = EdgeLabel::new(0);

fn main() -> Result<(), Error> {
    let mut graph = Graph::new();
    let towns = graph.add_nodes(4)?;
    let [a, b, c, d] = [0_u32, 1, 2, 3].map(|i| {
        let first = u32::try_from(towns.start.index()).unwrap_or_default();
        (first + i).into()
    });
    for (from, to, km) in [(a, b, 7), (b, c, 4), (a, c, 15), (c, d, 2), (b, d, 9)] {
        graph.add_undirected_edge_with_value(from, to, ROAD, km)?;
    }
    let far = dijkstra(View::undirected_valued(&graph, ROAD), a, None, |e| {
        *e.weight()
    });
    for town in [b, c, d] {
        if let Some(km) = far.get(&town) {
            println!("town {} is {km} km away", town.index());
        }
    }
    Ok(())
}
