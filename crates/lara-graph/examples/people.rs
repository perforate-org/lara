//! A small social graph: people with ages, who follows whom, and the people two people both
//! follow.
//!
//! Run with `cargo run --example people`.

use lara_graph::{Direction, EdgeLabel, Error, Graph, NodeLabel, Property};

const PERSON: NodeLabel = NodeLabel::new(0);
const AGE: Property<u32> = Property::new(0);
const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
const SINCE: EdgeLabel<u16> = EdgeLabel::new(1);

fn main() -> Result<(), Error> {
    let mut graph = Graph::new();
    let mut people = Vec::new();
    for (name, age) in [("ada", 36), ("bo", 22), ("cy", 29), ("di", 41)] {
        let v = graph.add_node()?;
        graph.add_node_label(v, PERSON)?;
        graph.set_property(v, AGE, age)?;
        people.push((name, v));
    }
    let [(_, ada), (_, bo), (_, cy), (_, di)] = people[..] else {
        unreachable!("four people were added");
    };

    graph.add_edge(ada, cy, FOLLOWS)?;
    graph.add_edge(ada, di, FOLLOWS)?;
    graph.add_edge(bo, cy, FOLLOWS)?;
    graph.add_edge(bo, di, FOLLOWS)?;
    graph.add_edge_with_value(ada, bo, SINCE, 2019)?;

    let name = |v| {
        people
            .iter()
            .find(|(_, w)| *w == v)
            .map_or("?", |(n, _)| *n)
    };

    println!("{} people", graph.nodes_with_label(PERSON).count());
    for (v, age) in graph.nodes_in_range(AGE, 25..=40) {
        println!("{} is {age}", name(v));
    }
    for v in graph.neighbors_directed(di, FOLLOWS, Direction::Incoming) {
        println!("{} follows di", name(v));
    }
    for v in graph.common_neighbors(ada, bo, FOLLOWS, Direction::Outgoing) {
        println!("ada and bo both follow {}", name(v));
    }
    if let Some(year) = graph.edge_value(ada, bo, SINCE)? {
        println!("ada has known bo since {year}");
    }
    Ok(())
}
