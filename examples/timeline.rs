//! Reading edges by a range of the nodes at their other end.
//!
//! A node's edges of a label are kept in ascending order of the node at the other end, and nodes
//! are numbered in the order they are added. So when posts are added as they are written, a
//! range of node ids is a span of time, and "what did this user like yesterday" reads only the
//! edges to yesterday's posts, however many the user liked before or since.
//!
//! Run with `cargo run --example timeline`.

use lara_graph::{Direction, EdgeLabel, Error, Graph, NodeId};

const LIKED: EdgeLabel = EdgeLabel::new(0);
/// A rating from 1 to 5 stars.
const RATED: EdgeLabel<u8> = EdgeLabel::new(1);

fn main() -> Result<(), Error> {
    let mut graph = Graph::new();
    let alice = graph.add_node()?;
    let bob = graph.add_node()?;

    // Three days of posts, ten a day; each day's posts are a range of node ids.
    let monday = graph.add_nodes(10)?;
    let tuesday = graph.add_nodes(10)?;
    let wednesday = graph.add_nodes(10)?;

    // Alice likes every third post and rates every fourth; Bob likes the rest.
    for post in (monday.start.index()..wednesday.end.index()).map(node) {
        if post.index() % 3 == 0 {
            graph.add_edge(alice, post, LIKED)?;
        } else {
            graph.add_edge(bob, post, LIKED)?;
        }
        if post.index() % 4 == 0 {
            let stars = u8::try_from(post.index() % 5 + 1).unwrap_or(5);
            graph.add_edge_with_value(alice, post, RATED, stars)?;
        }
    }

    // What Alice liked on Tuesday: only the edges to Tuesday's posts are read.
    let liked = graph.neighbors_in_range(alice, LIKED, Direction::Outgoing, tuesday.clone());
    println!("on Tuesday Alice liked posts {:?}", ids(&liked));

    // Her ratings since Tuesday, with their values.
    for (post, stars) in graph.edges_in_range(alice, RATED, Direction::Outgoing, tuesday.start..) {
        println!("since Tuesday Alice rated post {} {stars}/5", post.index());
    }

    // The same works from the other end: who liked Monday's posts, read post by post.
    let fans: usize = (monday.start.index()..monday.end.index())
        .map(|post| graph.degree(node(post), LIKED, Direction::Incoming))
        .map(|likes| usize::try_from(likes).unwrap_or(usize::MAX))
        .sum();
    println!("Monday's posts got {fans} likes");
    assert_eq!(ids(&liked), [12, 15, 18, 21]);
    Ok(())
}

/// The node with index `i`.
fn node(i: usize) -> NodeId {
    NodeId::new(u32::try_from(i).unwrap_or(u32::MAX))
}

fn ids(nodes: &[NodeId]) -> Vec<usize> {
    nodes.iter().map(|n| n.index()).collect()
}
