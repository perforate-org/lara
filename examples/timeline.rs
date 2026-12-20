//! Reading edges by a range of the nodes at their other end.
//!
//! A node's edges of a label are kept in ascending order of the node at the other end, and nodes
//! are numbered in the order they are added. So when posts are added as they are written, a
//! range of node ids is a span of time, and "what did this user like yesterday" reads only the
//! edges to yesterday's posts, however many the user liked before or since. Read from the back,
//! the same range gives the newest first: "the last three posts she liked" reads three edges.
//!
//! The second half builds a home timeline: the newest posts of the people a user follows.
//!
//! Run with `cargo run --example timeline`.

extern crate alloc;

use alloc::collections::BinaryHeap;
use core::cmp::Reverse;
use lara_graph::{Direction, EdgeLabel, Error, Graph, NodeId, NodeLabel};

const LIKED: EdgeLabel = EdgeLabel::new(0);
/// A rating from 1 to 5 stars.
const RATED: EdgeLabel<u8> = EdgeLabel::new(1);
/// From a user to a user they follow.
const FOLLOWS: EdgeLabel = EdgeLabel::new(2);
/// From a user to a post they wrote.
const POSTED: EdgeLabel = EdgeLabel::new(3);
/// From a user to a post of someone they follow, written there when the post was.
const TIMELINE: EdgeLabel = EdgeLabel::new(4);
/// A user with too many followers to write each new post to all their timelines.
const CELEBRITY: NodeLabel = NodeLabel::new(0);

/// How many followers a user may have and still have each post written to their timelines.
/// Small here to show both ways; thousands in a real service.
const FAN_OUT_MOST: u32 = 3;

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

    // The three posts Alice liked last, newest first: read from the back, only three edges.
    let last: Vec<usize> = graph
        .edges_in_range(alice, LIKED, Direction::Outgoing, ..)
        .rev()
        .take(3)
        .map(|(post, ())| post.index())
        .collect();
    println!("Alice's last three likes: {last:?}");
    assert_eq!(last, [30, 27, 24]);

    home_timeline()
}

/// A home timeline: the newest posts of the people a user follows, a page at a time.
///
/// A post is written to each follower's timeline when it is posted ("fan-out on write"), so
/// reading a timeline reads one node's edges from the back. A user with many followers would
/// make each post cost a write per follower, so their posts are only kept on their own node,
/// and each follower reads them when reading the timeline ("fan-out on read"), merging them in.
fn home_timeline() -> Result<(), Error> {
    let mut graph = Graph::new();
    let carol = graph.add_node()?;
    let star = graph.add_node()?;
    let friends = nodes(&graph.add_nodes(2)?);
    let fans = nodes(&graph.add_nodes(4)?);
    let followed: Vec<NodeId> = friends.iter().copied().chain([star]).collect();
    for &user in &followed {
        graph.add_edge(carol, user, FOLLOWS)?;
    }
    for &fan in &fans {
        graph.add_edge(fan, star, FOLLOWS)?;
    }
    let mut posts = Vec::new();
    for round in 0..4 {
        for &user in &followed {
            if round % 2 == 0 || user == star {
                posts.push((post(&mut graph, user)?, user));
            }
        }
    }

    // Carol's first page of three, then the next from where it ended.
    let first = page(&graph, carol, NodeId::new(u32::MAX), 3)?;
    let next = page(&graph, carol, first.last().copied().unwrap_or(carol), 3)?;
    println!("Carol's timeline: {:?}, then {:?}", ids(&first), ids(&next));
    let newest: Vec<NodeId> = posts.iter().rev().take(6).map(|&(p, _)| p).collect();
    assert_eq!([first, next].concat(), newest);
    Ok(())
}

/// Adds a post by `author`: to the timeline of each of their followers, unless they have too
/// many, in which case they are marked a celebrity for good, so that their followers always
/// read their posts, those written before too.
fn post(graph: &mut Graph, author: NodeId) -> Result<NodeId, Error> {
    let post = graph.add_node()?;
    graph.add_edge(author, post, POSTED)?;
    if graph.has_node_label(author, CELEBRITY)?
        || graph.degree(author, FOLLOWS, Direction::Incoming) > FAN_OUT_MOST
    {
        graph.add_node_label(author, CELEBRITY)?;
        return Ok(post);
    }
    // `LowLevelMut::add_edges` writes many at once.
    for follower in graph.neighbors_directed(author, FOLLOWS, Direction::Incoming) {
        graph.add_edge(follower, post, TIMELINE)?;
    }
    Ok(post)
}

/// Up to `most` posts for `user`'s timeline written before `before`, newest first: their own
/// timeline's edges and each celebrity's posts they follow, each read from the back and merged
/// a post at a time. A post that reached the timeline before its author became a celebrity
/// comes from both, and is kept once.
fn page(graph: &Graph, user: NodeId, before: NodeId, most: usize) -> Result<Vec<NodeId>, Error> {
    let mut streams = vec![
        graph
            .edges_in_range(user, TIMELINE, Direction::Outgoing, ..before)
            .rev(),
    ];
    for followed in graph.neighbors(user, FOLLOWS) {
        if graph.has_node_label(followed, CELEBRITY)? {
            streams.push(
                graph
                    .edges_in_range(followed, POSTED, Direction::Outgoing, ..before)
                    .rev(),
            );
        }
    }
    Ok(merged(streams, most))
}

/// Up to `most` posts of `streams`, each newest first, merged newest first, each post once.
fn merged(mut streams: Vec<impl Iterator<Item = (NodeId, ())>>, most: usize) -> Vec<NodeId> {
    let mut heads: BinaryHeap<(NodeId, Reverse<usize>)> = BinaryHeap::new();
    for (i, stream) in streams.iter_mut().enumerate() {
        if let Some((post, ())) = stream.next() {
            heads.push((post, Reverse(i)));
        }
    }
    let mut out: Vec<NodeId> = Vec::new();
    while out.len() < most {
        let Some((post, Reverse(i))) = heads.pop() else {
            break;
        };
        if out.last() != Some(&post) {
            out.push(post);
        }
        if let Some((next, ())) = streams.get_mut(i).and_then(Iterator::next) {
            heads.push((next, Reverse(i)));
        }
    }
    out
}

/// The nodes `range` holds.
fn nodes(range: &core::ops::Range<NodeId>) -> Vec<NodeId> {
    (range.start.index()..range.end.index()).map(node).collect()
}

/// The node with index `i`.
fn node(i: usize) -> NodeId {
    NodeId::new(u32::try_from(i).unwrap_or(u32::MAX))
}

fn ids(nodes: &[NodeId]) -> Vec<usize> {
    nodes.iter().map(|n| n.index()).collect()
}
