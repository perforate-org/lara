//! A graph in a canister's stable memory, kept across an upgrade.
//!
//! A canister keeps the graph in one virtual memory of a `MemoryManager` and calls the three
//! functions below from its hooks:
//!
//! ```rust,ignore
//! #[ic_cdk::init]
//! fn init() { GRAPH.set(Some(open(DefaultMemoryImpl::default()))) }
//!
//! #[ic_cdk::pre_upgrade]
//! fn pre_upgrade() { GRAPH.with_borrow_mut(|g| g.as_mut().map(before_upgrade)); }
//!
//! #[ic_cdk::post_upgrade]
//! fn post_upgrade() { GRAPH.set(Some(open(DefaultMemoryImpl::default()))) }
//! ```
//!
//! Off the IC, `DefaultMemoryImpl` is a vector in memory that its clones share, so `main` plays
//! an install, writes, an upgrade and a read after it, all in one process.
//!
//! Run with `cargo run --example canister --features ic-stable-structures`.

use ic_stable_structures::DefaultMemoryImpl;
use ic_stable_structures::memory_manager::{MemoryId, MemoryManager, VirtualMemory};
use lara_graph::low_level::LowLevelMut;
use lara_graph::{EdgeLabel, Graph, OpenError};

/// The graph's memory among the canister's virtual memories.
const GRAPH_MEMORY: MemoryId = MemoryId::new(0);

const FOLLOWS: EdgeLabel = EdgeLabel::new(0);

type Stable = VirtualMemory<DefaultMemoryImpl>;

/// The graph in `stable`, for `#[init]` and `#[post_upgrade]` alike: `Graph::init` formats an
/// empty memory and reopens one a former version of the canister wrote. A memory that holds
/// something else is refused, not overwritten.
fn open(stable: DefaultMemoryImpl) -> Result<Graph<Stable>, OpenError> {
    Graph::init(MemoryManager::init(stable).get(GRAPH_MEMORY))
}

/// For `#[pre_upgrade]`: writes the edge count back, so that the next version need not count the
/// edges at its first `edge_count`. Everything else is in stable memory already.
fn before_upgrade(graph: &mut Graph<Stable>) {
    LowLevelMut::new(graph).sync();
}

fn main() -> Result<(), Box<dyn core::error::Error>> {
    let stable = DefaultMemoryImpl::default();

    // Install, and serve some updates.
    let mut graph = open(stable.clone())?;
    let alice = graph.add_node()?;
    let bob = graph.add_node()?;
    graph.add_edge(alice, bob, FOLLOWS)?;
    before_upgrade(&mut graph);
    drop(graph);

    // The upgraded canister finds the same graph.
    let graph = open(stable)?;
    assert_eq!(graph.node_count(), 2);
    assert_eq!(graph.edge_count(), 1);
    assert!(graph.contains_edge(alice, bob, FOLLOWS));
    println!(
        "after the upgrade: {} nodes, {} edge",
        graph.node_count(),
        graph.edge_count()
    );
    Ok(())
}
