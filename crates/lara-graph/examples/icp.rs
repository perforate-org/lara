//! A canister that keeps a graph in stable memory across upgrades.
//!
//! The graph lives in one virtual memory of a `MemoryManager` and opens at its first use:
//! `Graph::init` formats that memory on the first install and reopens the graph a former version
//! wrote after an upgrade. `#[pre_upgrade]` writes the edge count back.
//!
//! Build the wasm with
//! `cargo build --release --example icp --features ic-stable-structures --target wasm32-unknown-unknown`.

use core::cell::RefCell;

use ic_stable_structures::DefaultMemoryImpl;
use ic_stable_structures::memory_manager::{MemoryId, MemoryManager, VirtualMemory};
use lara_graph::low_level::LowLevelMut;
use lara_graph::{EdgeLabel, Graph, NodeId};

/// The graph's memory among the canister's virtual memories.
const GRAPH_MEMORY: MemoryId = MemoryId::new(0);

const FOLLOWS: EdgeLabel = EdgeLabel::new(0);

thread_local! {
    static MEMORY_MANAGER: RefCell<MemoryManager<DefaultMemoryImpl>> =
        RefCell::new(MemoryManager::init(DefaultMemoryImpl::default()));

    // A memory that holds something other than a graph is refused, not overwritten: the canister
    // traps rather than lose it.
    static GRAPH: RefCell<Graph<VirtualMemory<DefaultMemoryImpl>>> = RefCell::new(
        match Graph::init(MEMORY_MANAGER.with_borrow(|m| m.get(GRAPH_MEMORY))) {
            Ok(graph) => graph,
            Err(error) => ic_cdk::trap(error.to_string()),
        },
    );
}

#[ic_cdk::pre_upgrade]
fn pre_upgrade() {
    // Everything else is in stable memory already; without this the next version counts the
    // edges once, at its first `edge_count`.
    GRAPH.with_borrow_mut(|graph| LowLevelMut::new(graph).sync());
}

// The graph opens at its first use without this hook. Opening it here instead makes an upgrade
// whose memory the graph refuses fail, and roll back, rather than trap on every call after it.
#[ic_cdk::post_upgrade]
fn post_upgrade() {
    GRAPH.with(|_| ());
}

/// Adds a user and returns its id.
#[ic_cdk::update]
fn add_user() -> u32 {
    GRAPH.with_borrow_mut(|graph| match graph.add_node() {
        Ok(user) => number(user),
        Err(error) => ic_cdk::trap(error.to_string()),
    })
}

/// Records that `user` follows `target`.
#[ic_cdk::update]
fn follow(user: u32, target: u32) {
    GRAPH.with_borrow_mut(|graph| {
        if let Err(error) = graph.add_edge(NodeId::new(user), NodeId::new(target), FOLLOWS) {
            ic_cdk::trap(error.to_string());
        }
    });
}

/// The users `user` follows, in ascending order of id.
#[ic_cdk::query]
fn following(user: u32) -> Vec<u32> {
    GRAPH.with_borrow(|graph| {
        graph
            .neighbors(NodeId::new(user), FOLLOWS)
            .iter()
            .map(number)
            .collect()
    })
}

/// A node's id as the `u32` the interface uses; node ids are below 2^32 - 1.
fn number(node: NodeId) -> u32 {
    u32::try_from(node.index()).unwrap_or_else(|_| ic_cdk::trap("a node id past u32"))
}
