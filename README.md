# lara-graph

LARA (Labeled Adjacency Rooted Array) is a labeled multigraph store on paged memory. It runs on
any memory that reads, writes and grows by 64 KiB pages: the heap by default, a file, a mapped
file, or Internet Computer stable memory beside
[ic-stable-structures](https://crates.io/crates/ic-stable-structures). The core is `no_std` +
`alloc`.

Each node's edges of one label and direction are a bucket kept in ascending order of the other
end:

- up to 20 bytes of targets and values sit in the bucket's head, inside the node's 32-byte
  record;
- up to 512 edges are a sorted array in one extent;
- a hub's edges are 4 KiB leaves under a directory of fences, each leaf a sorted part and a
  short unsorted tail, so that an insert touches one leaf.

Every edge is kept at both ends, so a node's in-edges read as fast as its out-edges. Edges are
directed or undirected, carry a `Label` and, if the label declares a width, a fixed-width value.
Parallel edges are a multiset. Nodes carry any set of `NodeLabel`s, each label lists its nodes,
and a `Column` keeps a fixed-width value per node.

The store, the buckets and the graph's operations are checked by Verus (`just verus`): every
node's buckets stay well formed and apart, the out-buckets hold the same multiset of edges as the
in-buckets, every write changes that multiset as it says, and every read hands out exactly a
node's edges of a label. The proofs trust only the memory to keep the `Memory` trait's contract.

## Use

```rust
use lara_graph::{Direction, Graph, Label};

const FOLLOWS: Label = Label::new(0);

let mut graph = Graph::new();
let alice = graph.add_node()?;
let bob = graph.add_node()?;
graph.add_edge(alice, FOLLOWS, bob)?;

assert_eq!(graph.neighbors(alice, FOLLOWS, Direction::Out).iter().collect::<Vec<_>>(), [bob]);
assert_eq!(graph.neighbors(bob, FOLLOWS, Direction::In).iter().collect::<Vec<_>>(), [alice]);
assert_eq!(graph.remove_edges_between(alice, FOLLOWS, bob), 1);
```

`visit` calls a closure with each neighbour in storage order without collecting them,
`visit_ascending` hands them out in ascending order from any node on (to page through a hub),
`neighbors_each` reads many nodes' neighbours in one call, and `sorted_neighbors`,
`common_neighbors`, `edges_between` and `contains_edge` answer by searching the sorted buckets.
With the `petgraph` feature, a label's edges are a petgraph graph for its algorithms.

With the `std` feature (on by default), `save` writes a heap graph to a file as a snapshot that
a crash leaves old or new, never torn, and `load` reads it back. `open_file` instead reads and
writes a file in place, which is not crash-safe; the `mmap` feature adds `MmapMemory`.

## Use in a canister

Enable the `ic-stable-structures` feature and open the graph with `init` on a memory from a
`MemoryManager`. `init` formats an empty memory and reopens a graph written before an upgrade,
so one call serves `#[init]` and `#[post_upgrade]`; a memory that holds something else is refused,
not overwritten. Call `sync` in `#[pre_upgrade]` so that the next `edge_count` need not count.

```rust,ignore
use std::cell::RefCell;

use ic_stable_structures::memory_manager::{MemoryId, MemoryManager, VirtualMemory};
use ic_stable_structures::DefaultMemoryImpl;
use lara_graph::Graph;

thread_local! {
    static MEMORY_MANAGER: RefCell<MemoryManager<DefaultMemoryImpl>> =
        RefCell::new(MemoryManager::init(DefaultMemoryImpl::default()));

    static GRAPH: RefCell<Graph<VirtualMemory<DefaultMemoryImpl>>> = RefCell::new(
        Graph::init(MEMORY_MANAGER.with(|m| m.borrow().get(MemoryId::new(0)))).unwrap(),
    );
}
```

The costs in `crates/lara-graph-bench/canbench_results.yml` are measured with
`codegen-units = 1` in the release profile, as a canister's wasm is often built. With the default
of sixteen, how rustc splits the crate follows its symbol hashes, and the split decides what is
inlined: costs then move by a few percent with unrelated code, or with where the build runs.

## Writes in bulk

Single operations return `Result<_, Error>` and change nothing when they fail. `add_edges` takes
a slice and returns `Result<_, BatchError>`, whose error carries the failing index. For an empty
graph, `bulk_load` builds every bucket in one pass, much faster than adding the same edges one
by one.

## Deleting nodes

`remove_node` deletes a node and its edges. For a node too large to delete in one call,
`begin_delete` marks it (it takes no new edges) and `delete_step` removes a bounded number of its
edges per call until it is deleted.

## Where things are written down

The code is the one source of truth. Each module's documentation (`cargo doc
--document-private-items`) draws its persistent layout and gives the reasons for its choices; the
measured instruction counts of every operation are in
[`crates/lara-graph-bench/canbench_results.yml`](crates/lara-graph-bench/canbench_results.yml).

## Repository

```text
crates/lara-graph/        the crate
crates/lara-graph-bench/  canbench instruction counts on the IC
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT)
at your option.
