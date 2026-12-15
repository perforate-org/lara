# lara-graph

LARA (Labeled Adjacency Range Array) is a labeled multigraph store on paged memory. It runs on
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

Because a bucket is sorted, a node's edges to a range of nodes are read as a range: from the
range's first node to its last, passing over a hub's leaves below the range by their fences and
reading none above it. Every edge is kept at both ends, so a node's in-edges read as fast as its
out-edges. Edges are directed or undirected, carry an `EdgeLabel` and, if the label has a value
type, a fixed-width value. Parallel edges are a multiset. Nodes carry any set of `NodeLabel`s, each label lists
its nodes, and a `Property` keeps a value of up to 8 bytes per node, read by node or by range.

The store, the buckets and the graph's operations are checked by Verus; see
[What is proved](#what-is-proved).

## Use

```rust
use lara_graph::{Direction, EdgeLabel, Graph};

const FOLLOWS: EdgeLabel = EdgeLabel::new(0);
const ROAD: EdgeLabel<u32> = EdgeLabel::new(1);

let mut graph = Graph::new();
let alice = graph.add_node()?;
let bob = graph.add_node()?;
graph.add_edge(alice, bob, FOLLOWS)?;
graph.add_edge_with_value(alice, bob, ROAD, 120)?;

assert_eq!(graph.neighbors(alice, FOLLOWS).iter().collect::<Vec<_>>(), [bob]);
let incoming = graph.neighbors_directed(bob, FOLLOWS, Direction::Incoming);
assert_eq!(incoming.iter().collect::<Vec<_>>(), [alice]);
assert_eq!(graph.edge_value(alice, bob, ROAD)?, Some(120));
assert_eq!(graph.neighbors_in_range(alice, FOLLOWS, Direction::Outgoing, bob..), [bob]);
assert_eq!(graph.remove_edges_between(alice, bob, FOLLOWS), 1);
```

Nodes carry labels and properties of a type:

```rust
use lara_graph::{Graph, NodeLabel, Property};

const PERSON: NodeLabel = NodeLabel::new(0);
const AGE: Property<u32> = Property::new(0);

let mut graph = Graph::new();
let alice = graph.add_node()?;
graph.add_node_label(alice, PERSON)?;
graph.set_property(alice, AGE, 31)?;

assert_eq!(graph.nodes_with_label(PERSON).collect::<Vec<_>>(), [alice]);
assert_eq!(graph.property(alice, AGE)?, Some(31));
assert_eq!(graph.nodes_in_range(AGE, 20..=40).collect::<Vec<_>>(), [(alice, 31)]);
```

Edges are named as petgraph names them: `add_edge(a, b, label)`, `contains_edge(a, b, label)`,
`neighbors_directed(a, label, direction)`. `sorted_neighbors`, `common_neighbors` and
`contains_edge` answer by searching the sorted buckets, and `neighbors_in_range` and
`edges_in_range` read only the edges to a range of nodes. With the `petgraph` feature, a label's
edges are a petgraph graph for its algorithms.

The crate root is the graph. Two modules hold the rest:

- `memory`: the `Memory` trait and the memories a graph runs on (`HeapMemory`, `FileMemory`,
  `MmapMemory`);
- `low_level`: the store's own calls, reached by `LowLevel::new(&graph)` and
  `LowLevelMut::new(&mut graph)`: closures over each neighbour without collecting them (`visit`,
  `visit_ascending` to page through a hub from any node on, `neighbors_each` for many nodes in
  one call), edge and property values as bytes, batches with values, and deleting a node step by
  step.

With the `std` feature (on by default), `save` writes a heap graph to a file as a snapshot that
a crash leaves old or new, never torn, and `load` reads it back. `open_file` instead reads and
writes a file in place, which is not crash-safe; the `mmap` feature adds
`memory::MmapMemory`.

A heap graph is `Clone`: `graph.clone()` copies its memory and opens the copy, which shares
nothing with the graph.

## Use in a canister

Enable the `ic-stable-structures` feature and open the graph with `init` on a memory from a
`MemoryManager`. `init` formats an empty memory and reopens a graph written before an upgrade,
so one call serves `#[init]` and `#[post_upgrade]`; a memory that holds something else is refused,
not overwritten. Call `LowLevelMut::new(&mut graph).sync()` in `#[pre_upgrade]` so that the next
`edge_count` need not count.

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

The costs in `benches/ic/canbench_results.yml` are measured with
`codegen-units = 1` in the release profile, as a canister's wasm is often built. With the default
of sixteen, how rustc splits the crate follows its symbol hashes, and the split decides what is
inlined: costs then move by a few percent with unrelated code, or with where the build runs.

## Writes in bulk

Single operations return `Result<_, Error>` and change nothing when they fail.
`extend_with_edges` takes `(a, b, label)` tuples and returns `Result<_, BatchError>`, whose error
carries the failing index. `Graph::from_edges` builds a new graph's buckets in one pass, much
faster than adding the same edges one by one. Batches of edges with values are in `low_level`.

## Deleting nodes

`remove_node` deletes a node and its edges. For a node too large to delete in one call,
`LowLevelMut::begin_delete` marks it (it takes no new edges) and `LowLevelMut::delete_step`
removes a bounded number of its edges per call until it is deleted.

## What is proved

Verus (`just verus`) checks the following, trusting only that the memory keeps the `Memory`
trait's contract:

- the store and its allocator hand out each byte once, and every node's buckets, in each of
  their forms, stay well formed and apart;
- the out-buckets hold the same multiset of edges as the in-buckets, and every write changes that
  multiset as it says;
- every read hands out exactly a node's edges of a label, in order;
- `bulk_load` puts its edges in order and keeps every one;
- values are spelled into bytes that sort as the values do (integers, floats in `total_cmp`
  order, `bool`).

Kani (`just kani`) checks that decoding a bucket's head and checking a store's header are total.

Outside the proofs, by design:

- The memories themselves (heap, file, mapped file, stable memory), `save` and `load`: they keep
  the contract on the word of the platform under them. Tests cover them.
- What a memory holds when it is opened. `Graph::open`, `Graph::load` and `Graph::init` take a
  memory this crate wrote and nothing has changed since; they check its header, cheaply, so
  that a memory holding something else is refused, but not every structure in it. Do not open
  bytes from an untrusted source.
- Thin layers over the proved operations: the typed values and properties, the petgraph views,
  read buffers and error messages. Types and tests cover them.

## Where things are written down

The code is the one source of truth. Each module's documentation (`cargo doc
--document-private-items`) draws its persistent layout and gives the reasons for its choices; the
measured instruction counts of every operation are in
[`benches/ic/canbench_results.yml`](benches/ic/canbench_results.yml).
How it compares with other graph libraries and with dynamic graph structures from the literature,
wins and losses both, is in [`docs/benchmarks.md`](docs/benchmarks.md), measured by the code in
[`benches/`](benches/README.md).

## Repository

```text
crates/lara-graph/        the crate
benches/ic/               canbench instruction counts on the IC
benches/compare/          against other Rust graph libraries
benches/research/         against dynamic graph structures from the literature (C++)
docs/benchmarks.md        the comparisons' latest results
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT)
at your option.
