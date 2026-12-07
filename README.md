# lara-graph

LARA (Labeled Adjacency Rooted Array) is a labeled multigraph store on paged memory. It runs
on any memory that reads, writes and grows by 64 KiB pages; its first target is Internet Computer
stable memory, beside [ic-stable-structures](https://crates.io/crates/ic-stable-structures). It
keeps two promises, in this order:

1. **CSR-speed scans.** A node's edges with one label and direction are read as contiguous slots:
   a node read, a label bucket list read and one data read.
2. **Bounded updates.** An insert or removal copies at most one run below a page or one page of
   index entries, however large the node. Building a hub's target index, once, takes a bounded
   step too: it covers at most 8192 edges. Keeping that index sorted is spread over inserts:
   every 16th insert into a hub moves at most 128 keys into its tree, and every 128th adds one block of
   128 keys, so no insert pays for the hub's whole index. Bounded is not free of tails: on 1M
   nodes and 10M edges the slowest insert took about 0.4 ms whatever the hub's degree, and one
   insert in 10,000 took 27-43 us or more.

Edges are directed or undirected, carry an `EdgeLabel` and, if the label declares a width, a
fixed-width value. Positions are stable: removing an edge leaves a hole that a later insert may
fill, and only an explicit `compact` moves edges. Hubs keep a target index, so pairing an edge's
two halves and refilling holes do not scan them: a bucket of 8192 edges or more builds one as it
grows, and a smaller paged one (over 1024) once removals have scanned it 32 times, about what
building costs, so that hubs only ever added to, or rarely removed from, skip the cost. Nodes
carry any set of `NodeLabel`s, and each label lists its nodes. The crate is `no_std` + `alloc`.

## Use in a canister

Enable the `ic-stable-structures` feature, give the graph four memories from a `MemoryManager`,
and open it with `init`, as ic-stable-structures' own structures are opened. `init` formats empty
memories and reopens a graph written before an upgrade, so one call serves `#[init]` and
`#[post_upgrade]`.

```rust
use std::cell::RefCell;

use ic_stable_structures::memory_manager::{MemoryId, MemoryManager, VirtualMemory};
use ic_stable_structures::DefaultMemoryImpl;
use lara_graph::{Edge, EdgeLabel, Graph, Memories, NodeLabel};

type Memory = VirtualMemory<DefaultMemoryImpl>;

thread_local! {
    static MEMORY_MANAGER: RefCell<MemoryManager<DefaultMemoryImpl>> =
        RefCell::new(MemoryManager::init(DefaultMemoryImpl::default()));

    // Memory ids 0 to 3, one per role. The proxies memory (3) stays empty until a proxy is added.
    static GRAPH: RefCell<Graph<Memory>> = RefCell::new(Graph::init(Memories::from_fn(|role| {
        MEMORY_MANAGER.with(|m| m.borrow().get(MemoryId::new(role.index())))
    })));
}

const PERSON: NodeLabel = NodeLabel::new(0);
const FOLLOWS: EdgeLabel = EdgeLabel::new(0);

GRAPH.with(|graph| {
    let mut graph = graph.borrow_mut();
    let alice = graph.add_node(&[PERSON]).unwrap();
    let bob = graph.add_node(&[PERSON]).unwrap();
    graph.add_edge(Edge::directed(alice, FOLLOWS, bob)).unwrap();

    let mut out = Vec::new();
    graph.neighbors(alice, FOLLOWS.outgoing(), &mut out).unwrap();
    assert_eq!(out.iter().map(|n| n.node()).collect::<Vec<_>>(), [bob]);
    assert_eq!(graph.remove_edges_between(alice, FOLLOWS.outgoing(), bob), Ok(1));
});
```

`Graph::format` formats (overwriting what the memories held) and `Graph::load` reopens;
`try_format`, `try_load` and `try_init` return an `InitError` instead of panicking. Off the IC,
`VecMemory` keeps a graph on the heap.

Each memory may be of its own type: `Graph<Memories<N, EP, ED, ..>>` takes them by role, and a
graph that never adds a proxy may leave `proxies` as `None`. Where nothing else names the graph's
type, name it at the call: `Graph::<VecMemory>::format(..)`.

The costs in `crates/lara-graph-bench/canbench_results.yml` are measured with
`codegen-units = 1` in the release profile, as a canister's wasm is often built. With the default
of sixteen, how rustc splits the crate follows its symbol hashes, and the split decides what is
inlined: costs then move by a few percent with unrelated code, or with where the build runs.

## Edges

An edge names its ends, its label and its kind: `Edge::directed(a, FOLLOWS, b)`, with
`.value(&bytes)` for a label that declares a width. A read names one adjacency of a node, a label
in one direction: `FOLLOWS.outgoing()`, `.incoming()` or `.undirected()`. `add_edge` puts each
half in the first hole its bucket can reuse, else at the end; an edge with
`.placement(Placement::Append)` always goes at the end, so that position order is insertion order.

## Node labels

A node's labels are a set of `NodeLabel`s, kept apart from its edges' `EdgeLabel`s. `add_node`
and `add_nodes` give new nodes theirs; `add_node_label` and `remove_node_label` change one, and
`set_node_labels` replaces the set. `node_labels` lists it and `has_node_label` checks one label,
with one 6-byte read for a node with at most two labels, so filtering neighbours by a label
during a traversal stays cheap. `visit_nodes_with_label` gives a label's nodes in ascending id
order, resuming after any node and stopping when the callback breaks, and `node_label_count`
their number. A deleted node loses its labels.

## Node columns

A `Column` holds one fixed-width value per node, for the nodes given one: a node property kept
beside the graph. `declare_column` names its width; `set_node_value`, `clear_node_value` and
`node_value` write, clear and read one node's value, `fill_node_values` gives many nodes one
value (a default), `visit_node_values` scans the values in id order, and `drop_column` releases
a column a bounded number of blocks per call.

A column is cut into blocks of 512 node ids. A block keeps only the values present, the ids
holding them (a run, or a 64-byte bitmap), and its smallest value: values up to eight bytes,
read as big-endian unsigned integers, are stored as their difference from it in as few whole
bytes as the block's spread needs (a bit each when they differ by at most one, nothing when all
are equal). Timestamps a few seconds apart take two bytes; a flag, a bit. A point read is three
or four page reads, and a write goes in place unless the value falls outside what its block's
coding holds, when the block (at most a page) is stored anew. A deleted node keeps its values
until they are cleared.

## Deleting nodes

`begin_delete` marks a node: it takes no new edges, and `delete_step` removes a bounded number of
its edges per call until it is deleted. Deleting many nodes that share a neighbour is cheaper
through `deleting_set` and `sweep`, which clear their edges from the shared bucket in one pass.

## Batch operations

Single operations return `Result<_, Error>` and are all-or-none. Batch operations take a slice
and return `Result<_, BatchError>`; the error carries the failing index and whether the graph
was changed.

| Operation | On failure |
| --- | --- |
| `add_edges` | Ordered bulk. The failing edge is all-or-none; earlier edges remain. |
| `set_edge_values` | Checks every node and value first; a later reservation failure restores earlier values. |
| `remove_edges` | Checks every node first, then removes all or nothing. |
| `begin_delete_many` | Checks every node first, then marks all or nothing. |

For an empty graph with nodes and widths already declared, `bulk_load` builds every bucket and
its target index in one pass. Within a bucket, positions follow input order. It returns
`Error::NotEmpty` if the graph already holds edges. It is much cheaper than `add_edges` for the
same edges. Off the IC, the `parallel` feature adds `bulk_load_parallel`, which sorts the edges into
their buckets on several threads and builds the same graph byte for byte.

To read from several threads at once, freeze the graph. `FrozenGraph::copy_of(&graph)` copies its
bytes and leaves the graph writable. `FrozenGraph::from(graph)` freezes a `VecMemory` graph
without a copy. A `FrozenGraph` derefs to `Graph` for every read and offers no write. It is `Send`
and `Sync`, and a clone shares its bytes. Its reads take no lock, so each thread reads as fast as
one alone: four threads read one, two and three hops 4.4 to 4.8 times as fast as one.
`thaw` returns a graph to write again.

`BatchError::Unchanged` means no element was applied. `BatchError::PartiallyApplied` means the
elements before `index` were applied; only `add_edges` can return it. A canister can turn a partial batch into an all-or-none
update by trapping on `PartiallyApplied`; the IC then discards the call's state changes:

```rust,ignore
match graph.add_edges(&edges) {
    Ok(halves) => halves,
    Err(BatchError::Unchanged { error, .. }) => return Err(error.to_string()),
    Err(BatchError::PartiallyApplied { index, error }) => {
        ic_cdk::trap(&format!("batch edge {index}: {error}"));
    }
}
```

The trap rolls back the whole update call, including any other writes made earlier in the same
call, and does not roll back other canisters called before the trap. Put a batch that must be
all-or-none in its own update call. Batches are not a transaction API; `ReadBatch` is only a
read-side context that holds node-record and list-page caches.

## Memories

Each memory starts, as ic-stable-structures' do, with a 3-byte magic and a version byte.

| Role | Holds |
| --- | --- |
| `Nodes` | one record per node: 24 bytes under `Inline` (the default), 8 under `Compact` |
| `Pages` | label buckets (edges, their values and target indexes), each node's label bucket list, the width table, larger node label sets, each label's nodes and the node columns; before every 128 of them, a page of 32-byte allocation records |
| `NodeLabels` | the roots of the label postings and the node column directory, then one 6-byte label cell per node up to the last that has labels: a graph that never labels a node keeps it at its first 64 KiB page, which holds the header and the first 10,918 cells |
| `Proxies` | one record per proxy, as wide as a node's; optional, and empty until the first proxy |

## Where things are written down

The code is the one source of truth. Each module's documentation (`cargo doc
--document-private-items`) draws its persistent layout and gives the reasons for its choices;
`crates/lara-graph/tests/public-api.txt` pins the public API; the measured instruction counts
of every operation are in
[`crates/lara-graph-bench/canbench_results.yml`](crates/lara-graph-bench/canbench_results.yml).

## Repository

```text
crates/lara-graph/        the crate
crates/lara-graph-bench/  canbench instruction counts on the IC
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT)
at your option.
