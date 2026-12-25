# lara, in Blood

LARA written again in [Blood](https://blood-lang.org/), beside the Rust crate and apart from it: a
labeled multigraph on paged memory, with values on edges, labels and properties on nodes, and hubs
split into sorted 4 KiB leaves. It keeps the Rust crate's
[persistent layout](../README.md#persistent-layout), version 1, so that each opens, changes and
saves the other's files.

**Status**: an experiment. Blood is itself in an early alpha; this is written for its version 0.0.22,
which `package.blood` names.

```blood
const FOLLOWS: lara.EdgeLabel<()> = lara.EdgeLabel { id: 0 }
const ROAD: lara.EdgeLabel<u32> = lara.EdgeLabel { id: 1 }

let g = lara.Graph.new()
let alice = g.add_node()?
let bob = g.add_node()?
g.add_edge(alice, bob, FOLLOWS)?
g.add_edge_with_value(alice, bob, ROAD, 120u32)?

assert g.neighbors(alice, FOLLOWS, .Outgoing).len() == 1
assert g.edge_value(alice, bob, ROAD)? == .Some(120u32)
g.save("graph.lara")?
```

## What is here

| file | holds |
|---|---|
| `src/store.blood` | the memory: pages, extents of fourteen sizes, the table of nodes |
| `src/head.blood`, `src/record.blood` | a bucket's head, and a node's record of heads |
| `src/bucket.blood`, `src/hub.blood` | a bucket's edges, inline, in an array or in a hub |
| `src/labels.blood`, `src/value.blood` | what each label's values are, and the types they can have |
| `src/graph.blood`, `src/node_labels.blood`, `src/properties.blood` | the graph's operations |
| `src/check.blood` | opening bytes, checked through, and saving |
| `src/tool.blood`, `src/bench.blood`, `interop/` | the checks and the benchmark against the Rust crate |

What the Rust crate has and this does not: the Verus proofs, memories other than the heap (mapped
files, stable memory), 128-bit values other than as bytes, deletion of a node in steps, adding a
batch of edges to a graph that has some already, and the `petgraph` feature.

## Check it

```sh
blood check
blood test                       # against a model, on damaged files, and on the Rust crate's fixture
interop/run.sh [ROUNDS] [STEPS]  # hands files between the two and compares all that they hold
interop/bench.sh [NODES] [EDGES] [ROUNDS]
```

CI runs none of these yet.

## Beside the Rust crate

`interop/bench.sh` gives both the same graph and the same work, one process each, and checks that
their answers are the same. `skew` has heavy-tailed degrees; in `ring` every node has ten edges out
and ten in. "Checked" is the Rust crate built with overflow checks, which a Blood release build
always has. The loads each check the whole file, in their own way. Measured on 2026-12-25 on a
shared 4-core cloud machine, on one thread, with Blood 0.0.22 and Rust 1.100.1: a difference of a
tenth is noise.

`skew`, 100,000 nodes and 1,000,000 edges, the least of 5 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 212.7 | 210.6 | 322.1 | 1.51 |
| bulk | 67.5 | 73.5 | 53.1 | 0.79 |
| 1-hop | 69.5 | 68.7 | 101.9 | 1.47 |
| scan | 3.5 | 3.6 | 5.9 | 1.67 |
| 2-hop | 739.8 | 959.5 | 1419.4 | 1.92 |
| contains-hit | 101.3 | 100.0 | 132.2 | 1.31 |
| contains-miss | 92.2 | 97.8 | 124.1 | 1.35 |
| common | 420.7 | 429.4 | 514.2 | 1.22 |
| insert-valued | 279.7 | 290.2 | 397.8 | 1.42 |
| edge-value | 134.0 | 136.4 | 179.7 | 1.34 |
| set-property | 25.9 | 26.4 | 36.9 | 1.42 |
| get-property | 6.0 | 6.3 | 12.7 | 2.13 |
| label-nodes | 31.5 | 30.3 | 32.5 | 1.03 |
| save | 7.5 | 8.5 | 7.6 | 1.01 |
| load-checked | 70.8 | 71.6 | 81.2 | 1.15 |
| remove | 279.6 | 294.7 | 482.4 | 1.73 |
| memory, MiB | 12.3 | 12.3 | 12.9 | 1.05 |

`ring`, 100,000 nodes and 1,000,000 edges, the least of 5 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 101.9 | 105.1 | 159.2 | 1.56 |
| bulk | 56.3 | 61.9 | 43.7 | 0.78 |
| 1-hop | 81.9 | 72.8 | 75.7 | 0.92 |
| scan | 1.4 | 1.3 | 2.0 | 1.47 |
| 2-hop | 608.2 | 605.9 | 628.2 | 1.03 |
| contains-hit | 50.1 | 57.3 | 48.6 | 0.97 |
| contains-miss | 54.5 | 53.7 | 79.3 | 1.46 |
| common | 152.0 | 154.4 | 149.3 | 0.98 |
| insert-valued | 130.8 | 133.7 | 204.2 | 1.56 |
| edge-value | 67.4 | 68.9 | 70.2 | 1.04 |
| set-property | 26.3 | 26.6 | 36.1 | 1.37 |
| get-property | 5.7 | 6.2 | 12.5 | 2.18 |
| label-nodes | 32.1 | 31.4 | 31.5 | 0.98 |
| save | 9.3 | 9.2 | 7.8 | 0.84 |
| load-checked | 42.3 | 43.4 | 64.1 | 1.51 |
| remove | 167.4 | 176.6 | 140.0 | 0.84 |
| memory, MiB | 13.2 | 13.2 | 13.2 | 1.00 |

`skew`, 1,000,000 nodes and 10,000,000 edges, the least of 2 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 431.4 | 432.8 | 629.6 | 1.46 |
| bulk | 61.1 | 67.5 | 65.0 | 1.06 |
| 1-hop | 155.3 | 167.1 | 196.5 | 1.26 |
| scan | 6.8 | 7.3 | 10.2 | 1.51 |
| 2-hop | 2501.8 | 3086.8 | 3937.3 | 1.57 |
| contains-hit | 244.9 | 252.9 | 266.7 | 1.09 |
| contains-miss | 235.6 | 255.8 | 238.9 | 1.01 |
| common | 678.4 | 690.8 | 795.7 | 1.17 |
| insert-valued | 531.8 | 535.2 | 740.4 | 1.39 |
| edge-value | 289.1 | 284.7 | 341.5 | 1.18 |
| set-property | 25.9 | 26.1 | 35.9 | 1.39 |
| get-property | 28.5 | 27.4 | 45.4 | 1.59 |
| label-nodes | 32.9 | 32.3 | 43.9 | 1.33 |
| save | 6.8 | 8.1 | 7.7 | 1.13 |
| load-checked | 107.4 | 104.5 | 101.5 | 0.94 |
| remove | 416.4 | 420.6 | 867.9 | 2.08 |
| memory, MiB | 140.2 | 140.2 | 135.8 | 0.97 |

`ring`, 1,000,000 nodes and 10,000,000 edges, the least of 2 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 103.3 | 109.7 | 154.5 | 1.50 |
| bulk | 59.4 | 65.5 | 47.4 | 0.80 |
| 1-hop | 187.4 | 192.1 | 203.1 | 1.08 |
| scan | 1.8 | 1.9 | 2.4 | 1.32 |
| 2-hop | 2229.3 | 2224.6 | 2235.5 | 1.00 |
| contains-hit | 110.8 | 114.7 | 99.3 | 0.90 |
| contains-miss | 146.1 | 141.9 | 142.2 | 0.97 |
| common | 224.5 | 234.1 | 251.3 | 1.12 |
| insert-valued | 131.2 | 140.4 | 202.8 | 1.55 |
| edge-value | 139.8 | 133.1 | 135.6 | 0.97 |
| set-property | 26.0 | 25.8 | 35.5 | 1.37 |
| get-property | 26.3 | 28.2 | 46.9 | 1.79 |
| label-nodes | 32.9 | 32.5 | 41.8 | 1.27 |
| save | 7.7 | 7.7 | 7.5 | 0.97 |
| load-checked | 44.8 | 44.4 | 69.3 | 1.55 |
| remove | 225.4 | 217.2 | 178.5 | 0.79 |
| memory, MiB | 130.6 | 130.6 | 130.6 | 1.00 |
