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
| `src/edits.blood` | one edge put in or taken out where its bucket lies |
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
fifth is noise.

`skew`, 100,000 nodes and 1,000,000 edges, the least of 10 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 280.0 | 314.9 | 330.0 | 1.18 |
| bulk | 91.5 | 107.4 | 78.5 | 0.86 |
| 1-hop | 88.2 | 93.9 | 111.4 | 1.26 |
| scan | 4.7 | 4.6 | 6.8 | 1.45 |
| 2-hop | 950.2 | 1215.1 | 1835.0 | 1.93 |
| contains-hit | 134.1 | 126.7 | 152.3 | 1.14 |
| contains-miss | 123.0 | 126.9 | 146.1 | 1.19 |
| common | 594.0 | 576.4 | 687.3 | 1.16 |
| insert-valued | 378.7 | 415.0 | 430.2 | 1.14 |
| edge-value | 196.8 | 229.7 | 244.2 | 1.24 |
| set-property | 34.9 | 35.5 | 51.4 | 1.47 |
| get-property | 8.2 | 8.8 | 15.9 | 1.94 |
| label-nodes | 40.8 | 41.7 | 36.3 | 0.89 |
| save | 10.9 | 14.3 | 12.5 | 1.15 |
| load-checked | 94.4 | 102.9 | 116.7 | 1.24 |
| remove | 343.3 | 368.7 | 407.7 | 1.19 |
| memory, MiB | 12.3 | 12.3 | 12.4 | 1.01 |

`ring`, 100,000 nodes and 1,000,000 edges, the least of 10 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 133.9 | 134.2 | 149.8 | 1.12 |
| bulk | 76.1 | 87.1 | 65.6 | 0.86 |
| 1-hop | 117.6 | 96.8 | 109.7 | 0.93 |
| scan | 2.1 | 1.9 | 2.7 | 1.29 |
| 2-hop | 715.8 | 708.6 | 759.6 | 1.06 |
| contains-hit | 66.0 | 67.5 | 68.2 | 1.03 |
| contains-miss | 63.4 | 64.8 | 102.6 | 1.62 |
| common | 205.2 | 205.8 | 219.8 | 1.07 |
| insert-valued | 172.6 | 175.3 | 174.2 | 1.01 |
| edge-value | 89.9 | 92.2 | 125.0 | 1.39 |
| set-property | 35.5 | 35.7 | 50.3 | 1.42 |
| get-property | 8.5 | 8.8 | 15.6 | 1.84 |
| label-nodes | 42.0 | 41.3 | 38.1 | 0.91 |
| save | 14.7 | 14.8 | 13.3 | 0.90 |
| load-checked | 63.9 | 62.0 | 100.9 | 1.58 |
| remove | 197.7 | 209.2 | 183.0 | 0.93 |
| memory, MiB | 13.2 | 13.2 | 13.2 | 1.00 |

`skew`, 1,000,000 nodes and 10,000,000 edges, the least of 4 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 502.7 | 495.4 | 551.7 | 1.10 |
| bulk | 88.4 | 106.6 | 89.0 | 1.01 |
| 1-hop | 162.6 | 180.0 | 224.7 | 1.38 |
| scan | 7.9 | 8.8 | 13.4 | 1.70 |
| 2-hop | 2817.1 | 3759.4 | 5165.0 | 1.83 |
| contains-hit | 281.3 | 288.1 | 323.5 | 1.15 |
| contains-miss | 274.0 | 288.4 | 290.2 | 1.06 |
| common | 878.6 | 877.0 | 1082.8 | 1.23 |
| insert-valued | 621.6 | 620.1 | 685.5 | 1.10 |
| edge-value | 328.4 | 326.0 | 364.3 | 1.11 |
| set-property | 35.4 | 35.7 | 47.9 | 1.35 |
| get-property | 34.3 | 34.4 | 58.1 | 1.69 |
| label-nodes | 43.4 | 42.0 | 35.8 | 0.82 |
| save | 10.2 | 13.6 | 14.0 | 1.37 |
| load-checked | 138.5 | 137.8 | 139.4 | 1.01 |
| remove | 504.9 | 492.7 | 689.1 | 1.36 |
| memory, MiB | 140.2 | 140.2 | 139.0 | 0.99 |

`ring`, 1,000,000 nodes and 10,000,000 edges, the least of 4 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 125.1 | 128.1 | 115.3 | 0.92 |
| bulk | 80.5 | 89.7 | 80.5 | 1.00 |
| 1-hop | 187.5 | 191.2 | 206.7 | 1.10 |
| scan | 2.5 | 2.4 | 3.0 | 1.20 |
| 2-hop | 2343.3 | 2337.0 | 2279.4 | 0.97 |
| contains-hit | 120.7 | 119.1 | 129.2 | 1.07 |
| contains-miss | 142.5 | 148.9 | 164.7 | 1.16 |
| common | 323.7 | 338.3 | 322.0 | 0.99 |
| insert-valued | 165.1 | 167.7 | 151.0 | 0.91 |
| edge-value | 143.0 | 144.5 | 189.0 | 1.32 |
| set-property | 34.9 | 35.4 | 48.5 | 1.39 |
| get-property | 32.4 | 36.0 | 58.8 | 1.81 |
| label-nodes | 42.4 | 41.6 | 35.6 | 0.84 |
| save | 12.7 | 12.7 | 11.8 | 0.93 |
| load-checked | 64.4 | 65.0 | 105.9 | 1.64 |
| remove | 239.5 | 254.0 | 285.5 | 1.19 |
| memory, MiB | 130.6 | 130.6 | 130.6 | 1.00 |
