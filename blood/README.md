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
| insert | 258.9 | 249.0 | 306.1 | 1.18 |
| bulk | 89.7 | 104.2 | 74.9 | 0.84 |
| 1-hop | 79.0 | 86.1 | 107.5 | 1.36 |
| scan | 4.3 | 4.3 | 6.2 | 1.45 |
| 2-hop | 873.9 | 1128.8 | 1657.6 | 1.90 |
| contains-hit | 113.8 | 115.6 | 148.2 | 1.30 |
| contains-miss | 106.3 | 107.4 | 131.6 | 1.24 |
| common | 531.4 | 534.6 | 641.6 | 1.21 |
| insert-valued | 345.4 | 369.5 | 390.8 | 1.13 |
| edge-value | 145.0 | 163.0 | 192.9 | 1.33 |
| set-property | 18.8 | 20.9 | 36.5 | 1.94 |
| get-property | 6.0 | 6.2 | 8.9 | 1.48 |
| label-nodes | 39.4 | 39.3 | 35.5 | 0.90 |
| save | 8.9 | 12.0 | 10.9 | 1.22 |
| load-checked | 82.5 | 88.4 | 107.9 | 1.31 |
| remove | 302.9 | 325.0 | 371.6 | 1.23 |
| memory, MiB | 12.3 | 12.3 | 12.4 | 1.01 |

`ring`, 100,000 nodes and 1,000,000 edges, the least of 10 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 120.8 | 122.9 | 130.3 | 1.08 |
| bulk | 74.3 | 81.3 | 59.6 | 0.80 |
| 1-hop | 106.3 | 87.2 | 97.6 | 0.92 |
| scan | 1.9 | 1.7 | 2.4 | 1.26 |
| 2-hop | 636.1 | 634.2 | 693.8 | 1.09 |
| contains-hit | 60.8 | 61.4 | 62.2 | 1.02 |
| contains-miss | 59.1 | 58.5 | 95.2 | 1.61 |
| common | 185.8 | 186.8 | 207.2 | 1.12 |
| insert-valued | 160.9 | 162.0 | 159.7 | 0.99 |
| edge-value | 79.0 | 77.0 | 88.2 | 1.12 |
| set-property | 20.4 | 21.4 | 35.4 | 1.73 |
| get-property | 5.9 | 5.7 | 9.2 | 1.55 |
| label-nodes | 39.0 | 37.8 | 34.3 | 0.88 |
| save | 12.7 | 13.0 | 11.2 | 0.88 |
| load-checked | 58.3 | 59.0 | 92.1 | 1.58 |
| remove | 180.5 | 192.7 | 171.2 | 0.95 |
| memory, MiB | 13.2 | 13.2 | 13.2 | 1.00 |

`skew`, 1,000,000 nodes and 10,000,000 edges, the least of 4 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 465.1 | 474.3 | 532.8 | 1.15 |
| bulk | 83.0 | 94.6 | 82.3 | 0.99 |
| 1-hop | 165.1 | 180.3 | 199.5 | 1.21 |
| scan | 7.9 | 8.6 | 12.4 | 1.58 |
| 2-hop | 2897.4 | 3789.7 | 4720.2 | 1.63 |
| contains-hit | 273.8 | 280.4 | 305.0 | 1.11 |
| contains-miss | 272.5 | 276.4 | 276.4 | 1.01 |
| common | 826.2 | 838.0 | 1059.1 | 1.28 |
| insert-valued | 580.2 | 591.3 | 650.4 | 1.12 |
| edge-value | 319.9 | 315.5 | 363.4 | 1.14 |
| set-property | 20.1 | 21.1 | 34.9 | 1.74 |
| get-property | 28.0 | 28.6 | 36.5 | 1.31 |
| label-nodes | 40.5 | 38.4 | 33.9 | 0.84 |
| save | 9.4 | 12.2 | 11.3 | 1.19 |
| load-checked | 126.9 | 126.1 | 133.6 | 1.05 |
| remove | 455.6 | 477.6 | 637.5 | 1.40 |
| memory, MiB | 140.2 | 140.2 | 139.0 | 0.99 |

`ring`, 1,000,000 nodes and 10,000,000 edges, the least of 4 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 119.5 | 119.3 | 105.2 | 0.88 |
| bulk | 76.6 | 89.8 | 74.3 | 0.97 |
| 1-hop | 189.6 | 196.8 | 204.0 | 1.08 |
| scan | 2.4 | 2.3 | 2.7 | 1.15 |
| 2-hop | 2334.9 | 2319.9 | 2170.3 | 0.93 |
| contains-hit | 122.3 | 120.4 | 130.0 | 1.06 |
| contains-miss | 146.4 | 144.8 | 157.5 | 1.08 |
| common | 318.8 | 321.5 | 302.4 | 0.95 |
| insert-valued | 155.0 | 159.0 | 144.5 | 0.93 |
| edge-value | 141.0 | 139.4 | 157.0 | 1.11 |
| set-property | 19.6 | 21.2 | 34.4 | 1.75 |
| get-property | 27.9 | 26.1 | 36.1 | 1.29 |
| label-nodes | 41.4 | 39.9 | 34.5 | 0.83 |
| save | 11.9 | 11.0 | 10.9 | 0.92 |
| load-checked | 60.6 | 60.4 | 97.6 | 1.61 |
| remove | 209.7 | 235.0 | 237.1 | 1.13 |
| memory, MiB | 130.6 | 130.6 | 130.6 | 1.00 |
