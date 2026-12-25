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
| insert | 207.3 | 214.7 | 327.5 | 1.58 |
| bulk | 102.2 | 105.3 | 54.7 | 0.53 |
| 1-hop | 71.8 | 72.0 | 102.3 | 1.42 |
| scan | 3.6 | 3.6 | 5.9 | 1.64 |
| 2-hop | 743.8 | 952.9 | 1449.6 | 1.95 |
| contains-hit | 102.6 | 99.1 | 135.0 | 1.32 |
| contains-miss | 94.6 | 92.6 | 126.4 | 1.34 |
| common | 421.3 | 431.1 | 514.0 | 1.22 |
| insert-valued | 308.6 | 285.3 | 404.5 | 1.31 |
| edge-value | 160.0 | 145.7 | 205.9 | 1.29 |
| set-property | 25.8 | 26.8 | 37.0 | 1.43 |
| get-property | 6.4 | 6.8 | 12.8 | 2.00 |
| label-nodes | 31.1 | 33.6 | 33.1 | 1.06 |
| save | 6.6 | 9.0 | 8.6 | 1.30 |
| load-checked | 147.1 | 150.7 | 83.0 | 0.56 |
| remove | 296.5 | 301.2 | 500.5 | 1.69 |
| memory, MiB | 12.3 | 12.3 | 12.9 | 1.05 |

`ring`, 100,000 nodes and 1,000,000 edges, the least of 5 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 102.7 | 106.3 | 159.6 | 1.55 |
| bulk | 93.5 | 98.4 | 44.7 | 0.48 |
| 1-hop | 88.7 | 74.9 | 82.9 | 0.93 |
| scan | 1.4 | 1.4 | 2.0 | 1.45 |
| 2-hop | 621.4 | 615.1 | 661.1 | 1.06 |
| contains-hit | 50.2 | 58.1 | 49.8 | 0.99 |
| contains-miss | 55.0 | 55.3 | 81.6 | 1.49 |
| common | 152.1 | 155.0 | 152.8 | 1.00 |
| insert-valued | 125.2 | 131.5 | 205.5 | 1.64 |
| edge-value | 69.9 | 73.3 | 71.8 | 1.03 |
| set-property | 26.7 | 27.7 | 36.4 | 1.36 |
| get-property | 6.3 | 6.6 | 12.7 | 2.01 |
| label-nodes | 31.8 | 32.8 | 35.3 | 1.11 |
| save | 9.8 | 9.8 | 8.8 | 0.90 |
| load-checked | 108.8 | 110.7 | 69.5 | 0.64 |
| remove | 177.7 | 190.3 | 142.1 | 0.80 |
| memory, MiB | 13.2 | 13.2 | 13.2 | 1.00 |

`skew`, 1,000,000 nodes and 10,000,000 edges, the least of 2 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 449.7 | 453.6 | 667.3 | 1.48 |
| bulk | 95.8 | 99.6 | 68.9 | 0.72 |
| 1-hop | 162.1 | 179.3 | 244.0 | 1.51 |
| scan | 7.2 | 7.8 | 11.8 | 1.65 |
| 2-hop | 2631.0 | 3158.0 | 4257.2 | 1.62 |
| contains-hit | 258.8 | 258.9 | 288.0 | 1.11 |
| contains-miss | 255.2 | 262.3 | 263.7 | 1.03 |
| common | 693.5 | 733.2 | 842.9 | 1.22 |
| insert-valued | 547.1 | 569.4 | 771.6 | 1.41 |
| edge-value | 290.0 | 300.4 | 352.1 | 1.21 |
| set-property | 26.4 | 27.4 | 35.6 | 1.35 |
| get-property | 30.4 | 31.2 | 51.7 | 1.70 |
| label-nodes | 32.7 | 34.1 | 43.9 | 1.34 |
| save | 8.5 | 8.8 | 7.7 | 0.91 |
| load-checked | 179.9 | 187.9 | 103.8 | 0.58 |
| remove | 441.5 | 460.5 | 884.7 | 2.00 |
| memory, MiB | 140.2 | 140.2 | 135.8 | 0.97 |

`ring`, 1,000,000 nodes and 10,000,000 edges, the least of 2 rounds:

| ns per operation | Rust | Rust, checked | Blood | Blood / Rust |
|---|---|---|---|---|
| insert | 106.8 | 107.3 | 153.8 | 1.44 |
| bulk | 98.1 | 100.6 | 49.2 | 0.50 |
| 1-hop | 195.0 | 196.3 | 211.9 | 1.09 |
| scan | 1.8 | 1.9 | 2.5 | 1.36 |
| 2-hop | 2238.3 | 2233.2 | 2294.4 | 1.03 |
| contains-hit | 120.0 | 119.5 | 101.5 | 0.85 |
| contains-miss | 146.2 | 147.0 | 147.6 | 1.01 |
| common | 230.0 | 232.3 | 239.8 | 1.04 |
| insert-valued | 131.5 | 139.8 | 203.9 | 1.55 |
| edge-value | 139.9 | 132.2 | 138.5 | 0.99 |
| set-property | 26.4 | 26.8 | 35.6 | 1.35 |
| get-property | 30.1 | 32.6 | 48.2 | 1.60 |
| label-nodes | 32.6 | 34.0 | 43.4 | 1.33 |
| save | 8.4 | 8.1 | 7.8 | 0.93 |
| load-checked | 91.5 | 94.3 | 69.8 | 0.76 |
| remove | 213.1 | 216.6 | 175.3 | 0.82 |
| memory, MiB | 130.6 | 130.6 | 130.6 | 1.00 |
