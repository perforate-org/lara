# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-15 with `benches/compare/run.sh` (as of `5472029`) on lara-graph `e651d8f`, on a cloud machine
with 4 cores of an Intel Xeon at 2.1 GHz and 15 GiB, Linux 6.18. Each figure is the least of
three interleaved rounds (petgraph: one round, and none on `power`). Graphs have 1,000,000 nodes
and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns; memory is the growth
of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 160 | 170 | 57 | 1462 |
| 1-hop in batches, per node | 78 | – | – | – |
| 2-hop, per start | 2674 | 3506 | 1124 | 137960 |
| 3-hop, per path | 0.9 | 1.3 | 0.4 | 70 |
| insert one by one, per edge | 458 | 228 | – | 25 |
| bulk build, per edge | 176 | 44 | 39 (append + freeze) | 20 |
| remove, per edge | 795 | – | – | 42381 |
| memory, MiB | 126 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 172 | 185 | 40 | 1477 |
| 1-hop in batches, per node | 120 | – | – | – |
| 2-hop, per start | 822 | 1845 | 205 | 33451 |
| 3-hop, per path | 3.2 | 14.3 | 0.9 | 260 |
| insert one by one, per edge | 707 | 237 | – | 25 |
| bulk build, per edge | 284 | 52 | 42 (append + freeze) | 25 |
| remove, per edge | 1214 | – | – | 43529 |
| memory, MiB | 179 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 141 | 152 | 43 |
| 1-hop in batches, per node | 82 | – | – |
| 2-hop, per start | 44311 | 64896 | 21904 |
| 3-hop, per path | 0.4 | 0.7 | 0.2 |
| insert one by one, per edge | 516 | 158 | – |
| bulk build, per edge | 177 | 62 | 35 (append + freeze) |
| remove, per edge | 1267 | – | – |
| memory, MiB | 120 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 149 | 131 | 48 | 581 |
| 1-hop in batches, per node | 66 | – | – | – |
| 2-hop, per start | 1688 | 1473 | 454 | 5969 |
| 3-hop, per path | 5.4 | 5.8 | 2.0 | 20.7 |
| insert one by one, per edge | 119 | 75 | – | 17 |
| bulk build, per edge | 151 | 39 | 20 (append + freeze) | 11 |
| remove, per edge | 693 | – | – | 348 |
| memory, MiB | 124 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays; lara on a heap reserved up front, so that
growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 463 | 432 | 845 | 3855 | 27429 | 39831 |
| skew | graph-builder | 355 | 317 | 709 | 2002 | 5136 | 255574 |
| skew | petgraph | 90 | 71 | 162 | 1400 | 1579 | 520320 |
| labels | lara | 663 | 655 | 1093 | 1353 | 29978 | 43357 |
| labels | graph-builder | 361 | 322 | 715 | 2059 | 5203 | 254612 |
| labels | petgraph | 97 | 76 | 174 | 1439 | 1630 | 538886 |
| power | lara | 496 | 418 | 3193 | 7133 | 12515 | 45258 |
| power | graph-builder | 273 | 277 | 602 | 1219 | 5850 | 1066404 |
| power | petgraph | 88 | 70 | 168 | 1416 | 1587 | 548064 |
| ring | lara | 134 | 132 | 178 | 563 | 3995 | 40500 |
| ring | graph-builder | 85 | 62 | 173 | 227 | 388 | 2845 |
| ring | petgraph | 38 | 33 | 37 | 1197 | 1347 | 542696 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node (7% faster on three graphs, 14% slower on
  `ring`). Multi-hop reads are faster on the skewed graphs: 2-hop 1.3–2.2 times, 3-hop 1.4–4.5
  times, most on `labels`, where graph_builder filters every edge by its label. On `ring` they are
  even (2-hop 15% slower, 3-hop 7% faster). lara takes 1.9–2.8 times less memory than
  graph_builder and 1.1–1.6 times less than petgraph, which reads 4–9 times slower.
- **A frozen CSR (oxgraph) reads 2.8–4.3 times faster** than lara node by node, and takes no
  inserts or removals: changing it means building it again. lara's batched read narrows the gap
  to 1.4–3 times. lara is smaller than oxgraph on three graphs of four.
- **Inserts are where lara loses.** One at a time it is 1.6–3.3 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. The cost buys the sorted buckets
  that the read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 40–45 µs on every graph, where
  petgraph and graph_builder reach 0.25–1 ms on the skewed graphs when a vector doubles. lara's
  weak point is its p99 on `power`, 3.2 µs against 0.2–0.6 µs: a hub leaf merges its unsorted
  tail once every 64 inserts.

## Research structures

Measured 2026-12-15 with `benches/research/run.sh` on lara-graph `e651d8f`, on the same machine
as above. Every structure stores the graph undirected, one edge at a time, on one thread, each
in its own transaction where it has transactions. Memory is the resident set's growth over the
inserts, per undirected edge. The latency percentiles come from one insert in 64, so the true
maximum can be higher. Each figure is from one run.

### Graph500, scale 20 (1,048,576 nodes, 16,084,507 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 52 | 171 | 764 | 21.9 | 31 | 14.1 | 55 | 0.22 | 170 | 1233 |
| csr(static) | 16 | 32 | 52 | 13.9 | 60331 | 16.1 | 39 | 0.03 | 147 | 806 |
| lara | 547 | 512 | 5792 | 32.4 | 1602 | 13.5 | 172 | 0.88 | 181 | 1840 |
| vcsr | 250 | 240 | 1229 | 32.8 | 348869 | 64.4 | 100 | 0.24 | 204 | 1232 |
| dgap | 381 | 515 | 1008 | 34.9 | 225 | 40.8 | 167 | 1.60 | 210 | 1284 |
| aspen | 15616 | 14895 | 31146 | 198.5 | 1978 | 16.7 | 943 | 9.16 | 729 | 4308 |
| teseo | 3951 | 2899 | 15518 | 2461.2 | 5110 | 118.9 | 1509 | 23.81 | 1174 | 7299 |
| livegraph | 35205 | 31668 | 79356 | 554.1 | 1661 | 135.7 | 518 | 12.94 | 530 | 4748 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 113 | 278 | 1692 | 46.6 | 237 | 16.5 | 102 | 0.15 | 316 | 1779 |
| csr(static) | 15 | 35 | 53 | 14.5 | 60571 | 16.1 | 70 | 0.03 | 349 | 1210 |
| lara | 503 | 537 | 1062 | 32.0 | 1004 | 16.2 | 238 | 0.56 | 428 | 3326 |
| vcsr | 310 | 291 | 1201 | 31.0 | 6597 | 77.2 | 123 | 0.16 | 318 | 1712 |
| dgap | 378 | 559 | 993 | 30.7 | 160733 | 39.1 | 277 | 1.59 | 405 | 1712 |
| aspen | 15604 | 15160 | 32291 | 290.4 | 2127 | 24.5 | 1405 | 12.28 | 1690 | 7119 |
| teseo | 4432 | 3488 | 8268 | 2906.3 | 10344 | 126.5 | 1568 | 25.59 | 1780 | 4957 |
| livegraph | 34794 | 31789 | 75755 | 808.6 | 23867 | 136.4 | 844 | 21.46 | 1012 | 8369 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 1460 ms on Graph500 and 2104 ms on uniform, against 1840 and 3326 ms node by node.

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.5–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–4.8 times smaller
  than VCSR and DGAP, and 8–10 times smaller than Teseo and LiveGraph.
- **Against the transactional structures, lara wins every column.** Teseo, LiveGraph and Aspen
  pay for a transaction or a new version per edge: 4–35 µs per insert, against lara's 0.5 µs.
  Their reads are 1.5–9 times slower too. Their papers report throughput over many threads, which
  this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 1.6–2.2 times faster, DGAP 1.3–1.4 times.
  - 1-hop: VCSR is 1.7–1.9 times faster; DGAP is level with lara on Graph500 and 1.2 times
    slower on uniform.
  - BFS: lara is the fastest of the three on Graph500; on uniform VCSR is 1.35 times faster and
    DGAP 1.06 times.
  - PageRank node by node: both are 1.4–1.9 times faster; with lara's batched read, 1.1–1.2
    times.
  - Worst insert: VCSR stops for 349 ms on Graph500 and DGAP for 161 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is 1.0–1.6 ms.
  - lara's p99 insert on Graph500 (5.8 µs) is worse than theirs (1.0–1.2 µs): a hub leaf merges
    its unsorted tail once every 64 inserts.
- **Teseo, LiveGraph and Aspen keep a set of edges,** so the input's reverse pairs count once in
  them and twice in the others: about 2% of Graph500's edges.
