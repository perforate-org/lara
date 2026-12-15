# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-15 with `benches/compare/run.sh` on lara-graph `b38122d`, on a cloud machine
with 4 cores of an Intel Xeon at 2.1 GHz and 15 GiB, Linux 6.18. Each figure is the least of
three interleaved rounds (petgraph: one round, and none on `power`). Graphs have 1,000,000 nodes
and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns; memory is the growth
of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 170 | 180 | 62 | 1636 |
| 1-hop in batches, per node | 94 | – | – | – |
| 2-hop, per start | 2883 | 3802 | 1195 | 131821 |
| 3-hop, per path | 1.0 | 1.5 | 0.5 | 78 |
| insert one by one, per edge | 494 | 260 | – | 26 |
| bulk build, per edge | 186 | 68 | 45 (append + freeze) | 19 |
| remove, per edge | 833 | – | – | 49718 |
| memory, MiB | 126 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 174 | 198 | 49 | 1606 |
| 1-hop in batches, per node | 130 | – | – | – |
| 2-hop, per start | 869 | 1896 | 229 | 38835 |
| 3-hop, per path | 3.5 | 14.7 | 1.0 | 345 |
| insert one by one, per edge | 796 | 239 | – | 29 |
| bulk build, per edge | 304 | 56 | 48 (append + freeze) | 22 |
| remove, per edge | 1236 | – | – | 49051 |
| memory, MiB | 178 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 155 | 170 | 50 |
| 1-hop in batches, per node | 87 | – | – |
| 2-hop, per start | 41851 | 72210 | 23343 |
| 3-hop, per path | 0.4 | 0.8 | 0.2 |
| insert one by one, per edge | 531 | 192 | – |
| bulk build, per edge | 182 | 75 | 38 (append + freeze) |
| remove, per edge | 1282 | – | – |
| memory, MiB | 120 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 167 | 139 | 56 | 580 |
| 1-hop in batches, per node | 80 | – | – | – |
| 2-hop, per start | 1931 | 1625 | 571 | 5998 |
| 3-hop, per path | 6.3 | 6.5 | 2.5 | 22.4 |
| insert one by one, per edge | 131 | 79 | – | 19 |
| bulk build, per edge | 176 | 36 | 26 (append + freeze) | 12 |
| remove, per edge | 667 | – | – | 388 |
| memory, MiB | 124 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays; lara on a heap reserved up front, so that
growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 477 | 445 | 879 | 4127 | 28148 | 50593 |
| skew | graph-builder | 380 | 340 | 758 | 2124 | 5451 | 258049 |
| skew | petgraph | 92 | 73 | 160 | 1441 | 1632 | 587698 |
| labels | lara | 691 | 683 | 1135 | 1408 | 30265 | 45840 |
| labels | graph-builder | 375 | 336 | 748 | 2119 | 5458 | 273913 |
| labels | petgraph | 98 | 77 | 170 | 1455 | 1643 | 576703 |
| power | lara | 503 | 419 | 3306 | 7357 | 12836 | 47512 |
| power | graph-builder | 291 | 289 | 647 | 1325 | 6108 | 1032434 |
| power | petgraph | 88 | 71 | 164 | 1431 | 1601 | 576201 |
| ring | lara | 144 | 133 | 184 | 600 | 4035 | 41832 |
| ring | graph-builder | 89 | 65 | 172 | 234 | 1203 | 3350 |
| ring | petgraph | 41 | 35 | 39 | 1313 | 1534 | 649072 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node (5–12% faster on three graphs, 20% slower on
  `ring`). Multi-hop reads are faster on the skewed graphs: 2-hop 1.3–2.2 times, 3-hop 1.5–4.2
  times, most on `labels`, where graph_builder filters every edge by its label. On `ring` they are
  even (2-hop 19% slower, 3-hop 3% faster). lara takes 1.9–2.8 times less memory than
  graph_builder and 1.1–1.6 times less than petgraph, which reads 3.5–10 times slower.
- **A frozen CSR (oxgraph) reads 2.7–3.6 times faster** than lara node by node, and takes no
  inserts or removals: changing it means building it again. lara's batched read narrows the gap
  to 1.4–2.7 times. lara is smaller than oxgraph on three graphs of four.
- **Inserts are where lara loses.** One at a time it is 1.7–3.3 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. The cost buys the sorted buckets
  that the read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 42–51 µs on every graph, where
  petgraph and graph_builder reach 0.26–1 ms on the skewed graphs when a vector doubles. lara's
  weak point is its p99 on `power`, 3.3 µs against 0.16–0.65 µs: a hub leaf merges its unsorted
  tail once every 64 inserts.

### Against the previous run

The figures above replace a run on `e651d8f` the same morning. Run side by side on this machine
(three interleaved rounds, the least of each), `b38122d` inserts 2–10% faster and removes 5–14%
faster, from prefetching an edge's two buckets (#178) and the far end's record before a change
(#179); reads and memory are unchanged. The machine ran about 10% slower than for the previous
run, so the absolute figures hide most of that: compare within a table.

## Research structures

Measured 2026-12-15 with `benches/research/run.sh` on lara-graph `b38122d`, on the same machine
as above. Every structure stores the graph undirected, one edge at a time, on one thread, each
in its own transaction where it has transactions. Memory is the resident set's growth over the
inserts, per undirected edge. The latency percentiles come from one insert in 64, so the true
maximum can be higher. Each figure is from one run.

### Graph500, scale 20 (1,048,576 nodes, 16,084,507 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 61 | 201 | 859 | 25.9 | 202 | 14.1 | 60 | 0.26 | 192 | 1396 |
| csr(static) | 17 | 35 | 54 | 16.2 | 66624 | 16.1 | 50 | 0.03 | 198 | 854 |
| lara | 598 | 548 | 6157 | 42.0 | 206 | 13.5 | 175 | 0.95 | 246 | 1983 |
| vcsr | 268 | 255 | 1392 | 32.4 | 368017 | 64.4 | 118 | 0.26 | 209 | 1240 |
| dgap | 398 | 533 | 1055 | 42.6 | 253 | 40.8 | 180 | 1.72 | 205 | 1507 |
| aspen | 18382 | 17079 | 41340 | 324.3 | 2196 | 16.7 | 1079 | 9.80 | 914 | 4725 |
| teseo | 5015 | 3587 | 20429 | 3392.2 | 8117 | 113.1 | 1188 | 6.81 | 685 | 3491 |
| livegraph | 39786 | 33718 | 91803 | 1074.8 | 2292 | 135.7 | 532 | 13.71 | 588 | 5153 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 130 | 318 | 1743 | 48.2 | 216 | 16.5 | 120 | 0.16 | 335 | 1774 |
| csr(static) | 17 | 35 | 55 | 12.9 | 66466 | 16.1 | 78 | 0.03 | 389 | 1104 |
| lara | 464 | 488 | 939 | 30.9 | 215 | 16.2 | 241 | 0.55 | 425 | 3341 |
| vcsr | 340 | 326 | 1343 | 38.1 | 6858 | 77.2 | 142 | 0.15 | 380 | 1727 |
| dgap | 378 | 578 | 1004 | 23.2 | 161447 | 39.1 | 275 | 1.46 | 426 | 1699 |
| aspen | 16756 | 15661 | 38903 | 419.0 | 2695 | 24.4 | 1572 | 12.37 | 1712 | 8070 |
| teseo | 5114 | 3924 | 10618 | 3596.6 | 8434 | 124.0 | 1635 | 22.63 | 1821 | 9549 |
| livegraph | 41740 | 35071 | 101921 | 1150.2 | 28501 | 136.4 | 920 | 23.26 | 1122 | 9277 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 1619 ms on Graph500 and 2050 ms on uniform, against 1983 and 3341 ms node by node.

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.5–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–4.8 times smaller
  than VCSR and DGAP, and 8–10 times smaller than Teseo and LiveGraph.
- **Against the transactional structures, lara wins every column.** Teseo, LiveGraph and Aspen
  pay for a transaction or a new version per edge: 5–42 µs per insert, against lara's 0.5–0.6 µs.
  Their 1-hop reads are 3–7 times slower, and BFS and PageRank 1.8–4.3 times. Their papers report
  throughput over many threads, which this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 1.4–2.2 times faster, DGAP 1.2–1.5 times.
  - 1-hop: VCSR is 1.5–1.7 times faster; DGAP is level with lara on Graph500 and 1.1 times
    slower on uniform.
  - BFS: VCSR is 1.1–1.2 times faster and DGAP 1.2 times on Graph500, level on uniform. One run
    each, so this is within the spread: lara's own BFS on Graph500 took 202–246 ms over four runs
    that day.
  - PageRank node by node: both are 1.3–2.0 times faster; with lara's batched read, 1.1–1.3
    times.
  - Worst insert: VCSR stops for 368 ms on Graph500 and DGAP for 161 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is 0.2 ms.
  - lara's p99 insert on Graph500 (6.2 µs) is worse than theirs (1.1–1.4 µs): a hub leaf merges
    its unsorted tail once every 64 inserts.
- **Teseo, LiveGraph and Aspen keep a set of edges,** so the input's reverse pairs count once in
  them and twice in the others: about 2% of Graph500's edges.
