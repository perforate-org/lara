# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-16 with `benches/compare/run.sh` on lara-graph `f188d72`, on a cloud machine
with 4 cores of an Intel Xeon at 2.1 GHz and 15 GiB, Linux 6.18. Each figure is the least of
three interleaved rounds (petgraph: one round, and none on `power`). Graphs have 1,000,000 nodes
and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns; memory is the
growth of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 212 | 197 | 65 | 1636 |
| 1-hop in batches, per node | 124 | – | – | – |
| 2-hop, per start | 4077 | 4256 | 1272 | 155441 |
| 3-hop, per path | 1.1 | 1.6 | 0.5 | 86 |
| insert one by one, per edge | 548 | 295 | – | 35 |
| bulk build, per edge | 234 | 76 | 45 (append + freeze) | 28 |
| remove, per edge | 1034 | – | – | 54992 |
| memory, MiB | 126 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 204 | 305 | 43 | 1616 |
| 1-hop in batches, per node | 148 | – | – | – |
| 2-hop, per start | 973 | 2232 | 241 | 40178 |
| 3-hop, per path | 4.0 | 15.6 | 1.1 | 349 |
| insert one by one, per edge | 849 | 321 | – | 25 |
| bulk build, per edge | 265 | 62 | 49 (append + freeze) | 34 |
| remove, per edge | 1506 | – | – | 68792 |
| memory, MiB | 178 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 173 | 191 | 61 |
| 1-hop in batches, per node | 106 | – | – |
| 2-hop, per start | 49148 | 81251 | 28371 |
| 3-hop, per path | 0.5 | 1.1 | 0.3 |
| insert one by one, per edge | 674 | 228 | – |
| bulk build, per edge | 261 | 86 | 54 (append + freeze) |
| remove, per edge | 1507 | – | – |
| memory, MiB | 120 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 249 | 158 | 98 | 710 |
| 1-hop in batches, per node | 104 | – | – | – |
| 2-hop, per start | 2222 | 1724 | 1177 | 6756 |
| 3-hop, per path | 7.7 | 7.0 | 4.1 | 25.0 |
| insert one by one, per edge | 149 | 92 | – | 20 |
| bulk build, per edge | 221 | 57 | 35 (append + freeze) | 18 |
| remove, per edge | 812 | – | – | 555 |
| memory, MiB | 124 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays; lara on a heap reserved up front, so that
growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 575 | 544 | 1077 | 4783 | 31561 | 70126 |
| skew | graph-builder | 419 | 378 | 841 | 2376 | 6130 | 278621 |
| skew | petgraph | 125 | 132 | 222 | 1625 | 1911 | 670562 |
| labels | lara | 803 | 788 | 1389 | 1740 | 34708 | 56796 |
| labels | graph-builder | 408 | 367 | 821 | 2299 | 5904 | 295036 |
| labels | petgraph | 130 | 135 | 225 | 1711 | 2020 | 646892 |
| power | lara | 665 | 556 | 4165 | 9774 | 17652 | 59384 |
| power | graph-builder | 368 | 355 | 847 | 1640 | 7878 | 1366388 |
| power | petgraph | 141 | 149 | 241 | 2026 | 2319 | 843496 |
| ring | lara | 163 | 156 | 266 | 858 | 3806 | 56691 |
| ring | graph-builder | 107 | 83 | 225 | 315 | 449 | 4324 |
| ring | petgraph | 45 | 38 | 47 | 1501 | 1759 | 609682 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node on the skewed graphs (7% slower on `skew`, 10%
  faster on `power`, 1.5 times faster on `labels`, where graph_builder filters every edge by its
  label) and 1.6 times slower on `ring`. Multi-hop reads are faster on the skewed graphs: 2-hop
  up to 2.3 times, 3-hop 1.5–3.9 times, most on `labels`. On `ring` graph_builder is ahead
  (2-hop 1.3 times, 3-hop 1.1 times). lara takes 1.9–2.8 times less memory than graph_builder
  and 1.1–1.6 times less than petgraph, which reads 2.9–7.9 times slower.
- **A frozen CSR (oxgraph) reads 2.5–4.7 times faster** than lara node by node, and takes no
  inserts or removals: changing it means building it again. lara's batched read narrows the gap
  to 1.1–3.4 times. lara is smaller than oxgraph on three graphs and level with it on `labels`.
- **Inserts are where lara loses.** One at a time it is 1.6–3.0 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. The cost buys the sorted buckets
  that the read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 57–70 µs on every graph, where
  petgraph and graph_builder reach 0.28–1.4 ms on the skewed graphs when a vector doubles. lara's
  weak point is its p99 on `power`, 4.2 µs against 0.24–0.85 µs: a hub leaf merges its unsorted
  tail once every 64 inserts.

## Research structures

Measured 2026-12-16 with `benches/research/run.sh` on lara-graph `f188d72`, on the same machine
as above. Every structure stores the graph undirected, one edge at a time, on one thread, each
in its own transaction where it has transactions. Memory is the resident set's growth over the
inserts, per undirected edge. The latency percentiles come from one insert in 64, so the true
maximum can be higher. Each figure is from one run.

### Graph500, scale 20 (1,048,576 nodes, 16,084,507 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 83 | 253 | 1064 | 29.9 | 1598 | 14.1 | 88 | 0.35 | 260 | 1948 |
| csr(static) | 20 | 37 | 56 | 16.6 | 89445 | 16.1 | 73 | 0.06 | 258 | 1238 |
| lara | 839 | 772 | 7365 | 66.0 | 564 | 13.5 | 267 | 1.20 | 256 | 2654 |
| vcsr | 389 | 328 | 1882 | 39.8 | 634249 | 64.4 | 142 | 0.33 | 299 | 2056 |
| dgap | 526 | 611 | 1234 | 56.1 | 496 | 40.8 | 269 | 2.23 | 297 | 2389 |
| aspen | 22038 | 20960 | 51670 | 356.8 | 1998 | 16.7 | 1440 | 11.01 | 1110 | 6719 |
| teseo | 5755 | 4139 | 24471 | 3217.7 | 8751 | 111.9 | 2052 | 36.19 | 1446 | 6426 |
| livegraph | 49909 | 46897 | 117605 | 1427.4 | 2861 | 135.7 | 736 | 19.96 | 831 | 7778 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 210 | 422 | 1647 | 61.5 | 381 | 16.5 | 151 | 0.22 | 601 | 2414 |
| csr(static) | 20 | 37 | 59 | 12.2 | 81178 | 16.1 | 137 | 0.06 | 487 | 1502 |
| lara | 617 | 617 | 1282 | 72.5 | 582 | 16.2 | 351 | 0.80 | 615 | 4447 |
| vcsr | 624 | 503 | 2532 | 43.0 | 13651 | 77.2 | 167 | 0.17 | 444 | 2310 |
| dgap | 564 | 699 | 1500 | 35.1 | 263603 | 39.1 | 409 | 1.68 | 550 | 2469 |
| aspen | 21139 | 21243 | 55546 | 422.7 | 2446 | 24.4 | 1666 | 13.07 | 2195 | 10131 |
| teseo | 5750 | 4513 | 11067 | 3019.7 | 10479 | 118.3 | 1969 | 33.62 | 2280 | 3904 |
| livegraph | 48552 | 46565 | 113116 | 1366.9 | 37610 | 136.4 | 1011 | 26.16 | 1237 | 10968 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 2595 ms on Graph500 and 2926 ms on uniform, against 2654 and 4447 ms node by node.

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.5–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–4.8 times smaller
  than VCSR and DGAP, and 7–10 times smaller than Teseo and LiveGraph.
- **Against the transactional structures, lara wins nearly every column.** Teseo, LiveGraph and
  Aspen pay for a transaction or a new version per edge: 5.8–50 µs per insert, against lara's
  0.6–0.8 µs. Their 1-hop reads are 2.8–7.7 times slower and BFS 2.0–5.6 times. PageRank is
  2.3–2.9 times slower, except Teseo's on uniform, which is 1.1 times faster than lara's node by
  node and 1.3 times slower than its batched read. Their papers report throughput over many
  threads, which this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 2.2 times faster on Graph500 and level on uniform; DGAP is 1.1–1.6
    times faster.
  - 1-hop: VCSR is 1.9–2.1 times faster; DGAP is level with lara on Graph500 and 1.2 times
    slower on uniform.
  - BFS: lara is 1.2 times faster than both on Graph500; on uniform VCSR is 1.4 times faster and
    DGAP 1.1 times. One run each, so this is within the spread: lara's own BFS on Graph500 took
    239–305 ms over four runs that day.
  - PageRank node by node: both are 1.1–1.9 times faster; with lara's batched read, 1.1–1.3
    times.
  - Worst insert: VCSR stops for 634 ms on Graph500 and DGAP for 264 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is 0.6 ms.
  - lara's p99 insert on Graph500 (7.4 µs) is worse than theirs (1.2–1.9 µs): a hub leaf merges
    its unsorted tail once every 64 inserts.
- **Teseo, LiveGraph and Aspen keep a set of edges,** so the input's reverse pairs count once in
  them and twice in the others: about 2% of Graph500's edges.
