# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-22 with `benches/compare/run.sh` on lara-graph `313492d`, on a cloud machine
with 4 cores of an Intel Xeon at 2.1 GHz and 15 GiB, Linux 6.18. Each figure is the least of
three interleaved rounds (petgraph: one round, and none on `power`). Graphs have 1,000,000 nodes
and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns; memory is the
growth of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 176 | 172 | 61 | 1536 |
| 1-hop in batches, per node | 88 | – | – | – |
| 2-hop, per start | 3009 | 3788 | 1157 | 128359 |
| 3-hop, per path | 1.1 | 1.4 | 0.5 | 72 |
| insert one by one, per edge | 503 | 236 | – | 26 |
| bulk build, per edge | 188 | 55 | 42 (append + freeze) | 19 |
| remove, per edge | 820 | – | – | 45888 |
| memory, MiB | 126 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 169 | 196 | 39 | 1514 |
| 1-hop in batches, per node | 124 | – | – | – |
| 2-hop, per start | 858 | 1886 | 206 | 33881 |
| 3-hop, per path | 3.4 | 15 | 0.9 | 271 |
| insert one by one, per edge | 749 | 234 | – | 25 |
| bulk build, per edge | 236 | 62 | 42 (append + freeze) | 19 |
| remove, per edge | 1157 | – | – | 45958 |
| memory, MiB | 178 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | graph-builder | oxgraph |
|---|---|---|---|
| 1-hop, per node | 146 | 167 | 49 |
| 1-hop in batches, per node | 77 | – | – |
| 2-hop, per start | 42746 | 69784 | 23583 |
| 3-hop, per path | 0.4 | 0.7 | 0.2 |
| insert one by one, per edge | 559 | 163 | – |
| bulk build, per edge | 181 | 62 | 37 (append + freeze) |
| remove, per edge | 1294 | – | – |
| memory, MiB | 121 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|
| 1-hop, per node | 168 | 139 | 58 | 588 |
| 1-hop in batches, per node | 79 | – | – | – |
| 2-hop, per start | 1904 | 1573 | 598 | 6460 |
| 3-hop, per path | 6.2 | 6.5 | 2.6 | 23 |
| insert one by one, per edge | 125 | 78 | – | 19 |
| bulk build, per edge | 158 | 42 | 24 (append + freeze) | 13 |
| remove, per edge | 686 | – | – | 404 |
| memory, MiB | 124 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays; lara on a heap reserved up front, so that
growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 466 | 444 | 838 | 1292 | 27135 | 39341 |
| skew | graph-builder | 371 | 331 | 733 | 2131 | 5425 | 258967 |
| skew | petgraph | 93 | 76 | 165 | 1461 | 1642 | 584839 |
| labels | lara | 674 | 669 | 1096 | 1318 | 29512 | 40793 |
| labels | graph-builder | 359 | 320 | 711 | 2022 | 5145 | 249417 |
| labels | petgraph | 104 | 83 | 180 | 1504 | 1702 | 585528 |
| power | lara | 551 | 492 | 1184 | 5716 | 9932 | 40814 |
| power | graph-builder | 287 | 288 | 626 | 1259 | 5841 | 1053776 |
| power | petgraph | 91 | 73 | 170 | 1407 | 1596 | 538551 |
| ring | lara | 145 | 137 | 191 | 610 | 3706 | 40089 |
| ring | graph-builder | 97 | 69 | 184 | 288 | 1477 | 14988 |
| ring | petgraph | 44 | 38 | 39 | 1331 | 1498 | 578530 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node on `skew` (2% slower), 1.1 times faster on
  `power`, 1.2 times faster on `labels`, where graph_builder filters every edge by its label, and
  1.2 times slower on `ring`. Multi-hop reads are faster on the skewed graphs: 2-hop 1.3–2.2
  times, 3-hop 1.3–4.3 times, most on `labels`. On `ring` graph_builder's 2-hop is 1.2 times
  faster and 3-hop is level. lara takes 1.9–2.8 times less memory than graph_builder and 1.1–1.6
  times less than petgraph, whose one-hop reads are 3.5–9.0 times slower.
- **A frozen CSR (oxgraph) reads 2.9–4.4 times faster** than lara node by node at one hop, and
  takes no inserts or removals: changing it means building it again. lara's batched read narrows
  the gap to 1.4–3.2 times. lara is smaller than oxgraph on three graphs and level with it on
  `labels`.
- **Inserts are where lara loses.** One at a time it is 1.6–3.4 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. The cost buys the sorted buckets
  that the read and memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 39–41 µs on every graph, where
  petgraph and graph_builder reach 0.25–1.1 ms on the skewed graphs when a vector doubles. lara's
  weak point is its p99.9 on `power`, 5.7 µs against graph_builder's 1.3 µs: a hub leaf merges
  its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour. Its p99
  there is 1.2 µs against 0.6 µs.

## Research structures

Measured 2026-12-22 with `benches/research/run.sh` on lara-graph `313492d`, on the same machine
as above. Every structure stores the graph undirected, one edge at a time, on one thread, each
in its own transaction where it has transactions. Memory is the resident set's growth over the
inserts, per undirected edge. The latency percentiles come from one insert in 64, so the true
maximum can be higher. Each figure is from one run.

### Graph500, scale 20 (1,048,576 nodes, 16,084,507 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 58 | 204 | 875 | 25.1 | 67 | 14.1 | 62 | 0.24 | 180 | 1344 |
| csr(static) | 18 | 37 | 56 | 8.4 | 65723 | 16.1 | 47 | 0.04 | 172 | 876 |
| lara | 598 | 573 | 4640 | 33.5 | 307 | 13.6 | 179 | 0.90 | 191 | 1862 |
| vcsr | 249 | 244 | 1271 | 28.9 | 346692 | 64.4 | 89 | 0.26 | 203 | 1301 |
| dgap | 387 | 524 | 1024 | 44.0 | 221 | 40.8 | 171 | 1.57 | 200 | 1222 |
| aspen | 17158 | 16436 | 33900 | 166.6 | 1168 | 16.7 | 975 | 9.55 | 756 | 4342 |
| teseo | 4166 | 3076 | 17481 | 2808.7 | 5565 | 116.6 | 1561 | 21.25 | 1173 | 7349 |
| livegraph | 38284 | 34152 | 86852 | 733.0 | 2880 | 135.7 | 533 | 13.64 | 555 | 4947 |

### Uniform, scale 20 (1,048,576 nodes, 16,777,090 undirected edges)

| library | insert ns/edge | p50 ns | p99 ns | p99.99 µs | max µs | memory B/edge | 1-hop ns | scan ns/edge | BFS ms | PR×10 ms |
|---|---|---|---|---|---|---|---|---|---|---|
| vector<vector> | 118 | 308 | 1754 | 35.3 | 157 | 16.5 | 105 | 0.15 | 322 | 1764 |
| csr(static) | 17 | 37 | 56 | 11.5 | 66351 | 16.1 | 76 | 0.04 | 379 | 1177 |
| lara | 467 | 495 | 937 | 29.4 | 108 | 16.2 | 250 | 0.53 | 430 | 3481 |
| vcsr | 332 | 321 | 1322 | 31.3 | 7197 | 77.2 | 142 | 0.15 | 368 | 1749 |
| dgap | 375 | 567 | 975 | 22.5 | 155495 | 39.1 | 264 | 1.47 | 391 | 1626 |
| aspen | 15363 | 15217 | 29031 | 153.2 | 1233 | 24.5 | 1329 | 11.93 | 1602 | 7048 |
| teseo | 4060 | 3279 | 7409 | 2587.3 | 9330 | 123.5 | 1503 | 24.90 | 1738 | 9659 |
| livegraph | 39271 | 34339 | 90617 | 693.7 | 28734 | 136.4 | 922 | 23.74 | 1124 | 8855 |

lara also ran PageRank reading 256 nodes per call (`neighbors_each`), which prefetches across
nodes: 1530 ms on Graph500 and 1994 ms on uniform, against 1862 and 3481 ms node by node.

### Reading

- **Memory: lara is the smallest of the structures that take updates,** at 13.6–16.2 bytes per
  undirected edge, both directions stored: as small as a vector per node, 2.4–4.8 times smaller
  than VCSR and DGAP, and 8–10 times smaller than Teseo and LiveGraph.
- **Against the transactional structures, lara wins every column.** Teseo, LiveGraph and Aspen
  pay for a transaction or a new version per edge: 4.1–39 µs per insert, against lara's
  0.5–0.6 µs. Their 1-hop reads are 3.0–8.7 times slower, BFS 2.6–6.1 times and PageRank 2.0–3.9
  times. Their papers report throughput over many threads, which this does not measure.
- **Against the packed-memory-array CSRs (VCSR, DGAP), lara loses on raw speed** and wins on
  memory and worst cases:
  - Mean insert: VCSR is 2.4 times faster on Graph500 and 1.4 times on uniform; DGAP is 1.5 and
    1.2 times faster.
  - 1-hop: VCSR is 1.8–2.0 times faster; DGAP is level with lara.
  - BFS: level on Graph500, where the three are within 6%; on uniform VCSR is 1.2 times faster
    and DGAP 1.1 times. One run each, so this is within the spread: lara's own BFS on Graph500
    took 191–207 ms over three runs that day.
  - PageRank node by node: both are 1.4–2.1 times faster; with lara's batched read, 1.1–1.3
    times.
  - Worst insert: VCSR stops for 347 ms on Graph500 and DGAP for 155 ms on uniform, when they
    rebuild or resize the whole array. lara's worst sampled insert is 0.3 ms.
  - lara's p99 insert on Graph500 (4.6 µs) is worse than theirs (1.0–1.3 µs): a hub leaf merges
    its tail when 64 inserts have filled it, and a full leaf moves edges to a neighbour.
- **Teseo, LiveGraph and Aspen keep a set of edges,** so the input's reverse pairs count once in
  them and twice in the others: about 2% of Graph500's edges.
