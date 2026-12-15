# Benchmarks

How lara-graph compares with other graph stores: Rust graph libraries, and dynamic graph
structures from the research literature. The code that measured every figure here is in
[`benches/`](../benches/README.md), which also says what each run does and how to run it again.

These are figures from one machine on one day. They age as the code changes, and a cloud machine
varies by tens of percent between runs, so compare figures within a table, not across tables or
with other runs. Wins and losses are both shown.

## Rust graph libraries

Measured 2026-12-15 with `benches/compare/run.sh` on lara-graph `e651d8f`, on a cloud machine
with 4 cores of an Intel Xeon at 2.1 GHz and 15 GiB, Linux 6.18. Each figure is the least of
three interleaved rounds (petgraph: one round, and none on `power`). Graphs have 1,000,000 nodes
and 10,000,000 directed edges; reads are of one label, outgoing. Times are ns; memory is the growth
of the resident set while building, in MiB.

### `skew` (heavy-tailed degrees)

| | lara | lara-old | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|---|
| 1-hop, per node | 160 | 266 | 170 | 57 | 1462 |
| 1-hop in batches, per node | 78 | 95 | – | – | – |
| 2-hop, per start | 2674 | 6374 | 3506 | 1124 | 137960 |
| 3-hop, per path | 0.9 | 3.4 | 1.3 | 0.4 | 70 |
| insert one by one, per edge | 458 | 511 | 228 | – | 25 |
| bulk build, per edge | 176 | 134 | 44 | 39 (append + freeze) | 20 |
| remove, per edge | 795 | 1039 | – | – | 42381 |
| memory, MiB | 126 | 127 | 340 | 157 | 202 |

### `labels` (`skew` with four labels)

| | lara | lara-old | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|---|
| 1-hop, per node | 172 | 189 | 185 | 40 | 1477 |
| 1-hop in batches, per node | 120 | 80 | – | – | – |
| 2-hop, per start | 822 | 1226 | 1845 | 205 | 33451 |
| 3-hop, per path | 3.2 | 6.9 | 14.3 | 0.9 | 260 |
| insert one by one, per edge | 707 | 850 | 237 | – | 25 |
| bulk build, per edge | 284 | 183 | 52 | 42 (append + freeze) | 25 |
| remove, per edge | 1214 | 1273 | – | – | 43529 |
| memory, MiB | 179 | 204 | 340 | 176 | 202 |

### `power` (power law, exponent 2.1)

| | lara | lara-old | graph-builder | oxgraph |
|---|---|---|---|---|
| 1-hop, per node | 141 | 229 | 152 | 43 |
| 1-hop in batches, per node | 82 | 94 | – | – |
| 2-hop, per start | 44311 | 173720 | 64896 | 21904 |
| 3-hop, per path | 0.4 | 2.2 | 0.7 | 0.2 |
| insert one by one, per edge | 516 | 684 | 158 | – |
| bulk build, per edge | 177 | 150 | 62 | 35 (append + freeze) |
| remove, per edge | 1267 | 1946 | – | – |
| memory, MiB | 120 | 147 | 316 | 168 |

### `ring` (ten edges per node)

| | lara | lara-old | graph-builder | oxgraph | petgraph |
|---|---|---|---|---|---|
| 1-hop, per node | 149 | 238 | 131 | 48 | 581 |
| 1-hop in batches, per node | 66 | 86 | – | – | – |
| 2-hop, per start | 1688 | 2473 | 1473 | 454 | 5969 |
| 3-hop, per path | 5.4 | 11.3 | 5.8 | 2.0 | 20.7 |
| insert one by one, per edge | 119 | 182 | 75 | – | 17 |
| bulk build, per edge | 151 | 126 | 39 | 20 (append + freeze) | 11 |
| remove, per edge | 693 | 932 | – | – | 348 |
| memory, MiB | 124 | 123 | 352 | 157 | 202 |

### Insert latency, ns

Every insert timed, each the least of three replays; lara on a heap reserved up front, so that
growing the memory never copies it.

| graph | library | mean | p50 | p99 | p99.9 | p99.99 | max |
|---|---|---|---|---|---|---|---|
| skew | lara | 463 | 432 | 845 | 3855 | 27429 | 39831 |
| skew | lara-old | 442 | 413 | 746 | 958 | 30700 | 486950 |
| skew | graph-builder | 355 | 317 | 709 | 2002 | 5136 | 255574 |
| skew | petgraph | 90 | 71 | 162 | 1400 | 1579 | 520320 |
| labels | lara | 663 | 655 | 1093 | 1353 | 29978 | 43357 |
| labels | lara-old | 674 | 648 | 1102 | 1314 | 30406 | 447326 |
| labels | graph-builder | 361 | 322 | 715 | 2059 | 5203 | 254612 |
| labels | petgraph | 97 | 76 | 174 | 1439 | 1630 | 538886 |
| power | lara | 496 | 418 | 3193 | 7133 | 12515 | 45258 |
| power | lara-old | 570 | 464 | 833 | 28379 | 63007 | 437458 |
| power | graph-builder | 273 | 277 | 602 | 1219 | 5850 | 1066404 |
| power | petgraph | 88 | 70 | 168 | 1416 | 1587 | 548064 |
| ring | lara | 134 | 132 | 178 | 563 | 3995 | 40500 |
| ring | lara-old | 165 | 133 | 354 | 377 | 24292 | 39915 |
| ring | graph-builder | 85 | 62 | 173 | 227 | 388 | 2845 |
| ring | petgraph | 38 | 33 | 37 | 1197 | 1347 | 542696 |

### Reading

- **Against the other stores that take updates, lara reads fast and is small.** One hop by node
  is on par with graph_builder's vector per node (7% faster on three graphs, 14% slower on
  `ring`). Multi-hop reads are faster on the skewed graphs: 2-hop 1.3–2.2 times, 3-hop 1.4–4.5
  times, most on `labels`, where graph_builder filters every edge by its label. On `ring` they are
  even (2-hop 15% slower, 3-hop 7% faster). lara takes 1.9–2.8 times less memory than
  graph_builder and 1.1–1.6 times less than petgraph, which reads 4–9 times slower.
- **Against the lara-graph it replaced,** reads are faster everywhere (1-hop 1.1–1.7 times, 3-hop
  2–5.5 times) except batched 1-hop on `labels` (1.5 times slower), and memory is the same or
  smaller.
- **A frozen CSR (oxgraph) reads 2.8–4.3 times faster** than lara node by node, and takes no
  inserts or removals: changing it means building it again. lara's batched read narrows the gap
  to 1.4–3 times. lara is smaller than oxgraph on three graphs of four.
- **Inserts are where lara loses.** One at a time it is 1.6–3.3 times slower than graph_builder
  and far slower than petgraph, which appends to an edge list. Its bulk build is 1.2–1.6 times
  slower than the lara-graph it replaced. The cost buys the sorted buckets that the read and
  memory figures come from.
- **The slowest inserts are short.** lara's worst insert is 40–45 µs on every graph. The others
  reach 0.25–1 ms on the skewed graphs, when a vector doubles (petgraph, graph_builder) or a hub
  index is merged (the old lara-graph). lara's weak point is its p99 on `power`, 3.2 µs against
  0.6–0.8 µs: a hub leaf merges its unsorted tail once every 64 inserts.

## Research structures

Pending: the run of `benches/research/run.sh` on the same machine.
