#!/bin/sh
# Runs the whole comparison: three rounds of every library on every graph, interleaved so that a
# slow spell of the machine falls on all of them, then each library's insert latency. Writes the
# raw output to $OUT (default target/compare-<date>) and prints the tables. One to two hours at
# the default size (1M nodes, 10M edges) on a 4-core machine; NODES and EDGES change it.
set -eu
cd "$(dirname "$0")"
NODES=${NODES:-1000000}
EDGES=${EDGES:-10000000}
OUT=${OUT:-target/compare-$(date +%Y-%m-%d)}
mkdir -p "$OUT"
cargo build --release --locked
bin=target/release/lara-graph-compare
{
    echo "# lara $(git rev-parse --short HEAD), $(date -u +%Y-%m-%dT%H:%MZ)"
    echo "# $(uname -srm); $(nproc) cpus; $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
} > "$OUT/machine.txt"
for round in 1 2 3; do
    for graph in skew labels power ring; do
        for library in lara lara-old graph-builder oxgraph petgraph; do
            # petgraph's reads and removals take minutes per run, and its hubs' 2-hop reads on
            # the power-law graph far longer: one round, no power-law graph.
            if [ "$library" = petgraph ] && { [ "$round" != 1 ] || [ "$graph" = power ]; }; then
                continue
            fi
            echo "### $round"
            "$bin" ops "$library" "$graph" "$NODES" "$EDGES"
            [ "$library" = oxgraph ] || "$bin" bulk "$library" "$graph" "$NODES" "$EDGES"
        done
    done
done > "$OUT/ops.txt" 2>&1
for graph in skew labels power ring; do
    for library in lara lara-old graph-builder petgraph; do
        "$bin" latency "$library" "$graph" "$NODES" "$EDGES"
    done
done > "$OUT/latency.txt" 2>&1
python3 table.py "$OUT" | tee "$OUT/tables.md"
