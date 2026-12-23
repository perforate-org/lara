#!/bin/sh
# Runs every structure on both graphs, one process each, after build.sh: three rounds, but one of
# Aspen, Teseo and LiveGraph, whose inserts take most of the time. Then the reads over several
# threads. Writes the JSON lines to $WORK/results.jsonl and $WORK/threads.jsonl and prints the
# tables, each figure the least of the rounds. About an hour and a half at scale 20 on a 4-core
# machine.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$here/target/research}
SCALE=${SCALE:-20}
cd "$WORK"
{
    echo "# lara $(git -C "$here" rev-parse --short HEAD), $(date -u +%Y-%m-%dT%H:%MZ)"
    echo "# $(uname -srm); $(nproc) cpus; $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
} > machine.txt
for round in 1 2 3; do
    for graph in "kron$SCALE" "uniform$SCALE"; do
        ./vecvec "$graph.bin" vv
        ./vecvec "$graph.bin" csr
        ./lara_b undirected "$graph.bin"
        ./lara_b undirected "$graph.bin" weighted
        ./vcsr_b "$graph.bin"
        PMEM_IS_PMEM_FORCE=1 PMEM_NO_FLUSH=1 ./dgap_b "$graph.bin" | grep '^{'
        rm -f /dev/shm/dgap.pool
        ./radixgraph_b "$graph.bin"
        ./radixgraph_b "$graph.bin" compacted
        [ "$round" = 1 ] || continue
        ./aspen_b "$graph.bin"
        ./teseo_b "$graph.bin"
        ./livegraph_b "$graph.bin"
    done
done > results.jsonl
# The reads over several threads. The rounds' results go to standard error.
for graph in "kron$SCALE" "uniform$SCALE"; do
    ./vecvec "$graph.bin" csr threads
    ./lara_b threads "$graph.bin"
    ./lara_b threads "$graph.bin" weighted
    ./radixgraph_b "$graph.bin" threads
    ./radixgraph_b "$graph.bin" compacted threads
done > threads.jsonl
python3 "$here/table.py" results.jsonl machine.txt threads.jsonl | tee tables.md
