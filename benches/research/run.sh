#!/bin/sh
# Runs every structure on both graphs, one process each, after build.sh. Writes the JSON lines
# to $WORK/results.jsonl and prints the tables. About an hour at scale 20 on a 4-core machine,
# most of it LiveGraph's and Aspen's inserts.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$here/target/research}
SCALE=${SCALE:-20}
cd "$WORK"
{
    echo "# lara $(git -C "$here" rev-parse --short HEAD), $(date -u +%Y-%m-%dT%H:%MZ)"
    echo "# $(uname -srm); $(nproc) cpus; $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
} > machine.txt
for graph in "kron$SCALE" "uniform$SCALE"; do
    ./vecvec "$graph.bin" vv
    ./vecvec "$graph.bin" csr
    ./lara_b undirected "$graph.bin"
    ./vcsr_b "$graph.bin"
    PMEM_IS_PMEM_FORCE=1 PMEM_NO_FLUSH=1 ./dgap_b "$graph.bin" | grep '^{'
    rm -f /dev/shm/dgap.pool
    ./aspen_b "$graph.bin" | grep '^{'
    ./teseo_b "$graph.bin"
    ./livegraph_b "$graph.bin"
done > results.jsonl
python3 "$here/table.py" results.jsonl machine.txt | tee tables.md
