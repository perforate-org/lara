#!/bin/sh
# Fetches the research structures at the commits measured, builds each with the driver in
# harness/, builds lara's driver (../compare), and writes the two graphs. Everything goes under
# $WORK (default target/research). Needs, on Ubuntu 24.04:
#
#   apt-get install g++ autoconf automake libtool autoconf-archive \
#       libnuma-dev libevent-dev libtbb-dev libpmemobj-dev
#
# SCALE (default 20) sets the graphs' size: 2^SCALE nodes, 16 edges per node before duplicates
# are dropped.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-$here/target/research}
SCALE=${SCALE:-20}
mkdir -p "$WORK" && cd "$WORK"

fetch() { # <directory> <github repository> <commit>
    [ -d "$1/.git" ] && [ "$(git -C "$1" rev-parse HEAD)" = "$3" ] && return
    rm -rf "$1" && git init -q "$1"
    git -C "$1" fetch -q --depth 1 "https://github.com/$2.git" "$3"
    git -C "$1" checkout -q FETCH_HEAD
}
fetch vcsr DIR-LAB/VCSR 7c004d115197eab0002b641290616addc4569124
fetch dgap DIR-LAB/DGAP 6f09a6c5db83600c8d9f63e603585ee64eb7644a
fetch teseo cwida/teseo 2c37c2831c4d2acaaa838a86e1318363ce68c45b
fetch livegraph thu-pacman/LiveGraph eea5a40ce6ee443f901e44323c1119f59113eaf3
fetch aspen ldhulipala/aspen ecc3193da05aef3b4e5f5de7cab77b215c0b8211
fetch radixgraph ForwardStar/RadixGraph 9feba538841c000364b07117c2494646ab0b0740

h=$here/harness
cxx="g++ -O3 -DNDEBUG -std=c++17 -march=native -w -I$h"

$cxx "$h/gen.cpp" -o gen
$cxx -fopenmp "$h/vecvec.cpp" -o vecvec
$cxx -fopenmp -Ivcsr/vcsr/src "$h/vcsr.cpp" -o vcsr_b
# DGAP reserves a 512 GiB pool; 6 GiB holds a scale-20 graph and fits /dev/shm.
sed -i 's|^#define DB_POOL_SIZE .*|#define DB_POOL_SIZE (((size_t)6) << 30)|' dgap/dgap/src/util.h
$cxx -fopenmp -Idgap/dgap/src "$h/dgap.cpp" -o dgap_b -lpmemobj -lpmem
# Teseo's release build, as its README gives it. Its sources need <cstdint> included, which
# newer compilers no longer pull in through other headers; CXXFLAGS replaces the configure
# script's own, so the release flags are repeated.
if [ ! -f teseo/build/libteseo.a ]; then
    (cd teseo && autoreconf -iv > /dev/null 2>&1 && mkdir -p build && cd build &&
        CXXFLAGS="-O3 -march=native -mtune=native -fno-stack-protector -include cstdint" \
            ../configure --enable-optimize --disable-debug > /dev/null && make -j"${JOBS:-$(nproc)}" > /dev/null)
fi
$cxx -pthread -Iteseo/include -Iteseo/build/include "$h/teseo.cpp" teseo/build/libteseo.a \
    -o teseo_b -lnuma -levent_core -levent_pthreads
# LiveGraph's library is two sources; its CMake build needs a FindTBB that newer TBBs break.
$cxx -fopenmp -pthread -Ilivegraph "$h/livegraph.cpp" livegraph/src/graph.cpp \
    livegraph/src/transaction.cpp -o livegraph_b -ltbb
# Aspen's flags from its makefile, built serially (no PFLAGS).
$cxx -DEDGELONG -mcx16 -DUSEMALLOC -Iaspen/code "$h/aspen.cpp" -o aspen_b -ldl
# RadixGraph's sources are C++20; the later -std wins. Its CMake build adds its analytics.
rg=radixgraph/src
$cxx -std=c++20 -fopenmp -I$rg "$h/radixgraph.cpp" $rg/radixgraph.cpp $rg/sort.cpp $rg/utils.cpp \
    -o radixgraph_b -ltbb

cargo build --release --locked --manifest-path "$here/../compare/Cargo.toml" \
    --target-dir "$WORK/compare"
ln -sf "$WORK/compare/release/lara-graph-compare" lara_b

[ -f "kron$SCALE.bin" ] || ./gen kron "$SCALE" 16 "kron$SCALE.bin"
[ -f "uniform$SCALE.bin" ] || ./gen uniform "$SCALE" 16 "uniform$SCALE.bin"
echo "built in $WORK"
