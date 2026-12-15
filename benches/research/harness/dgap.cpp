// DGAP (DIR-LAB/DGAP, SC'23): a packed-memory-array CSR for persistent memory, through PMDK.
// Run with its pool on /dev/shm and PMEM_IS_PMEM_FORCE=1 PMEM_NO_FLUSH=1, so that it works as
// DRAM without flushes. Like VCSR it starts from one placeholder edge pair (0,1).
#include "bench.hpp"
#include "benchmark.h"

struct G {
  WGraph* g;
  explicit G(uint32_t n) {
    pvector<EdgePair<NodeID, WNode>> el(2);
    el[0] = EdgePair<NodeID, WNode>(0, WNode(1));
    el[1] = EdgePair<NodeID, WNode>(1, WNode(0));
    unlink("/dev/shm/dgap.pool");
    g = new WGraph("/dev/shm/dgap.pool", el, true, 2, n);
  }
  void insert(uint32_t u, uint32_t v) {
    g->insert(u, v);
    g->insert(v, u);
  }
  void finish() {}
  template <class F>
  void neigh(uint32_t u, F&& f) {
    for (auto x : g->out_neigh(u)) f((uint32_t)x.v);
  }
};

int main(int, char** argv) {
  Edges E = load(argv[1]);
  long r0 = rss_kb();
  G g(E.n);
  run("dgap", g, E, r0);
}
