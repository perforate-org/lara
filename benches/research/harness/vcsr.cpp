// VCSR (DIR-LAB/VCSR, CCGrid'22): a vertex-centric packed-memory-array CSR. Built from its
// `vcsr/src` headers. Its graph starts from one placeholder edge pair (0,1), as its own loader
// requires a non-empty list.
#include "bench.hpp"
#include "benchmark.h"

struct G {
  WGraph* g;
  explicit G(uint32_t n) {
    pvector<EdgePair<NodeID, WNode>> el(2);
    el[0] = EdgePair<NodeID, WNode>(0, WNode(1, 1, 0));
    el[1] = EdgePair<NodeID, WNode>(1, WNode(0, 1, 0));
    g = new WGraph(el, true, 2, n);
  }
  void insert(uint32_t u, uint32_t v) {
    g->insert(u, v, 1);
    g->insert(v, u, 1);
  }
  void finish() {}
  template <class F>
  void neigh(uint32_t u, F&& f) {
    for (auto& x : g->out_neigh(u)) f((uint32_t)x.v);
  }
};

int main(int, char** argv) {
  Edges E = load(argv[1]);
  long r0 = rss_kb();
  G g(E.n);
  run("vcsr", g, E, r0);
}
