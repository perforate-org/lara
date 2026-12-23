// Aspen (ldhulipala/aspen, PLDI'19): compressed purely functional trees, versioned. Each insert
// is a batch of the edge's two directions; built serially (no Cilk). Reads go through one
// version taken after the last insert. Its removals print two lines each to std::cout, which is
// shut so that they are not timed.
#include "graph/api.h"
#include "bench.hpp"

struct G {
  versioned_graph<treeplus_graph> VG;
  uint32_t n;
  decltype(VG.acquire_version())* S = nullptr;
  explicit G(uint32_t n) : VG(empty_treeplus_graph()), n(n) {}
  void insert(uint32_t u, uint32_t v) {
    std::tuple<uintV, uintV> e[2] = {{u, v}, {v, u}};
    VG.insert_edges_batch(2, e, false, false, n, true);
  }
  void remove(uint32_t u, uint32_t v) {
    std::tuple<uintV, uintV> e[2] = {{u, v}, {v, u}};
    VG.delete_edges_batch(2, e, false, false, n, true);
  }
  void finish() { S = new decltype(VG.acquire_version())(VG.acquire_version()); }
  template <class F>
  void neigh(uint32_t u, F&& f) {
    auto mv = S->graph.find_vertex(u);
    auto call = [&](uintV, uintV w) { f((uint32_t)w); };
    if (mv.valid) mv.value.map_nghs(u, call);
  }
};

int main(int, char** argv) {
  std::cout.setstate(std::ios::failbit);
  Edges E = load(argv[1]);
  long r0 = rss_kb();
  G g(E.n);
  run("aspen", g, E, r0);
}
