// Baselines: a vector of neighbours per node (`vecvec <edges> vv`), and a static CSR built after
// every insert (`vecvec <edges> csr`), whose inserts only append to a list. `threads` after either
// times its reads over several threads instead.
#include "threads.hpp"

struct Lists {
  std::vector<std::vector<uint32_t>> a;
  explicit Lists(uint32_t n) : a(n) {}
  void insert(uint32_t u, uint32_t v) {
    a[u].push_back(v);
    a[v].push_back(u);
  }
  void remove(uint32_t u, uint32_t v) {
    drop(a[u], v);
    drop(a[v], u);
  }
  static void drop(std::vector<uint32_t>& list, uint32_t x) {
    auto at = std::find(list.begin(), list.end(), x);
    if (at != list.end()) *at = list.back(), list.pop_back();
  }
  void finish() {}
  template <class F>
  void neigh(uint32_t u, F&& f) {
    for (uint32_t v : a[u]) f(v);
  }
};

struct Csr {
  uint32_t n;
  std::vector<uint64_t> off;
  std::vector<uint32_t> adj;
  std::vector<std::pair<uint32_t, uint32_t>> pending;
  explicit Csr(uint32_t n) : n(n) {}
  void insert(uint32_t u, uint32_t v) {
    pending.push_back({u, v});
    pending.push_back({v, u});
  }
  void finish() {
    off.assign(n + 1, 0);
    for (auto& p : pending) off[p.first + 1]++;
    for (uint32_t i = 0; i < n; i++) off[i + 1] += off[i];
    adj.resize(pending.size());
    auto at = off;
    for (auto& p : pending) adj[at[p.first]++] = p.second;
    std::vector<std::pair<uint32_t, uint32_t>>().swap(pending);
  }
  template <class F>
  void neigh(uint32_t u, F&& f) {
    for (uint64_t i = off[u]; i < off[u + 1]; i++) f(adj[i]);
  }
};

int main(int argc, char** argv) {
  Edges E = load(argv[1]);
  long r0 = rss_kb();
  bool threads = asked(argc, argv, "threads");
  if (asked(argc, argv, "csr")) {
    Csr g(E.n);
    threads ? run_threads("csr(static)", g, E) : run("csr(static)", g, E, r0);
  } else {
    Lists g(E.n);
    threads ? run_threads("vector<vector>", g, E) : run("vector<vector>", g, E, r0);
  }
}
