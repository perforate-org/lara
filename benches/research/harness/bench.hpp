// The driver every structure runs: the same edges inserted one at a time, then the same reads.
// A structure supplies `insert(u, v)`, which adds the undirected edge, `finish()`, which readies
// it for reading, and `neigh(u, f)`, which calls `f` with each neighbour of `u`; one that takes
// removals also supplies `remove(u, v)`. lara's side is `benches/compare/src/research.rs`, which
// prints the same line.
#pragma once
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <type_traits>
#include <unistd.h>
#include <utility>
#include <vector>

// The edge file gen.cpp writes: u32 node count, u64 edge count, then each edge as two u32s.
struct Edges {
  uint32_t n = 0;
  std::vector<uint32_t> e;
  uint64_t m() const { return e.size() / 2; }
};

inline Edges load(const char* path) {
  Edges edges;
  uint64_t m = 0;
  FILE* f = fopen(path, "rb");
  bool ok = f && fread(&edges.n, 4, 1, f) == 1 && fread(&m, 8, 1, f) == 1;
  edges.e.resize(2 * m);
  ok = ok && fread(edges.e.data(), 4, 2 * m, f) == 2 * m;
  if (f) fclose(f);
  if (!ok) {
    fprintf(stderr, "cannot read %s\n", path);
    exit(1);
  }
  return edges;
}

inline long rss_kb() {
  long size = 0, resident = 0;
  FILE* f = fopen("/proc/self/statm", "r");
  if (!f || fscanf(f, "%ld %ld", &size, &resident) != 2) resident = 0;
  if (f) fclose(f);
  return resident * sysconf(_SC_PAGESIZE) / 1024;
}

inline double now() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

// Inserts every edge, timing one insert in 64 into `lat`, which it sorts.
template <class G>
void insert_all(G& g, const Edges& E, std::vector<double>& lat) {
  lat.reserve(E.m() / 64 + 1);
  for (uint64_t i = 0; i < E.m(); i++) {
    double a = (i & 63) == 0 ? now() : 0;
    g.insert(E.e[2 * i], E.e[2 * i + 1]);
    if ((i & 63) == 0) lat.push_back(now() - a);
  }
  std::sort(lat.begin(), lat.end());
}

// Every node's degree, counted by reading its neighbours.
template <class G>
std::vector<uint32_t> degrees(G& g, uint32_t n) {
  std::vector<uint32_t> deg(n);
  for (uint32_t u = 0; u < n; u++) g.neigh(u, [&](uint32_t) { deg[u]++; });
  return deg;
}

// Breadth-first search from `src`; how many nodes it reaches.
template <class G>
uint64_t bfs(G& g, uint32_t n, uint32_t src) {
  std::vector<int32_t> dist(n, -1);
  std::vector<uint32_t> fr{src}, nx;
  dist[src] = 0;
  uint64_t seen = 1;
  auto reach = [&](uint32_t u, uint32_t v) {
    if (dist[v] >= 0) return;
    dist[v] = dist[u] + 1;
    nx.push_back(v);
    seen++;
  };
  while (!fr.empty()) {
    nx.clear();
    for (uint32_t u : fr) g.neigh(u, [&](uint32_t v) { reach(u, v); });
    fr.swap(nx);
  }
  return seen;
}

// Ten push iterations of PageRank.
template <class G>
void pagerank(G& g, const std::vector<uint32_t>& deg) {
  size_t n = deg.size();
  std::vector<double> pr(n, 1.0 / n), nxp(n);
  for (int it = 0; it < 10; it++) {
    std::fill(nxp.begin(), nxp.end(), 0.15 / n);
    for (uint32_t u = 0; u < n; u++) {
      double c = deg[u] ? 0.85 * pr[u] / deg[u] : 0;
      if (deg[u]) g.neigh(u, [&](uint32_t v) { nxp[v] += c; });
    }
    pr.swap(nxp);
  }
}

// Whether a structure has `remove(u, v)`.
template <class G, class = void>
struct removes : std::false_type {};
template <class G>
struct removes<G, std::void_t<decltype(std::declval<G&>().remove(0u, 0u))>> : std::true_type {};

// Removes one inserted edge in ten, one at a time, and prints the time each took and how many
// neighbours are left, both directions counted.
template <class G>
void remove_tenth(G& g, const Edges& E) {
  if constexpr (removes<G>::value) {
    uint64_t count = 0;
    double a = now();
    for (uint64_t i = 0; i < E.m(); i += 10, count++) g.remove(E.e[2 * i], E.e[2 * i + 1]);
    double t = now() - a;
    g.finish();
    uint64_t left = 0;
    for (uint32_t d : degrees(g, E.n)) left += d;
    printf(",\"remove_ns\":%.1f,\"edges_left\":%lu", t / count * 1e9, left);
  }
}

// Inserts every edge, then reads: 1-hop from a million random nodes, the degree of every node,
// BFS from the node of highest degree and ten push iterations of PageRank. Then it removes a
// tenth of the edges, where the structure can. `rss0` is the resident memory before the
// structure was made.
template <class G>
void run(const char* name, G& g, const Edges& E, long rss0) {
  uint64_t m = E.m();
  std::vector<double> lat;
  double a = now();
  insert_all(g, E, lat);
  double tins = now() - a;
  long mem = rss_kb() - rss0;
  a = now();
  g.finish();
  double tfin = now() - a;
  long ready = rss_kb() - rss0;

  uint32_t n = E.n;
  std::mt19937 r(7);
  std::vector<uint32_t> q(1000000);
  for (auto& x : q) x = r() % n;
  a = now();
  uint64_t s = 0;
  for (uint32_t u : q) g.neigh(u, [&](uint32_t v) { s += v; });
  double t1 = now() - a;

  a = now();
  std::vector<uint32_t> deg = degrees(g, n);
  double tscan = now() - a;
  uint64_t tot = 0;
  for (uint32_t d : deg) tot += d;
  uint32_t src = std::max_element(deg.begin(), deg.end()) - deg.begin();
  a = now();
  uint64_t seen = bfs(g, n, src);
  double tbfs = now() - a;
  a = now();
  pagerank(g, deg);
  double tpr = now() - a;

  size_t k = lat.size();
  printf(
      "{\"lib\":\"%s\",\"m\":%lu,\"insert_ns\":%.1f,\"p50_ns\":%.0f,\"p99_ns\":%.0f,"
      "\"p9999_ns\":%.0f,\"max_us\":%.1f,\"mem_mib\":%.1f,\"B_per_edge\":%.1f,\"hop1_ns\":%.1f,"
      "\"scan_ns_per_edge\":%.2f,\"bfs_ms\":%.1f,\"bfs_seen\":%lu,\"pr10_ms\":%.1f,"
      "\"edges_seen\":%lu,\"chk\":%lu,\"finish_ms\":%.1f,\"ready_B_per_edge\":%.1f",
      name, m, tins / m * 1e9, lat[k / 2] * 1e9, lat[k * 99 / 100] * 1e9,
      lat[k * 9999 / 10000] * 1e9, lat[k - 1] * 1e6, mem / 1024.0, mem * 1024.0 / m,
      t1 / q.size() * 1e9, tscan / tot * 1e9, tbfs * 1e3, seen, tpr * 1e3, tot, s, tfin * 1e3,
      ready * 1024.0 / m);
  remove_tenth(g, E);
  printf("}\n");
}

// Whether `word` is among the arguments after the edge file.
inline bool asked(int argc, char** argv, const char* word) {
  for (int i = 2; i < argc; i++)
    if (!strcmp(argv[i], word)) return true;
  return false;
}
