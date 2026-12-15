// The driver every structure runs: the same edges inserted one at a time, then the same reads.
// A structure supplies `insert(u, v)`, which adds the undirected edge, `finish()`, which readies
// it for reading, and `neigh(u, f)`, which calls `f` with each neighbour of `u`. lara's side is
// `benches/compare/src/research.rs`, which prints the same line.
#pragma once
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <unistd.h>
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

// Inserts every edge, timing one insert in 64; then 1-hop from a million random nodes, the degree
// of every node, BFS from the node of highest degree and ten push iterations of PageRank.
// `rss0` is the resident memory before the structure was made.
template <class G>
void run(const char* name, G& g, const Edges& E, long rss0) {
  uint64_t m = E.m();
  std::vector<double> lat;
  lat.reserve(m / 64 + 1);
  double t0 = now();
  for (uint64_t i = 0; i < m; i++) {
    if ((i & 63) == 0) {
      double a = now();
      g.insert(E.e[2 * i], E.e[2 * i + 1]);
      lat.push_back(now() - a);
    } else {
      g.insert(E.e[2 * i], E.e[2 * i + 1]);
    }
  }
  double tins = now() - t0;
  long mem = rss_kb() - rss0;
  g.finish();
  std::sort(lat.begin(), lat.end());

  uint32_t n = E.n;
  std::mt19937 r(7);
  std::vector<uint32_t> q(1000000);
  for (auto& x : q) x = r() % n;
  double a = now();
  uint64_t s = 0;
  for (uint32_t u : q) g.neigh(u, [&](uint32_t v) { s += v; });
  double t1 = now() - a;

  std::vector<uint32_t> deg(n);
  a = now();
  uint64_t tot = 0;
  for (uint32_t u = 0; u < n; u++) {
    uint32_t d = 0;
    g.neigh(u, [&](uint32_t) { d++; });
    deg[u] = d;
    tot += d;
  }
  double tscan = now() - a;

  uint32_t src = std::max_element(deg.begin(), deg.end()) - deg.begin();
  std::vector<int32_t> dist(n, -1);
  std::vector<uint32_t> fr{src}, nx;
  dist[src] = 0;
  uint64_t seen = 1;
  a = now();
  while (!fr.empty()) {
    nx.clear();
    for (uint32_t u : fr)
      g.neigh(u, [&](uint32_t v) {
        if (dist[v] < 0) {
          dist[v] = dist[u] + 1;
          nx.push_back(v);
          seen++;
        }
      });
    fr.swap(nx);
  }
  double tbfs = now() - a;

  std::vector<double> pr(n, 1.0 / n), nxp(n);
  a = now();
  for (int it = 0; it < 10; it++) {
    std::fill(nxp.begin(), nxp.end(), 0.15 / n);
    for (uint32_t u = 0; u < n; u++) {
      if (!deg[u]) continue;
      double c = 0.85 * pr[u] / deg[u];
      g.neigh(u, [&](uint32_t v) { nxp[v] += c; });
    }
    pr.swap(nxp);
  }
  double tpr = now() - a;

  size_t k = lat.size();
  printf(
      "{\"lib\":\"%s\",\"m\":%lu,\"insert_ns\":%.1f,\"p50_ns\":%.0f,\"p99_ns\":%.0f,"
      "\"p9999_ns\":%.0f,\"max_us\":%.1f,\"mem_mib\":%.1f,\"B_per_edge\":%.1f,\"hop1_ns\":%.1f,"
      "\"scan_ns_per_edge\":%.2f,\"bfs_ms\":%.1f,\"bfs_seen\":%lu,\"pr10_ms\":%.1f,"
      "\"edges_seen\":%lu,\"chk\":%lu}\n",
      name, m, tins / m * 1e9, lat[k / 2] * 1e9, lat[k * 99 / 100] * 1e9,
      lat[k * 9999 / 10000] * 1e9, lat[k - 1] * 1e6, mem / 1024.0, mem * 1024.0 / m,
      t1 / q.size() * 1e9, tscan / tot * 1e9, tbfs * 1e3, seen, tpr * 1e3, tot, s);
}
