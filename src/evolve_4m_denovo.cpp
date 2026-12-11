// evolve_4m_denovo.cpp -- Phase 4M 100% Zero-DNA (De Novo) Schur-6 Local Search Engine
//
// ZERO seeds are ever loaded from the legacy 8,267 c=1 pool for search initialization!
// (Legacy checkpoints are optionally read ONLY as a read-only distance ruler for
//  `min_hamming_to_old_pool` telemetry when saving De Novo discoveries.)
//
// Three 4-core De Novo modes (12 cores total):
//   1. B1_RAMP       : Scratch random 6-coloring at N=360 -> PAWS/Tabu/BLS ramp to 539 with backtracking
//   2. B2_PAWS_RAND  : Pure uniform random 6-coloring directly on N=539 with triple-level PAWS + Tabu + BLS
//   3. B3_SHIFT_LIFT : Scratch non-palindromic 5-color c=0 on m in [150..160] -> exact Translation Shift Lift
//                      to N = 3m+1 in [451..481] (mathematically guaranteed c=0, ZERO mirror DNA!) -> ramp/PAWS to 539
//
// Compile: g++ -O3 -march=native -std=c++20 -Wall -Wextra -o src/evolve_4m_denovo src/evolve_4m_denovo.cpp
// Usage:
//   ./src/evolve_4m_denovo --selftest
//   ./src/evolve_4m_denovo MODE SEED SECONDS WORKER_TAG [PAWS_DECAY] [TABU_BASE] [BREAKOUT_STALL]

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <fcntl.h>
#include <fstream>
#include <iomanip>
#include <limits>
#include <sstream>
#include <string>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

using namespace std;

static constexpr int MAX_N = 544;
static constexpr int K_COLORS = 6;
static constexpr int TARGET_N = 539;

// ============================================================================
// Fast xoshiro256** PRNG
// ============================================================================
struct Rng {
  uint64_t s[4]{};

  static uint64_t splitmix64(uint64_t &x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
  }

  void seed(uint64_t sd) {
    uint64_t x = sd ^ 0x4d20261205ULL;
    for (int i = 0; i < 4; i++) s[i] = splitmix64(x);
  }

  static inline uint64_t rotl(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
  }

  inline uint64_t next() {
    uint64_t res = rotl(s[1] * 5, 7) * 9;
    uint64_t t = s[1] << 17;
    s[2] ^= s[0];
    s[3] ^= s[1];
    s[1] ^= s[2];
    s[0] ^= s[3];
    s[2] ^= t;
    s[3] = rotl(s[3], 45);
    return res;
  }

  inline int randint(int lo, int hi) {
    return lo + (int)(next() % (uint64_t)(hi - lo + 1));
  }

  inline double uniform01() {
    return (double)(next() >> 11) * (1.0 / 9007199254740992.0);
  }
};

static double wallSec(chrono::steady_clock::time_point t0) {
  return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

static uint64_t fnv1aHash(const vector<uint8_t> &col, int n) {
  uint64_t h = 1469598103934665603ULL;
  for (int i = 1; i <= n; i++) {
    h ^= (uint64_t)(col[i] + 1);
    h *= 1099511628211ULL;
  }
  return h;
}

static string hex16(uint64_t h) {
  char buf[32];
  snprintf(buf, sizeof(buf), "%016llx", (unsigned long long)h);
  return string(buf);
}

// ============================================================================
// Exact pal_full (M in [480..1078], valid_pairs >= 150) & 5-color pal check
// ============================================================================
struct PalResult {
  double pal = 0.0;
  int bestM = -1;
  int matches = 0;
  int total = 0;
};

static PalResult computePalFull(const vector<uint8_t> &col, int n,
                                int mLo = 480, int mHi = 1078, int minPairs = 150) {
  PalResult best;
  best.pal = -1.0;
  for (int M = mLo; M <= mHi; M++) {
    int xLo = max(1, M - n);
    int xHi = min(n, (M - 1) / 2);
    int tot = xHi - xLo + 1;
    if (tot < minPairs) continue;
    int m = 0;
    for (int x = xLo; x <= xHi; x++) {
      if (col[x] == col[M - x]) m++;
    }
    double r = (double)m / (double)tot;
    if (r > best.pal) {
      best.pal = r;
      best.bestM = M;
      best.matches = m;
      best.total = tot;
    }
  }
  if (best.pal < 0.0) best.pal = 0.0;
  return best;
}

static PalResult computePalSmall5(const vector<uint8_t> &col, int m) {
  // Check all reflection axes on [1..m] with at least m/3 pairs.
  int minP = max(40, m / 3);
  return computePalFull(col, m, m / 2, 2 * m, minP);
}

// ============================================================================
// Exact Color-Invariant Hamming Distance (6-color bitmask DP: 64 states, ~400 ops)
// ============================================================================
static int exactAlignedHamming(const uint8_t *a, const uint8_t *b, int n, int k = 6) {
  int cnt[6][6];
  memset(cnt, 0, sizeof(cnt));
  for (int i = 0; i < n; i++) {
    cnt[a[i]][b[i]]++;
  }
  int dp[64];
  int sz = 1 << k;
  for (int m = 0; m < sz; m++) dp[m] = -1;
  dp[0] = 0;
  for (int mask = 0; mask < sz; mask++) {
    int r = __builtin_popcount((unsigned)mask);
    if (r >= k || dp[mask] < 0) continue;
    int base = dp[mask];
    for (int c = 0; c < k; c++) {
      if (!(mask & (1 << c))) {
        int nm = mask | (1 << c);
        int cand = base + cnt[r][c];
        if (cand > dp[nm]) dp[nm] = cand;
      }
    }
  }
  return n - dp[sz - 1];
}

// Read-only legacy pool ruler (NEVER used to seed search!).
struct LegacyPoolRuler {
  vector<array<uint8_t, TARGET_N>> pool;

  void loadReadOnly(const string &dirPath) {
    DIR *dp = opendir(dirPath.c_str());
    if (!dp) return;
    struct dirent *ent;
    while ((ent = readdir(dp)) != nullptr) {
      string name = ent->d_name;
      if (name.rfind("c1_n539_", 0) != 0) continue;
      if (name.size() < 4 || name.substr(name.size() - 4) != ".txt") continue;
      ifstream ifs(dirPath + "/" + name);
      if (!ifs) continue;
      array<uint8_t, TARGET_N> arr{};
      int x = 0, cnt = 0;
      while (cnt < TARGET_N && (ifs >> x)) {
        if (x >= 1 && x <= K_COLORS) arr[cnt++] = (uint8_t)(x - 1);
      }
      if (cnt == TARGET_N) pool.push_back(arr);
    }
    closedir(dp);
  }

  int minHamming(const vector<uint8_t> &col, int n) const {
    if (pool.empty() || n < TARGET_N) return -1;
    int best = TARGET_N;
    const uint8_t *src = &col[1];
    for (const auto &ref : pool) {
      int h = exactAlignedHamming(src, ref.data(), TARGET_N, K_COLORS);
      if (h < best) {
        best = h;
        if (best == 0) break;
      }
    }
    return best;
  }
};

// ============================================================================
// Exact Incremental Schur + Triple-Level Dynamic PAWS Engine (General N, K)
// ============================================================================
struct Triple {
  uint16_t x, y, z;  // 1 <= x <= y, z = x + y <= N
};

struct RegAdj {
  uint16_t u, w;
  uint32_t tid;
};

struct DblAdj {
  uint16_t other;
  uint32_t tid;
};

struct SchurPAWS {
  int N = 0;
  int K = 6;
  vector<uint8_t> col;  // 1-indexed [1..N], values 0..K-1

  vector<Triple> triples;
  vector<uint16_t> tripleW;        // dynamic weight >= 1 per triple
  vector<uint32_t> boostedList;    // triples with tripleW > 1
  vector<uint8_t> inBoosted;       // flag

  // CSR adjacency per node v in [1..N]
  vector<uint32_t> regOff;
  vector<RegAdj> regAdj;
  vector<uint32_t> dblOff;
  vector<DblAdj> dblAdj;

  // Exact incremental unweighted & weighted conflict tables: [v * 6 + c]
  int rawConf[(MAX_N + 1) * K_COLORS]{};
  int wConf[(MAX_N + 1) * K_COLORS]{};
  int totalRaw = 0;
  int64_t totalWeighted = 0;

  // Dynamic Tabu table: tabuUntil[v * 6 + c]
  uint64_t tabuUntil[(MAX_N + 1) * K_COLORS]{};
  uint64_t stepCount = 0;
  uint64_t totalMoves = 0;

  // Active conflicting node list (maintained O(1) via pos[])
  vector<int> confNodes;
  int confPos[MAX_N + 1]{};

  void buildGraph(int n, int k) {
    N = n;
    K = k;
    triples.clear();
    vector<int> regDeg(N + 1, 0), dblDeg(N + 1, 0);

    for (int x = 1; x <= N / 2; x++) {
      for (int y = x; x + y <= N; y++) {
        int z = x + y;
        triples.push_back({(uint16_t)x, (uint16_t)y, (uint16_t)z});
        if (x == y) {
          dblDeg[x]++;
          dblDeg[z]++;
        } else {
          regDeg[x]++;
          regDeg[y]++;
          regDeg[z]++;
        }
      }
    }

    regOff.assign(N + 2, 0);
    dblOff.assign(N + 2, 0);
    for (int v = 1; v <= N; v++) {
      regOff[v + 1] = regOff[v] + (uint32_t)regDeg[v];
      dblOff[v + 1] = dblOff[v] + (uint32_t)dblDeg[v];
    }
    regAdj.resize(regOff[N + 1]);
    dblAdj.resize(dblOff[N + 1]);

    vector<uint32_t> rCur = regOff, dCur = dblOff;
    for (uint32_t tid = 0; tid < (uint32_t)triples.size(); tid++) {
      uint16_t x = triples[tid].x, y = triples[tid].y, z = triples[tid].z;
      if (x == y) {
        dblAdj[dCur[x]++] = {z, tid};
        dblAdj[dCur[z]++] = {x, tid};
      } else {
        regAdj[rCur[x]++] = {y, z, tid};
        regAdj[rCur[y]++] = {x, z, tid};
        regAdj[rCur[z]++] = {x, y, tid};
      }
    }

    tripleW.assign(triples.size(), 1);
    inBoosted.assign(triples.size(), 0);
    boostedList.clear();
    if ((int)col.size() < N + 1) col.resize(N + 1, 0);
  }

  inline void syncConfNode(int v) {
    int c = rawConf[v * K_COLORS + col[v]];
    if (c > 0) {
      if (confPos[v] < 0) {
        confPos[v] = (int)confNodes.size();
        confNodes.push_back(v);
      }
    } else {
      int p = confPos[v];
      if (p >= 0) {
        int last = confNodes.back();
        confNodes[p] = last;
        confPos[last] = p;
        confNodes.pop_back();
        confPos[v] = -1;
      }
    }
  }

  void recomputeTables(bool resetWeights = true) {
    if (resetWeights) {
      fill(tripleW.begin(), tripleW.end(), (uint16_t)1);
      fill(inBoosted.begin(), inBoosted.end(), (uint8_t)0);
      boostedList.clear();
    }
    memset(rawConf, 0, sizeof(rawConf));
    memset(wConf, 0, sizeof(wConf));
    totalRaw = 0;
    totalWeighted = 0;

    for (uint32_t tid = 0; tid < (uint32_t)triples.size(); tid++) {
      const auto &t = triples[tid];
      int wt = (int)tripleW[tid];
      uint8_t cx = col[t.x], cy = col[t.y], cz = col[t.z];
      if (t.x == t.y) {
        rawConf[t.x * K_COLORS + cz] += 1;
        wConf[t.x * K_COLORS + cz] += wt;
        rawConf[t.z * K_COLORS + cx] += 1;
        wConf[t.z * K_COLORS + cx] += wt;
        if (cx == cz) {
          totalRaw += 1;
          totalWeighted += wt;
        }
      } else {
        if (cy == cz) {
          rawConf[t.x * K_COLORS + cy] += 1;
          wConf[t.x * K_COLORS + cy] += wt;
        }
        if (cx == cz) {
          rawConf[t.y * K_COLORS + cx] += 1;
          wConf[t.y * K_COLORS + cx] += wt;
        }
        if (cx == cy) {
          rawConf[t.z * K_COLORS + cx] += 1;
          wConf[t.z * K_COLORS + cx] += wt;
        }
        if (cx == cy && cy == cz) {
          totalRaw += 1;
          totalWeighted += wt;
        }
      }
    }

    confNodes.clear();
    for (int v = 0; v <= N; v++) confPos[v] = -1;
    for (int v = 1; v <= N; v++) {
      if (rawConf[v * K_COLORS + col[v]] > 0) {
        confPos[v] = (int)confNodes.size();
        confNodes.push_back(v);
      }
    }
  }

  void resetTabu() {
    memset(tabuUntil, 0, sizeof(tabuUntil));
    stepCount = 0;
  }

  inline void flipNode(int v, uint8_t newC) {
    uint8_t oldC = col[v];
    if (oldC == newC) return;

    totalRaw += rawConf[v * K_COLORS + newC] - rawConf[v * K_COLORS + oldC];
    totalWeighted += (int64_t)(wConf[v * K_COLORS + newC] - wConf[v * K_COLORS + oldC]);
    col[v] = newC;
    syncConfNode(v);

    // Doubling triples touching v
    for (uint32_t i = dblOff[v], e = dblOff[v + 1]; i < e; i++) {
      int o = dblAdj[i].other;
      int wt = (int)tripleW[dblAdj[i].tid];
      rawConf[o * K_COLORS + oldC] -= 1;
      wConf[o * K_COLORS + oldC] -= wt;
      rawConf[o * K_COLORS + newC] += 1;
      wConf[o * K_COLORS + newC] += wt;
      if (col[o] == oldC || col[o] == newC) syncConfNode(o);
    }

    // Regular triples (x < y < z) touching v
    const RegAdj *__restrict__ ra = regAdj.data();
    const uint8_t *__restrict__ cArr = col.data();
    const uint16_t *__restrict__ tw = tripleW.data();
    for (uint32_t i = regOff[v], e = regOff[v + 1]; i < e; i++) {
      int u = ra[i].u;
      int w = ra[i].w;
      uint8_t cu = cArr[u];
      uint8_t cw = cArr[w];
      if (cu == oldC) {
        int wt = (int)tw[ra[i].tid];
        rawConf[w * K_COLORS + oldC] -= 1;
        wConf[w * K_COLORS + oldC] -= wt;
        if (cw == oldC) syncConfNode(w);
      } else if (cu == newC) {
        int wt = (int)tw[ra[i].tid];
        rawConf[w * K_COLORS + newC] += 1;
        wConf[w * K_COLORS + newC] += wt;
        if (cw == newC) syncConfNode(w);
      }
      if (cw == oldC) {
        int wt = (int)tw[ra[i].tid];
        rawConf[u * K_COLORS + oldC] -= 1;
        wConf[u * K_COLORS + oldC] -= wt;
        if (cu == oldC) syncConfNode(u);
      } else if (cw == newC) {
        int wt = (int)tw[ra[i].tid];
        rawConf[u * K_COLORS + newC] += 1;
        wConf[u * K_COLORS + newC] += wt;
        if (cu == newC) syncConfNode(u);
      }
    }
    totalMoves++;
  }

  // Find all currently violated triple IDs (fast: only inspect confNodes)
  void collectViolatedTriples(vector<uint32_t> &out) const {
    out.clear();
    for (int v : confNodes) {
      uint8_t cv = col[v];
      for (uint32_t i = dblOff[v], e = dblOff[v + 1]; i < e; i++) {
        int o = dblAdj[i].other;
        if (v < o && col[o] == cv) out.push_back(dblAdj[i].tid);
      }
      for (uint32_t i = regOff[v], e = regOff[v + 1]; i < e; i++) {
        int u = regAdj[i].u, w = regAdj[i].w;
        // Deduplicate by requiring v < u && v < w (v is smallest of the 3)
        if (v < u && v < w && col[u] == cv && col[w] == cv) {
          out.push_back(regAdj[i].tid);
        }
      }
    }
  }

  // Dynamic PAWS weight bump on all currently violated triples (+1)
  void pawsBump(int maxW = 500) {
    vector<uint32_t> viol;
    collectViolatedTriples(viol);
    for (uint32_t tid : viol) {
      if ((int)tripleW[tid] >= maxW) continue;
      tripleW[tid] += 1;
      if (!inBoosted[tid]) {
        inBoosted[tid] = 1;
        boostedList.push_back(tid);
      }
      const auto &t = triples[tid];
      uint8_t c = col[t.x];
      if (t.x == t.y) {
        wConf[t.x * K_COLORS + c] += 1;
        wConf[t.z * K_COLORS + c] += 1;
      } else {
        wConf[t.x * K_COLORS + c] += 1;
        wConf[t.y * K_COLORS + c] += 1;
        wConf[t.z * K_COLORS + c] += 1;
      }
      totalWeighted += 1;
    }
  }

  // Soft PAWS decay: decrement all boosted triples by 1
  void pawsDecay() {
    size_t keep = 0;
    for (size_t i = 0; i < boostedList.size(); i++) {
      uint32_t tid = boostedList[i];
      if (tripleW[tid] <= 1) {
        inBoosted[tid] = 0;
        continue;
      }
      tripleW[tid] -= 1;
      const auto &t = triples[tid];
      uint8_t cx = col[t.x], cy = col[t.y], cz = col[t.z];
      if (t.x == t.y) {
        wConf[t.x * K_COLORS + cz] -= 1;
        wConf[t.z * K_COLORS + cx] -= 1;
        if (cx == cz) totalWeighted -= 1;
      } else {
        if (cy == cz) wConf[t.x * K_COLORS + cy] -= 1;
        if (cx == cz) wConf[t.y * K_COLORS + cx] -= 1;
        if (cx == cy) wConf[t.z * K_COLORS + cx] -= 1;
        if (cx == cy && cy == cz) totalWeighted -= 1;
      }
      if (tripleW[tid] > 1) {
        boostedList[keep++] = tid;
      } else {
        inBoosted[tid] = 0;
      }
    }
    boostedList.resize(keep);
  }

  // Brute-force verify rawConf, wConf, totalRaw, totalWeighted
  bool bruteForceVerify(int &errCode) const {
    vector<int> rCheck((N + 1) * K_COLORS, 0);
    vector<int> wCheck((N + 1) * K_COLORS, 0);
    int tr = 0;
    int64_t tw = 0;
    for (uint32_t tid = 0; tid < (uint32_t)triples.size(); tid++) {
      const auto &t = triples[tid];
      int wt = (int)tripleW[tid];
      uint8_t cx = col[t.x], cy = col[t.y], cz = col[t.z];
      if (t.x == t.y) {
        rCheck[t.x * K_COLORS + cz] += 1;
        wCheck[t.x * K_COLORS + cz] += wt;
        rCheck[t.z * K_COLORS + cx] += 1;
        wCheck[t.z * K_COLORS + cx] += wt;
        if (cx == cz) { tr += 1; tw += wt; }
      } else {
        if (cy == cz) { rCheck[t.x * K_COLORS + cy] += 1; wCheck[t.x * K_COLORS + cy] += wt; }
        if (cx == cz) { rCheck[t.y * K_COLORS + cx] += 1; wCheck[t.y * K_COLORS + cx] += wt; }
        if (cx == cy) { rCheck[t.z * K_COLORS + cx] += 1; wCheck[t.z * K_COLORS + cx] += wt; }
        if (cx == cy && cy == cz) { tr += 1; tw += wt; }
      }
    }
    if (tr != totalRaw) { errCode = 1; return false; }
    if (tw != totalWeighted) { errCode = 2; return false; }
    for (int v = 1; v <= N; v++) {
      for (int c = 0; c < K; c++) {
        if (rCheck[v * K_COLORS + c] != rawConf[v * K_COLORS + c]) { errCode = 3; return false; }
        if (wCheck[v * K_COLORS + c] != wConf[v * K_COLORS + c]) { errCode = 4; return false; }
      }
    }
    errCode = 0;
    return true;
  }

  // Soft half-decay of excess PAWS weights (used on BLS breakout)
  void pawsHalfDecay() {
    size_t keep = 0;
    for (size_t i = 0; i < boostedList.size(); i++) {
      uint32_t tid = boostedList[i];
      int nw = 1 + ((int)tripleW[tid] - 1) / 2;
      tripleW[tid] = (uint16_t)nw;
      if (nw > 1) {
        boostedList[keep++] = tid;
      } else {
        inBoosted[tid] = 0;
      }
    }
    boostedList.resize(keep);
    recomputeTables(false);
  }

  // Run TRUE PAWS (Pure Additive Weighting) + Tabu + Breakout Local Search
  // Returns best unweighted conflict count found, storing best coloring in bestCol.
  int searchPAWS(Rng &rng, uint64_t maxSteps, double deadlineSec,
                 chrono::steady_clock::time_point t0,
                 int pawsDecayEvery, int tabuBase, int breakoutStall,
                 vector<uint8_t> &bestCol,
                 bool stopOnZero = true) {
    int bestRaw = totalRaw;
    int curBest = totalRaw;
    bestCol = col;
    if (stopOnZero && bestRaw == 0) return 0;

    uint64_t lastImp = 0;
    int pawsBumps = 0;

    for (uint64_t it = 0; it < maxSteps; it++) {
      if ((it & 2047ULL) == 0 && wallSec(t0) >= deadlineSec) break;
      if (totalRaw == 0) {
        bestRaw = 0;
        bestCol = col;
        if (stopOnZero) return 0;
      }

      stepCount++;
      int bestV = -1;
      uint8_t bestC = 0;
      int bestWD = numeric_limits<int>::max();
      int bestRD = numeric_limits<int>::max();
      int ties = 0;

      // Evaluate moves on currently conflicting nodes
      int ncn = (int)confNodes.size();
      for (int idx = 0; idx < ncn; idx++) {
        int v = confNodes[idx];
        uint8_t oldC = col[v];
        int curW = wConf[v * K_COLORS + oldC];
        int curR = rawConf[v * K_COLORS + oldC];
        for (int c = 0; c < K; c++) {
          if (c == oldC) continue;
          int wd = wConf[v * K_COLORS + c] - curW;
          if (wd > bestWD) continue;
          int rd = rawConf[v * K_COLORS + c] - curR;
          bool isTabu = (tabuUntil[v * K_COLORS + c] > stepCount);
          if (isTabu && wd >= 0) continue;
          if (isTabu && totalRaw > 1 && totalWeighted + wd > 0 && totalRaw + rd >= bestRaw) continue;

          if (wd < bestWD || (wd == bestWD && rd < bestRD)) {
            bestWD = wd;
            bestRD = rd;
            bestV = v;
            bestC = (uint8_t)c;
            ties = 1;
          } else if (wd == bestWD && rd == bestRD) {
            ties++;
            if ((int)(rng.next() % (uint64_t)ties) == 0) {
              bestV = v;
              bestC = (uint8_t)c;
            }
          }
        }
      }

      if (bestV > 0 && bestWD <= 0) {
        // True PAWS: accept improving or flat weighted move!
        uint8_t prevC = col[bestV];
        int tenure = tabuBase + (int)(rng.next() % (uint64_t)max(6, tabuBase + ncn / 3));
        tabuUntil[bestV * K_COLORS + prevC] = stepCount + (uint64_t)tenure;
        flipNode(bestV, bestC);
        if (totalRaw < bestRaw) {
          bestRaw = totalRaw;
          curBest = totalRaw;
          bestCol = col;
          lastImp = it;
          if (stopOnZero && bestRaw == 0) return 0;
        } else if (totalRaw == bestRaw && (it & 511ULL) == 0) {
          bestCol = col;
        } else if (totalRaw < curBest) {
          curBest = totalRaw;
          lastImp = it;
        }
      } else {
        // Strict local minimum (no non-tabu move with wd <= 0):
        // 12% WalkSAT escape move on a conflicting node, 88% PURE PAWS bump without moving!
        if (ncn > 0 && (rng.next() % 100ULL) < 12ULL) {
          int v = confNodes[rng.next() % (uint64_t)ncn];
          uint8_t oc = col[v];
          int bwd = numeric_limits<int>::max();
          uint8_t bc = (uint8_t)((oc + 1 + (rng.next() % (uint64_t)(K - 1))) % K);
          for (int c = 0; c < K; c++) {
            if (c == oc) continue;
            int wd = wConf[v * K_COLORS + c] - wConf[v * K_COLORS + oc];
            if (wd < bwd) { bwd = wd; bc = (uint8_t)c; }
          }
          tabuUntil[v * K_COLORS + oc] = stepCount + (uint64_t)(max(4, tabuBase - 2) + rng.randint(0, 10));
          flipNode(v, bc);
          if (totalRaw < bestRaw) {
            bestRaw = totalRaw;
            curBest = totalRaw;
            bestCol = col;
            lastImp = it;
            if (stopOnZero && bestRaw == 0) return 0;
          }
        } else {
          pawsBump();
          pawsBumps++;
          if (pawsBumps >= pawsDecayEvery) {
            pawsDecay();
            pawsBumps = 0;
          }
        }
      }

      if (it - lastImp >= (uint64_t)breakoutStall) {
        // Smart BLS breakout: 65% revert to bestCol, halve excess weights, apply 4..9 targeted kicks
        if ((rng.next() % 100ULL) < 65ULL) {
          col = bestCol;
        }
        pawsHalfDecay();
        int nKicks = rng.randint(4, 9);
        for (int k = 0; k < nKicks; k++) {
          int pv = (!confNodes.empty() && (rng.next() % 100ULL) < 60ULL)
                       ? confNodes[rng.next() % (uint64_t)confNodes.size()]
                       : rng.randint(1, N);
          uint8_t oc = col[pv];
          uint8_t nc = (uint8_t)((oc + 1 + (rng.next() % (uint64_t)(K - 1))) % K);
          flipNode(pv, nc);
          if (totalRaw < bestRaw) {
            bestRaw = totalRaw;
            bestCol = col;
            if (stopOnZero && bestRaw == 0) return 0;
          }
        }
        resetTabu();
        lastImp = it;
        curBest = totalRaw;
      }
    }
    return bestRaw;
  }

  // Random or greedy initialization (100% Zero-DNA)
  void initUniformRandom(Rng &rng) {
    for (int v = 1; v <= N; v++) col[v] = (uint8_t)(rng.next() % (uint64_t)K);
    recomputeTables(true);
    resetTabu();
  }

  void initGreedyRandom(Rng &rng) {
    // Random permutation greedy fill (zero mirror bias, zero old-pool DNA)
    vector<int> order(N);
    for (int i = 0; i < N; i++) order[i] = i + 1;
    for (int i = N - 1; i > 0; i--) {
      int j = (int)(rng.next() % (uint64_t)(i + 1));
      swap(order[i], order[j]);
    }
    vector<int8_t> assigned(N + 1, -1);
    for (int v : order) {
      int score[6] = {0, 0, 0, 0, 0, 0};
      // Count conflicts with already assigned vertices
      if ((v & 1) == 0 && assigned[v / 2] >= 0) score[assigned[v / 2]]++;
      if (2 * v <= N && assigned[2 * v] >= 0) score[assigned[2 * v]]++;
      for (int x = 1; x <= N; x++) {
        if (x == v || assigned[x] < 0) continue;
        int cx = assigned[x];
        // v + x = z
        int z = v + x;
        if (z <= N && z != v && assigned[z] == cx) score[cx]++;
        // x + y = v -> y = v - x
        int y = v - x;
        if (y >= 1 && y < x && assigned[y] == cx) score[cx]++;
      }
      int bestS = score[0];
      for (int c = 1; c < K; c++) bestS = min(bestS, score[c]);
      int cands[6], nc = 0;
      for (int c = 0; c < K; c++) if (score[c] == bestS) cands[nc++] = c;
      uint8_t pick = (uint8_t)cands[rng.next() % (uint64_t)nc];
      assigned[v] = (int8_t)pick;
      col[v] = pick;
    }
    recomputeTables(true);
    resetTabu();
  }
};

// ============================================================================
// Disk Save + Atomic Flock Event Logger + Smart C=3 Diversity Cap (200, Ham>=80)
// ============================================================================
struct SaveStats {
  uint64_t savedC0 = 0;
  uint64_t savedC1 = 0;
  uint64_t savedC2 = 0;
  uint64_t savedC3 = 0;
  uint64_t skippedC3 = 0;
};

static void writeColoringTxt(const string &path, const vector<uint8_t> &col, int n) {
  string tmp = path + ".tmp." + to_string(getpid());
  ofstream ofs(tmp);
  for (int i = 1; i <= n; i++) {
    if (i > 1) ofs << ' ';
    ofs << (int)(col[i] + 1);
  }
  ofs << '\n';
  ofs.close();
  rename(tmp.c_str(), path.c_str());
}

static string formatViolatedJson(const SchurPAWS &S) {
  vector<uint32_t> viol;
  S.collectViolatedTriples(viol);
  ostringstream oss;
  oss << "[";
  for (size_t i = 0; i < viol.size() && i < 6; i++) {
    if (i > 0) oss << ",";
    const auto &t = S.triples[viol[i]];
    oss << "[" << t.x << "," << t.y << "," << t.z << "]";
  }
  oss << "]";
  return oss.str();
}

static bool recordDeNovoDiscovery(const string &group, const string &workerTag,
                                  const vector<uint8_t> &col, int n, int confCount,
                                  const string &confsJson, int srcM,
                                  const LegacyPoolRuler &ruler, SaveStats &st,
                                  int &bestSavedN520) {
  (void)bestSavedN520;
  PalResult pf = computePalFull(col, n);
  int minHamOld = (n >= TARGET_N) ? ruler.minHamming(col, n) : -1;
  uint64_t h = fnv1aHash(col, n);
  string hs = hex16(h);

  mkdir("logs/phase4m", 0755);
  mkdir("checkpoints", 0755);

  int lockFd = open("logs/phase4m/.events.lock", O_CREAT | O_RDWR, 0644);
  if (lockFd >= 0) flock(lockFd, LOCK_EX);

  bool doSave = false;
  string reason = "SKIP";
  string filePath;
  int minHamPeer = -1;

  // Phase 4M.1 36-hour Disk Safety Filter:
  //   - Unlimited disk save: N >= 539 c = 0, N = 539 c = 1, and N >= 527 c = 0 (beating 526 record!)
  //   - N = 539 c = 2: ONLY if pal_full < 0.60 AND aligned min_ham >= 80 against saved elite c=2!
  //   - Ordinary c = 2 (pal_full >= 0.60) and ALL c = 3: NEVER write to disk (stats logged only)!
  if (n >= TARGET_N && confCount == 0) {
    doSave = true;
    reason = "WORLD_RECORD_C0";
    filePath = "checkpoints/c0_n" + to_string(n) + "_4m_" + hs + ".txt";
    st.savedC0++;
  } else if (confCount == 0 && n >= 527) {
    doSave = true;
    reason = "DENOVO_C0_GE527";
    filePath = "checkpoints/dn_n" + to_string(n) + "_c0_4m_" + hs + ".txt";
    st.savedC0++;
  } else if (confCount == 0) {
    reason = "SKIP_C0_LE526";
  } else if (n == TARGET_N && confCount == 1) {
    doSave = true;
    reason = "DENOVO_C1";
    filePath = "checkpoints/dn_n539_c1_4m_" + hs + ".txt";
    st.savedC1++;
  } else if (n == TARGET_N && confCount == 2) {
    if (pf.pal >= 0.60) {
      reason = "SKIP_C2_PAL_GE60";
    } else {
      // Elite low-pal c=2 (<0.60): verify aligned min_ham >= 80 against existing elite c=2 files
      minHamPeer = TARGET_N;
      DIR *dp = opendir("checkpoints");
      if (dp) {
        struct dirent *e;
        array<uint8_t, TARGET_N> buf{};
        while ((e = readdir(dp)) != nullptr) {
          string nm = e->d_name;
          if (nm.rfind("dn_n539_c2_4m_", 0) != 0 || nm.size() <= 4 ||
              nm.substr(nm.size() - 4) != ".txt") continue;
          ifstream ifs("checkpoints/" + nm);
          int x = 0, cnt = 0;
          while (cnt < TARGET_N && (ifs >> x)) buf[cnt++] = (uint8_t)(x - 1);
          if (cnt == TARGET_N) {
            int hc = exactAlignedHamming(&col[1], buf.data(), TARGET_N, K_COLORS);
            if (hc < minHamPeer) {
              minHamPeer = hc;
              if (minHamPeer < 80) break;
            }
          }
        }
        closedir(dp);
      }
      if (minHamPeer >= 80) {
        doSave = true;
        reason = "DENOVO_C2_ELITE_LT60";
        filePath = "checkpoints/dn_n539_c2_4m_" + hs + ".txt";
        st.savedC2++;
      } else {
        reason = "SKIP_C2_HAM_LT80";
      }
    }
  } else if (n == TARGET_N && confCount == 3) {
    reason = "SKIP_C3_4M1_NODISK";
    st.skippedC3++;
  }

  if (doSave && !filePath.empty()) {
    struct stat sb{};
    if (stat(filePath.c_str(), &sb) != 0) {
      writeColoringTxt(filePath, col, n);
    }
  }

  // Append event JSONL (append-only, stats always preserved!)
  {
    ofstream ofs("logs/phase4m/denovo_events.jsonl", ios::app);
    auto nowSec = chrono::duration_cast<chrono::seconds>(
                      chrono::system_clock::now().time_since_epoch())
                      .count();
    ofs << "{\"ts\":" << nowSec
        << ",\"group\":\"" << group << "\""
        << ",\"worker\":\"" << workerTag << "\""
        << ",\"N\":" << n
        << ",\"conflicts\":" << confCount
        << ",\"pal_full\":" << fixed << setprecision(4) << pf.pal
        << ",\"best_M_full\":" << pf.bestM
        << ",\"min_ham_old\":" << minHamOld
        << ",\"min_ham_peer\":" << minHamPeer
        << ",\"src_m\":" << srcM
        << ",\"confs\":" << confsJson
        << ",\"saved\":" << (doSave ? "true" : "false")
        << ",\"reason\":\"" << reason << "\""
        << ",\"file\":\"" << (doSave ? filePath : "") << "\"}\n";
  }

  if (lockFd >= 0) {
    flock(lockFd, LOCK_UN);
    close(lockFd);
  }
  return doSave;
}

static bool worldRecordExists() {
  struct stat sb{};
  return stat("records/WORLD_RECORD_FOUND.flag", &sb) == 0;
}

static vector<uint8_t> applyTranslationShiftLift(const vector<uint8_t> &col5, int m) {
  int nLift = 3 * m + 1;
  vector<uint8_t> lifted(nLift + 1, 0);
  for (int x = 1; x <= m; x++) lifted[x] = col5[x];
  for (int x = m + 1; x <= 2 * m + 1; x++) lifted[x] = 5;  // 6th color (0-indexed = 5)
  for (int x = 1; x <= m; x++) lifted[2 * m + 1 + x] = col5[x];
  return lifted;
}

// ============================================================================
// B3 Helper: Generate Scratch Non-Palindromic 5-Color c=0 on [1..m] + Shift Lift
// ============================================================================
static bool generateFresh5ColorNonPal(Rng &rng, int mTarget, double deadlineSec,
                                      chrono::steady_clock::time_point t0,
                                      vector<uint8_t> &out5, int &outM,
                                      double &outPal5) {
  // Direct TRUE-PAWS 5-color solve at mStart in [150..min(152,mTarget)] (hits c=0 in ~0.2-1.5s!),
  // then opportunistically ramp upward toward mTarget (up to 160 -> N=481)!
  // Strictly enforces pal_full(lifted, 3*m+1) < 0.70 AND natural-axis pal(3*m+2) < 0.70!
  SchurPAWS S5;
  int mStart = min(mTarget, 150);
  bool haveValid = false;
  vector<uint8_t> bestValidCol;
  int bestValidM = 0;
  double bestValidPal = 1.0;

  auto checkAndStore = [&](const vector<uint8_t> &c5, int m) -> bool {
    if (m < 150) return false;
    vector<uint8_t> lt = applyTranslationShiftLift(c5, m);
    int nLift = 3 * m + 1;
    PalResult pf = computePalFull(lt, nLift, 480, 1078, 150);
    int mNat = 3 * m + 2;
    int eqNat = 0, totNat = 0;
    for (int x = 1; x <= nLift; x++) {
      int y = mNat - x;
      if (x < y && y <= nLift) { totNat++; if (lt[x] == lt[y]) eqNat++; }
    }
    double pNat = totNat > 0 ? (double)eqNat / (double)totNat : 0.0;
    double pEff = max(pf.pal, pNat);
    if (pEff < 0.70) {
      if (!haveValid || m > bestValidM || (m == bestValidM && pEff < bestValidPal)) {
        haveValid = true;
        bestValidCol = c5;
        bestValidM = m;
        bestValidPal = pEff;
      }
      return true;
    }
    return false;
  };

  vector<uint8_t> lastGoodCol;
  int lastGoodM = 0;
  // Fast multi-start uniform-random TRUE-PAWS at mStart=150 (1.0s/trial; ~0.3-3s expected to hit c=0!)
  S5.buildGraph(mStart, 5);
  for (int tri = 0; tri < 16 && wallSec(t0) < deadlineSec; tri++) {
    S5.initUniformRandom(rng);
    vector<uint8_t> bc;
    double subDl = min(deadlineSec, wallSec(t0) + 1.0);
    if (S5.searchPAWS(rng, 1000000ULL, subDl, t0, 24, 10, 5000, bc, true) == 0) {
      lastGoodCol = bc;
      lastGoodM = mStart;
      checkAndStore(lastGoodCol, lastGoodM);
      if (haveValid) break;
    }
  }
  if (lastGoodM < 150) return false;

  // Opportunistic upward ramp from mStart -> mTarget (up to 160 -> lift N=481)
  int fails = 0;
  while (lastGoodM < mTarget && wallSec(t0) < deadlineSec && fails < 2) {
    int nextM = lastGoodM + 1;
    S5.buildGraph(nextM, 5);
    for (int i = 1; i <= lastGoodM; i++) S5.col[i] = lastGoodCol[i];
    S5.col[nextM] = (uint8_t)(rng.next() % 5ULL);
    S5.recomputeTables(true);
    int bC = 0, bRC = S5.rawConf[nextM * K_COLORS + 0], ties = 1;
    for (int c = 1; c < 5; c++) {
      int rc = S5.rawConf[nextM * K_COLORS + c];
      if (rc < bRC) { bRC = rc; bC = c; ties = 1; }
      else if (rc == bRC && (int)(rng.next() % (uint64_t)(++ties)) == 0) bC = c;
    }
    S5.flipNode(nextM, (uint8_t)bC);
    S5.resetTabu();
    vector<uint8_t> bc;
    double subDl = min(deadlineSec, wallSec(t0) + 0.8);
    if (S5.searchPAWS(rng, 450000ULL, subDl, t0, 22, 9, 4500, bc, true) == 0) {
      lastGoodM = nextM;
      lastGoodCol = bc;
      fails = 0;
      checkAndStore(lastGoodCol, lastGoodM);
    } else {
      fails++;
    }
  }

  // If still palindromic on natural axis, break mirror pairs and re-solve
  if (!haveValid && lastGoodM >= 150) {
    for (int brk = 0; brk < 4 && !haveValid && wallSec(t0) < deadlineSec; brk++) {
      S5.buildGraph(lastGoodM, 5);
      S5.col = lastGoodCol;
      int M = lastGoodM + 1;
      vector<int> eqX;
      for (int x = 1; x <= lastGoodM; x++) {
        int y = M - x;
        if (x < y && y <= lastGoodM && S5.col[x] == S5.col[y]) eqX.push_back(x);
      }
      int flips = min((int)eqX.size(), rng.randint(10, 20));
      for (int i = 0; i < flips; i++) {
        int j = i + (int)(rng.next() % (uint64_t)((int)eqX.size() - i));
        swap(eqX[i], eqX[j]);
        int v = (rng.next() & 1ULL) ? eqX[i] : (M - eqX[i]);
        S5.col[v] = (uint8_t)((S5.col[v] + 1 + rng.next() % 4ULL) % 5ULL);
      }
      S5.recomputeTables(true);
      S5.resetTabu();
      vector<uint8_t> bc;
      if (S5.searchPAWS(rng, 350000ULL, deadlineSec, t0, 22, 9, 4500, bc, true) == 0) {
        lastGoodCol = bc;
        checkAndStore(lastGoodCol, lastGoodM);
      }
    }
  }

  if (!haveValid) return false;
  out5 = bestValidCol;
  outM = bestValidM;
  outPal5 = computePalSmall5(bestValidCol, bestValidM).pal;
  return true;
}

// ============================================================================
// Mode Runners: B1_RAMP, B2_PAWS_RAND, B3_SHIFT_LIFT
// ============================================================================
static void runRampFromState(SchurPAWS &S, Rng &rng, double restartDeadline,
                             double globalDeadline, chrono::steady_clock::time_point t0,
                             const string &group, const string &workerTag, int srcM,
                             int pawsDecay, int tabuBase, int breakoutStall,
                             const LegacyPoolRuler &ruler, SaveStats &st,
                             int &globalMaxC0N, int &bestSavedN520,
                             int &best539C, int &restartsDone) {
  int curN = S.N;
  vector<uint8_t> lastZeroCol = S.col;
  int lastZeroN = (S.totalRaw == 0) ? curN : 0;
  int stallBacktracks = 0;

  while (wallSec(t0) < min(restartDeadline, globalDeadline) && !worldRecordExists()) {
    if (S.totalRaw == 0) {
      lastZeroN = curN;
      lastZeroCol = S.col;
      if (curN > globalMaxC0N) globalMaxC0N = curN;

      if (curN >= TARGET_N) {
        string cj = formatViolatedJson(S);
        recordDeNovoDiscovery(group, workerTag, S.col, curN, 0, cj, srcM, ruler, st, bestSavedN520);
        best539C = 0;
        printf("[4M_WORLD_RECORD] group=%s worker=%s N=%d conflicts=0!\n",
               group.c_str(), workerTag.c_str(), curN);
        fflush(stdout);
        return;
      }
      if (curN >= 527) {
        recordDeNovoDiscovery(group, workerTag, S.col, curN, 0, "[]", srcM, ruler, st, bestSavedN520);
      }

      int step = (curN < 465) ? 2 : 1;
      int nextN = min(TARGET_N, curN + step);
      vector<uint8_t> prev = S.col;
      S.buildGraph(nextN, K_COLORS);
      for (int i = 1; i <= curN; i++) S.col[i] = prev[i];
      for (int v = curN + 1; v <= nextN; v++) S.col[v] = (uint8_t)(rng.next() % K_COLORS);
      S.recomputeTables(true);
      // Greedily pick best color for newly added nodes
      for (int v = curN + 1; v <= nextN; v++) {
        int bRC = S.rawConf[v * K_COLORS + 0], bC = 0, ties = 1;
        for (int c = 1; c < K_COLORS; c++) {
          int rc = S.rawConf[v * K_COLORS + c];
          if (rc < bRC) { bRC = rc; bC = c; ties = 1; }
          else if (rc == bRC && (int)(rng.next() % (uint64_t)(++ties)) == 0) bC = c;
        }
        S.flipNode(v, (uint8_t)bC);
      }
      S.resetTabu();
      curN = nextN;
      stallBacktracks = 0;
      continue;
    }

    uint64_t budget = (curN < 470) ? 120000ULL
                    : (curN < 505) ? 350000ULL
                    : (curN < 525) ? 800000ULL
                                   : 2000000ULL;
    vector<uint8_t> bestCol;
    int bRaw = S.searchPAWS(rng, budget, min(restartDeadline, globalDeadline), t0,
                            pawsDecay, tabuBase, breakoutStall, bestCol, true);
    if (bRaw == 0) {
      S.col = bestCol;
      S.recomputeTables(true);
      continue;
    }

    if (curN == TARGET_N && bRaw < best539C) best539C = bRaw;
    if (curN == TARGET_N && bRaw <= 3) {
      S.col = bestCol;
      S.recomputeTables(true);
      string cj = formatViolatedJson(S);
      recordDeNovoDiscovery(group, workerTag, S.col, curN, bRaw, cj, srcM, ruler, st, bestSavedN520);
    }

    // Backtrack on stall or restart
    stallBacktracks++;
    if (stallBacktracks >= 4 || lastZeroN <= 370) {
      break;  // Fresh restart
    }
    int back = rng.randint(3, 12);
    int targetN = max(360, lastZeroN - back);
    S.buildGraph(targetN, K_COLORS);
    for (int i = 1; i <= targetN; i++) S.col[i] = lastZeroCol[i];
    int kicks = max(8, (targetN * rng.randint(5, 14)) / 100);
    for (int k = 0; k < kicks; k++) {
      int v = rng.randint(1, targetN);
      S.col[v] = (uint8_t)(rng.next() % K_COLORS);
    }
    S.recomputeTables(true);
    S.resetTabu();
    curN = targetN;
    vector<uint8_t> btBest;
    int btR = S.searchPAWS(rng, 250000ULL, min(restartDeadline, globalDeadline), t0,
                           pawsDecay, tabuBase, breakoutStall, btBest, true);
    if (btR == 0) {
      S.col = btBest;
      S.recomputeTables(true);
    } else {
      break;
    }
  }
  restartsDone++;
}

static int runB1Ramp(Rng &rng, double durSec, const string &workerTag,
                     int pawsDecay, int tabuBase, int breakoutStall,
                     const LegacyPoolRuler &ruler) {
  auto t0 = chrono::steady_clock::now();
  SchurPAWS S;
  SaveStats st;
  int globalMaxC0N = 0, bestSavedN520 = 519, best539C = 9999, restarts = 0;
  double lastLog = 0.0;

  printf("[4M_DN_INIT] group=B1_RAMP worker=%s pawsDecay=%d tabu=%d stall=%d legacyRuler=%zu zeroDNA=1\n",
         workerTag.c_str(), pawsDecay, tabuBase, breakoutStall, ruler.pool.size());
  fflush(stdout);

  while (wallSec(t0) < durSec && !worldRecordExists()) {
    double now = wallSec(t0);
    double epDur = rng.randint(75, 140);
    S.buildGraph(360, K_COLORS);
    if ((restarts & 1) == 0) S.initGreedyRandom(rng);
    else S.initUniformRandom(rng);
    vector<uint8_t> bc;
    int r0 = S.searchPAWS(rng, 120000ULL, min(now + 15.0, durSec), t0,
                          pawsDecay, tabuBase, breakoutStall, bc, true);
    if (r0 == 0) {
      S.col = bc;
      S.recomputeTables(true);
      runRampFromState(S, rng, now + epDur, durSec, t0, "B1_RAMP", workerTag, 0,
                       pawsDecay, tabuBase, breakoutStall, ruler, st,
                       globalMaxC0N, bestSavedN520, best539C, restarts);
    } else {
      restarts++;
    }

    double el = wallSec(t0);
    if (el - lastLog >= 45.0 || restarts == 1) {
      double spd = el > 0.0 ? (double)S.totalMoves / el : 0.0;
      printf("DN4M[%d] group=B1_RAMP worker=%s max_c0_N=%d min_c539=%d savedC0=%llu savedC1=%llu savedC2=%llu savedC3=%llu moves=%llu speed=%.0fk/s t=%.1f\n",
             restarts, workerTag.c_str(), globalMaxC0N, best539C,
             (unsigned long long)st.savedC0, (unsigned long long)st.savedC1,
             (unsigned long long)st.savedC2, (unsigned long long)st.savedC3,
             (unsigned long long)S.totalMoves, spd / 1e3, el);
      fflush(stdout);
      lastLog = el;
    }
  }
  return 0;
}

static int runB2PawsRand(Rng &rng, double durSec, const string &workerTag,
                         int pawsDecay, int tabuBase, int breakoutStall,
                         const LegacyPoolRuler &ruler) {
  auto t0 = chrono::steady_clock::now();
  SchurPAWS S;
  S.buildGraph(TARGET_N, K_COLORS);
  SaveStats st;
  int globalMinC = 9999, bestSavedN520 = 519;
  uint64_t cntLe10 = 0, cntLe5 = 0, cntLe3 = 0, cntC1 = 0, cntC0 = 0;
  int restarts = 0;
  double lastLog = 0.0;

  printf("[4M_DN_INIT] group=B2_PAWS_RAND worker=%s N=%d pawsDecay=%d tabu=%d stall=%d legacyRuler=%zu zeroDNA=1\n",
         workerTag.c_str(), TARGET_N, pawsDecay, tabuBase, breakoutStall, ruler.pool.size());
  fflush(stdout);

  while (wallSec(t0) < durSec && !worldRecordExists()) {
    double now = wallSec(t0);
    double epDur = rng.randint(60, 120);
    S.initUniformRandom(rng);

    vector<uint8_t> bestCol;
    int epBest = S.searchPAWS(rng, 40000000ULL, min(now + epDur, durSec), t0,
                              pawsDecay, tabuBase, breakoutStall, bestCol, true);
    // Extend budget dynamically if close to zero!
    if (epBest > 0 && epBest <= 5 && wallSec(t0) < durSec) {
      S.col = bestCol;
      S.recomputeTables(false);
      vector<uint8_t> bestCol2;
      int epBest2 = S.searchPAWS(rng, 25000000ULL, min(wallSec(t0) + 60.0, durSec), t0,
                                 pawsDecay, tabuBase, breakoutStall, bestCol2, true);
      if (epBest2 < epBest) {
        epBest = epBest2;
        bestCol = bestCol2;
      }
    }

    restarts++;
    if (epBest < globalMinC) globalMinC = epBest;
    if (epBest <= 10) cntLe10++;
    if (epBest <= 5) cntLe5++;
    if (epBest <= 3) cntLe3++;
    if (epBest == 1) cntC1++;
    if (epBest == 0) cntC0++;

    if (epBest <= 3) {
      S.col = bestCol;
      S.recomputeTables(true);
      string cj = formatViolatedJson(S);
      recordDeNovoDiscovery("B2_PAWS_RAND", workerTag, S.col, TARGET_N, epBest, cj, 0,
                            ruler, st, bestSavedN520);
      if (epBest == 0) {
        printf("[4M_WORLD_RECORD] group=B2_PAWS_RAND worker=%s N=%d conflicts=0!\n",
               workerTag.c_str(), TARGET_N);
        fflush(stdout);
        break;
      }
    }

    double el = wallSec(t0);
    if (el - lastLog >= 45.0 || restarts == 1) {
      double spd = el > 0.0 ? (double)S.totalMoves / el : 0.0;
      printf("DN4M[%d] group=B2_PAWS_RAND worker=%s min_c=%d le10=%llu le5=%llu le3=%llu c1=%llu c0=%llu savedC1=%llu savedC2=%llu savedC3=%llu moves=%llu speed=%.0fk/s t=%.1f\n",
             restarts, workerTag.c_str(), globalMinC,
             (unsigned long long)cntLe10, (unsigned long long)cntLe5,
             (unsigned long long)cntLe3, (unsigned long long)cntC1, (unsigned long long)cntC0,
             (unsigned long long)st.savedC1, (unsigned long long)st.savedC2,
             (unsigned long long)st.savedC3,
             (unsigned long long)S.totalMoves, spd / 1e3, el);
      fflush(stdout);
      lastLog = el;
    }
  }
  return 0;
}

static int runB3ShiftLift(Rng &rng, double durSec, const string &workerTag,
                          int pawsDecay, int tabuBase, int breakoutStall,
                          const LegacyPoolRuler &ruler) {
  auto t0 = chrono::steady_clock::now();
  SchurPAWS S;
  SaveStats st;
  int globalMaxC0N = 0, bestSavedN520 = 519, best539C = 9999;
  int restarts = 0, liftsOk = 0, maxLiftBaseN = 0;
  double lastLog = 0.0;

  printf("[4M_DN_INIT] group=B3_SHIFT_LIFT worker=%s m=[150..160] pawsDecay=%d tabu=%d stall=%d legacyRuler=%zu zeroDNA=1\n",
         workerTag.c_str(), pawsDecay, tabuBase, breakoutStall, ruler.pool.size());
  fflush(stdout);

  while (wallSec(t0) < durSec && !worldRecordExists()) {
    double now = wallSec(t0);
    int mTarget = rng.randint(150, 160);
    vector<uint8_t> col5;
    int mActual = 0;
    double pal5 = 1.0;

    if (!generateFresh5ColorNonPal(rng, mTarget, min(now + 12.0, durSec), t0, col5, mActual, pal5)) {
      continue;
    }
    vector<uint8_t> lifted = applyTranslationShiftLift(col5, mActual);
    int nLift = 3 * mActual + 1;
    PalResult pfLift = computePalFull(lifted, nLift);
    if (pfLift.pal >= 0.70) continue;  // Strictly non-palindromic lift!

    S.buildGraph(nLift, K_COLORS);
    for (int i = 1; i <= nLift; i++) S.col[i] = lifted[i];
    S.recomputeTables(true);
    if (S.totalRaw != 0) {
      fprintf(stderr, "FATAL: ShiftLift violated c=0 invariant at m=%d!\n", mActual);
      return 2;
    }

    liftsOk++;
    if (nLift > maxLiftBaseN) maxLiftBaseN = nLift;
    if (nLift > globalMaxC0N) globalMaxC0N = nLift;

    double epDur = rng.randint(80, 145);
    bool direct539 = ((liftsOk % 3) == 0);  // 33% direct 539 with upper perturb, 67% ramp from nLift

    if (!direct539) {
      runRampFromState(S, rng, wallSec(t0) + epDur, durSec, t0, "B3_SHIFT_LIFT", workerTag,
                       mActual, pawsDecay, tabuBase, breakoutStall, ruler, st,
                       globalMaxC0N, bestSavedN520, best539C, restarts);
    } else {
      // Extend directly to 539 with small random perturbation in upper block [2m+2..3m+1]
      S.buildGraph(TARGET_N, K_COLORS);
      for (int i = 1; i <= nLift; i++) S.col[i] = lifted[i];
      int perturbCnt = max(6, (mActual * rng.randint(6, 15)) / 100);
      for (int p = 0; p < perturbCnt; p++) {
        int v = rng.randint(2 * mActual + 2, nLift);
        S.col[v] = (uint8_t)(rng.next() % K_COLORS);
      }
      for (int v = nLift + 1; v <= TARGET_N; v++) S.col[v] = (uint8_t)(rng.next() % K_COLORS);
      S.recomputeTables(true);
      for (int v = nLift + 1; v <= TARGET_N; v++) {
        int bRC = S.rawConf[v * K_COLORS + 0], bC = 0, ties = 1;
        for (int c = 1; c < K_COLORS; c++) {
          int rc = S.rawConf[v * K_COLORS + c];
          if (rc < bRC) { bRC = rc; bC = c; ties = 1; }
          else if (rc == bRC && (int)(rng.next() % (uint64_t)(++ties)) == 0) bC = c;
        }
        S.flipNode(v, (uint8_t)bC);
      }
      S.resetTabu();
      vector<uint8_t> bestCol;
      int epBest = S.searchPAWS(rng, 35000000ULL, min(wallSec(t0) + epDur, durSec), t0,
                                pawsDecay, tabuBase, breakoutStall, bestCol, true);
      restarts++;
      if (epBest < best539C) best539C = epBest;
      if (epBest <= 3) {
        S.col = bestCol;
        S.recomputeTables(true);
        string cj = formatViolatedJson(S);
        recordDeNovoDiscovery("B3_SHIFT_LIFT", workerTag, S.col, TARGET_N, epBest, cj, mActual,
                              ruler, st, bestSavedN520);
        if (epBest == 0) {
          printf("[4M_WORLD_RECORD] group=B3_SHIFT_LIFT worker=%s N=%d conflicts=0!\n",
                 workerTag.c_str(), TARGET_N);
          fflush(stdout);
          break;
        }
      }
    }

    double el = wallSec(t0);
    if (el - lastLog >= 45.0 || restarts == 1) {
      double spd = el > 0.0 ? (double)S.totalMoves / el : 0.0;
      printf("DN4M[%d] group=B3_SHIFT_LIFT worker=%s lifts=%d maxLiftN=%d max_c0_N=%d min_c539=%d savedC0=%llu savedC1=%llu savedC2=%llu savedC3=%llu moves=%llu speed=%.0fk/s t=%.1f\n",
             restarts, workerTag.c_str(), liftsOk, maxLiftBaseN, globalMaxC0N, best539C,
             (unsigned long long)st.savedC0, (unsigned long long)st.savedC1,
             (unsigned long long)st.savedC2, (unsigned long long)st.savedC3,
             (unsigned long long)S.totalMoves, spd / 1e3, el);
      fflush(stdout);
      lastLog = el;
    }
  }
  return 0;
}

// ============================================================================
// Mandatory Selftest (PASS_4M_DENOVO)
// ============================================================================
static bool runExternalDoubleVerify(const string &path, int expectedN) {
  const char *pyExe = (access(".venv/bin/python", X_OK) == 0) ? ".venv/bin/python" : "python3";
  const char *verifyExe = (access("src/verify", X_OK) == 0) ? "./src/verify" : (access("verify", X_OK) == 0 ? "./verify" : nullptr);
  if (!verifyExe) return false;
  string cmd1 = string(pyExe) + " src/verify.py --max-colors 6 --expected-n " +
                to_string(expectedN) + " --count-all " + path + " >/dev/null 2>&1";
  string cmd2 = string(verifyExe) + " --max-colors 6 --expected-n " +
                to_string(expectedN) + " --count-all " + path + " >/dev/null 2>&1";
  int r1 = system(cmd1.c_str());
  int r2 = system(cmd2.c_str());
  return (r1 == 0 && r2 == 0);
}

static int runSelfTest4M(Rng &rng) {
  auto t0 = chrono::steady_clock::now();

  // TEST 1: 200/200 Brute-Force Delta Exactness (rawConf + wConf + PAWS bumps + decays)
  {
    SchurPAWS S;
    S.buildGraph(TARGET_N, K_COLORS);
    S.initUniformRandom(rng);
    int err = 0;
    if (!S.bruteForceVerify(err)) {
      fprintf(stderr, "FAIL_INIT_VERIFY err=%d\n", err);
      return 1;
    }
    int checked = 0;
    for (int step = 0; step < 200; step++) {
      int v = rng.randint(1, TARGET_N);
      uint8_t nc = (uint8_t)((S.col[v] + 1 + rng.next() % 5ULL) % 6ULL);
      S.flipNode(v, nc);
      if (step % 15 == 5) S.pawsBump();
      if (step % 35 == 20) S.pawsDecay();
      if (!S.bruteForceVerify(err)) {
        fprintf(stderr, "FAIL_DELTA_VERIFY step=%d err=%d\n", step, err);
        return 1;
      }
      checked++;
    }
    printf("[4M-TEST-1] BRUTE-FORCE rawConf + wConf + PAWS bump/decay EXACT %d/200 (0 dev!)\n", checked);
  }

  // TEST 2: pal_full verification on c1_n539_4l_eef4e5c8278621e4.txt (must expose M=640, ~0.8630!)
  {
    string p = "checkpoints/c1_n539_4l_eef4e5c8278621e4.txt";
    ifstream ifs(p);
    if (!ifs) { fprintf(stderr, "FAIL_OPEN %s\n", p.c_str()); return 1; }
    vector<uint8_t> col(TARGET_N + 1, 0);
    int x = 0, cnt = 0;
    while (cnt < TARGET_N && (ifs >> x)) col[++cnt] = (uint8_t)(x - 1);
    if (cnt != TARGET_N) { fprintf(stderr, "FAIL_LEN %d\n", cnt); return 1; }
    PalResult pf = computePalFull(col, TARGET_N);
    if (pf.bestM != 640 || fabs(pf.pal - 189.0 / 219.0) > 1e-4) {
      fprintf(stderr, "FAIL_PAL_FULL got M=%d pal=%.4f\n", pf.bestM, pf.pal);
      return 1;
    }
    printf("[4M-TEST-2] pal_full(eef4e5c8278621e4): best_M_full=%d pal_full=%.4f (%d/%d) EXACT!\n",
           pf.bestM, pf.pal, pf.matches, pf.total);
  }

  // TEST 3: B3_SHIFT_LIFT scratch non-palindromic 5-color m >= 150 -> N=3m+1 >= 451 double-verified c=0!
  {
    vector<uint8_t> col5;
    int mAct = 0;
    double pal5 = 1.0;
    bool ok = false;
    // Try generating fresh non-palindromic 5-color m in [150..160] (fast 1s multi-start at 150 + upward ramp!)
    for (int att = 0; att < 3 && !ok; att++) {
      ok = generateFresh5ColorNonPal(rng, 160, wallSec(t0) + 12.0, t0, col5, mAct, pal5);
      if (ok) {
        vector<uint8_t> lt = applyTranslationShiftLift(col5, mAct);
        if (computePalFull(lt, 3 * mAct + 1).pal >= 0.70) ok = false;
      }
    }
    if (!ok || mAct < 150) {
      fprintf(stderr, "FAIL_B3_5COLOR_GEN mAct=%d\n", mAct);
      return 1;
    }
    vector<uint8_t> lifted = applyTranslationShiftLift(col5, mAct);
    int nLift = 3 * mAct + 1;
    PalResult pf = computePalFull(lifted, nLift);
    if (pf.pal >= 0.70) {
      fprintf(stderr, "FAIL_B3_PAL_TOO_HIGH pal_full=%.4f\n", pf.pal);
      return 1;
    }
    string tmpPath = "/tmp/f4m_selftest_shiftlift.txt";
    writeColoringTxt(tmpPath, lifted, nLift);
    bool dv = runExternalDoubleVerify(tmpPath, nLift);
    unlink(tmpPath.c_str());
    if (!dv) {
      fprintf(stderr, "FAIL_B3_DOUBLE_VERIFY N=%d\n", nLift);
      return 1;
    }
    printf("[4M-TEST-3] B3_SHIFT_LIFT m=%d (pal5=%.4f) -> N=%d conflicts=0 DOUBLE-VERIFIED (verify.py + ./src/verify PASS!), pal_full=%.4f (M=%d)\n",
           mAct, pal5, nLift, pf.pal, pf.bestM);
  }

  // TEST 4: B2_PAWS_RAND repairs real N=538 c=1 (49, 201, 250) -> c=0 (double-verified)
  //         AND pure-random N=420 rapid descent check!
  {
    ifstream ifs("seeds/s6_538.txt");
    if (!ifs) { fprintf(stderr, "FAIL_LOAD_S538\n"); return 1; }
    vector<uint8_t> s538(539, 0);
    int x = 0, cnt = 0;
    while (cnt < 538 && (ifs >> x)) s538[++cnt] = (uint8_t)(x - 1);
    if (cnt != 538) { fprintf(stderr, "FAIL_S538_LEN %d\n", cnt); return 1; }

    SchurPAWS S;
    S.buildGraph(538, K_COLORS);
    bool madeC1 = false;
    int cfX = 0, cfY = 0, cfZ = 0;
    for (int v = 250; v <= 300 && !madeC1; v++) {
      uint8_t orig = s538[v];
      for (int ca = 0; ca < K_COLORS && !madeC1; ca++) {
        if (ca == orig) continue;
        S.col = s538;
        S.col[v] = (uint8_t)ca;
        S.recomputeTables(true);
        if (S.totalRaw == 1) {
          vector<uint32_t> viol;
          S.collectViolatedTriples(viol);
          cfX = S.triples[viol[0]].x;
          cfY = S.triples[viol[0]].y;
          cfZ = S.triples[viol[0]].z;
          madeC1 = true;
        }
      }
    }
    if (!madeC1) { fprintf(stderr, "FAIL_MAKE_538_C1\n"); return 1; }
    S.resetTabu();
    vector<uint8_t> best538;
    double tRep0 = wallSec(t0);
    int repRes = S.searchPAWS(rng, 2000000ULL, wallSec(t0) + 10.0, t0, 16, 10, 5000, best538, true);
    double repEl = wallSec(t0) - tRep0;
    if (repRes != 0) { fprintf(stderr, "FAIL_538_REPAIR c=%d\n", repRes); return 1; }
    string tmp538 = "/tmp/f4m_selftest_538.txt";
    writeColoringTxt(tmp538, best538, 538);
    bool dv538 = runExternalDoubleVerify(tmp538, 538);
    unlink(tmp538.c_str());
    if (!dv538) { fprintf(stderr, "FAIL_538_DOUBLE_VERIFY\n"); return 1; }

    // Pure-random N=420 rapid descent (5s cap, expect c=0 or very low)
    SchurPAWS SR;
    SR.buildGraph(420, K_COLORS);
    SR.initUniformRandom(rng);
    int initC = SR.totalRaw;
    vector<uint8_t> best420;
    double t420 = wallSec(t0);
    int res420 = SR.searchPAWS(rng, 2000000ULL, wallSec(t0) + 6.0, t0, 16, 12, 8000, best420, true);
    double el420 = wallSec(t0) - t420;
    if (res420 > 5) {
      fprintf(stderr, "FAIL_RAND_420_DESCENT initC=%d finalC=%d\n", initC, res420);
      return 1;
    }
    printf("[4M-TEST-4] B2_PAWS_RAND: N=538 c=1 (%d,%d,%d) -> c=0 in %.3fs (DOUBLE-VERIFIED!) | Pure-Random N=420: c=%d -> c=%d in %.3fs (%llu moves, %.0fk/s)\n",
           cfX, cfY, cfZ, repEl, initC, res420, el420,
           (unsigned long long)SR.totalMoves, el420 > 0 ? (double)SR.totalMoves / el420 / 1e3 : 0.0);
  }

  printf("PASS_4M_DENOVO elapsed=%.2fs\n", wallSec(t0));
  return 0;
}

int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    if (string(argv[i]) == "--selftest") {
      Rng rng;
      rng.seed(4132026ULL);
      return runSelfTest4M(rng);
    }
  }
  if (argc < 5) {
    fprintf(stderr, "Usage: %s MODE SEED SECONDS WORKER_TAG [PAWS_DECAY] [TABU_BASE] [BREAKOUT_STALL]\n", argv[0]);
    return 1;
  }
  string mode = argv[1];
  uint64_t seed = strtoull(argv[2], nullptr, 10);
  double durSec = atof(argv[3]);
  string workerTag = argv[4];
  int pawsDecay = argc > 5 ? atoi(argv[5]) : 16;
  int tabuBase = argc > 6 ? atoi(argv[6]) : 12;
  int breakoutStall = argc > 7 ? atoi(argv[7]) : 12000;

  Rng rng;
  rng.seed(seed);

  // Load legacy pool strictly as a READ-ONLY Hamming distance ruler (NEVER used as search seed!)
  LegacyPoolRuler ruler;
  ruler.loadReadOnly("checkpoints");

  if (mode == "B1_RAMP") {
    return runB1Ramp(rng, durSec, workerTag, pawsDecay, tabuBase, breakoutStall, ruler);
  } else if (mode == "B2_PAWS_RAND") {
    return runB2PawsRand(rng, durSec, workerTag, pawsDecay, tabuBase, breakoutStall, ruler);
  } else if (mode == "B3_SHIFT_LIFT") {
    return runB3ShiftLift(rng, durSec, workerTag, pawsDecay, tabuBase, breakoutStall, ruler);
  } else {
    fprintf(stderr, "Unknown MODE: %s (expected B1_RAMP | B2_PAWS_RAND | B3_SHIFT_LIFT)\n", mode.c_str());
    return 1;
  }
}
