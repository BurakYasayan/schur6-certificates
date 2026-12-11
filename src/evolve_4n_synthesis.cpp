// evolve_4n_synthesis.cpp -- Phase 4N "BÜYÜK SENTEZ" 12-Core Hybrid + De Novo + Extend-538 Engine
//
// Three complementary C++ PAWS + Tabu + BLS engines (NO artificial mirror penalty palW=0):
//   1. B_CROSS_PR       (6c): 6!-aligned Memetic Crossover (mod p slice / consensus+ruin / Path-Relinking
//                             valley) across distant parents (ham in [150..380]): 50% DN x low-pal Legacy,
//                             30% DN x DN, 20% Legacy x Legacy (different reflection axis), live-reloading!
//   2. B_DENOVO_PAWS    (4c): Pure uniform-random N=539 Zero-DNA PAWS + Tabu + BLS with diversified profiles.
//   3. B_EXTEND_538_RUIN(2c): Extend unique N=538 c=0 (evolve538_diverse_200 + evolved_words.txt.gz) -> 539
//                             with heavy structural ruin (mod p sum-free slice ~40..85 OR 2-step 539-cone
//                             ~60..120) + greedy recolor + PAWS/Tabu repair!
//
// Strict Disk Filter:
//   - N >= 539, c = 0 : Save ALWAYS (checkpoints/c0_n539_4n_...txt) -> immediate monitor double-verify & lock
//   - N = 539, c = 1  : Save ONLY if unique with min_ham >= 40 against saved N=539 c=1 pool
//   - N = 539, c = 2  : Save ONLY ultra-elite pal_full < 0.55 (checkpoints/c2_n539_4n_...txt)
//   - Ordinary c = 2 (>= 0.55) & ALL c >= 3: NEVER saved to disk (saved_c3 = 0)
//
// Compile: g++ -O3 -march=native -std=c++20 -Wall -Wextra -o src/evolve_4n_synthesis src/evolve_4n_synthesis.cpp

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
#include <unordered_set>
#include <vector>

using namespace std;

static constexpr int MAX_N = 544;
static constexpr int K_COLORS = 6;
static constexpr int TARGET_N = 539;
static constexpr double C2_ELITE_PAL_MAX = 0.55;
static constexpr int C1_MIN_HAM_UNIQUE = 40;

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
    uint64_t x = sd ^ 0x4e20261206ULL;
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
};

static double wallSec(chrono::steady_clock::time_point t0) {
  return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

static uint64_t fnv1aHash1(const vector<uint8_t> &col, int n) {
  uint64_t h = 1469598103934665603ULL;
  for (int i = 1; i <= n; i++) {
    h ^= (uint64_t)(col[i] + 1);
    h *= 1099511628211ULL;
  }
  return h;
}

static uint64_t fnv1aHashArr(const uint8_t *arr0, int n) {
  uint64_t h = 1469598103934665603ULL;
  for (int i = 0; i < n; i++) {
    h ^= (uint64_t)(arr0[i] + 1);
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
// Exact pal_full (M in [480..1078], valid_pairs >= 150)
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

static PalResult computePalFull0(const uint8_t *arr0, int n) {
  PalResult best;
  best.pal = -1.0;
  for (int M = 480; M <= 1078; M++) {
    int xLo = max(1, M - n);
    int xHi = min(n, (M - 1) / 2);
    int tot = xHi - xLo + 1;
    if (tot < 150) continue;
    int m = 0;
    for (int x = xLo; x <= xHi; x++) {
      if (arr0[x - 1] == arr0[M - x - 1]) m++;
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

// ============================================================================
// Exact 6!-Color-Invariant Hamming & Permutation Alignment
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

// Finds exact permutation permB2A[cB] = cA minimizing Hamming(A, permB2A(B))
static int exactAlignColoring(const uint8_t *a0, const uint8_t *b0, int n,
                              array<uint8_t, 6> &permB2A, uint8_t *outAlignedB0) {
  int cnt[6][6];
  memset(cnt, 0, sizeof(cnt));
  for (int i = 0; i < n; i++) cnt[a0[i]][b0[i]]++;

  int dp[64], choice[64];
  for (int m = 0; m < 64; m++) {
    dp[m] = -1;
    choice[m] = -1;
  }
  dp[0] = 0;
  for (int mask = 0; mask < 64; mask++) {
    int r = __builtin_popcount((unsigned)mask);
    if (r >= 6 || dp[mask] < 0) continue;
    int base = dp[mask];
    for (int c = 0; c < 6; c++) {
      if (!(mask & (1 << c))) {
        int nm = mask | (1 << c);
        int cand = base + cnt[r][c];
        if (cand > dp[nm]) {
          dp[nm] = cand;
          choice[nm] = c;
        }
      }
    }
  }

  int mask = 63;
  for (int r = 5; r >= 0; r--) {
    int c = choice[mask];
    permB2A[c] = (uint8_t)r;
    mask ^= (1 << c);
  }
  for (int i = 0; i < n; i++) outAlignedB0[i] = permB2A[b0[i]];
  return n - dp[63];
}

// ============================================================================
// Incremental Schur + Triple-Level PAWS Engine (General N, K)
// ============================================================================
struct Triple {
  uint16_t x, y, z;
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
  vector<uint16_t> tripleW;
  vector<uint32_t> boostedList;
  vector<uint8_t> inBoosted;

  vector<uint32_t> regOff;
  vector<RegAdj> regAdj;
  vector<uint32_t> dblOff;
  vector<DblAdj> dblAdj;

  int rawConf[(MAX_N + 1) * K_COLORS]{};
  int wConf[(MAX_N + 1) * K_COLORS]{};
  int totalRaw = 0;
  int64_t totalWeighted = 0;

  uint64_t tabuUntil[(MAX_N + 1) * K_COLORS]{};
  uint64_t stepCount = 0;
  uint64_t totalMoves = 0;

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

    for (uint32_t i = dblOff[v], e = dblOff[v + 1]; i < e; i++) {
      int o = dblAdj[i].other;
      int wt = (int)tripleW[dblAdj[i].tid];
      rawConf[o * K_COLORS + oldC] -= 1;
      wConf[o * K_COLORS + oldC] -= wt;
      rawConf[o * K_COLORS + newC] += 1;
      wConf[o * K_COLORS + newC] += wt;
      if (col[o] == oldC || col[o] == newC) syncConfNode(o);
    }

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
        if (v < u && v < w && col[u] == cv && col[w] == cv) {
          out.push_back(regAdj[i].tid);
        }
      }
    }
  }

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

  void initUniformRandom(Rng &rng) {
    for (int v = 1; v <= N; v++) col[v] = (uint8_t)(rng.next() % (uint64_t)K);
    recomputeTables(true);
    resetTabu();
  }

  // Greedy assignment ONLY over `isFree[v] == true` vertices while keeping fixed vertices in place
  void repairFreeGreedyRandom(Rng &rng, const vector<uint8_t> &isFree) {
    vector<int> freeOrder;
    freeOrder.reserve(N);
    vector<int8_t> assigned(N + 1, -1);
    for (int v = 1; v <= N; v++) {
      if (isFree[v]) {
        freeOrder.push_back(v);
      } else {
        assigned[v] = (int8_t)col[v];
      }
    }
    for (int i = (int)freeOrder.size() - 1; i > 0; i--) {
      int j = (int)(rng.next() % (uint64_t)(i + 1));
      swap(freeOrder[i], freeOrder[j]);
    }
    for (int v : freeOrder) {
      int score[6] = {0, 0, 0, 0, 0, 0};
      if ((v & 1) == 0 && assigned[v / 2] >= 0) score[assigned[v / 2]]++;
      if (2 * v <= N && assigned[2 * v] >= 0) score[assigned[2 * v]]++;
      for (uint32_t i = regOff[v], e = regOff[v + 1]; i < e; i++) {
        int u = regAdj[i].u, w = regAdj[i].w;
        int8_t cu = assigned[u], cw = assigned[w];
        if (cu >= 0 && cu == cw) score[cu]++;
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
// Parent Pools & Live Reloading for B_CROSS_PR + B_EXTEND_538_RUIN + MinHam Dedup
// ============================================================================
struct ParentSeed {
  array<uint8_t, TARGET_N> arr0{};
  double pal = 1.0;
  int bestM = -1;
  uint64_t hash = 0;
  string name;
};

static int countConflictsQuick0(const uint8_t *arr0, int n) {
  int c = 0;
  for (int x = 1; x <= n / 2; x++) {
    uint8_t cx = arr0[x - 1];
    for (int y = x; x + y <= n; y++) {
      if (arr0[y - 1] == cx && arr0[x + y - 1] == cx) c++;
    }
  }
  return c;
}

struct SynthesisBank {
  vector<ParentSeed> legacyAll;     // Sorted by pal ascending (lowest pal first!)
  vector<int> legacyLowPalIdx;      // legacy with pal < 0.85 (or lowest 40%)
  vector<ParentSeed> dnAnd4nC1;     // All De Novo c=1 + Phase 4N c=1 (live updated!)
  unordered_set<string> loadedNames;
  unordered_set<uint64_t> allC1Hashes;
  vector<array<uint8_t, TARGET_N>> allC1Arrs;  // [0..legacyArrCount) are legacy c1, rest DN+4N c1
  size_t legacyArrCount = 0;
  vector<array<uint8_t, 538>> s538Pool;        // Unique N=538 c=0 seeds

  void loadAllInitial(bool loadCrossParents, bool load538) {
    DIR *dp = opendir("checkpoints");
    vector<string> legFiles, dnFiles;
    if (dp) {
      struct dirent *ent;
      while ((ent = readdir(dp)) != nullptr) {
        string nm = ent->d_name;
        if (nm.size() < 4 || nm.substr(nm.size() - 4) != ".txt") continue;
        if (nm.rfind("c1_n539_4n_", 0) == 0 || nm.rfind("dn_n539_c1_4m_", 0) == 0) {
          dnFiles.push_back(nm);
        } else if (nm.rfind("c1_n539_", 0) == 0) {
          legFiles.push_back(nm);
        }
      }
      closedir(dp);
    }

    auto readArr539 = [&](const string &nm, array<uint8_t, TARGET_N> &arr) -> bool {
      ifstream ifs("checkpoints/" + nm);
      if (!ifs) return false;
      int x = 0, cnt = 0;
      while (cnt < TARGET_N && (ifs >> x)) {
        if (x >= 1 && x <= K_COLORS) arr[cnt++] = (uint8_t)(x - 1);
      }
      return cnt == TARGET_N;
    };

    for (const auto &nm : legFiles) {
      array<uint8_t, TARGET_N> arr{};
      if (!readArr539(nm, arr)) continue;
      uint64_t h = fnv1aHashArr(arr.data(), TARGET_N);
      loadedNames.insert(nm);
      if (allC1Hashes.insert(h).second) allC1Arrs.push_back(arr);
      if (loadCrossParents) {
        PalResult pf = computePalFull0(arr.data(), TARGET_N);
        legacyAll.push_back({arr, pf.pal, pf.bestM, h, nm});
      }
    }
    legacyArrCount = allC1Arrs.size();

    if (loadCrossParents) {
      sort(legacyAll.begin(), legacyAll.end(),
           [](const ParentSeed &a, const ParentSeed &b) { return a.pal < b.pal; });
      for (int i = 0; i < (int)legacyAll.size(); i++) {
        if (legacyAll[i].pal < 0.85 || i < (int)(legacyAll.size() * 2) / 5) {
          legacyLowPalIdx.push_back(i);
        }
      }
    }

    for (const auto &nm : dnFiles) {
      array<uint8_t, TARGET_N> arr{};
      if (!readArr539(nm, arr)) continue;
      uint64_t h = fnv1aHashArr(arr.data(), TARGET_N);
      loadedNames.insert(nm);
      if (allC1Hashes.insert(h).second) allC1Arrs.push_back(arr);
      if (loadCrossParents) {
        PalResult pf = computePalFull0(arr.data(), TARGET_N);
        dnAnd4nC1.push_back({arr, pf.pal, pf.bestM, h, nm});
      }
    }

    if (load538) {
      unordered_set<uint64_t> seen538;
      auto push538 = [&](const array<uint8_t, 538> &a) {
        if (countConflictsQuick0(a.data(), 538) != 0) return;
        uint64_t h = fnv1aHashArr(a.data(), 538);
        if (seen538.insert(h).second) s538Pool.push_back(a);
      };

      // 1. seeds/evolve538_diverse_200.txt (1-6 per char, 538 chars/line)
      {
        ifstream ifs("seeds/evolve538_diverse_200.txt");
        string line;
        while (getline(ifs, line)) {
          string toks;
          for (char ch : line) {
            if (ch >= '1' && ch <= '6') toks.push_back(ch);
          }
          if ((int)toks.size() == 538) {
            array<uint8_t, 538> a{};
            for (int i = 0; i < 538; i++) a[i] = (uint8_t)(toks[i] - '1');
            push538(a);
          }
        }
      }

      // 2. seeds/refs/Schur-Number-6/evolve538/evolved_words.txt.gz (last token 0..5 len==538)
      FILE *fp = popen("gzip -dc seeds/refs/Schur-Number-6/evolve538/evolved_words.txt.gz 2>/dev/null", "r");
      if (fp) {
        char buf[2048];
        while (fgets(buf, sizeof(buf), fp)) {
          string line(buf);
          // trim trailing whitespace
          while (!line.empty() && (line.back() == '\n' || line.back() == '\r' || line.back() == ' ' || line.back() == '\t')) {
            line.pop_back();
          }
          size_t sp = line.find_last_of(" \t");
          string word = (sp == string::npos) ? line : line.substr(sp + 1);
          if ((int)word.size() == 538) {
            bool ok = true;
            array<uint8_t, 538> a{};
            for (int i = 0; i < 538; i++) {
              if (word[i] < '0' || word[i] > '5') { ok = false; break; }
              a[i] = (uint8_t)(word[i] - '0');
            }
            if (ok) push538(a);
          }
        }
        pclose(fp);
      }
    }
  }

  void refreshNewC1(bool keepParents) {
    DIR *dp = opendir("checkpoints");
    if (!dp) return;
    struct dirent *ent;
    while ((ent = readdir(dp)) != nullptr) {
      string nm = ent->d_name;
      if (nm.size() < 4 || nm.substr(nm.size() - 4) != ".txt") continue;
      if (nm.rfind("c1_n539_4n_", 0) != 0 && nm.rfind("dn_n539_c1_4m_", 0) != 0) continue;
      if (loadedNames.count(nm)) continue;
      ifstream ifs("checkpoints/" + nm);
      if (!ifs) continue;
      array<uint8_t, TARGET_N> arr{};
      int x = 0, cnt = 0;
      while (cnt < TARGET_N && (ifs >> x)) {
        if (x >= 1 && x <= K_COLORS) arr[cnt++] = (uint8_t)(x - 1);
      }
      if (cnt != TARGET_N) continue;
      loadedNames.insert(nm);
      uint64_t h = fnv1aHashArr(arr.data(), TARGET_N);
      if (allC1Hashes.insert(h).second) allC1Arrs.push_back(arr);
      if (keepParents) {
        PalResult pf = computePalFull0(arr.data(), TARGET_N);
        dnAnd4nC1.push_back({arr, pf.pal, pf.bestM, h, nm});
      }
    }
    closedir(dp);
  }

  int minHamLegacy(const uint8_t *arr0) const {
    if (legacyArrCount == 0) return -1;
    int best = TARGET_N;
    for (size_t i = 0; i < legacyArrCount; i++) {
      int h = exactAlignedHamming(arr0, allC1Arrs[i].data(), TARGET_N, K_COLORS);
      if (h < best) {
        best = h;
        if (best == 0) break;
      }
    }
    return best;
  }

  int minHamAllC1(const uint8_t *arr0) const {
    if (allC1Arrs.empty()) return TARGET_N;
    int best = TARGET_N;
    for (const auto &ref : allC1Arrs) {
      int h = exactAlignedHamming(arr0, ref.data(), TARGET_N, K_COLORS);
      if (h < best) {
        best = h;
        if (best < C1_MIN_HAM_UNIQUE) break;
      }
    }
    return best;
  }
};

// ============================================================================
// Disk Save + Atomic Flock Event Logger + Mandatory Phase 4N Filter
// ============================================================================
struct SaveStats {
  uint64_t savedC0 = 0;
  uint64_t savedC1 = 0;
  uint64_t savedC2 = 0;
  uint64_t savedC3 = 0;
  uint64_t skippedC1Ham = 0;
  uint64_t skippedC2Pal = 0;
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

static string modeTagShort(const string &group) {
  if (group == "B_CROSS_PR") return "cross";
  if (group == "B_DENOVO_PAWS") return "dn";
  return "ext";
}

static bool recordSynthesisDiscovery(const string &group, const string &workerTag,
                                     const vector<uint8_t> &col, int n, int confCount,
                                     const string &confsJson, const string &opTag,
                                     SynthesisBank &bank, SaveStats &st,
                                     bool writeLog = true) {
  PalResult pf = computePalFull(col, n);
  int minHamOld = -1;
  int minHamAll = -1;
  uint64_t h = fnv1aHash1(col, n);
  string hs = hex16(h);
  string srcTag = modeTagShort(group);

  mkdir("logs/phase4n", 0755);
  mkdir("checkpoints", 0755);

  int lockFd = open("logs/phase4n/.events.lock", O_CREAT | O_RDWR, 0644);
  if (lockFd >= 0) flock(lockFd, LOCK_EX);

  bool doSave = false;
  string reason = "SKIP";
  string filePath;

  if (n >= TARGET_N && confCount == 0) {
    doSave = true;
    reason = "WORLD_RECORD_C0";
    filePath = "checkpoints/c0_n" + to_string(n) + "_4n_" + srcTag + "_" + hs + ".txt";
    st.savedC0++;
  } else if (n == TARGET_N && confCount == 1) {
    bank.refreshNewC1(group == "B_CROSS_PR");
    minHamAll = bank.minHamAllC1(&col[1]);
    minHamOld = bank.minHamLegacy(&col[1]);
    if (minHamAll >= C1_MIN_HAM_UNIQUE) {
      doSave = true;
      reason = (group == "B_DENOVO_PAWS") ? "SYNTH_DN_C1" : ((group == "B_CROSS_PR") ? "SYNTH_CROSS_C1" : "SYNTH_EXT538_C1");
      filePath = "checkpoints/c1_n539_4n_" + srcTag + "_" + hs + ".txt";
      st.savedC1++;
    } else {
      reason = "SKIP_C1_HAM_LT40";
      st.skippedC1Ham++;
    }
  } else if (n == TARGET_N && confCount == 2) {
    if (pf.pal >= C2_ELITE_PAL_MAX) {
      reason = "SKIP_C2_PAL_GE55";
      st.skippedC2Pal++;
    } else {
      filePath = "checkpoints/c2_n539_4n_" + srcTag + "_" + hs + ".txt";
      struct stat sb{};
      if (stat(filePath.c_str(), &sb) != 0) {
        doSave = true;
        reason = "SYNTH_C2_ELITE_LT55";
        st.savedC2++;
      } else {
        reason = "SKIP_C2_DUP_HASH";
      }
    }
  } else if (n == TARGET_N && confCount >= 3) {
    reason = "SKIP_C3_4N_NODISK";
    st.skippedC3++;
  }

  if (doSave && !filePath.empty()) {
    struct stat sb{};
    if (stat(filePath.c_str(), &sb) != 0) {
      writeColoringTxt(filePath, col, n);
      if (confCount == 1 && n == TARGET_N) {
        array<uint8_t, TARGET_N> a{};
        memcpy(a.data(), &col[1], TARGET_N);
        uint64_t ah = fnv1aHashArr(a.data(), TARGET_N);
        string nm = filePath.substr(filePath.find_last_of('/') + 1);
        bank.loadedNames.insert(nm);
        if (bank.allC1Hashes.insert(ah).second) bank.allC1Arrs.push_back(a);
      }
    }
  }

  if (writeLog) {
    ofstream ofs("logs/phase4n/synthesis_events.jsonl", ios::app);
    auto nowSec = chrono::duration_cast<chrono::seconds>(
                      chrono::system_clock::now().time_since_epoch())
                      .count();
    ofs << "{\"ts\":" << nowSec
        << ",\"group\":\"" << group << "\""
        << ",\"worker\":\"" << workerTag << "\""
        << ",\"op\":\"" << opTag << "\""
        << ",\"N\":" << n
        << ",\"conflicts\":" << confCount
        << ",\"pal_full\":" << fixed << setprecision(4) << pf.pal
        << ",\"best_M_full\":" << pf.bestM
        << ",\"min_ham_old\":" << minHamOld
        << ",\"min_ham_all\":" << minHamAll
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

// ============================================================================
// MODE 1: B_CROSS_PR (Memetic Crossover + Path-Relinking PAWS, 6 cores)
// ============================================================================
static void buildCrossOp1ModP(Rng &rng, const array<uint8_t, TARGET_N> &A,
                              const array<uint8_t, TARGET_N> &B, SchurPAWS &S,
                              int &outP) {
  static constexpr int PRIMES[4] = {5, 7, 11, 13};
  int p = PRIMES[rng.next() % 4ULL];
  outP = p;
  vector<int> res(p);
  for (int i = 0; i < p; i++) res[i] = i;
  for (int i = p - 1; i > 0; i--) {
    int j = (int)(rng.next() % (uint64_t)(i + 1));
    swap(res[i], res[j]);
  }
  int nTakeA = rng.randint(max(1, p / 3), max(2, (2 * p) / 3));
  vector<uint8_t> takeA(p, 0);
  for (int i = 0; i < nTakeA; i++) takeA[res[i]] = 1;
  for (int x = 1; x <= TARGET_N; x++) {
    S.col[x] = takeA[x % p] ? A[x - 1] : B[x - 1];
  }
  S.recomputeTables(true);
  S.resetTabu();
}

static void buildCrossOp2ConsensusRuin(Rng &rng, const array<uint8_t, TARGET_N> &A,
                                       const array<uint8_t, TARGET_N> &B, SchurPAWS &S) {
  // Identify A and B conflict nodes
  vector<uint8_t> aConf(TARGET_N + 1, 0), bConf(TARGET_N + 1, 0);
  auto markParentConf = [&](const array<uint8_t, TARGET_N> &arr, vector<uint8_t> &mark) {
    for (int x = 1; x <= TARGET_N / 2; x++) {
      uint8_t cx = arr[x - 1];
      for (int y = x; x + y <= TARGET_N; y++) {
        if (arr[y - 1] == cx && arr[x + y - 1] == cx) {
          mark[x] = 1; mark[y] = 1; mark[x + y] = 1;
        }
      }
    }
  };
  markParentConf(A, aConf);
  markParentConf(B, bConf);

  vector<uint8_t> isFree(TARGET_N + 1, 0);
  for (int x = 1; x <= TARGET_N; x++) {
    if (A[x - 1] == B[x - 1]) {
      S.col[x] = A[x - 1];
    } else {
      if ((rng.next() & 1ULL) == 0ULL) {
        isFree[x] = 1;
      } else {
        S.col[x] = (rng.next() & 1ULL) ? A[x - 1] : B[x - 1];
      }
    }
    if (aConf[x] || bConf[x]) isFree[x] = 1;
  }

  // Open 1-step Schur neighborhood of conflict hotspots + 15..35 random spots
  vector<int> seeds;
  for (int x = 1; x <= TARGET_N; x++) if (aConf[x] || bConf[x]) seeds.push_back(x);
  for (int v : seeds) {
    for (uint32_t i = S.dblOff[v], e = S.dblOff[v + 1]; i < e; i++) {
      if ((rng.next() % 100ULL) < 35ULL) isFree[S.dblAdj[i].other] = 1;
    }
    for (uint32_t i = S.regOff[v], e = S.regOff[v + 1]; i < e; i++) {
      if ((rng.next() % 100ULL) < 25ULL) {
        isFree[S.regAdj[i].u] = 1;
        isFree[S.regAdj[i].w] = 1;
      }
    }
  }
  int hot = rng.randint(15, 35);
  for (int k = 0; k < hot; k++) isFree[rng.randint(1, TARGET_N)] = 1;

  S.repairFreeGreedyRandom(rng, isFree);
}

static void buildCrossOp3PathRelink(Rng &rng, const array<uint8_t, TARGET_N> &A,
                                    const array<uint8_t, TARGET_N> &B, SchurPAWS &S) {
  for (int x = 1; x <= TARGET_N; x++) S.col[x] = A[x - 1];
  S.recomputeTables(true);

  vector<int> diff;
  diff.reserve(TARGET_N);
  for (int x = 1; x <= TARGET_N; x++) {
    if (A[x - 1] != B[x - 1]) diff.push_back(x);
  }
  int D = (int)diff.size();
  if (D < 4) {
    S.resetTabu();
    return;
  }

  int vLo = max(1, (D * 35) / 100);
  int vHi = min(D - 1, (D * 65) / 100);
  if (vHi < vLo) vHi = vLo;

  int bestValleyC = numeric_limits<int>::max();
  vector<uint8_t> bestValleyCol = S.col;
  int rem = D;

  for (int step = 1; step <= D; step++) {
    int bestIdx = 0;
    int bestDelta = numeric_limits<int>::max();
    int ties = 0;
    for (int i = 0; i < rem; i++) {
      int v = diff[i];
      uint8_t tc = B[v - 1];
      uint8_t oc = S.col[v];
      int d = S.rawConf[v * K_COLORS + tc] - S.rawConf[v * K_COLORS + oc];
      if (d < bestDelta) {
        bestDelta = d;
        bestIdx = i;
        ties = 1;
      } else if (d == bestDelta) {
        ties++;
        if ((int)(rng.next() % (uint64_t)ties) == 0) bestIdx = i;
      }
    }
    int mv = diff[bestIdx];
    S.flipNode(mv, B[mv - 1]);
    diff[bestIdx] = diff[rem - 1];
    rem--;

    if (S.totalRaw == 0) {
      // Found c=0 right inside the Path-Relinking bridge!
      return;
    }
    if (step >= vLo && step <= vHi) {
      if (S.totalRaw < bestValleyC || (S.totalRaw == bestValleyC && (rng.next() & 1ULL))) {
        bestValleyC = S.totalRaw;
        bestValleyCol = S.col;
      }
    }
  }

  S.col = bestValleyCol;
  S.recomputeTables(true);
  S.resetTabu();
}

static int runBCrossPR(Rng &rng, double durSec, const string &workerTag,
                       int pawsDecay, int tabuBase, int breakoutStall,
                       SynthesisBank &bank) {
  auto t0 = chrono::steady_clock::now();
  SchurPAWS S;
  S.buildGraph(TARGET_N, K_COLORS);
  SaveStats st;
  int globalMinC = 9999;
  uint64_t cntLe10 = 0, cntLe5 = 0, cntLe3 = 0, cntC1 = 0, cntC0 = 0;
  int restarts = 0;
  double lastLog = 0.0;

  printf("[4N_INIT] group=B_CROSS_PR worker=%s dnPool=%zu legPool=%zu(low=%zu) pawsDecay=%d tabu=%d stall=%d\n",
         workerTag.c_str(), bank.dnAnd4nC1.size(), bank.legacyAll.size(),
         bank.legacyLowPalIdx.size(), pawsDecay, tabuBase, breakoutStall);
  fflush(stdout);

  while (wallSec(t0) < durSec && !worldRecordExists()) {
    if ((restarts % 5) == 0) bank.refreshNewC1(true);

    // Choose pair type: 50% DN x low-pal Legacy | 30% DN x DN | 20% Legacy x Legacy (different axis)
    const ParentSeed *pA = nullptr, *pB = nullptr;
    string pairKind = "DNxLEG";
    int roll = (int)(rng.next() % 100ULL);
    if (roll < 50 && !bank.dnAnd4nC1.empty() && !bank.legacyLowPalIdx.empty()) {
      pairKind = "DNxLEG";
      for (int att = 0; att < 50; att++) {
        const auto &a = bank.dnAnd4nC1[rng.next() % (uint64_t)bank.dnAnd4nC1.size()];
        int li = bank.legacyLowPalIdx[rng.next() % (uint64_t)bank.legacyLowPalIdx.size()];
        const auto &b = bank.legacyAll[li];
        int h = exactAlignedHamming(a.arr0.data(), b.arr0.data(), TARGET_N, K_COLORS);
        if (h >= 150 && h <= 380) { pA = &a; pB = &b; break; }
      }
    } else if (roll < 80 && bank.dnAnd4nC1.size() >= 2) {
      pairKind = "DNxDN";
      for (int att = 0; att < 50; att++) {
        const auto &a = bank.dnAnd4nC1[rng.next() % (uint64_t)bank.dnAnd4nC1.size()];
        const auto &b = bank.dnAnd4nC1[rng.next() % (uint64_t)bank.dnAnd4nC1.size()];
        if (&a == &b) continue;
        int h = exactAlignedHamming(a.arr0.data(), b.arr0.data(), TARGET_N, K_COLORS);
        if (h >= 150 && h <= 380) { pA = &a; pB = &b; break; }
      }
    } else if (bank.legacyAll.size() >= 2) {
      pairKind = "LEGxLEG";
      const auto &poolL = !bank.legacyLowPalIdx.empty() ? bank.legacyLowPalIdx : vector<int>{};
      for (int att = 0; att < 60; att++) {
        int ia = !poolL.empty() ? poolL[rng.next() % (uint64_t)poolL.size()] : (int)(rng.next() % (uint64_t)bank.legacyAll.size());
        int ib = (int)(rng.next() % (uint64_t)bank.legacyAll.size());
        const auto &a = bank.legacyAll[ia];
        const auto &b = bank.legacyAll[ib];
        if (abs(a.bestM - b.bestM) < 4) continue;  // Different reflection axis!
        int h = exactAlignedHamming(a.arr0.data(), b.arr0.data(), TARGET_N, K_COLORS);
        if (h >= 150 && h <= 380) { pA = &a; pB = &b; break; }
      }
    }
    // Fallback if constrained pair didn't hit [150..380]
    if (!pA || !pB) {
      if (!bank.dnAnd4nC1.empty() && !bank.legacyAll.empty()) {
        pA = &bank.dnAnd4nC1[rng.next() % (uint64_t)bank.dnAnd4nC1.size()];
        pB = &bank.legacyAll[rng.next() % (uint64_t)bank.legacyAll.size()];
        pairKind = "DNxLEG_FB";
      } else if (bank.legacyAll.size() >= 2) {
        pA = &bank.legacyAll[rng.next() % (uint64_t)bank.legacyAll.size()];
        pB = &bank.legacyAll[rng.next() % (uint64_t)bank.legacyAll.size()];
        pairKind = "LEGxLEG_FB";
      } else {
        S.initUniformRandom(rng);
      }
    }

    string opTag = "UNIFORM";
    if (pA && pB) {
      array<uint8_t, 6> perm{};
      array<uint8_t, TARGET_N> alignedB{};
      exactAlignColoring(pA->arr0.data(), pB->arr0.data(), TARGET_N, perm, alignedB.data());
      int opSel = (int)(rng.next() % 3ULL);
      if (opSel == 0) {
        int pUsed = 0;
        buildCrossOp1ModP(rng, pA->arr0, alignedB, S, pUsed);
        opTag = pairKind + "_MOD" + to_string(pUsed);
      } else if (opSel == 1) {
        buildCrossOp2ConsensusRuin(rng, pA->arr0, alignedB, S);
        opTag = pairKind + "_CONS_RUIN";
      } else {
        buildCrossOp3PathRelink(rng, pA->arr0, alignedB, S);
        opTag = pairKind + "_PATHRELINK";
      }
    }

    double now = wallSec(t0);
    double epDur = rng.randint(55, 110);
    vector<uint8_t> bestCol;
    int epBest = (S.totalRaw == 0)
                     ? (bestCol = S.col, 0)
                     : S.searchPAWS(rng, 40000000ULL, min(now + epDur, durSec), t0,
                                    pawsDecay, tabuBase, breakoutStall, bestCol, true);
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

    if (epBest <= 2) {
      S.col = bestCol;
      S.recomputeTables(true);
      string cj = formatViolatedJson(S);
      recordSynthesisDiscovery("B_CROSS_PR", workerTag, S.col, TARGET_N, epBest, cj, opTag, bank, st);
      if (epBest == 0) {
        printf("[4N_WORLD_RECORD] group=B_CROSS_PR worker=%s op=%s N=%d conflicts=0!\n",
               workerTag.c_str(), opTag.c_str(), TARGET_N);
        fflush(stdout);
        break;
      }
    } else if (epBest == 3) {
      st.skippedC3++;
    }

    double el = wallSec(t0);
    if (el - lastLog >= 45.0 || restarts == 1) {
      double spd = el > 0.0 ? (double)S.totalMoves / el : 0.0;
      printf("DN4N[%d] group=B_CROSS_PR worker=%s min_c=%d le10=%llu le5=%llu le3=%llu c1=%llu c0=%llu savedC1=%llu savedC2=%llu savedC3=%llu moves=%llu speed=%.0fk/s t=%.1f\n",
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

// ============================================================================
// MODE 2: B_DENOVO_PAWS (Pure Uniform Random Zero-DNA PAWS, 4 cores)
// ============================================================================
static int runBDeNovoPaws(Rng &rng, double durSec, const string &workerTag,
                          int pawsDecay, int tabuBase, int breakoutStall,
                          SynthesisBank &bank) {
  auto t0 = chrono::steady_clock::now();
  SchurPAWS S;
  S.buildGraph(TARGET_N, K_COLORS);
  SaveStats st;
  int globalMinC = 9999;
  uint64_t cntLe10 = 0, cntLe5 = 0, cntLe3 = 0, cntC1 = 0, cntC0 = 0;
  int restarts = 0;
  double lastLog = 0.0;

  printf("[4N_INIT] group=B_DENOVO_PAWS worker=%s N=%d pawsDecay=%d tabu=%d stall=%d legRuler=%zu zeroDNA=1\n",
         workerTag.c_str(), TARGET_N, pawsDecay, tabuBase, breakoutStall, bank.allC1Arrs.size());
  fflush(stdout);

  while (wallSec(t0) < durSec && !worldRecordExists()) {
    double now = wallSec(t0);
    double epDur = rng.randint(60, 120);
    S.initUniformRandom(rng);

    vector<uint8_t> bestCol;
    int epBest = S.searchPAWS(rng, 40000000ULL, min(now + epDur, durSec), t0,
                              pawsDecay, tabuBase, breakoutStall, bestCol, true);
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

    if (epBest <= 2) {
      S.col = bestCol;
      S.recomputeTables(true);
      string cj = formatViolatedJson(S);
      recordSynthesisDiscovery("B_DENOVO_PAWS", workerTag, S.col, TARGET_N, epBest, cj, "PURE_PAWS", bank, st);
      if (epBest == 0) {
        printf("[4N_WORLD_RECORD] group=B_DENOVO_PAWS worker=%s N=%d conflicts=0!\n",
               workerTag.c_str(), TARGET_N);
        fflush(stdout);
        break;
      }
    } else if (epBest == 3) {
      st.skippedC3++;
    }

    double el = wallSec(t0);
    if (el - lastLog >= 45.0 || restarts == 1) {
      double spd = el > 0.0 ? (double)S.totalMoves / el : 0.0;
      printf("DN4N[%d] group=B_DENOVO_PAWS worker=%s min_c=%d le10=%llu le5=%llu le3=%llu c1=%llu c0=%llu savedC1=%llu savedC2=%llu savedC3=%llu moves=%llu speed=%.0fk/s t=%.1f\n",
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

// ============================================================================
// MODE 3: B_EXTEND_538_RUIN (N=538 c=0 -> 539 + Heavy mod p / 2-step Cone Ruin)
// ============================================================================
static void ruinExtend538ModP(Rng &rng, const array<uint8_t, 538> &base538,
                              SchurPAWS &S, int &outP, int &outRuined) {
  for (int x = 1; x <= 538; x++) S.col[x] = base538[x - 1];
  // Assign 539 greedily first
  S.col[TARGET_N] = 0;
  S.recomputeTables(true);
  int bRC = S.rawConf[TARGET_N * K_COLORS + 0], bC = 0, ties = 1;
  for (int c = 1; c < K_COLORS; c++) {
    int rc = S.rawConf[TARGET_N * K_COLORS + c];
    if (rc < bRC) { bRC = rc; bC = c; ties = 1; }
    else if (rc == bRC && (int)(rng.next() % (uint64_t)(++ties)) == 0) bC = c;
  }
  S.col[TARGET_N] = (uint8_t)bC;

  static constexpr int PRIMES[3] = {7, 11, 13};
  int p = PRIMES[rng.next() % 3ULL];
  outP = p;
  // Exact ~40..85 element sum-free residue slice:
  //   p=7 (1 res -> 77), p=11 (1 res -> 49), p=13 (1 res -> ~42 or 2 sum-free res -> ~83)
  int nRes = (p == 13 && (rng.next() & 1ULL)) ? 2 : 1;
  vector<uint8_t> inR(p, 0);
  int picked = 0;
  for (int att = 0; att < 30 && picked < nRes; att++) {
    int r = rng.randint(1, p - 1);
    if (inR[r]) continue;
    // Check sum-free against already chosen
    bool sf = ((2 * r) % p != r);
    for (int prev = 1; prev < p && sf; prev++) {
      if (!inR[prev]) continue;
      if ((prev + r) % p == r || (prev + r) % p == prev || (2 * r) % p == prev || (2 * prev) % p == r) {
        sf = false;
      }
    }
    if (sf) { inR[r] = 1; picked++; }
  }
  if (picked == 0) inR[rng.randint(1, p - 1)] = 1;

  vector<uint8_t> isFree(TARGET_N + 1, 0);
  int rCnt = 0;
  for (int x = 1; x <= TARGET_N; x++) {
    if (inR[x % p] || x == TARGET_N) {
      isFree[x] = 1;
      rCnt++;
    }
  }
  outRuined = rCnt;
  S.repairFreeGreedyRandom(rng, isFree);
  // Inject 25% noise on freed positions to escape original 538 basin
  for (int x = 1; x <= TARGET_N; x++) {
    if (isFree[x] && (rng.next() % 100ULL) < 25ULL) {
      S.flipNode(x, (uint8_t)(rng.next() % (uint64_t)K_COLORS));
    }
  }
  S.resetTabu();
}

static void ruinExtend538Cone539(Rng &rng, const array<uint8_t, 538> &base538,
                                 SchurPAWS &S, int &outRuined) {
  for (int x = 1; x <= 538; x++) S.col[x] = base538[x - 1];
  S.col[TARGET_N] = (uint8_t)(rng.next() % (uint64_t)K_COLORS);
  S.recomputeTables(true);
  int bRC = S.rawConf[TARGET_N * K_COLORS + 0], bC = 0, ties = 1;
  for (int c = 1; c < K_COLORS; c++) {
    int rc = S.rawConf[TARGET_N * K_COLORS + c];
    if (rc < bRC) { bRC = rc; bC = c; ties = 1; }
    else if (rc == bRC && (int)(rng.next() % (uint64_t)(++ties)) == 0) bC = c;
  }
  S.flipNode(TARGET_N, (uint8_t)bC);

  int targetRuin = rng.randint(60, 120);
  vector<uint8_t> isFree(TARGET_N + 1, 0);
  vector<int> frontier;
  auto addNode = [&](int v) {
    if (v >= 1 && v <= TARGET_N && !isFree[v]) {
      isFree[v] = 1;
      frontier.push_back(v);
    }
  };
  addNode(TARGET_N);

  // 1) All currently violated nodes around 539 first (strictly capped at targetRuin)
  for (int v : S.confNodes) {
    if ((int)frontier.size() >= targetRuin) break;
    addNode(v);
  }
  // 2) Random subsample of equal-color reflection pairs (x, 539-x) up to <= 20 pairs
  vector<int> eqPairs;
  for (int x = 1; x <= 269; x++) {
    if (S.col[x] == S.col[TARGET_N - x]) eqPairs.push_back(x);
  }
  for (int i = (int)eqPairs.size() - 1; i > 0; i--) {
    int j = (int)(rng.next() % (uint64_t)(i + 1));
    swap(eqPairs[i], eqPairs[j]);
  }
  int maxPairTake = min((int)eqPairs.size(), max(4, targetRuin / 6));
  for (int i = 0; i < maxPairTake && (int)frontier.size() + 1 < targetRuin; i++) {
    addNode(eqPairs[i]);
    if ((int)frontier.size() < targetRuin) addNode(TARGET_N - eqPairs[i]);
  }
  // 3) BFS 2-step Schur cone expansion from frontier until targetRuin in [60..120] is reached
  size_t head = 0;
  while ((int)frontier.size() < targetRuin && head < frontier.size()) {
    int v = frontier[head++];
    vector<int> nbrs;
    for (uint32_t i = S.dblOff[v], e = S.dblOff[v + 1]; i < e; i++) nbrs.push_back(S.dblAdj[i].other);
    for (uint32_t i = S.regOff[v], e = S.regOff[v + 1]; i < e; i++) {
      nbrs.push_back(S.regAdj[i].u);
      nbrs.push_back(S.regAdj[i].w);
    }
    for (int i = (int)nbrs.size() - 1; i > 0; i--) {
      int j = (int)(rng.next() % (uint64_t)(i + 1));
      swap(nbrs[i], nbrs[j]);
    }
    int take = min((int)nbrs.size(), rng.randint(4, 12));
    for (int i = 0; i < take && (int)frontier.size() < targetRuin; i++) addNode(nbrs[i]);
  }
  while ((int)frontier.size() < targetRuin) addNode(rng.randint(1, TARGET_N));

  outRuined = (int)frontier.size();
  S.repairFreeGreedyRandom(rng, isFree);
  for (int x : frontier) {
    if ((rng.next() % 100ULL) < 25ULL) {
      S.flipNode(x, (uint8_t)(rng.next() % (uint64_t)K_COLORS));
    }
  }
  S.resetTabu();
}

static int runBExtend538Ruin(Rng &rng, double durSec, const string &workerTag,
                             int pawsDecay, int tabuBase, int breakoutStall,
                             SynthesisBank &bank) {
  auto t0 = chrono::steady_clock::now();
  SchurPAWS S;
  S.buildGraph(TARGET_N, K_COLORS);
  SaveStats st;
  int globalMinC = 9999;
  uint64_t cntLe10 = 0, cntLe5 = 0, cntLe3 = 0, cntC1 = 0, cntC0 = 0;
  int restarts = 0;
  double lastLog = 0.0;

  printf("[4N_INIT] group=B_EXTEND_538_RUIN worker=%s s538Pool=%zu pawsDecay=%d tabu=%d stall=%d\n",
         workerTag.c_str(), bank.s538Pool.size(), pawsDecay, tabuBase, breakoutStall);
  fflush(stdout);

  if (bank.s538Pool.empty()) {
    fprintf(stderr, "FATAL: Empty N=538 pool for B_EXTEND_538_RUIN!\n");
    return 1;
  }

  while (wallSec(t0) < durSec && !worldRecordExists()) {
    const auto &base538 = bank.s538Pool[rng.next() % (uint64_t)bank.s538Pool.size()];
    string opTag;
    if ((rng.next() & 1ULL) == 0ULL) {
      int pUsed = 0, rCnt = 0;
      ruinExtend538ModP(rng, base538, S, pUsed, rCnt);
      opTag = "EXT538_MOD" + to_string(pUsed) + "_R" + to_string(rCnt);
    } else {
      int rCnt = 0;
      ruinExtend538Cone539(rng, base538, S, rCnt);
      opTag = "EXT538_CONE_R" + to_string(rCnt);
    }

    double now = wallSec(t0);
    double epDur = rng.randint(55, 95);
    vector<uint8_t> bestCol;
    int epBest = (S.totalRaw == 0)
                     ? (bestCol = S.col, 0)
                     : S.searchPAWS(rng, 40000000ULL, min(now + epDur, durSec), t0,
                                    pawsDecay, tabuBase, breakoutStall, bestCol, true);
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

    if (epBest <= 2) {
      S.col = bestCol;
      S.recomputeTables(true);
      string cj = formatViolatedJson(S);
      recordSynthesisDiscovery("B_EXTEND_538_RUIN", workerTag, S.col, TARGET_N, epBest, cj, opTag, bank, st);
      if (epBest == 0) {
        printf("[4N_WORLD_RECORD] group=B_EXTEND_538_RUIN worker=%s op=%s N=%d conflicts=0!\n",
               workerTag.c_str(), opTag.c_str(), TARGET_N);
        fflush(stdout);
        break;
      }
    } else if (epBest == 3) {
      st.skippedC3++;
    }

    double el = wallSec(t0);
    if (el - lastLog >= 45.0 || restarts == 1) {
      double spd = el > 0.0 ? (double)S.totalMoves / el : 0.0;
      printf("DN4N[%d] group=B_EXTEND_538_RUIN worker=%s min_c=%d le10=%llu le5=%llu le3=%llu c1=%llu c0=%llu savedC1=%llu savedC2=%llu savedC3=%llu moves=%llu speed=%.0fk/s t=%.1f\n",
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

// ============================================================================
// Mandatory Selftest (PASS_4N_SYNTHESIS)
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

static int runSelfTest4N(Rng &rng) {
  auto t0 = chrono::steady_clock::now();

  SynthesisBank bank;
  bank.loadAllInitial(true, true);
  if (bank.dnAnd4nC1.empty() || bank.legacyAll.empty() || bank.s538Pool.empty()) {
    fprintf(stderr, "FAIL_BANK dn=%zu leg=%zu s538=%zu\n",
            bank.dnAnd4nC1.size(), bank.legacyAll.size(), bank.s538Pool.size());
    return 1;
  }
  printf("[4N-TEST-1] Pools loaded: dnC1=%zu legC1=%zu(low=%zu) allC1=%zu s538=%zu\n",
         bank.dnAnd4nC1.size(), bank.legacyAll.size(), bank.legacyLowPalIdx.size(),
         bank.allC1Arrs.size(), bank.s538Pool.size());

  // TEST 2: Exact 6!-alignment verification against all 720 permutations
  {
    const auto &A = bank.dnAnd4nC1[0].arr0;
    const auto &B = bank.legacyAll[0].arr0;
    array<uint8_t, 6> perm{};
    array<uint8_t, TARGET_N> alB{};
    int hAligned = exactAlignColoring(A.data(), B.data(), TARGET_N, perm, alB.data());
    int hCheck = exactAlignedHamming(A.data(), B.data(), TARGET_N, K_COLORS);
    int manualH = 0;
    for (int i = 0; i < TARGET_N; i++) if (A[i] != alB[i]) manualH++;
    if (hAligned != hCheck || manualH != hAligned) {
      fprintf(stderr, "FAIL_ALIGN %d vs %d vs %d\n", hAligned, hCheck, manualH);
      return 1;
    }
    printf("[4N-TEST-2] exactAlignColoring EXACT: ham=%d (perm=[%d,%d,%d,%d,%d,%d])\n",
           hAligned, perm[0], perm[1], perm[2], perm[3], perm[4], perm[5]);
  }

  // TEST 3: Test all 3 B_CROSS_PR operators + B_EXTEND_538_RUIN ruin builds
  {
    SchurPAWS S;
    S.buildGraph(TARGET_N, K_COLORS);
    const auto &A = bank.dnAnd4nC1[0].arr0;
    const auto &B = bank.legacyAll[bank.legacyLowPalIdx[0]].arr0;
    array<uint8_t, 6> perm{};
    array<uint8_t, TARGET_N> alB{};
    exactAlignColoring(A.data(), B.data(), TARGET_N, perm, alB.data());

    int pUsed = 0;
    buildCrossOp1ModP(rng, A, alB, S, pUsed);
    int cOp1 = S.totalRaw;
    buildCrossOp2ConsensusRuin(rng, A, alB, S);
    int cOp2 = S.totalRaw;
    buildCrossOp3PathRelink(rng, A, alB, S);
    int cOp3 = S.totalRaw;

    int p538 = 0, r538a = 0, r538b = 0;
    ruinExtend538ModP(rng, bank.s538Pool[0], S, p538, r538a);
    int cExA = S.totalRaw;
    ruinExtend538Cone539(rng, bank.s538Pool[0], S, r538b);
    int cExB = S.totalRaw;

    printf("[4N-TEST-3] Operators OK: Op1(mod%d) c=%d | Op2(cons+ruin) c=%d | Op3(PR-valley) c=%d | Ext538Mod%d(r=%d) c=%d | Ext538Cone(r=%d) c=%d\n",
           pUsed, cOp1, cOp2, cOp3, p538, r538a, cExA, r538b, cExB);
  }

  // TEST 4: PAWS repair on real N=538 c=1 -> c=0 DOUBLE-VERIFIED!
  {
    SchurPAWS S;
    S.buildGraph(538, K_COLORS);
    const auto &b538 = bank.s538Pool[0];
    bool made = false;
    for (int v = 250; v <= 300 && !made; v++) {
      for (int c = 0; c < 6 && !made; c++) {
        if (c == b538[v - 1]) continue;
        for (int i = 1; i <= 538; i++) S.col[i] = b538[i - 1];
        S.col[v] = (uint8_t)c;
        S.recomputeTables(true);
        if (S.totalRaw == 1) made = true;
      }
    }
    if (!made) { fprintf(stderr, "FAIL_MAKE_538\n"); return 1; }
    S.resetTabu();
    vector<uint8_t> best538;
    int res = S.searchPAWS(rng, 2000000ULL, wallSec(t0) + 10.0, t0, 16, 10, 5000, best538, true);
    if (res != 0) { fprintf(stderr, "FAIL_REPAIR_538 c=%d\n", res); return 1; }
    string tmp = "/tmp/f4n_selftest_538.txt";
    writeColoringTxt(tmp, best538, 538);
    bool dv = runExternalDoubleVerify(tmp, 538);
    unlink(tmp.c_str());
    if (!dv) { fprintf(stderr, "FAIL_DOUBLE_VERIFY_538\n"); return 1; }
    printf("[4N-TEST-4] N=538 c=1 -> c=0 DOUBLE-VERIFIED (verify.py + ./src/verify PASS!)\n");
  }

  printf("PASS_4N_SYNTHESIS elapsed=%.2fs\n", wallSec(t0));
  return 0;
}

int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    if (string(argv[i]) == "--selftest") {
      Rng rng;
      rng.seed(4142026ULL);
      return runSelfTest4N(rng);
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
  int pawsDecay = argc > 5 ? atoi(argv[5]) : 24;
  int tabuBase = argc > 6 ? atoi(argv[6]) : 12;
  int breakoutStall = argc > 7 ? atoi(argv[7]) : 12000;

  Rng rng;
  rng.seed(seed);

  SynthesisBank bank;
  bank.loadAllInitial(mode == "B_CROSS_PR", mode == "B_EXTEND_538_RUIN");

  if (mode == "B_CROSS_PR") {
    return runBCrossPR(rng, durSec, workerTag, pawsDecay, tabuBase, breakoutStall, bank);
  } else if (mode == "B_DENOVO_PAWS") {
    return runBDeNovoPaws(rng, durSec, workerTag, pawsDecay, tabuBase, breakoutStall, bank);
  } else if (mode == "B_EXTEND_538_RUIN") {
    return runBExtend538Ruin(rng, durSec, workerTag, pawsDecay, tabuBase, breakoutStall, bank);
  } else {
    fprintf(stderr, "Unknown MODE: %s\n", mode.c_str());
    return 1;
  }
}
