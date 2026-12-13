// ============================================================================
// Gomoku V295-DFPN-M18：现代深度优先证明数搜索 (DF-PN) + 定理 M18-Exact 动态敏感集
//                        + 快速纯 VCT 必杀加速器 + E-S 势能反证加速器
//
// 专为正面强攻空棋盘核心难点轨道 (H6/F6/G6/G5 及直止 H8 H7、斜止 H8 G7) 的
// 严格有限手数上界 (W29 / W31 / W33 / W35) 全量证明而设计！
//
// 100% 原始 15x15 全盘零近似：
//   * OR 节点 (黑方攻方 ∃)：冲四 + 活三(bfork) + 堵白活三(wfork) + Top-K 局部强攻着法；
//     任意时刻只要证出 pn == 0，即 100% 严格构成黑方在 <= deadline 手内率先连五的完备策略！
//   * AND 节点 (白方防方 ∀)：
//       - F1 (黑冲四): 唯一堵点；
//       - F2 (黑活三): 完备击中集 hit_mask ∪ Empties(pureW[3])；
//       - F3 (白方自由步): 采用【PASS 门控 + 定理 M18-Exact 延迟展开】！
//           1) 先让 DF-PN 证通虚拟 PASS 子树 (pn_pass == 0)；
//           2) 一旦 PASS 证通，立即提取 PASS 显式树的精确支撑 (va, delta[572])，
//              仅对 15x15 全盘 225 空位中满足 M18-Exact 敏感条件的格子展开全部子节点；
//           3) 仅当 PASS 与全部敏感白应着均证出 pn == 0 时，AND 节点才证通 pn == 0！
//   * 证通后可直接沿 TT 导出 100% 原始 15x15 显式 AND-OR JSON 证明树，
//     完全兼容独立零信任审计器 v294_bi_m18_auditor.py 逐节点核验！
//
// 编译：g++ -std=c++20 -O3 -march=native -DNDEBUG -static gomoku_v295_dfpn_vct.cpp -o gomoku_v295_dfpn.exe
// ============================================================================

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

static constexpr uint32_t INF_PN = 1000000000U;

struct Bits {
  uint64_t w[4]{0, 0, 0, 0};
  inline void set(int q) { w[q >> 6] |= (1ULL << (q & 63)); }
  inline void clear(int q) { w[q >> 6] &= ~(1ULL << (q & 63)); }
  inline bool test(int q) const { return (w[q >> 6] >> (q & 63)) & 1ULL; }
  inline bool any() const { return (w[0] | w[1] | w[2] | w[3]) != 0; }
  inline Bits operator&(const Bits& o) const {
    return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
  }
  inline void orb_eq(const Bits& o) { w[0] |= o.w[0]; w[1] |= o.w[1]; w[2] |= o.w[2]; w[3] |= o.w[3]; }
  inline bool operator==(const Bits& o) const {
    return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
  }
  inline int popcount() const {
    return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
           __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
  }
};

struct LineBits {
  uint64_t w[9]{0, 0, 0, 0, 0, 0, 0, 0, 0};
  inline void set(int id) { w[id >> 6] |= (1ULL << (id & 63)); }
  inline void clear(int id) { w[id >> 6] &= ~(1ULL << (id & 63)); }
  template <class Fn>
  inline void for_each(Fn&& fn) const {
    for (int i = 0; i < 9; ++i) {
      uint64_t m = w[i];
      while (m) {
        int b = __builtin_ctzll(m);
        fn((i << 6) | b);
        m &= m - 1;
      }
    }
  }
};

// DF-PN 精确置换表：严格区分 (occA, occD, turn, rem_ply)，同时维护跨深度单调界！
struct DfpnEntry {
  Bits a{}, d{};
  uint8_t turn_tag = 0; // 1=OR(atk), 2=AND(def), 0=空槽
  uint8_t rem_ply = 0;  // 该槽存储 (pn, dn) 对应的精确 rem_ply
  uint8_t vct_tried = 0; // 1=已在此节点尝试过 fast_pure_vct 失败，禁止重访重复浪费！
  uint8_t pad0 = 0;
  uint32_t pn = 1;
  uint32_t dn = 1;
  int16_t best_move = -1; // -1=未定, -2=已由纯VCT/双四/即时证胜
  uint16_t work = 0;
};

struct DfpnTT {
  size_t num_buckets = 1ULL << 19;
  size_t mask = (1ULL << 19) - 1;
  struct Bucket { DfpnEntry slot[2]; };
  vector<Bucket> buckets;
  size_t filled = 0;

  // 独立跨深度单调表（4-way 精确桶，永久优先保护已证胜条目，确保 M18 敏感集与证明树 100% 无损导出！）
  struct MonoEntry {
    Bits a{}, d{};
    uint8_t turn_tag = 0;
    uint8_t min_proved_h = 255;
    uint8_t max_disproved_h = 0;
    int16_t best_move = -1;
    uint8_t pad = 0;
  };
  struct MonoBucket { MonoEntry slot[4]; };
  size_t mono_buckets = 1ULL << 18;
  size_t mono_mask = (1ULL << 18) - 1;
  vector<MonoBucket> mono;

  explicit DfpnTT(int tt_bits = 19) {
    if (tt_bits < 16) tt_bits = 16;
    if (tt_bits > 22) tt_bits = 22;
    num_buckets = 1ULL << tt_bits;
    mask = num_buckets - 1;
    buckets.resize(num_buckets);
    mono_buckets = 1ULL << (tt_bits - 1);
    mono_mask = mono_buckets - 1;
    mono.resize(mono_buckets);
  }

  static inline uint64_t mix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
  }

  static inline uint64_t hash_key(const Bits& a, const Bits& d, uint8_t ttag, uint8_t h) {
    uint64_t k = mix64(0x9e3779b97f4a7c15ULL ^ ((uint64_t)ttag << 56) ^ ((uint64_t)h << 40));
    for (int i = 0; i < 4; ++i) k = mix64(k ^ a.w[i]);
    for (int i = 0; i < 4; ++i) k = mix64(k ^ (d.w[i] + 0x517cc1b727220a95ULL));
    return k;
  }

  static inline uint64_t hash_mono(const Bits& a, const Bits& d, uint8_t ttag) {
    uint64_t k = mix64(0x517cc1b727220a95ULL ^ ((uint64_t)ttag << 56));
    for (int i = 0; i < 4; ++i) k = mix64(k ^ a.w[i]);
    for (int i = 0; i < 4; ++i) k = mix64(k ^ (d.w[i] + 0x9e3779b97f4a7c15ULL));
    return k;
  }

  inline MonoEntry* probe_mono(const Bits& a, const Bits& d, uint8_t ttag) {
    MonoBucket& bk = mono[hash_mono(a, d, ttag) & mono_mask];
    for (int i = 0; i < 4; ++i) {
      if (bk.slot[i].turn_tag == ttag && bk.slot[i].a == a && bk.slot[i].d == d) return &bk.slot[i];
    }
    return nullptr;
  }

  inline void store_mono(const Bits& a, const Bits& d, uint8_t ttag, uint8_t h, bool proved, int best_m) {
    MonoBucket& bk = mono[hash_mono(a, d, ttag) & mono_mask];
    MonoEntry* target = nullptr;
    for (int i = 0; i < 4; ++i) {
      if (bk.slot[i].turn_tag == ttag && bk.slot[i].a == a && bk.slot[i].d == d) {
        target = &bk.slot[i];
        break;
      }
    }
    if (!target) {
      for (int i = 0; i < 4; ++i) {
        if (bk.slot[i].turn_tag == 0) { target = &bk.slot[i]; break; }
      }
      if (!target) {
        // 优先替换未证胜槽；若全为已证胜，仅当新条目也是已证胜时替换 min_proved_h 最大的浅层槽
        int victim = -1;
        for (int i = 0; i < 4; ++i) {
          if (bk.slot[i].min_proved_h == 255) { victim = i; break; }
        }
        if (victim < 0) {
          if (!proved) return;
          victim = 0;
          for (int i = 1; i < 4; ++i) {
            if (bk.slot[i].min_proved_h < bk.slot[victim].min_proved_h) victim = i;
          }
        }
        target = &bk.slot[victim];
      }
      target->a = a; target->d = d; target->turn_tag = ttag;
      target->min_proved_h = 255; target->max_disproved_h = 0; target->best_move = -1;
    }
    if (proved) {
      if (h < target->min_proved_h) {
        target->min_proved_h = h;
        if (best_m >= -2) target->best_move = (int16_t)best_m;
      } else if (best_m >= 0 && target->best_move < 0) {
        target->best_move = (int16_t)best_m;
      }
    } else {
      if (h > target->max_disproved_h) target->max_disproved_h = h;
    }
  }

  inline DfpnEntry* probe(const Bits& a, const Bits& d, uint8_t ttag, uint8_t h) {
    uint64_t hk = hash_key(a, d, ttag, h);
    Bucket& bk = buckets[hk & mask];
    if (bk.slot[0].turn_tag == ttag && bk.slot[0].rem_ply == h && bk.slot[0].a == a && bk.slot[0].d == d) return &bk.slot[0];
    if (bk.slot[1].turn_tag == ttag && bk.slot[1].rem_ply == h && bk.slot[1].a == a && bk.slot[1].d == d) return &bk.slot[1];
    return nullptr;
  }

  inline DfpnEntry* upsert(const Bits& a, const Bits& d, uint8_t ttag, uint8_t h,
                           uint32_t pn, uint32_t dn, int best_m) {
    if (pn == 0) store_mono(a, d, ttag, h, true, best_m);
    else if (dn == 0) store_mono(a, d, ttag, h, false, -1);

    uint64_t hk = hash_key(a, d, ttag, h);
    Bucket& bk = buckets[hk & mask];
    DfpnEntry* e = nullptr;
    if (bk.slot[0].turn_tag == ttag && bk.slot[0].rem_ply == h && bk.slot[0].a == a && bk.slot[0].d == d) e = &bk.slot[0];
    else if (bk.slot[1].turn_tag == ttag && bk.slot[1].rem_ply == h && bk.slot[1].a == a && bk.slot[1].d == d) e = &bk.slot[1];
    else if (bk.slot[0].turn_tag == 0) { e = &bk.slot[0]; ++filled; e->a = a; e->d = d; e->turn_tag = ttag; e->rem_ply = h; e->best_move = -1; e->work = 0; e->vct_tried = 0; }
    else if (bk.slot[1].turn_tag == 0) { e = &bk.slot[1]; ++filled; e->a = a; e->d = d; e->turn_tag = ttag; e->rem_ply = h; e->best_move = -1; e->work = 0; e->vct_tried = 0; }
    else {
      bool s0p = (bk.slot[0].pn == 0);
      bool s1p = (bk.slot[1].pn == 0);
      if (pn == 0 && !s0p) { bk.slot[1] = bk.slot[0]; e = &bk.slot[0]; }
      else if (pn != 0 && s0p && !s1p) { e = &bk.slot[1]; }
      else if (h >= bk.slot[0].rem_ply) { bk.slot[1] = bk.slot[0]; e = &bk.slot[0]; }
      else { e = &bk.slot[1]; }
      e->a = a; e->d = d; e->turn_tag = ttag; e->rem_ply = h; e->best_move = -1; e->work = 0; e->vct_tried = 0;
    }
    e->pn = pn; e->dn = dn;
    if (best_m >= -2) e->best_move = (int16_t)best_m;
    if (e->work < 65535) ++e->work;
    return e;
  }
};

struct ExactSupport {
  Bits va{};
  Bits vd{};
  uint8_t delta[572]{};
};

struct DfpnVctSolver {
  int attacker_color = 1;
  array<array<int, 5>, 572> lines{};
  vector<int> belongs[225];
  array<uint8_t, 225> board{}; // 0=空, 1=ATK, 2=DEF
  array<uint8_t, 572> cntA{}, cntD{};
  int nA[6]{572, 0, 0, 0, 0, 0};
  int nD[6]{572, 0, 0, 0, 0, 0};
  LineBits pureA[6]{}, pureD[6]{};
  Bits occA{}, occD{};
  DfpnTT tt;

  int ax0 = 1, ay0 = 1, ax1 = 13, ay1 = 13;
  uint8_t atk_in_box[225]{};
  int max_or_branch = 24;
  uint64_t max_nodes = 10000000;
  double max_sec = 0.0;
  chrono::steady_clock::time_point t_start;
  uint64_t nodes = 0;
  uint64_t vct_wins = 0;
  uint64_t es_disproves = 0;
  uint64_t m18_gates = 0;
  bool timed_out = false;
  vector<int> root_prefer;

  DfpnVctSolver(int atk_col, const vector<string>& bset, const vector<string>& wset,
                int x0, int y0, int x1, int y1, int or_k, uint64_t cap, int tt_bits, double msec)
      : attacker_color(atk_col), tt(tt_bits), ax0(x0), ay0(y0), ax1(x1), ay1(y1),
        max_or_branch(or_k), max_nodes(cap), max_sec(msec), t_start(chrono::steady_clock::now()) {
    for (int y = 0; y < 15; ++y)
      for (int x = 0; x < 15; ++x)
        atk_in_box[y * 15 + x] = (x >= ax0 && x <= ax1 && y >= ay0 && y <= ay1) ? 1 : 0;

    int idx = 0;
    const int dirs[4][2] = {{1, 0}, {0, 1}, {1, 1}, {1, -1}};
    for (int y = 0; y < 15; ++y) {
      for (int x = 0; x < 15; ++x) {
        for (auto& d : dirs) {
          int ex = x + 4 * d[0], ey = y + 4 * d[1];
          if (ex < 0 || ex >= 15 || ey < 0 || ey >= 15) continue;
          for (int k = 0; k < 5; ++k) {
            int q = 15 * (y + k * d[1]) + (x + k * d[0]);
            lines[idx][k] = q;
            belongs[q].push_back(idx);
          }
          ++idx;
        }
      }
    }
    const auto& as = (atk_col == 1) ? bset : wset;
    const auto& ds = (atk_col == 1) ? wset : bset;
    for (const auto& s : as) put(parse_sq(s), 1);
    for (const auto& s : ds) put(parse_sq(s), 2);
  }

  static int parse_sq(const string& s) {
    int x = s[0] - 'A', y = stoi(s.substr(1)) - 1;
    return (x >= 0 && x < 15 && y >= 0 && y < 15) ? y * 15 + x : -1;
  }
  static string sq_name(int q) {
    if (q < 0) return "PASS";
    return string(1, char('A' + (q % 15))) + to_string((q / 15) + 1);
  }

  inline void put(int q, int side) {
    board[q] = (uint8_t)side;
    if (side == 1) {
      occA.set(q);
      for (int id : belongs[q]) {
        uint8_t a = cntA[id], d = cntD[id];
        if (d == 0) { --nA[a]; ++nA[a + 1]; if (a > 0) pureA[a].clear(id); pureA[a + 1].set(id); }
        if (a == 0) { --nD[d]; if (d > 0) pureD[d].clear(id); }
        cntA[id] = a + 1;
      }
    } else {
      occD.set(q);
      for (int id : belongs[q]) {
        uint8_t a = cntA[id], d = cntD[id];
        if (a == 0) { --nD[d]; ++nD[d + 1]; if (d > 0) pureD[d].clear(id); pureD[d + 1].set(id); }
        if (d == 0) { --nA[a]; if (a > 0) pureA[a].clear(id); }
        cntD[id] = d + 1;
      }
    }
  }

  inline void undo(int q, int side) {
    board[q] = 0;
    if (side == 1) {
      occA.clear(q);
      for (int id : belongs[q]) {
        uint8_t a = cntA[id] - 1, d = cntD[id];
        cntA[id] = a;
        if (d == 0) { --nA[a + 1]; ++nA[a]; pureA[a + 1].clear(id); if (a > 0) pureA[a].set(id); }
        if (a == 0) { ++nD[d]; if (d > 0) pureD[d].set(id); }
      }
    } else {
      occD.clear(q);
      for (int id : belongs[q]) {
        uint8_t a = cntA[id], d = cntD[id] - 1;
        cntD[id] = d;
        if (a == 0) { --nD[d + 1]; ++nD[d]; pureD[d + 1].clear(id); if (d > 0) pureD[d].set(id); }
        if (d == 0) { ++nA[a]; if (a > 0) pureA[a].set(id); }
      }
    }
  }

  inline int immediate(int side, int out[225], int* out_lines = nullptr) const {
    if ((side == 1 ? nA[4] : nD[4]) == 0) return 0;
    uint8_t seen[225]{}; int cnt = 0;
    const LineBits& lb = (side == 1) ? pureA[4] : pureD[4];
    lb.for_each([&](int id) {
      for (int q : lines[id]) if (!board[q] && !seen[q]) {
        seen[q] = 1; if (out_lines) out_lines[cnt] = id; out[cnt++] = q;
      }
    });
    return cnt;
  }

  bool compute_forks(int side, Bits& hit_mask, vector<int>* witness_lines = nullptr) const {
    const int n3 = (side == 1) ? nA[3] : nD[3];
    if (n3 < 2) return false;
    const LineBits& lb3 = (side == 1) ? pureA[3] : pureD[3];
    uint8_t ep_cnt[225]{}; uint8_t ep_list[225][20]; int line_list[225][20];
    int touched[225], ntouched = 0;
    lb3.for_each([&](int id) {
      int a = -1, b = -1;
      for (int q : lines[id]) if (!board[q]) { if (a < 0) a = q; else b = q; }
      if (ep_cnt[a] == 0) touched[ntouched++] = a;
      if (ep_cnt[b] == 0) touched[ntouched++] = b;
      if (ep_cnt[a] < 20) { ep_list[a][ep_cnt[a]] = (uint8_t)b; line_list[a][ep_cnt[a]] = id; ++ep_cnt[a]; }
      if (ep_cnt[b] < 20) { ep_list[b][ep_cnt[b]] = (uint8_t)a; line_list[b][ep_cnt[b]] = id; ++ep_cnt[b]; }
    });
    bool found = false; hit_mask = Bits{};
    for (int i = 0; i < ntouched; ++i) {
      int u = touched[i], c = ep_cnt[u];
      if (c < 2) continue;
      for (int p = 0; p < c; ++p) {
        int e1 = ep_list[u][p];
        for (int q = p + 1; q < c; ++q) {
          int e2 = ep_list[u][q];
          if (e1 == e2) continue;
          Bits dp{}; dp.set(u); dp.set(e1); dp.set(e2);
          if (!found) {
            hit_mask = dp; found = true;
            if (witness_lines) { witness_lines->push_back(line_list[u][p]); witness_lines->push_back(line_list[u][q]); }
          } else {
            Bits nxt = hit_mask & dp;
            if (!(nxt == hit_mask)) {
              hit_mask = nxt;
              if (witness_lines) { witness_lines->push_back(line_list[u][p]); witness_lines->push_back(line_list[u][q]); }
            }
          }
          if (!hit_mask.any()) return true;
        }
      }
    }
    return found;
  }

  // 快速全局 E-S 势能下界反证：当攻方剩余手数 a_rem <= 4 且势能不足以成五，立即 DISPROVED！
  inline bool fast_es_disprove(bool atk_turn, int rem_ply) const {
    int a_rem = (rem_ply + (atk_turn ? 1 : 0)) / 2;
    if (a_rem <= 0) return true;
    if (a_rem > 4) return false;
    int phi = 0;
    if (a_rem >= 1) phi += nA[4] * 16;
    if (a_rem >= 2) phi += nA[3] * 8;
    if (a_rem >= 3) phi += nA[2] * 4;
    if (a_rem >= 4) phi += nA[1] * 2;
    if (phi < 16) return true;
    if (!atk_turn && phi < 32) return true;
    return false;
  }

  // 超快 0-quiet 纯 VCT（仅冲四 + 活三 + T10a），用于 DF-PN 叶节点瞬杀与 PASS 速测！
  // 若证胜会把每步 best_move 写入 mono TT 供后续完整证明树重建！
  bool fast_pure_vct(int ply, bool atk_turn, int& budget, int* out_move = nullptr) {
    if (budget <= 0 || ply <= 0) return false;
    --budget;
    if (nD[5] > 0) return false;
    if (nA[5] > 0) return true;
    int aWins[225], dWins[225];
    int naW = immediate(1, aWins), ndW = immediate(2, dWins);
    if (atk_turn) {
      if (naW > 0) { if (out_move) *out_move = aWins[0]; return true; }
      if (ndW >= 2 || ply <= 2) return false;
      if (ndW == 1) {
        int q = dWins[0]; put(q, 1);
        bool ok = fast_pure_vct(ply - 1, false, budget);
        undo(q, 1);
        if (ok) { if (out_move) *out_move = q; tt.store_mono(occA, occD, 1, (uint8_t)ply, true, q); }
        return ok;
      }
      if (auto* m = tt.probe_mono(occA, occD, 1)) {
        if (ply >= m->min_proved_h) { if (out_move) *out_move = m->best_move; return true; }
        if (ply <= m->max_disproved_h) return false;
      }
      // 1) 冲四
      int cands[225], nc = 0; uint8_t seen[225]{};
      if (nA[3] > 0 && ply >= 3) {
        pureA[3].for_each([&](int id) {
          for (int q : lines[id]) if (!board[q] && atk_in_box[q] && !seen[q]) { seen[q] = 1; cands[nc++] = q; }
        });
      }
      // 2) 活三 + T10a
      if (nA[2] > 0 && ply >= 5) {
        int a2[225], na2 = 0; uint8_t s2[225]{};
        pureA[2].for_each([&](int id) {
          for (int q : lines[id]) if (!board[q] && atk_in_box[q] && !s2[q]) { s2[q] = 1; a2[na2++] = q; }
        });
        for (int i = 0; i < na2; ++i) {
          int q = a2[i]; if (seen[q]) continue;
          put(q, 1);
          Bits hm{};
          bool fk = compute_forks(1, hm, nullptr);
          if (fk && !hm.any() && nD[3] == 0) {
            undo(q, 1);
            if (out_move) *out_move = q;
            tt.store_mono(occA, occD, 1, (uint8_t)ply, true, q);
            return true;
          }
          undo(q, 1);
          if (fk) { seen[q] = 1; cands[nc++] = q; }
        }
      }
      for (int i = 0; i < nc && budget > 0; ++i) {
        int q = cands[i]; put(q, 1);
        bool ok = fast_pure_vct(ply - 1, false, budget);
        undo(q, 1);
        if (ok) { if (out_move) *out_move = q; tt.store_mono(occA, occD, 1, (uint8_t)ply, true, q); return true; }
      }
      return false;
    } else {
      if (ndW > 0) return false;
      if (naW >= 2) return (ply >= 2);
      if (ply <= 1) return false;
      if (naW == 1) {
        int d = aWins[0]; put(d, 2);
        bool ok = fast_pure_vct(ply - 1, true, budget);
        undo(d, 2);
        return ok;
      }
      Bits hm{};
      if (ply >= 4 && compute_forks(1, hm, nullptr)) {
        Bits def = hm;
        if (nD[3] > 0) pureD[3].for_each([&](int id) { for (int q : lines[id]) if (!board[q]) def.set(q); });
        for (int d = 0; d < 225; ++d) {
          if (board[d] || !def.test(d)) continue;
          put(d, 2);
          bool ok = fast_pure_vct(ply - 1, true, budget);
          undo(d, 2);
          if (!ok) return false;
        }
        tt.store_mono(occA, occD, 2, (uint8_t)ply, true, -2);
        return true;
      }
      return false;
    }
  }

  inline bool is_sensitive_exact(int d, const ExactSupport& es) const {
    if (es.va.test(d)) return true;
    for (int id : belongs[d]) {
      if (cntA[id] == 0 && (int)cntD[id] + 1 + (int)es.delta[id] >= 3) return true;
    }
    return false;
  }

  // 从 mono TT 重建任意已证胜子树的 ExactSupport（供 F3 PASS 门控精确敏感集与导出用！）
  bool collect_proved_support(int ply, bool atk_turn, ExactSupport& out, int depth = 0) {
    out = ExactSupport{};
    if (depth > 40) return false;
    if (nA[5] > 0) {
      int lid = -1; pureA[5].for_each([&](int id) { if (lid < 0) lid = id; });
      for (int q : lines[lid]) out.va.set(q);
      return true;
    }
    int aWins[225], dWins[225], aLines[225];
    int naW = immediate(1, aWins, aLines), ndW = immediate(2, dWins);
    if (atk_turn) {
      if (naW > 0) {
        out.va.set(aWins[0]);
        for (int q : lines[aLines[0]]) out.va.set(q);
        return true;
      }
      int m = -1;
      if (ndW == 1) m = dWins[0];
      else {
        if (auto* me = tt.probe_mono(occA, occD, 1); me && ply >= me->min_proved_h && me->best_move >= 0) m = me->best_move;
        else if (auto* de = tt.probe(occA, occD, 1, (uint8_t)ply); de && de->pn == 0 && de->best_move >= 0) m = de->best_move;
        else return false;
      }
      put(m, 1);
      if (ndW == 0 && nD[3] == 0 && ply >= 5) {
        Bits hm{}; vector<int> alines;
        if (compute_forks(1, hm, &alines) && !hm.any()) {
          out.va.set(m);
          for (int id : alines) for (int q : lines[id]) out.va.set(q);
          undo(m, 1); return true;
        }
      }
      bool ok = collect_proved_support(ply - 1, false, out, depth + 1);
      undo(m, 1);
      if (ok) out.va.set(m);
      return ok;
    } else {
      if (ndW > 0) return false;
      if (naW >= 2) {
        for (int q : lines[aLines[0]]) out.va.set(q);
        for (int q : lines[aLines[1]]) out.va.set(q);
        return true;
      }
      if (naW == 1) {
        int d = aWins[0]; put(d, 2);
        bool ok = collect_proved_support(ply - 1, true, out, depth + 1);
        undo(d, 2);
        if (!ok) return false;
        for (int q : lines[aLines[0]]) out.va.set(q);
        out.vd.set(d);
        for (int id : belongs[d]) ++out.delta[id];
        return true;
      }
      Bits hm{}; vector<int> alines;
      if (ply >= 4 && compute_forks(1, hm, &alines)) {
        for (int id : alines) for (int q : lines[id]) out.va.set(q);
        Bits def = hm;
        if (nD[3] > 0) pureD[3].for_each([&](int id) { for (int q : lines[id]) if (!board[q]) def.set(q); });
        for (int d = 0; d < 225; ++d) {
          if (board[d] || !def.test(d)) continue;
          ExactSupport ch;
          put(d, 2);
          bool ok = collect_proved_support(ply - 1, true, ch, depth + 1);
          undo(d, 2);
          if (!ok) return false;
          out.va.orb_eq(ch.va); out.vd.orb_eq(ch.vd); out.vd.set(d);
          for (int id : belongs[d]) ++ch.delta[id];
          for (int id = 0; id < 572; ++id) if (ch.delta[id] > out.delta[id]) out.delta[id] = ch.delta[id];
        }
        return true;
      }
      // F3：先提取 PASS 子树！
      ExactSupport pass_es;
      if (!collect_proved_support(ply - 1, true, pass_es, depth + 1)) return false;
      out.va = pass_es.va; out.vd = pass_es.vd;
      for (int id = 0; id < 572; ++id) out.delta[id] = (uint8_t)(pass_es.delta[id] + 1);
      for (int d = 0; d < 225; ++d) {
        if (board[d] || !is_sensitive_exact(d, pass_es)) continue;
        ExactSupport ch;
        put(d, 2);
        bool ok = collect_proved_support(ply - 1, true, ch, depth + 1);
        undo(d, 2);
        if (!ok) return false;
        out.va.orb_eq(ch.va); out.vd.orb_eq(ch.vd); out.vd.set(d);
        for (int id : belongs[d]) ++ch.delta[id];
        for (int id = 0; id < 572; ++id) if (ch.delta[id] > out.delta[id]) out.delta[id] = ch.delta[id];
      }
      return true;
    }
  }

  // 查询子节点当前 (pn, dn)（查 mono 表 -> 查精确表 -> 即时终局 -> 初始化启发）
  inline void lookup_pndn(int ply, bool atk_turn, uint32_t& pn, uint32_t& dn) {
    if (nD[5] > 0) { pn = INF_PN; dn = 0; return; }
    if (nA[5] > 0) { pn = 0; dn = INF_PN; return; }
    if (ply <= 0) { pn = INF_PN; dn = 0; return; }
    uint8_t ttag = atk_turn ? 1 : 2;
    if (auto* m = tt.probe_mono(occA, occD, ttag)) {
      if (ply >= m->min_proved_h) { pn = 0; dn = INF_PN; return; }
      if (ply <= m->max_disproved_h) { pn = INF_PN; dn = 0; return; }
    }
    if (auto* e = tt.probe(occA, occD, ttag, (uint8_t)ply)) {
      pn = e->pn; dn = e->dn; return;
    }
    int aWins[225], dWins[225];
    int naW = immediate(1, aWins), ndW = immediate(2, dWins);
    if (atk_turn) {
      if (naW > 0) { pn = 0; dn = INF_PN; return; }
      if (ndW >= 2 || ply <= 2) { pn = INF_PN; dn = 0; return; }
    } else {
      if (ndW > 0) { pn = INF_PN; dn = 0; return; }
      if (naW >= 2) { if (ply >= 2) { pn = 0; dn = INF_PN; } else { pn = INF_PN; dn = 0; } return; }
      if (ply <= 1) { pn = INF_PN; dn = 0; return; }
    }
    if (fast_es_disprove(atk_turn, ply)) {
      ++es_disproves;
      tt.store_mono(occA, occD, ttag, (uint8_t)ply, false, -1);
      pn = INF_PN; dn = 0; return;
    }
    // 启发式初始 (pn, dn)：强偏向纯 VCT (冲四/活三)，重罚静默 F3 以保持 M18 敏感集极致精简！
    if (atk_turn) {
      pn = 1;
      dn = (nA[3] > 0 || nA[2] >= 2) ? 3 : 2;
    } else {
      if (naW == 1) { pn = 1; dn = 2; }
      else {
        Bits hm{};
        if (ply >= 4 && compute_forks(1, hm, nullptr)) {
          int c = hm.popcount();
          pn = (uint32_t)max(1, c);
          dn = 2;
        } else {
          pn = 80; // 静默白步高惩罚，迫使 DF-PN 优先用纯 VCT 证通，绝不轻易拉爆 M18 delta！
          dn = 1;
        }
      }
    }
  }

  static inline uint32_t sat_add(uint32_t a, uint32_t b) {
    uint64_t s = (uint64_t)a + b;
    return (s >= INF_PN) ? INF_PN : (uint32_t)s;
  }

  // 生成 OR 节点 (黑方攻方 ∃) 候选着法列表
  int gen_or_moves(int ply, bool is_root, int out[64]) {
    int dWins[225]; int ndW = immediate(2, dWins);
    if (ndW == 1) { out[0] = dWins[0]; return 1; }
    struct C { int q; int sc; };
    C cands[225]; int nc = 0; uint8_t seen[225]{};
    auto add = [&](int q, int sc, bool allow_out = false) {
      if ((!allow_out && !atk_in_box[q]) || board[q] || seen[q]) return;
      seen[q] = 1;
      if (is_root) {
        for (size_t i = 0; i < root_prefer.size(); ++i)
          if (root_prefer[i] == q) sc += 5000000 - (int)i * 10000;
      }
      cands[nc++] = {q, sc};
    };

    Bits df_hit{};
    bool def_fk = (nD[3] >= 2) && compute_forks(2, df_hit, nullptr);

    if (nA[3] > 0 && ply >= 3) {
      pureA[3].for_each([&](int id) { for (int q : lines[id]) if (!board[q] && atk_in_box[q]) add(q, 500000); });
    }
    if (def_fk) {
      for (int q = 0; q < 225; ++q) if (!board[q] && df_hit.test(q)) add(q, 350000, true);
    } else {
      if (nA[2] > 0 && ply >= 5) {
        int a2[225], na2 = 0; uint8_t deg2[225]{};
        pureA[2].for_each([&](int id) {
          for (int q : lines[id]) if (!board[q] && atk_in_box[q]) {
            if (deg2[q] == 0) a2[na2++] = q;
            ++deg2[q];
          }
        });
        for (int i = 0; i < na2; ++i) {
          int q = a2[i]; if (seen[q]) continue;
          put(q, 1); Bits hm{}; bool fk = compute_forks(1, hm, nullptr); undo(q, 1);
          if (fk) add(q, 200000 + deg2[q] * 2000 - hm.popcount() * 400);
        }
      }
      if (ply >= 7) {
        for (int q = 0; q < 225; ++q) {
          if (!atk_in_box[q] || board[q] || seen[q]) continue;
          int qx = q % 15, qy = q / 15;
          bool near = false;
          for (int dy = -2; dy <= 2 && !near; ++dy)
            for (int dx = -2; dx <= 2; ++dx) {
              int nx = qx + dx, ny = qy + dy;
              if (nx >= 0 && nx < 15 && ny >= 0 && ny < 15 && board[ny * 15 + nx] != 0) { near = true; break; }
            }
          if (!near) continue;
          int sc = 0;
          for (int id : belongs[q]) {
            if (cntD[id] == 0) sc += (1 << (2 * cntA[id] + 1));
            if (cntA[id] == 0) sc += (1 << (cntD[id] + 1));
          }
          if (sc >= 10) add(q, sc);
        }
      }
    }
    sort(cands, cands + nc, [](const C& a, const C& b) { return a.sc > b.sc; });
    int lim = min(nc, max_or_branch);
    for (int i = 0; i < lim; ++i) out[i] = cands[i].q;
    return lim;
  }

  // DF-PN 核心递归 MID (Multiple Iterative Deepening)!
  // 对 OR 节点 (atk_turn==true): phi = pn, delta = dn (目标 phi == 0)
  // 对 AND 节点 (atk_turn==false): phi = dn, delta = pn (目标 delta == 0)
  void mid(int ply, bool atk_turn, uint32_t th_pn, uint32_t th_dn, bool is_root = false) {
    if (++nodes > max_nodes) { timed_out = true; return; }
    if (max_sec > 0.0 && (nodes & 4095) == 0) {
      if (chrono::duration<double>(chrono::steady_clock::now() - t_start).count() >= max_sec) {
        timed_out = true; return;
      }
    }
    uint8_t ttag = atk_turn ? 1 : 2;

    // 0) 快速检查 mono 表 & 即时终局 & 一次性 0-quiet 纯 VCT 必杀（防重访重复调用！）
    uint32_t cur_pn = 1, cur_dn = 1;
    lookup_pndn(ply, atk_turn, cur_pn, cur_dn);
    if (cur_pn == 0 || cur_dn == 0 || cur_pn >= th_pn || cur_dn >= th_dn) {
      tt.upsert(occA, occD, ttag, (uint8_t)ply, cur_pn, cur_dn, -1);
      return;
    }

    DfpnEntry* cur_e = tt.probe(occA, occD, ttag, (uint8_t)ply);
    if (atk_turn && (nA[3] > 0 || nA[2] >= 2) && ply >= 3 && (!cur_e || !cur_e->vct_tried)) {
      int bgt = is_root ? 4000 : 180;
      int vm = -1;
      bool vct_ok = fast_pure_vct(ply, true, bgt, &vm);
      if (vct_ok) {
        ++vct_wins;
        tt.upsert(occA, occD, 1, (uint8_t)ply, 0, INF_PN, vm);
        return;
      }
      cur_e = tt.upsert(occA, occD, 1, (uint8_t)ply, cur_pn, cur_dn, -1);
      cur_e->vct_tried = 1;
    }

    // 1) 生成当前节点的子节点列表！
    int moves[226];
    int nm = 0;
    bool is_f3_pass_gate = false;
    ExactSupport pass_es;
    bool pass_already_proved = false;

    if (atk_turn) {
      nm = gen_or_moves(ply, is_root, moves);
      if (nm == 0) { tt.upsert(occA, occD, 1, (uint8_t)ply, INF_PN, 0, -1); return; }
    } else {
      int aWins[225]; int naW = immediate(1, aWins);
      if (naW == 1) {
        moves[0] = aWins[0]; nm = 1;
      } else {
        Bits hm{};
        if (ply >= 4 && compute_forks(1, hm, nullptr)) {
          Bits def = hm;
          if (nD[3] > 0) pureD[3].for_each([&](int id) { for (int q : lines[id]) if (!board[q]) def.set(q); });
          for (int q = 0; q < 225; ++q) if (!board[q] && def.test(q)) moves[nm++] = q;
          if (nm == 0) { tt.upsert(occA, occD, 2, (uint8_t)ply, 0, INF_PN, -2); return; }
        } else {
          // F3 自由步：【PASS 门控 + 定理 M18-Exact 延迟展开！】
          if (ply < 5) { tt.upsert(occA, occD, 2, (uint8_t)ply, INF_PN, 0, -1); return; }
          is_f3_pass_gate = true;
          // 先检查 PASS (ply - 1, atk_turn=true) 是否已经证通！
          // 优先给较宽预算跑 0-quiet 纯 VCT，确保 PASS 尽量 0-F3 证通以极大缩减 M18 敏感格！
          uint32_t ppn = 1, pdn = 1;
          lookup_pndn(ply - 1, true, ppn, pdn);
          DfpnEntry* pe = tt.probe(occA, occD, 1, (uint8_t)(ply - 1));
          if (ppn > 0 && pdn > 0 && (nA[3] > 0 || nA[2] >= 2) && (!pe || !pe->vct_tried)) {
            int bgt = is_root ? 6000 : 1200;
            int vm = -1;
            if (fast_pure_vct(ply - 1, true, bgt, &vm)) {
              ++vct_wins;
              tt.upsert(occA, occD, 1, (uint8_t)(ply - 1), 0, INF_PN, vm);
              ppn = 0; pdn = INF_PN;
            } else {
              pe = tt.upsert(occA, occD, 1, (uint8_t)(ply - 1), ppn, pdn, -1);
              pe->vct_tried = 1;
            }
          }
          if (pdn == 0) {
            // 连白方弃权 PASS 黑方都赢不了 -> 立即反证！
            tt.upsert(occA, occD, 2, (uint8_t)ply, INF_PN, 0, -1);
            return;
          }
          if (ppn > 0) {
            // PASS 尚未证通：门控仅放 PASS (-1) 一个子节点让 DF-PN 优先集中攻克 PASS！
            moves[0] = -1; nm = 1;
          } else {
            // PASS 已证通！立即提取精确 ExactSupport 并按定理 M18-Exact 展开全部敏感格！
            pass_already_proved = true;
            ++m18_gates;
            if (!collect_proved_support(ply - 1, true, pass_es)) {
              for (int q = 0; q < 225; ++q) pass_es.va.set(q);
            }
            for (int q = 0; q < 225; ++q) {
              if (!board[q] && is_sensitive_exact(q, pass_es)) moves[nm++] = q;
            }
            if (nm == 0) { tt.upsert(occA, occD, 2, (uint8_t)ply, 0, INF_PN, -2); return; }
          }
        }
      }
    }

    // 2) DF-PN 循环：带子表惰性刷新的精确 MID 循环（大幅削减重复 put/undo/compute_forks）
    uint32_t c_pn[226], c_dn[226];
    auto refresh_one = [&](int i) {
      int m = moves[i];
      if (m < 0) {
        lookup_pndn(ply - 1, true, c_pn[i], c_dn[i]);
      } else {
        put(m, atk_turn ? 1 : 2);
        lookup_pndn(ply - 1, !atk_turn, c_pn[i], c_dn[i]);
        undo(m, atk_turn ? 1 : 2);
      }
    };
    auto refresh_all = [&]() {
      for (int i = 0; i < nm; ++i) refresh_one(i);
    };
    refresh_all();
    int iters = 0;

    while (!timed_out) {
      auto aggregate = [&](uint32_t& my_pn, uint32_t& my_dn, int& best_i,
                           uint32_t& best_c_pn, uint32_t& best_c_dn, uint32_t& second_val) {
        my_pn = atk_turn ? INF_PN : 0;
        my_dn = atk_turn ? 0 : INF_PN;
        best_i = -1;
        best_c_pn = INF_PN; best_c_dn = INF_PN; second_val = INF_PN;
        for (int i = 0; i < nm; ++i) {
          uint32_t cpn = c_pn[i], cdn = c_dn[i];
          if (atk_turn) {
            if (cpn < my_pn) my_pn = cpn;
            my_dn = sat_add(my_dn, cdn);
            if (cpn < best_c_pn) {
              second_val = best_c_pn;
              best_c_pn = cpn; best_c_dn = cdn; best_i = i;
            } else if (cpn < second_val) {
              second_val = cpn;
            }
          } else {
            my_pn = sat_add(my_pn, cpn);
            if (cdn < my_dn) my_dn = cdn;
            if (cdn < best_c_dn) {
              second_val = best_c_dn;
              best_c_pn = cpn; best_c_dn = cdn; best_i = i;
            } else if (cdn < second_val) {
              second_val = cdn;
            }
          }
        }
      };

      uint32_t my_pn, my_dn, best_c_pn, best_c_dn, second_val;
      int best_i;
      aggregate(my_pn, my_dn, best_i, best_c_pn, best_c_dn, second_val);

      // 特殊处理：如果刚才在 F3 门控阶段 PASS (-1) 刚刚证通了 (my_pn == 0 && !pass_already_proved)，
      // 不能直接把 AND 判成 pn=0，而是立刻切入完整 M18-Exact 敏感格展开！
      if (is_f3_pass_gate && !pass_already_proved && my_pn == 0) {
        pass_already_proved = true;
        ++m18_gates;
        nm = 0;
        if (!collect_proved_support(ply - 1, true, pass_es)) {
          for (int q = 0; q < 225; ++q) pass_es.va.set(q);
        }
        for (int q = 0; q < 225; ++q) {
          if (!board[q] && is_sensitive_exact(q, pass_es)) moves[nm++] = q;
        }
        if (nm == 0) { tt.upsert(occA, occD, 2, (uint8_t)ply, 0, INF_PN, -2); return; }
        refresh_all();
        continue;
      }

      if (my_pn == 0 || my_dn == 0 || my_pn >= th_pn || my_dn >= th_dn) {
        // 退出前全量同步一次共享 TT，防止因兄弟置换表更新导致误退出！
        if (iters > 0) {
          refresh_all();
          aggregate(my_pn, my_dn, best_i, best_c_pn, best_c_dn, second_val);
        }
      }

      int win_m = (atk_turn && my_pn == 0 && best_i >= 0) ? moves[best_i] : -2;
      tt.upsert(occA, occD, ttag, (uint8_t)ply, my_pn, my_dn, (my_pn == 0) ? win_m : -1);

      if (my_pn == 0 || my_dn == 0 || my_pn >= th_pn || my_dn >= th_dn) return;

      // 计算子节点的精确递归阈值 (th_c_pn, th_c_dn) + 1+ε 抗乒乓抖动松弛！
      // 在 AND 节点适度放宽 th_c_dn 防止在几十个易证敏感白招间反复横跳！
      uint32_t th_c_pn, th_c_dn;
      if (atk_turn) {
        uint32_t next_pn = (second_val >= INF_PN / 2) ? INF_PN
                         : max(sat_add(second_val, 1), (uint32_t)min<uint64_t>(INF_PN, (uint64_t)second_val * 5ULL / 4ULL + 2ULL));
        th_c_pn = min(th_pn, next_pn);
        th_c_dn = sat_add(th_dn - my_dn, best_c_dn);
      } else {
        uint32_t next_dn = (second_val >= INF_PN / 2) ? INF_PN
                         : max(sat_add(second_val, 1), (uint32_t)min<uint64_t>(INF_PN, (uint64_t)second_val * 2ULL + 4ULL));
        th_c_pn = sat_add(th_pn - my_pn, best_c_pn);
        th_c_dn = min(th_dn, next_dn);
      }

      int bm = moves[best_i];
      if (bm < 0) {
        mid(ply - 1, true, th_c_pn, th_c_dn, false);
      } else {
        put(bm, atk_turn ? 1 : 2);
        mid(ply - 1, !atk_turn, th_c_pn, th_c_dn, false);
        undo(bm, atk_turn ? 1 : 2);
      }
      ++iters;
      if ((iters & 31) == 0) refresh_all();
      else refresh_one(best_i);
    }
  }

  // 导出 100% 兼容 v294_bi_m18_auditor.py 的显式 JSON 证明树！
  bool export_tree(int ply, bool atk_turn, ostream& os, int& out_nodes, int depth = 0) {
    ++out_nodes;
    if (depth > 40) return false;
    if (nA[5] > 0) {
      int lid = -1; pureA[5].for_each([&](int id) { if (lid < 0) lid = id; });
      os << "{\"t\":\"A5\",\"l\":" << lid << "}";
      return true;
    }
    int aWins[225], dWins[225], aLines[225];
    int naW = immediate(1, aWins, aLines), ndW = immediate(2, dWins);
    if (atk_turn) {
      if (naW > 0) {
        os << "{\"t\":\"A1\",\"m\":\"" << sq_name(aWins[0]) << "\",\"l\":" << aLines[0] << "}";
        return true;
      }
      int m = -1;
      if (ndW == 1) m = dWins[0];
      else {
        if (auto* me = tt.probe_mono(occA, occD, 1); me && ply >= me->min_proved_h && me->best_move >= 0) m = me->best_move;
        else if (auto* de = tt.probe(occA, occD, 1, (uint8_t)ply); de && de->pn == 0 && de->best_move >= 0) m = de->best_move;
        else return false;
      }
      put(m, 1);
      if (ndW == 0 && nD[3] == 0 && ply >= 5) {
        Bits hm{}; vector<int> alines;
        if (compute_forks(1, hm, &alines) && !hm.any()) {
          undo(m, 1);
          os << "{\"t\":\"AT10\",\"m\":\"" << sq_name(m) << "\",\"ls\":[";
          for (size_t i = 0; i < alines.size(); ++i) { if (i) os << ","; os << alines[i]; }
          os << "]}";
          return true;
        }
      }
      os << "{\"t\":\"A\",\"m\":\"" << sq_name(m) << "\",\"c\":";
      bool ok = export_tree(ply - 1, false, os, out_nodes, depth + 1);
      undo(m, 1);
      os << "}";
      return ok;
    } else {
      if (ndW > 0) return false;
      if (naW >= 2) { os << "{\"t\":\"AD4\",\"ls\":[" << aLines[0] << "," << aLines[1] << "]}"; return true; }
      if (naW == 1) {
        int d = aWins[0]; put(d, 2);
        os << "{\"t\":\"F1\",\"l\":" << aLines[0] << ",\"d\":\"" << sq_name(d) << "\",\"c\":";
        bool ok = export_tree(ply - 1, true, os, out_nodes, depth + 1);
        undo(d, 2); os << "}"; return ok;
      }
      Bits hm{}; vector<int> alines;
      if (ply >= 4 && compute_forks(1, hm, &alines)) {
        Bits def = hm;
        if (nD[3] > 0) pureD[3].for_each([&](int id) { for (int q : lines[id]) if (!board[q]) def.set(q); });
        os << "{\"t\":\"F2\",\"ls\":[";
        for (size_t i = 0; i < alines.size(); ++i) { if (i) os << ","; os << alines[i]; }
        os << "],\"ch\":{";
        bool first = true;
        for (int d = 0; d < 225; ++d) {
          if (board[d] || !def.test(d)) continue;
          if (!first) os << ",";
          first = false;
          put(d, 2); os << "\"" << sq_name(d) << "\":";
          bool ok = export_tree(ply - 1, true, os, out_nodes, depth + 1);
          undo(d, 2);
          if (!ok) return false;
        }
        os << "}}"; return true;
      }
      ExactSupport pass_es;
      if (!collect_proved_support(ply - 1, true, pass_es)) return false;
      os << "{\"t\":\"F3\",\"pass\":";
      if (!export_tree(ply - 1, true, os, out_nodes, depth + 1)) return false;
      os << ",\"ch\":{";
      bool first = true;
      for (int d = 0; d < 225; ++d) {
        if (board[d] || !is_sensitive_exact(d, pass_es)) continue;
        if (!first) os << ",";
        first = false;
        put(d, 2); os << "\"" << sq_name(d) << "\":";
        bool ck = export_tree(ply - 1, true, os, out_nodes, depth + 1);
        undo(d, 2);
        if (!ck) return false;
      }
      os << "}}"; return true;
    }
  }
};

static vector<string> split_csv(const string& s) {
  vector<string> out; string cur;
  for (char c : s) {
    if (c == ',' || c == ' ') { if (!cur.empty()) { out.push_back(cur); cur.clear(); } }
    else cur += c;
  }
  if (!cur.empty()) out.push_back(cur);
  return out;
}

int main(int argc, char** argv) {
  vector<string> bset, wset, pref;
  int attacker = 1, turn = 1, rem_ply = 27, or_k = 24, tt_bits = 19;
  int ax0 = 1, ay0 = 1, ax1 = 13, ay1 = 13;
  uint64_t maxnodes = 10000000;
  double max_sec = 0.0;
  string dump_path;

  for (int i = 1; i < argc; ++i) {
    string a = argv[i];
    if (a == "--attacker" && i + 1 < argc) attacker = stoi(argv[++i]);
    else if (a == "--bset" && i + 1 < argc) bset = split_csv(argv[++i]);
    else if (a == "--wset" && i + 1 < argc) wset = split_csv(argv[++i]);
    else if (a == "--prefer" && i + 1 < argc) pref = split_csv(argv[++i]);
    else if (a == "--turn" && i + 1 < argc) turn = stoi(argv[++i]);
    else if (a == "--rem-ply" && i + 1 < argc) rem_ply = stoi(argv[++i]);
    else if (a == "--or-k" && i + 1 < argc) or_k = stoi(argv[++i]);
    else if (a == "--tt-bits" && i + 1 < argc) tt_bits = stoi(argv[++i]);
    else if (a == "--maxnodes" && i + 1 < argc) maxnodes = strtoull(argv[++i], nullptr, 10);
    else if (a == "--max-sec" && i + 1 < argc) max_sec = stod(argv[++i]);
    else if (a == "--abox" && i + 1 < argc) {
      auto v = split_csv(argv[++i]);
      if (v.size() == 4) { ax0 = stoi(v[0]); ay0 = stoi(v[1]); ax1 = stoi(v[2]); ay1 = stoi(v[3]); }
    }
    else if (a == "--dump" && i + 1 < argc) dump_path = argv[++i];
    else { cerr << "Unknown arg: " << a << "\n"; return 2; }
  }

  DfpnVctSolver s(attacker, bset, wset, ax0, ay0, ax1, ay1, or_k, maxnodes, tt_bits, max_sec);
  for (auto& p : pref) s.root_prefer.push_back(DfpnVctSolver::parse_sq(p));

  bool atk_turn = (turn == attacker);
  auto t0 = chrono::steady_clock::now();
  s.mid(rem_ply, atk_turn, INF_PN, INF_PN, true);
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

  uint32_t rpn = 1, rdn = 1;
  s.lookup_pndn(rem_ply, atk_turn, rpn, rdn);
  int rm = -1;
  if (auto* me = s.tt.probe_mono(s.occA, s.occD, atk_turn ? 1 : 2); me && rem_ply >= me->min_proved_h) rm = me->best_move;
  else if (auto* de = s.tt.probe(s.occA, s.occD, atk_turn ? 1 : 2, (uint8_t)rem_ply)) rm = de->best_move;

  bool is_unbounded = (or_k >= 225 && ax0 == 0 && ay0 == 0 && ax1 == 14 && ay1 == 14);
  string status = (rpn == 0) ? "PROVED" : (rdn == 0 ? (is_unbounded ? "DISPROVED" : "BOUNDED_FAIL") : "TIMEOUT");
  cout << "STATUS=" << status
       << " pn=" << rpn << " dn=" << rdn
       << " rem_ply=" << rem_ply
       << " total_ply=" << (rpn == 0 ? (int)(bset.size() + wset.size() + rem_ply) : -1)
       << " first=" << (rm >= 0 ? DfpnVctSolver::sq_name(rm) : "-")
       << " nodes=" << s.nodes
       << " tt=" << s.tt.filled
       << " vct=" << s.vct_wins
       << " es=" << s.es_disproves
       << " m18g=" << s.m18_gates
       << " seconds=" << sec << "\n" << flush;

  if (rpn == 0 && !dump_path.empty()) {
    ofstream ofs(dump_path);
    int tnodes = 0;
    ofs << "{\"attacker\":" << attacker << ",\"turn\":" << turn
        << ",\"win_ply\":" << rem_ply << ",\"total_ply\":" << (int)(bset.size() + wset.size() + rem_ply)
        << ",\"bset\":[";
    for (size_t i = 0; i < bset.size(); ++i) { if (i) ofs << ","; ofs << "\"" << bset[i] << "\""; }
    ofs << "],\"wset\":[";
    for (size_t i = 0; i < wset.size(); ++i) { if (i) ofs << ","; ofs << "\"" << wset[i] << "\""; }
    ofs << "],\"tree\":";
    bool exp_ok = s.export_tree(rem_ply, atk_turn, ofs, tnodes);
    ofs << ",\"tree_nodes\":" << tnodes << ",\"export_ok\":" << (exp_ok ? "true" : "false") << "}\n";
    cout << "EXPORT_OK=" << (exp_ok ? "YES" : "NO") << " tree_nodes=" << tnodes << "\n" << flush;
  }
  return 0;
}
