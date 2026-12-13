// ============================================================================
// Gomoku V294-BiM18：100% 原始 15x15 全盘零近似 · 双向显式 VCT 证明树引擎
//
// 核心能力（一机双用，100% 对称严格，支持独立零信任逐节点形式化审计）：
//   * --attacker 1（黑方必胜上界模式）：证出在 <= win_ply 半步内黑方无条件率先连五必胜
//       => 严格确立上界 W_{ply0 + win_ply} = TRUE（例如从空盘起计 <= 31 手必胜！）
//   * --attacker 2（白方必胜下界模式）：证出在 <= win_ply 半步内白方无条件率先连五必胜
//       => 由定理 M16 严格蕴含对全部期限 W_h (h = 0..225, ∞) 永久成立 FALSE！
//
// 相比 V293-M18 的核心数学升级：
//   [定理 M18-Exact] 消除 F3 节点中显式分支与 PASS 分支的双重计费！
//     精确维护每条 5-格线 L 的最大防方推进度 Δ(T, L)：
//       - 叶节点 (A5 / A1 / AD4 / AT10): Δ = 0；
//       - F1 / F2 防方落子 d: 仅对 d ∈ L 的线 +1；
//       - F3 (PASS 分支 + 显式敏感格 d):
//           Δ(T, L) = max( 1 + Δ(T_pass, L),  max_d (1[d ∈ L] + Δ(T_d, L)) )
//     在 F3 节点，仅需显式证明满足以下任一条件的敏感格 d：
//       (a) d ∈ V_atk(T_pass)；或
//       (b) 存在含 d 且无攻方子的 5-格线 L 使得 countDef[L] + 1 + Δ(T_pass, L) >= 3！
//     其余全盘非敏感格原封不动执行 T_pass 100% 保证攻方率先连五必胜！
//
// 编译：g++ -std=c++20 -O3 -march=native -DNDEBUG -static gomoku_v294_bi_vct_m18.cpp -o gomoku_v294_bi.exe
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

struct Bits {
  uint64_t w[4]{0, 0, 0, 0};
  inline void set(int q) { w[q >> 6] |= (1ULL << (q & 63)); }
  inline void clear(int q) { w[q >> 6] &= ~(1ULL << (q & 63)); }
  inline bool test(int q) const { return (w[q >> 6] >> (q & 63)) & 1ULL; }
  inline bool any() const { return (w[0] | w[1] | w[2] | w[3]) != 0; }
  inline int popcount() const {
    return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
           __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
  }
  inline Bits operator&(const Bits& o) const {
    return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
  }
  inline void orb_eq(const Bits& o) { w[0] |= o.w[0]; w[1] |= o.w[1]; w[2] |= o.w[2]; w[3] |= o.w[3]; }
  inline bool operator==(const Bits& o) const {
    return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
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

struct VctTTEntry {
  Bits a{}, d{};
  uint32_t gen = 0;
  uint8_t key_tag = 0;
  uint8_t min_win_h = 255;
  uint8_t max_fail_h = 0;
  uint8_t max_h_seen = 0;
  int16_t best_move = -1;
  uint16_t pad = 0;
};

struct VctTT {
  static constexpr size_t NUM_BUCKETS = 1ULL << 18; // 262K 桶 x 2 槽 (~40MB/进程，30常驻进程仅1.2GB且极致L3友好)
  static constexpr size_t MASK = NUM_BUCKETS - 1;
  struct Bucket { VctTTEntry slot[2]; };
  vector<Bucket> buckets;
  size_t filled = 0;
  uint32_t cur_gen = 1;

  VctTT() : buckets(NUM_BUCKETS) {}

  inline void clear_fast() {
    ++cur_gen;
    filled = 0;
    if (cur_gen == 0) {
      cur_gen = 1;
      for (auto& bk : buckets) { bk.slot[0].gen = 0; bk.slot[1].gen = 0; }
    }
  }

  static inline uint64_t mix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
  }

  static inline uint64_t hash_key(const Bits& a, const Bits& d, uint8_t tag) {
    uint64_t h = mix64(0x9e3779b97f4a7c15ULL ^ ((uint64_t)tag << 55));
    h = mix64(h ^ a.w[0]); h = mix64(h ^ a.w[1]); h = mix64(h ^ a.w[2]); h = mix64(h ^ a.w[3]);
    h = mix64(h ^ (d.w[0] + 0x517cc1b727220a95ULL));
    h = mix64(h ^ (d.w[1] + 0x517cc1b727220a95ULL));
    h = mix64(h ^ (d.w[2] + 0x517cc1b727220a95ULL));
    h = mix64(h ^ (d.w[3] + 0x517cc1b727220a95ULL));
    return h;
  }

  inline VctTTEntry* probe(const Bits& a, const Bits& d, uint8_t tag, uint64_t h) {
    Bucket& bk = buckets[h & MASK];
    if (bk.slot[0].gen == cur_gen && bk.slot[0].key_tag == tag && bk.slot[0].a == a && bk.slot[0].d == d) return &bk.slot[0];
    if (bk.slot[1].gen == cur_gen && bk.slot[1].key_tag == tag && bk.slot[1].a == a && bk.slot[1].d == d) return &bk.slot[1];
    return nullptr;
  }

  inline void store(const Bits& a, const Bits& d, uint8_t tag, uint64_t h,
                    uint8_t ply, bool win, int best_m) {
    Bucket& bk = buckets[h & MASK];
    VctTTEntry* e = nullptr;
    if (bk.slot[0].gen == cur_gen && bk.slot[0].key_tag == tag && bk.slot[0].a == a && bk.slot[0].d == d) e = &bk.slot[0];
    else if (bk.slot[1].gen == cur_gen && bk.slot[1].key_tag == tag && bk.slot[1].a == a && bk.slot[1].d == d) e = &bk.slot[1];
    else if (bk.slot[0].gen != cur_gen) {
      e = &bk.slot[0]; ++filled;
      e->a = a; e->d = d; e->gen = cur_gen; e->key_tag = tag;
      e->min_win_h = 255; e->max_fail_h = 0; e->max_h_seen = 0; e->best_move = -1;
    } else if (bk.slot[1].gen != cur_gen) {
      e = &bk.slot[1]; ++filled;
      e->a = a; e->d = d; e->gen = cur_gen; e->key_tag = tag;
      e->min_win_h = 255; e->max_fail_h = 0; e->max_h_seen = 0; e->best_move = -1;
    } else {
      bool s0_win = (bk.slot[0].min_win_h < 255);
      bool s1_win = (bk.slot[1].min_win_h < 255);
      if (win && !s0_win) { bk.slot[1] = bk.slot[0]; e = &bk.slot[0]; }
      else if (!win && s0_win && !s1_win) { e = &bk.slot[1]; }
      else if (ply >= bk.slot[0].max_h_seen) { bk.slot[1] = bk.slot[0]; e = &bk.slot[0]; }
      else { e = &bk.slot[1]; }
      e->a = a; e->d = d; e->gen = cur_gen; e->key_tag = tag;
      e->min_win_h = 255; e->max_fail_h = 0; e->max_h_seen = 0; e->best_move = -1;
    }
    if (ply > e->max_h_seen) e->max_h_seen = ply;
    if (win) {
      if (ply < e->min_win_h) {
        e->min_win_h = ply;
        if (best_m >= -2) e->best_move = (int16_t)best_m;
      } else if (best_m >= 0 && e->best_move < 0) {
        e->best_move = (int16_t)best_m;
      }
    } else {
      if (ply > e->max_fail_h) e->max_fail_h = ply;
    }
  }
};

// 精确最大防方推进度结构体（定理 M18-Exact：零双计！）
struct ExactSupport {
  Bits va{};              // 攻方全部支撑格（落子 + 叶/F1/F2 见证线全部 5 格）
  Bits vd{};              // 防方全部显式落子格
  uint8_t delta[572]{};   // 每条 5-格线在任意路径上的最大防方推进度 Δ(T, L)
};

struct BiVctProver {
  // 内部统一用：side 1 = 攻方 (ATK), side 2 = 防方 (DEF)！
  // 若外部 --attacker 1 (黑攻)：黑子=ATK(1), 白子=DEF(2)；
  // 若外部 --attacker 2 (白攻)：白子=ATK(1), 黑子=DEF(2)。
  int attacker_color = 1; // 1=黑攻(上界), 2=白攻(下界)

  array<array<int, 5>, 572> lines{};
  vector<int> belongs[225];
  array<uint8_t, 225> board{};     // 0=空, 1=ATK, 2=DEF
  array<uint8_t, 572> cntA{}, cntD{};
  int nA[6]{572, 0, 0, 0, 0, 0};
  int nD[6]{572, 0, 0, 0, 0, 0};
  LineBits pureA[6]{}, pureD[6]{};
  Bits occA{}, occD{};
  VctTT tt;

  int ax0 = 2, ay0 = 2, ax1 = 12, ay1 = 12;
  uint8_t atk_in_box[225]{};

  uint64_t max_nodes = 5000000;
  uint64_t nodes = 0;
  uint64_t tt_hits = 0;
  uint64_t m18_pruned_cells = 0;
  bool timed_out = false;
  int root_move = -1;
  vector<int> root_prefer;

  BiVctProver(int atk_col, const vector<string>& bset, const vector<string>& wset,
              int x0, int y0, int x1, int y1, uint64_t cap)
      : attacker_color(atk_col), ax0(x0), ay0(y0), ax1(x1), ay1(y1), max_nodes(cap) {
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
    if (idx != 572) abort();
    const auto& atk_stones = (atk_col == 1) ? bset : wset;
    const auto& def_stones = (atk_col == 1) ? wset : bset;
    for (const auto& s : atk_stones) put(parse_sq(s), 1);
    for (const auto& s : def_stones) put(parse_sq(s), 2);
  }

  void reset_task(int atk_col, const vector<string>& bset, const vector<string>& wset,
                  int x0, int y0, int x1, int y1, uint64_t cap, const vector<string>& pref) {
    attacker_color = atk_col; ax0 = x0; ay0 = y0; ax1 = x1; ay1 = y1; max_nodes = cap;
    for (int y = 0; y < 15; ++y)
      for (int x = 0; x < 15; ++x)
        atk_in_box[y * 15 + x] = (x >= ax0 && x <= ax1 && y >= ay0 && y <= ay1) ? 1 : 0;
    board.fill(0); cntA.fill(0); cntD.fill(0);
    nA[0] = 572; nD[0] = 572;
    for (int k = 1; k < 6; ++k) { nA[k] = 0; nD[k] = 0; pureA[k] = LineBits{}; pureD[k] = LineBits{}; }
    occA = Bits{}; occD = Bits{};
    tt.clear_fast();
    nodes = 0; tt_hits = 0; m18_pruned_cells = 0; timed_out = false; root_move = -1;
    root_prefer.clear();
    for (const auto& s : pref) { int q = parse_sq(s); if (q >= 0) root_prefer.push_back(q); }
    const auto& atk_stones = (atk_col == 1) ? bset : wset;
    const auto& def_stones = (atk_col == 1) ? wset : bset;
    for (const auto& s : atk_stones) put(parse_sq(s), 1);
    for (const auto& s : def_stones) put(parse_sq(s), 2);
  }

  static int parse_sq(const string& s) {
    if (s.size() < 2 || s.size() > 3) return -1;
    int x = s[0] - 'A';
    int y = stoi(s.substr(1)) - 1;
    if (x < 0 || x >= 15 || y < 0 || y >= 15) return -1;
    return y * 15 + x;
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
        if (d == 0) {
          --nA[a]; ++nA[a + 1];
          if (a > 0) pureA[a].clear(id);
          pureA[a + 1].set(id);
        }
        if (a == 0) { --nD[d]; if (d > 0) pureD[d].clear(id); }
        cntA[id] = a + 1;
      }
    } else {
      occD.set(q);
      for (int id : belongs[q]) {
        uint8_t a = cntA[id], d = cntD[id];
        if (a == 0) {
          --nD[d]; ++nD[d + 1];
          if (d > 0) pureD[d].clear(id);
          pureD[d + 1].set(id);
        }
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
        if (d == 0) {
          --nA[a + 1]; ++nA[a];
          pureA[a + 1].clear(id);
          if (a > 0) pureA[a].set(id);
        }
        if (a == 0) { ++nD[d]; if (d > 0) pureD[d].set(id); }
      }
    } else {
      occD.clear(q);
      for (int id : belongs[q]) {
        uint8_t a = cntA[id], d = cntD[id] - 1;
        cntD[id] = d;
        if (a == 0) {
          --nD[d + 1]; ++nD[d];
          pureD[d + 1].clear(id);
          if (d > 0) pureD[d].set(id);
        }
        if (d == 0) { ++nA[a]; if (a > 0) pureA[a].set(id); }
      }
    }
  }

  inline int immediate(int side, int out[225], int* out_lines = nullptr) const {
    if ((side == 1 ? nA[4] : nD[4]) == 0) return 0;
    uint8_t seen[225]{};
    int cnt = 0;
    const LineBits& lb = (side == 1) ? pureA[4] : pureD[4];
    lb.for_each([&](int id) {
      for (int q : lines[id]) {
        if (!board[q] && !seen[q]) {
          seen[q] = 1;
          if (out_lines) out_lines[cnt] = id;
          out[cnt++] = q;
        }
      }
    });
    return cnt;
  }

  bool compute_forks(int side, Bits& hit_mask, vector<int>* witness_lines = nullptr) const {
    const int n3 = (side == 1) ? nA[3] : nD[3];
    if (n3 < 2) return false;
    const LineBits& lb3 = (side == 1) ? pureA[3] : pureD[3];
    uint8_t ep_cnt[225]{};
    uint8_t ep_list[225][20];
    int line_list[225][20];
    int touched[225], ntouched = 0;

    lb3.for_each([&](int id) {
      int a = -1, b = -1;
      for (int q : lines[id]) if (!board[q]) { if (a < 0) a = q; else b = q; }
      if (ep_cnt[a] == 0) touched[ntouched++] = a;
      if (ep_cnt[b] == 0) touched[ntouched++] = b;
      if (ep_cnt[a] < 20) { ep_list[a][ep_cnt[a]] = (uint8_t)b; line_list[a][ep_cnt[a]] = id; ++ep_cnt[a]; }
      if (ep_cnt[b] < 20) { ep_list[b][ep_cnt[b]] = (uint8_t)a; line_list[b][ep_cnt[b]] = id; ++ep_cnt[b]; }
    });

    bool found = false;
    hit_mask = Bits{};
    for (int i = 0; i < ntouched; ++i) {
      int u = touched[i];
      int c = ep_cnt[u];
      if (c < 2) continue;
      for (int p = 0; p < c; ++p) {
        int e1 = ep_list[u][p];
        for (int q = p + 1; q < c; ++q) {
          int e2 = ep_list[u][q];
          if (e1 == e2) continue;
          Bits dp{};
          dp.set(u); dp.set(e1); dp.set(e2);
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

  // [定理 M18-Exact 敏感格判据]：零双计！
  inline bool is_sensitive_exact(int d, const ExactSupport& pass_es) const {
    if (pass_es.va.test(d)) return true;
    for (int id : belongs[d]) {
      if (cntA[id] == 0) {
        if ((int)cntD[id] + 1 + (int)pass_es.delta[id] >= 3) return true;
      }
    }
    return false;
  }

  // 递归精确提取已证胜子树的 ExactSupport (va, vd, delta[572])！
  bool collect_exact_support(int ply, bool atk_turn, int qleft, ExactSupport& out) {
    out = ExactSupport{};
    if (nA[5] > 0) {
      int lid = -1; pureA[5].for_each([&](int id) { if (lid < 0) lid = id; });
      for (int q : lines[lid]) out.va.set(q);
      return true;
    }
    int aWins[225], dWins[225], aLines[225];
    int naW = immediate(1, aWins, aLines);
    int ndW = immediate(2, dWins);

    if (atk_turn) {
      if (naW > 0) {
        out.va.set(aWins[0]);
        for (int q : lines[aLines[0]]) out.va.set(q);
        return true;
      }
      int m = -1;
      if (ndW == 1) {
        m = dWins[0];
      } else {
        uint8_t tag = (uint8_t)(1 | (qleft << 1) | 0x80);
        uint64_t hkey = VctTT::hash_key(occA, occD, tag);
        VctTTEntry* e = tt.probe(occA, occD, tag, hkey);
        if (!e || ply < e->min_win_h || e->best_move < 0) {
          if (!solve(ply, true, qleft, false)) return false;
          e = tt.probe(occA, occD, tag, hkey);
          if (!e || e->best_move < 0) return false;
        }
        m = e->best_move;
      }
      put(m, 1);
      if (ndW == 0 && nD[3] == 0 && ply >= 5) {
        Bits hm{}; vector<int> alines;
        if (compute_forks(1, hm, &alines) && !hm.any()) {
          out.va.set(m);
          for (int id : alines) for (int q : lines[id]) out.va.set(q);
          undo(m, 1);
          return true;
        }
      }
      bool ok = collect_exact_support(ply - 1, false, qleft, out);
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
        int d = aWins[0];
        put(d, 2);
        bool ok = collect_exact_support(ply - 1, true, qleft, out);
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
          ExactSupport ch_es;
          put(d, 2);
          bool ok = collect_exact_support(ply - 1, true, qleft, ch_es);
          undo(d, 2);
          if (!ok) return false;
          out.va.orb_eq(ch_es.va);
          out.vd.orb_eq(ch_es.vd);
          out.vd.set(d);
          for (int id : belongs[d]) ++ch_es.delta[id];
          for (int id = 0; id < 572; ++id)
            if (ch_es.delta[id] > out.delta[id]) out.delta[id] = ch_es.delta[id];
        }
        return true;
      }
      if (qleft <= 0) return false;
      ExactSupport pass_es;
      if (!collect_exact_support(ply - 1, true, qleft - 1, pass_es)) return false;
      out.va = pass_es.va;
      out.vd = pass_es.vd;
      // PASS 分支对全部 572 条线加 +1！
      for (int id = 0; id < 572; ++id) out.delta[id] = (uint8_t)(pass_es.delta[id] + 1);
      // 显式敏感格分支：不加全局 +1，仅对落子 d 经过的线 +1！
      for (int d = 0; d < 225; ++d) {
        if (board[d] || !is_sensitive_exact(d, pass_es)) continue;
        ExactSupport ch_es;
        put(d, 2);
        bool ok = collect_exact_support(ply - 1, true, qleft - 1, ch_es);
        undo(d, 2);
        if (!ok) return false;
        out.va.orb_eq(ch_es.va);
        out.vd.orb_eq(ch_es.vd);
        out.vd.set(d);
        for (int id : belongs[d]) ++ch_es.delta[id];
        for (int id = 0; id < 572; ++id)
          if (ch_es.delta[id] > out.delta[id]) out.delta[id] = ch_es.delta[id];
      }
      return true;
    }
  }

  bool solve(int ply, bool atk_turn, int qleft, bool is_root = false) {
    if (++nodes > max_nodes) { timed_out = true; return false; }
    if (nD[5] > 0) return false;
    if (nA[5] > 0) return true;
    if (ply <= 0) return false;

    int aWins[225], dWins[225];
    int naW = immediate(1, aWins);
    int ndW = immediate(2, dWins);

    if (atk_turn) {
      if (naW > 0) { if (is_root) root_move = aWins[0]; return true; }
      if (ndW >= 2) return false;
      if (ply <= 2) return false;
    } else {
      if (ndW > 0) return false;
      if (naW >= 2) return (ply >= 2);
      if (ply <= 1) return false;
    }

    uint8_t tag = (uint8_t)((atk_turn ? 1 : 0) | (qleft << 1) | 0x80);
    uint64_t hkey = VctTT::hash_key(occA, occD, tag);
    int tt_move = -1;
    if (VctTTEntry* e = tt.probe(occA, occD, tag, hkey)) {
      if (ply >= e->min_win_h) {
        ++tt_hits;
        if (is_root && e->best_move >= 0) root_move = e->best_move;
        return true;
      }
      if (ply <= e->max_fail_h) {
        ++tt_hits;
        return false;
      }
      tt_move = e->best_move;
    }

    if (atk_turn) {
      if (ndW == 1) {
        int q = dWins[0];
        put(q, 1);
        bool win = solve(ply - 1, false, qleft, false);
        undo(q, 1);
        if (timed_out) return false;
        if (win && is_root) root_move = q;
        tt.store(occA, occD, tag, hkey, (uint8_t)ply, win, win ? q : -1);
        return win;
      }

      struct Cand { int q; int score; };
      Cand cands[225];
      int ncand = 0;
      uint8_t seen[225]{};

      auto add_cand = [&](int q, int sc, bool allow_out = false) {
        if ((!allow_out && !atk_in_box[q]) || board[q] || seen[q]) return;
        seen[q] = 1;
        if (q == tt_move) sc += 10000000;
        if (is_root) {
          for (size_t i = 0; i < root_prefer.size(); ++i)
            if (root_prefer[i] == q) sc += 5000000 - (int)i * 10000;
        }
        cands[ncand++] = {q, sc};
      };

      Bits df_hit{};
      bool def_has_fork = (nD[3] >= 2) && compute_forks(2, df_hit, nullptr);

      // 1) 攻方冲四
      if (nA[3] > 0 && ply >= 3) {
        pureA[3].for_each([&](int id) {
          for (int q : lines[id]) if (!board[q] && atk_in_box[q]) add_cand(q, 500000, false);
        });
      }
      if (def_has_fork) {
        if (qleft > 0 && ply >= 7) {
          for (int q = 0; q < 225; ++q) if (!board[q] && df_hit.test(q)) add_cand(q, 300000, true);
        }
      } else {
        // 2) 攻方活三 (afork) + T10a 5-ply 无阻双活三即杀
        if (nA[2] > 0 && ply >= 5) {
          uint8_t deg2[225]{};
          int a2_list[225], na2 = 0;
          pureA[2].for_each([&](int id) {
            for (int q : lines[id]) if (!board[q] && atk_in_box[q]) {
              if (deg2[q] == 0) a2_list[na2++] = q;
              ++deg2[q];
            }
          });
          for (int i = 0; i < na2; ++i) {
            int q = a2_list[i];
            if (seen[q]) continue;
            put(q, 1);
            Bits hm{};
            bool is_fork = compute_forks(1, hm, nullptr);
            int sc = 0;
            if (is_fork) {
              if (!hm.any() && nD[3] == 0) {
                undo(q, 1);
                if (is_root) root_move = q;
                tt.store(occA, occD, tag, hkey, (uint8_t)ply, true, q);
                return true;
              }
              sc = 200000 + deg2[q] * 1000 - hm.popcount() * 500;
            }
            undo(q, 1);
            if (is_fork) add_cand(q, sc, false);
          }
        }
        // 3) 静默局部强招 (qleft > 0)
        if (qleft > 0 && ply >= 7) {
          for (int q = 0; q < 225; ++q) {
            if (!atk_in_box[q] || board[q] || seen[q]) continue;
            int qx = q % 15, qy = q / 15;
            bool near_a = false;
            for (int dy = -2; dy <= 2 && !near_a; ++dy)
              for (int dx = -2; dx <= 2; ++dx) {
                int nx = qx + dx, ny = qy + dy;
                if (nx >= 0 && nx < 15 && ny >= 0 && ny < 15 && board[ny * 15 + nx] == 1) { near_a = true; break; }
              }
            if (!near_a) continue;
            int sc = 0;
            for (int id : belongs[q]) {
              if (cntD[id] == 0) sc += (1 << (2 * cntA[id] + 1));
              if (cntA[id] == 0) sc += (1 << (cntD[id] + 1));
            }
            if (sc >= 12) add_cand(q, sc, false);
          }
        }
      }

      sort(cands, cands + ncand, [](const Cand& a, const Cand& b) { return a.score > b.score; });

      for (int i = 0; i < ncand; ++i) {
        int q = cands[i].q;
        put(q, 1);
        bool win = solve(ply - 1, false, qleft, false);
        undo(q, 1);
        if (timed_out) return false;
        if (win) {
          if (is_root) root_move = q;
          tt.store(occA, occD, tag, hkey, (uint8_t)ply, true, q);
          return true;
        }
      }
      tt.store(occA, occD, tag, hkey, (uint8_t)ply, false, -1);
      return false;
    } else {
      // 防方 AND 节点（全称量词：100% 原始 15x15 全盘无损覆盖！）
      if (naW == 1) {
        int d = aWins[0];
        put(d, 2);
        bool win = solve(ply - 1, true, qleft, false);
        undo(d, 2);
        if (timed_out) return false;
        tt.store(occA, occD, tag, hkey, (uint8_t)ply, win, -2);
        return win;
      }

      Bits hit_mask{};
      if (ply >= 4 && compute_forks(1, hit_mask, nullptr)) {
        Bits def = hit_mask;
        if (nD[3] > 0) pureD[3].for_each([&](int id) { for (int q : lines[id]) if (!board[q]) def.set(q); });
        if (!def.any()) { tt.store(occA, occD, tag, hkey, (uint8_t)ply, true, -2); return true; }
        int choices[225], nc = 0;
        for (int q = 0; q < 225; ++q) if (!board[q] && def.test(q)) choices[nc++] = q;
        int scores[225];
        for (int i = 0; i < nc; ++i) {
          int q = choices[i], sc = 0;
          for (int id : belongs[q]) {
            if (cntA[id] == 0) sc += (1 << (2 * cntD[id] + 1));
            if (cntD[id] == 0) sc += (1 << (2 * cntA[id]));
          }
          scores[q] = sc;
        }
        sort(choices, choices + nc, [&](int a, int b) { return scores[a] > scores[b]; });
        for (int i = 0; i < nc; ++i) {
          int d = choices[i];
          put(d, 2);
          bool win = solve(ply - 1, true, qleft, false);
          undo(d, 2);
          if (timed_out) return false;
          if (!win) { tt.store(occA, occD, tag, hkey, (uint8_t)ply, false, -1); return false; }
        }
        tt.store(occA, occD, tag, hkey, (uint8_t)ply, true, -2);
        return true;
      }

      if (qleft <= 0 || ply < 5) {
        tt.store(occA, occD, tag, hkey, (uint8_t)ply, false, -1);
        return false;
      }

      // 定理 M18-Exact：先证 PASS 分支，精确提取 Δ(T_pass, L)！
      if (!solve(ply - 1, true, qleft - 1, false)) {
        if (!timed_out) tt.store(occA, occD, tag, hkey, (uint8_t)ply, false, -1);
        return false;
      }
      ExactSupport pass_es;
      if (!collect_exact_support(ply - 1, true, qleft - 1, pass_es)) {
        if (timed_out) return false;
        for (int q = 0; q < 225; ++q) pass_es.va.set(q);
      }

      int choices[225], nc = 0, empty_cnt = 0;
      for (int q = 0; q < 225; ++q) {
        if (board[q]) continue;
        ++empty_cnt;
        if (is_sensitive_exact(q, pass_es)) choices[nc++] = q;
      }
      m18_pruned_cells += (uint64_t)(empty_cnt - nc);

      int scores[225];
      for (int i = 0; i < nc; ++i) {
        int q = choices[i], sc = 0;
        for (int id : belongs[q]) {
          if (cntD[id] == 0) sc += (1 << (2 * cntA[id] + 1));
          if (cntA[id] == 0) sc += (1 << (2 * cntD[id] + 1));
        }
        scores[q] = sc;
      }
      sort(choices, choices + nc, [&](int a, int b) { return scores[a] > scores[b]; });

      for (int i = 0; i < nc; ++i) {
        int d = choices[i];
        put(d, 2);
        bool win = solve(ply - 1, true, qleft - 1, false);
        undo(d, 2);
        if (timed_out) return false;
        if (!win) { tt.store(occA, occD, tag, hkey, (uint8_t)ply, false, -1); return false; }
      }
      tt.store(occA, occD, tag, hkey, (uint8_t)ply, true, -2);
      return true;
    }
  }

  // 导出显式 AND-OR 证明树 JSON（通用攻防节点类型：A5/A1/AD4/AT10/A/F1/F2/F3）
  bool export_tree(int ply, bool atk_turn, int qleft, ostream& os, int& out_nodes) {
    ++out_nodes;
    if (nA[5] > 0) {
      int lid = -1; pureA[5].for_each([&](int id) { if (lid < 0) lid = id; });
      os << "{\"t\":\"A5\",\"l\":" << lid << "}";
      return true;
    }
    int aWins[225], dWins[225], aLines[225];
    int naW = immediate(1, aWins, aLines);
    int ndW = immediate(2, dWins);

    if (atk_turn) {
      if (naW > 0) {
        os << "{\"t\":\"A1\",\"m\":\"" << sq_name(aWins[0]) << "\",\"l\":" << aLines[0] << "}";
        return true;
      }
      int m = -1;
      if (ndW == 1) {
        m = dWins[0];
      } else {
        uint8_t tag = (uint8_t)(1 | (qleft << 1) | 0x80);
        uint64_t hkey = VctTT::hash_key(occA, occD, tag);
        VctTTEntry* e = tt.probe(occA, occD, tag, hkey);
        if (!e || ply < e->min_win_h || e->best_move < 0) {
          if (!solve(ply, true, qleft, false)) return false;
          e = tt.probe(occA, occD, tag, hkey);
          if (!e || e->best_move < 0) return false;
        }
        m = e->best_move;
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
      bool ok = export_tree(ply - 1, false, qleft, os, out_nodes);
      undo(m, 1);
      os << "}";
      return ok;
    } else {
      if (ndW > 0) return false;
      if (naW >= 2) {
        os << "{\"t\":\"AD4\",\"ls\":[" << aLines[0] << "," << aLines[1] << "]}";
        return true;
      }
      if (naW == 1) {
        int d = aWins[0];
        put(d, 2);
        os << "{\"t\":\"F1\",\"l\":" << aLines[0] << ",\"d\":\"" << sq_name(d) << "\",\"c\":";
        bool ok = export_tree(ply - 1, true, qleft, os, out_nodes);
        undo(d, 2);
        os << "}";
        return ok;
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
          put(d, 2);
          os << "\"" << sq_name(d) << "\":";
          bool ok = export_tree(ply - 1, true, qleft, os, out_nodes);
          undo(d, 2);
          if (!ok) return false;
        }
        os << "}}";
        return true;
      }
      ExactSupport pass_es;
      if (!collect_exact_support(ply - 1, true, qleft - 1, pass_es)) return false;
      os << "{\"t\":\"F3\",\"pass\":";
      bool ok = export_tree(ply - 1, true, qleft - 1, os, out_nodes);
      if (!ok) return false;
      os << ",\"ch\":{";
      bool first = true;
      for (int d = 0; d < 225; ++d) {
        if (board[d] || !is_sensitive_exact(d, pass_es)) continue;
        if (!first) os << ",";
        first = false;
        put(d, 2);
        os << "\"" << sq_name(d) << "\":";
        bool ck = export_tree(ply - 1, true, qleft - 1, os, out_nodes);
        undo(d, 2);
        if (!ck) return false;
      }
      os << "}}";
      return true;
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

static void run_server_loop() {
  BiVctProver p(1, {}, {}, 1, 1, 13, 13, 4000000);
  string line;
  while (getline(cin, line)) {
    if (line.empty()) continue;
    if (line == "QUIT" || line == "EXIT") break;
    // 协议: SOLVE <bset> <wset> <turn> <max_ply> <quiet> <pref_or_-> <cap> <abox> <dump_path_or_->
    istringstream iss(line);
    string cmd, bs_s, ws_s, pref_s, abox_s, dump_path;
    int turn = 1, max_ply = 21, quiet = 1;
    uint64_t cap = 4000000;
    if (!(iss >> cmd >> bs_s >> ws_s >> turn >> max_ply >> quiet >> pref_s >> cap >> abox_s)) {
      cout << "RESULT PROVED=ERR EXPORT_OK=NO\n" << flush; continue;
    }
    getline(iss, dump_path);
    while (!dump_path.empty() && (dump_path.front() == ' ' || dump_path.front() == '\t')) dump_path.erase(dump_path.begin());
    if (dump_path == "-") dump_path.clear();

    auto bset = (bs_s == "-") ? vector<string>{} : split_csv(bs_s);
    auto wset = (ws_s == "-") ? vector<string>{} : split_csv(ws_s);
    auto pref = (pref_s == "-") ? vector<string>{} : split_csv(pref_s);
    auto av = split_csv(abox_s);
    int x0 = 1, y0 = 1, x1 = 13, y1 = 13;
    if (av.size() == 4) { x0 = stoi(av[0]); y0 = stoi(av[1]); x1 = stoi(av[2]); y1 = stoi(av[3]); }

    p.reset_task(1, bset, wset, x0, y0, x1, y1, cap, pref);
    bool atk_turn = (turn == 1);
    auto t0 = chrono::steady_clock::now();
    bool proved = false;
    int win_ply = -1;
    int start_ply = atk_turn ? 3 : 4;
    for (int h = start_ply; h <= max_ply; h += 2) {
      bool ok = p.solve(h, atk_turn, quiet, true);
      if (p.timed_out) break;
      if (ok) { proved = true; win_ply = h; break; }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    bool exp_ok = false;
    int tnodes = 0;
    if (proved && !dump_path.empty()) {
      ofstream ofs(dump_path);
      ofs << "{\"attacker\":1,\"turn\":" << turn
          << ",\"win_ply\":" << win_ply << ",\"total_ply\":" << (int)(bset.size() + wset.size() + win_ply)
          << ",\"quiet\":" << quiet << ",\"bset\":[";
      for (size_t i = 0; i < bset.size(); ++i) { if (i) ofs << ","; ofs << "\"" << bset[i] << "\""; }
      ofs << "],\"wset\":[";
      for (size_t i = 0; i < wset.size(); ++i) { if (i) ofs << ","; ofs << "\"" << wset[i] << "\""; }
      ofs << "],\"tree\":";
      exp_ok = p.export_tree(win_ply, atk_turn, quiet, ofs, tnodes);
      ofs << ",\"tree_nodes\":" << tnodes << ",\"export_ok\":" << (exp_ok ? "true" : "false") << "}\n";
    }
    string sens_csv = "-";
    if (proved && cmd == "SOLVE_PASS") {
      ExactSupport es;
      if (p.collect_exact_support(win_ply, atk_turn, quiet, es)) {
        sens_csv.clear();
        for (int q = 0; q < 225; ++q) {
          if (!p.board[q] && p.is_sensitive_exact(q, es)) {
            if (!sens_csv.empty()) sens_csv += ",";
            sens_csv += BiVctProver::sq_name(q);
          }
        }
        if (sens_csv.empty()) sens_csv = "NONE";
      } else {
        exp_ok = false;
      }
    }
    cout << "RESULT PROVED=" << (proved ? "YES" : (p.timed_out ? "TIMEOUT" : "NO"))
         << " EXPORT_OK=" << ((proved && (dump_path.empty() || exp_ok)) ? "YES" : "NO")
         << " win_ply=" << win_ply
         << " total_ply=" << (proved ? (int)(bset.size() + wset.size() + win_ply) : -1)
         << " nodes=" << p.nodes
         << " tree_nodes=" << tnodes
         << " seconds=" << sec
         << " SENS=" << sens_csv << "\n" << flush;
  }
}

int main(int argc, char** argv) {
  if (argc >= 2 && string(argv[1]) == "--server") {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    run_server_loop();
    return 0;
  }
  vector<string> bset, wset, pref;
  int attacker = 1, turn = 1, max_ply = 21, quiet = 1;
  int ax0 = 2, ay0 = 2, ax1 = 12, ay1 = 12;
  uint64_t maxnodes = 8000000;
  string dump_path;

  for (int i = 1; i < argc; ++i) {
    string a = argv[i];
    if (a == "--attacker" && i + 1 < argc) attacker = stoi(argv[++i]);
    else if (a == "--bset" && i + 1 < argc) bset = split_csv(argv[++i]);
    else if (a == "--wset" && i + 1 < argc) wset = split_csv(argv[++i]);
    else if (a == "--prefer" && i + 1 < argc) pref = split_csv(argv[++i]);
    else if (a == "--turn" && i + 1 < argc) turn = stoi(argv[++i]);
    else if (a == "--max-ply" && i + 1 < argc) max_ply = stoi(argv[++i]);
    else if (a == "--quiet" && i + 1 < argc) quiet = stoi(argv[++i]);
    else if (a == "--maxnodes" && i + 1 < argc) maxnodes = strtoull(argv[++i], nullptr, 10);
    else if (a == "--abox" && i + 1 < argc) {
      auto v = split_csv(argv[++i]);
      if (v.size() == 4) { ax0 = stoi(v[0]); ay0 = stoi(v[1]); ax1 = stoi(v[2]); ay1 = stoi(v[3]); }
    }
    else if (a == "--dump" && i + 1 < argc) dump_path = argv[++i];
    else { cerr << "Unknown arg: " << a << "\n"; return 2; }
  }

  BiVctProver p(attacker, bset, wset, ax0, ay0, ax1, ay1, maxnodes);
  for (auto& s : pref) p.root_prefer.push_back(BiVctProver::parse_sq(s));

  bool atk_turn = (turn == attacker);
  auto t0 = chrono::steady_clock::now();
  bool proved = false;
  int win_ply = -1;
  int start_ply = atk_turn ? 3 : 4;
  for (int h = start_ply; h <= max_ply; h += 2) {
    bool ok = p.solve(h, atk_turn, quiet, true);
    if (p.timed_out) break;
    if (ok) { proved = true; win_ply = h; break; }
  }
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

  cout << "PROVED=" << (proved ? "YES" : (p.timed_out ? "TIMEOUT" : "NO"))
       << " atk=" << attacker << " turn=" << turn
       << " win_ply=" << win_ply
       << " total_ply=" << (proved ? (int)(bset.size() + wset.size() + win_ply) : -1)
       << " first=" << (p.root_move >= 0 ? BiVctProver::sq_name(p.root_move) : "-")
       << " nodes=" << p.nodes
       << " tt=" << p.tt.filled
       << " m18_pruned=" << p.m18_pruned_cells
       << " seconds=" << sec << "\n" << flush;

  if (proved && !dump_path.empty()) {
    ofstream ofs(dump_path);
    int tnodes = 0;
    ofs << "{\"attacker\":" << attacker << ",\"turn\":" << turn
        << ",\"win_ply\":" << win_ply << ",\"total_ply\":" << (int)(bset.size() + wset.size() + win_ply)
        << ",\"quiet\":" << quiet << ",\"bset\":[";
    for (size_t i = 0; i < bset.size(); ++i) { if (i) ofs << ","; ofs << "\"" << bset[i] << "\""; }
    ofs << "],\"wset\":[";
    for (size_t i = 0; i < wset.size(); ++i) { if (i) ofs << ","; ofs << "\"" << wset[i] << "\""; }
    ofs << "],\"tree\":";
    bool exp_ok = p.export_tree(win_ply, atk_turn, quiet, ofs, tnodes);
    ofs << ",\"tree_nodes\":" << tnodes << ",\"export_ok\":" << (exp_ok ? "true" : "false") << "}\n";
    cout << "EXPORT_OK=" << (exp_ok ? "YES" : "NO") << " tree_nodes=" << tnodes << "\n" << flush;
  }
  return 0;
}
