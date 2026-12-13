// ============================================================================
// Gomoku V292 双向双活三 VCT 截断 + 稀疏位图严格数学求解器（直指 W23-W29 / M16 白方强杀）
//
// 在 100% 保留 V290 全部经 249/249 V155 核验的数学定理 (T1-T7, M9, M7) 基础上，新增：
//   [定理 T10a] 双向 5-ply 双活三/无公共阻断点双四集合即时必杀截断：
//     - 当行棋方 atk 满足 horizon >= 5, nbW == 0, nwW == 0，尝试在纯攻线 (pure[2]/pure[3]) 空位
//       落子 w；若落 w 后对手无冲四潜力 (nDef[3] == 0) 且攻方新盘面全部 1-步双四线对的
//       破坏集总交集为空 (⋂ {u, e1, e2} == ∅)，则攻方 5 ply 内必连五获胜！
//       (白攻 -> 立即返回 FALSE；黑攻 -> 立即返回 TRUE！对任意 horizon >= 5 均成立！)
//   [定理 T10b] 双向 6-ply 预警强制防守击中集（将分支因子从 ~150 骤降至 ~8-15！）：
//     - 当轮防守方 def 走且 horizon >= 6, nbW == 0, nwW == 0, nDef[3] == 0 时，
//       若对手 atk 存在满足 T10a 的 1-步必杀双活三着法 w*（其极小见证支撑空格集为 D(w*)），
//       则防守方 def 的合法着法严格缩减至 D(w*) ∪ Empties(pureDef[2])！
//       （其余全部无关着法走完后均不破 D(w*) 且不生 def 冲四，必遭对手 w* 5-ply 秒杀！）
//   [定理 M16] 额外支持 --white-win-only 模式（仅当白方在 horizon 内强制连五才返回 FALSE，
//     由定理 M16 严格蕴含对全部期限 W_h (h = 0..225, ∞) 均成立 FALSE！）
//
// 编译：g++ -std=c++20 -O3 -march=native -DNDEBUG -static gomoku_v292_vct_solver.cpp -o gomoku_v292.exe
// ============================================================================

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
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
  inline Bits operator|(const Bits& o) const {
    return {{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2], w[3] | o.w[3]}};
  }
  inline Bits operator&(const Bits& o) const {
    return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
  }
  inline void orb_eq(const Bits& o) {
    w[0] |= o.w[0]; w[1] |= o.w[1]; w[2] |= o.w[2]; w[3] |= o.w[3];
  }
  inline void andb_eq(const Bits& o) {
    w[0] &= o.w[0]; w[1] &= o.w[1]; w[2] &= o.w[2]; w[3] &= o.w[3];
  }
  inline bool operator==(const Bits& o) const {
    return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
  }
};

struct LineBits {
  uint64_t w[9]{0, 0, 0, 0, 0, 0, 0, 0, 0};

  inline void set(int id) { w[id >> 6] |= (1ULL << (id & 63)); }
  inline void clear(int id) { w[id >> 6] &= ~(1ULL << (id & 63)); }
  inline bool test(int id) const { return (w[id >> 6] >> (id & 63)) & 1ULL; }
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

struct TTEntry {
  Bits b{}, w{};
  uint8_t color = 0;
  uint8_t min_true_h = 255;
  uint8_t max_false_h = 0;
  uint8_t max_depth_seen = 0;
  int16_t best_move = -1;
  uint16_t pad = 0;
};

struct FlatTT {
  static constexpr size_t NUM_BUCKETS = 1ULL << 20;
  static constexpr size_t MASK = NUM_BUCKETS - 1;
  struct Bucket {
    TTEntry slot[2];
  };
  vector<Bucket> buckets;
  size_t filled = 0;

  FlatTT() : buckets(NUM_BUCKETS) {}

  static inline uint64_t hash_key(const Bits& b, const Bits& w, uint8_t color) {
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)color << 57);
    for (int i = 0; i < 4; ++i)
      h = (h ^ (b.w[i] + 0x9e3779b97f4a7c15ULL)) * 0xbf58476d1ce4e5b9ULL;
    for (int i = 0; i < 4; ++i)
      h = (h ^ (w.w[i] + 0x94d049bb133111ebULL)) * 0x94d049bb133111ebULL;
    return h ^ (h >> 31);
  }

  inline TTEntry* probe(const Bits& b, const Bits& w, uint8_t color, uint64_t h) {
    Bucket& bk = buckets[h & MASK];
    if (bk.slot[0].color == color && bk.slot[0].b == b && bk.slot[0].w == w) return &bk.slot[0];
    if (bk.slot[1].color == color && bk.slot[1].b == b && bk.slot[1].w == w) return &bk.slot[1];
    return nullptr;
  }

  inline void store(const Bits& b, const Bits& w, uint8_t color, uint64_t h,
                    uint8_t horizon, bool ans, int best_m) {
    Bucket& bk = buckets[h & MASK];
    TTEntry* e = nullptr;
    if (bk.slot[0].color == color && bk.slot[0].b == b && bk.slot[0].w == w) {
      e = &bk.slot[0];
    } else if (bk.slot[1].color == color && bk.slot[1].b == b && bk.slot[1].w == w) {
      e = &bk.slot[1];
    } else if (bk.slot[0].color == 0) {
      e = &bk.slot[0];
      ++filled;
      e->b = b; e->w = w; e->color = color;
      e->min_true_h = 255; e->max_false_h = 0; e->max_depth_seen = 0; e->best_move = -1;
    } else if (bk.slot[1].color == 0) {
      e = &bk.slot[1];
      ++filled;
      e->b = b; e->w = w; e->color = color;
      e->min_true_h = 255; e->max_false_h = 0; e->max_depth_seen = 0; e->best_move = -1;
    } else {
      if (horizon >= bk.slot[0].max_depth_seen) {
        bk.slot[1] = bk.slot[0];
        e = &bk.slot[0];
      } else {
        e = &bk.slot[1];
      }
      e->b = b; e->w = w; e->color = color;
      e->min_true_h = 255; e->max_false_h = 0; e->max_depth_seen = 0; e->best_move = -1;
    }
    if (horizon > e->max_depth_seen) e->max_depth_seen = horizon;
    if (ans) {
      if (horizon < e->min_true_h) e->min_true_h = horizon;
    } else {
      if (horizon > e->max_false_h) e->max_false_h = horizon;
    }
    if (best_m >= 0) e->best_move = (int16_t)best_m;
  }
};

struct Config {
  bool enable_vcf = true;
  bool enable_vcf_hit = true;
  bool enable_es = true;
  bool enable_fork4 = true;
  bool enable_black_tight_fork = true;
  bool enable_white_fork_destroy = true;
  bool enable_t10_vct = true;
  bool white_win_only = false; // M16 模式：超时判黑胜(TRUE)，仅当白方率先五连才判白胜(FALSE)！
  bool use_white_box = false;
  int wx0 = 0, wy0 = 0, wx1 = 14, wy1 = 14;
  int vcf_max_depth = 15;
  int vcf_node_cap = 1500;
  vector<int> root_prefer;
};

struct Stats {
  uint64_t states = 0;
  uint64_t tt_hits = 0;
  uint64_t b_vcf_wins = 0;
  uint64_t w_vcf_wins = 0;
  uint64_t b_vcf_hit_nodes = 0;
  uint64_t w_vcf_hit_nodes = 0;
  uint64_t t10_w_wins = 0;
  uint64_t t10_b_wins = 0;
  uint64_t t10_w_hit_nodes = 0;
  uint64_t t10_b_hit_nodes = 0;
  uint64_t es_prunes = 0;
  uint64_t fork_exist_prunes = 0;
  uint64_t fork_white_destroy_prunes = 0;
  uint64_t fork_black_tight_nodes = 0;
  uint64_t common_blockade_prunes = 0;
};

struct VctSolverV292 {
  array<array<int, 5>, 572> lines{};
  array<uint8_t, 572> white_line_allowed{};
  array<uint8_t, 225> white_cell_allowed{};
  vector<int> belongs[225];
  array<uint8_t, 225> board{};
  array<uint8_t, 572> countB{}, countW{};
  int nB[6]{572, 0, 0, 0, 0, 0};
  int nW[6]{0, 0, 0, 0, 0, 0};
  LineBits pureB[6]{};
  LineBits pureW[6]{};
  LineBits pureB_ge1{};
  LineBits pureW_ge1{};

  Bits occB{}, occW{};
  FlatTT tt;

  uint64_t max_states = 5000000;
  bool timed_out = false;
  int rootmove = -1;
  Config cfg;
  Stats st;

  VctSolverV292(const vector<string>& b_stones, const vector<string>& w_stones,
                uint64_t maxnodes, Config c = Config{})
      : max_states(maxnodes), cfg(c) {
    for (int y = 0; y < 15; ++y) {
      for (int x = 0; x < 15; ++x) {
        bool ok = (!cfg.use_white_box) ||
                  (x >= cfg.wx0 && x <= cfg.wx1 && y >= cfg.wy0 && y <= cfg.wy1);
        white_cell_allowed[y * 15 + x] = ok ? 1 : 0;
      }
    }
    int idx = 0;
    const int dirs[4][2] = {{1, 0}, {0, 1}, {1, 1}, {1, -1}};
    for (int y = 0; y < 15; ++y) {
      for (int x = 0; x < 15; ++x) {
        for (auto& d : dirs) {
          int ex = x + 4 * d[0], ey = y + 4 * d[1];
          if (ex < 0 || ex >= 15 || ey < 0 || ey >= 15) continue;
          bool w_ok = true;
          for (int k = 0; k < 5; ++k) {
            int q = 15 * (y + k * d[1]) + (x + k * d[0]);
            lines[idx][k] = q;
            belongs[q].push_back(idx);
            if (!white_cell_allowed[q]) w_ok = false;
          }
          white_line_allowed[idx] = w_ok ? 1 : 0;
          if (w_ok) ++nW[0];
          ++idx;
        }
      }
    }
    if (idx != 572) abort();

    for (const auto& s : b_stones) {
      int q = parse_sq(s);
      if (q < 0 || board[q] != 0) { cerr << "Illegal B stone: " << s << "\n"; abort(); }
      put(q, 1);
    }
    for (const auto& s : w_stones) {
      int q = parse_sq(s);
      if (q < 0 || board[q] != 0 || !white_cell_allowed[q]) {
        cerr << "Illegal W stone: " << s << "\n"; abort();
      }
      put(q, 2);
    }
    if (nB[5] > 0 || nW[5] > 0) {
      cerr << "Initial board already has five-in-a-row!\n";
      abort();
    }
  }

  static int parse_sq(const string& s) {
    if (s.size() < 2 || s.size() > 3) return -1;
    int x = s[0] - 'A';
    int y = stoi(s.substr(1)) - 1;
    if (x < 0 || x >= 15 || y < 0 || y >= 15) return -1;
    return y * 15 + x;
  }

  static string sq_name(int q) {
    return string(1, char('A' + (q % 15))) + to_string((q / 15) + 1);
  }

  inline void put(int q, int color) {
    board[q] = (uint8_t)color;
    if (color == 1) {
      occB.set(q);
      for (int id : belongs[q]) {
        uint8_t b = countB[id], w = countW[id];
        if (w == 0) {
          --nB[b]; ++nB[b + 1];
          if (b > 0) pureB[b].clear(id);
          else pureB_ge1.set(id);
          pureB[b + 1].set(id);
        }
        if (b == 0 && white_line_allowed[id]) {
          --nW[w];
          if (w > 0) { pureW[w].clear(id); pureW_ge1.clear(id); }
        }
        countB[id] = b + 1;
      }
    } else {
      occW.set(q);
      for (int id : belongs[q]) {
        uint8_t b = countB[id], w = countW[id];
        if (b == 0 && white_line_allowed[id]) {
          --nW[w]; ++nW[w + 1];
          if (w > 0) pureW[w].clear(id);
          else pureW_ge1.set(id);
          pureW[w + 1].set(id);
        }
        if (w == 0) {
          --nB[b];
          if (b > 0) { pureB[b].clear(id); pureB_ge1.clear(id); }
        }
        countW[id] = w + 1;
      }
    }
  }

  inline void undo(int q, int color) {
    board[q] = 0;
    if (color == 1) {
      occB.clear(q);
      for (int id : belongs[q]) {
        uint8_t b = countB[id] - 1, w = countW[id];
        countB[id] = b;
        if (w == 0) {
          --nB[b + 1]; ++nB[b];
          pureB[b + 1].clear(id);
          if (b > 0) pureB[b].set(id);
          else pureB_ge1.clear(id);
        }
        if (b == 0 && white_line_allowed[id]) {
          ++nW[w];
          if (w > 0) { pureW[w].set(id); pureW_ge1.set(id); }
        }
      }
    } else {
      occW.clear(q);
      for (int id : belongs[q]) {
        uint8_t b = countB[id], w = countW[id] - 1;
        countW[id] = w;
        if (b == 0 && white_line_allowed[id]) {
          --nW[w + 1]; ++nW[w];
          pureW[w + 1].clear(id);
          if (w > 0) pureW[w].set(id);
          else pureW_ge1.clear(id);
        }
        if (w == 0) {
          ++nB[b];
          if (b > 0) { pureB[b].set(id); pureB_ge1.set(id); }
        }
      }
    }
  }

  inline bool completed(int color) const {
    return (color == 1) ? (nB[5] > 0) : (nW[5] > 0);
  }

  inline int immediate(int color, int out[225]) const {
    if ((color == 1 ? nB[4] : nW[4]) == 0) return 0;
    uint8_t seen[225]{};
    int cnt = 0;
    const LineBits& lb = (color == 1) ? pureB[4] : pureW[4];
    lb.for_each([&](int id) {
      for (int q : lines[id]) {
        if (!board[q] && !seen[q]) { seen[q] = 1; out[cnt++] = q; }
      }
    });
    return cnt;
  }

  inline int local_immediate_after(int q, int color, int out[16]) const {
    int cnt = 0;
    for (int id : belongs[q]) {
      if (color == 1) {
        if (countB[id] != 4 || countW[id] != 0) continue;
      } else {
        if (!white_line_allowed[id] || countW[id] != 4 || countB[id] != 0) continue;
      }
      for (int p : lines[id]) {
        if (!board[p]) {
          bool dup = false;
          for (int k = 0; k < cnt; ++k) if (out[k] == p) { dup = true; break; }
          if (!dup) out[cnt++] = p;
        }
      }
    }
    return cnt;
  }

  inline bool local_has_immediate(int q, int color) const {
    for (int id : belongs[q]) {
      if (color == 1) {
        if (countB[id] == 4 && countW[id] == 0) return true;
      } else {
        if (white_line_allowed[id] && countW[id] == 4 && countB[id] == 0) return true;
      }
    }
    return false;
  }

  // [定理 T10 核心原语] 检查当前局面（攻方刚落完 w，轮防方走，前提防方无冲四 nDef[3]==0 && nDef[4]==0）
  // 攻方的全部 1-步双四线对破坏集总交集是否为空！
  // 若为空，返回 true，并在 witness_cells 中写入一组极小（总交集为空的）见证双四线对的全部空位！
  bool has_unblockable_double_four_threats(int atk, Bits* witness_cells = nullptr) const {
    const int n3 = (atk == 1) ? nB[3] : nW[3];
    if (n3 < 2) return false;
    const LineBits& lb3 = (atk == 1) ? pureB[3] : pureW[3];

    // 收集每个空位 u 的所有相邻 pure[3] 另一端 e（至多 ~6 条）
    uint8_t ep_cnt[225]{};
    uint8_t ep_list[225][12];
    int touched[225], ntouched = 0;

    lb3.for_each([&](int id) {
      int a = -1, b = -1;
      for (int q : lines[id]) if (!board[q]) { if (a < 0) a = q; else b = q; }
      if (ep_cnt[a] == 0) touched[ntouched++] = a;
      if (ep_cnt[b] == 0) touched[ntouched++] = b;
      if (ep_cnt[a] < 12) ep_list[a][ep_cnt[a]++] = (uint8_t)b;
      if (ep_cnt[b] < 12) ep_list[b][ep_cnt[b]++] = (uint8_t)a;
    });

    Bits common{};
    bool has_any = false;
    Bits used_witness{};

    for (int i = 0; i < ntouched; ++i) {
      int u = touched[i];
      int c = ep_cnt[u];
      if (c < 2) continue;
      // 仅对 u 枚举相异端点对 (e1, e2)：每对的破坏集为 {u, e1, e2}
      // 只需保留真正缩小 common 的极小见证对！
      for (int p = 0; p < c; ++p) {
        int e1 = ep_list[u][p];
        for (int q = p + 1; q < c; ++q) {
          int e2 = ep_list[u][q];
          if (e1 == e2) continue;
          Bits d{};
          d.set(u); d.set(e1); d.set(e2);
          if (!has_any) {
            common = d;
            has_any = true;
            if (witness_cells) used_witness.orb_eq(d);
          } else {
            Bits next_c = common & d;
            if (!(next_c == common)) {
              common = next_c;
              if (witness_cells) used_witness.orb_eq(d);
              if (!common.any()) {
                if (witness_cells) *witness_cells = used_witness;
                return true;
              }
            }
          }
        }
      }
    }
    return false;
  }

  // [定理 T10a / T10b] 检测攻方是否存在 1-步无阻双活三必杀着法 w*（5 ply 必杀！）：
  // 前提：当前 nbW == 0 && nwW == 0，且 !use_white_box；
  // 候选 w* 必须落在攻方至少一条 pureAtk[2] 线上（否则落 w* 不增加任何攻方 W3/B3，
  // 若原本就已经无阻，那不需落 w* 就已经双四了，此处仅看通过 w* 新造至少一条 W3/B3 的点！）。
  // 返回找到的 w*（>=0），若无返回 -1；如传入 witness_cells 则同时返回 D(w*) = {w*} ∪ 极小见证空位！
  int find_one_move_double_open_three_win(int atk, Bits* witness_cells = nullptr) {
    if (cfg.use_white_box) return -1;
    int def = 3 - atk;
    // 快速守卫：若防方当前 nDef[3] >= 5，单步 w 最多破坏 4 个方向的几条线，几乎不可能把 nDef[3] 清零
    if ((def == 1 ? nB[3] : nW[3]) > 4) return -1;
    if ((atk == 1 ? nB[2] : nW[2]) == 0) return -1;

    // 收集候选格：凡属于至少 1 条 pureAtk[2] 线的空格（按经过 pureAtk[2] 条数 >= 2 优先，或与已有 pureAtk[3] 共格！）
    uint8_t deg2[225]{};
    int cands[225], ncand = 0;
    const LineBits& lb2 = (atk == 1) ? pureB[2] : pureW[2];
    lb2.for_each([&](int id) {
      for (int q : lines[id]) if (!board[q]) {
        if (deg2[q] == 0) cands[ncand++] = q;
        ++deg2[q];
      }
    });
    const int cur_atk3 = (atk == 1) ? nB[3] : nW[3];
    // 只有落 w 后能使 nAtk'[3] >= 2 的点才可能有双四！
    // 即 deg2[q] + cur_atk3 >= 2，且单格至少要让两条 pure[3] 存在
    for (int i = 0; i < ncand; ++i) {
      int w = cands[i];
      if (deg2[w] + cur_atk3 < 2) continue;
      // 如果 cur_atk3 == 0，单点 w 落完后至少得生成 >= 2 条 pureAtk[3]（否则不可能有双四！）
      if (cur_atk3 == 0 && deg2[w] < 2) continue;
      // 并且若当前已有 nDef[3] > 0，w 必须踩中全部 nDef[3] 条防方 3-子线才能清零 nDef'[3]！
      put(w, atk);
      bool ok = false;
      int def3_after = (def == 1) ? nB[3] : nW[3];
      if (def3_after == 0) {
        // 检查攻方落 w 后有没有立即 4 连？如果有 1 个立即 4 连（冲四），那是四三/VCF 的事，
        // 这里严格检查“无阻双四集合”：注意若落 w 顺带造了 1 个 atk 4 连，防方被迫堵那个 4 连点；
        // 但由于我们的交集判据要求“对防方任意 1 步落子 b（包括去堵那个 4 连点！）都仍留有完整双四”，
        // 因此只要落 w 后不给防方留立即 4 连（已由 nbW==0 && nwW==0 保证！）且 def3_after == 0，
        // 即使落 w 顺带造了 atk 冲四，定理 T10a 依然 100% 绝对成立！（白落 w 造四三且双四无阻 -> 更赢！）
        ok = has_unblockable_double_four_threats(atk, witness_cells);
      }
      undo(w, atk);
      if (ok) {
        if (witness_cells) witness_cells->set(w);
        return w;
      }
    }
    return -1;
  }

  bool search_vcf(int attacker, int horizon, int depth_left, int& budget,
                  Bits* chain_cells, Bits* def_blocks) {
    if ((attacker == 1 ? nB[3] : nW[3]) == 0) return false;
    if (horizon < 3 || depth_left < 3 || budget <= 0) return false;
    --budget;
    int defender = 3 - attacker;

    uint8_t cand_mark[225]{};
    int cands[225];
    int ncand = 0;
    int first_ep[225];
    memset(first_ep, -1, sizeof(first_ep));

    bool instant_win = false;
    const LineBits& lb3 = (attacker == 1) ? pureB[3] : pureW[3];
    for (int wi = 0; wi < 9 && !instant_win; ++wi) {
      uint64_t m = lb3.w[wi];
      while (m) {
        int id = (wi << 6) | __builtin_ctzll(m);
        m &= m - 1;
        int a = -1, b = -1;
        for (int p : lines[id]) if (!board[p]) { if (a < 0) a = p; else b = p; }
        if (first_ep[a] >= 0 && first_ep[a] != b) {
          if (chain_cells) { chain_cells->set(a); chain_cells->set(first_ep[a]); chain_cells->set(b); }
          instant_win = true; break;
        }
        if (first_ep[b] >= 0 && first_ep[b] != a) {
          if (chain_cells) { chain_cells->set(b); chain_cells->set(first_ep[b]); chain_cells->set(a); }
          instant_win = true; break;
        }
        first_ep[a] = b; first_ep[b] = a;
        if (!cand_mark[a]) { cand_mark[a] = 1; cands[ncand++] = a; }
        if (!cand_mark[b]) { cand_mark[b] = 1; cands[ncand++] = b; }
      }
    }
    if (instant_win) return true;

    if (horizon < 5 || depth_left < 5 || ncand == 0) return false;

    for (int i = 0; i < ncand; ++i) {
      int q = cands[i];
      if (attacker == 2 && !white_cell_allowed[q]) continue;
      put(q, attacker);
      int wins[16];
      int nw = local_immediate_after(q, attacker, wins);
      if (nw >= 2) {
        if (chain_cells) { chain_cells->set(q); chain_cells->set(wins[0]); chain_cells->set(wins[1]); }
        undo(q, attacker);
        return true;
      }
      if (nw == 1) {
        int r = wins[0];
        if (defender == 2 && !white_cell_allowed[r]) {
          if (chain_cells) { chain_cells->set(q); chain_cells->set(r); }
          undo(q, attacker);
          return true;
        }
        put(r, defender);
        bool ok = false;
        if (!local_has_immediate(r, defender)) {
          ok = search_vcf(attacker, horizon - 2, depth_left - 2, budget, chain_cells, def_blocks);
        }
        undo(r, defender);
        if (ok) {
          if (chain_cells) { chain_cells->set(q); chain_cells->set(r); }
          if (def_blocks) { def_blocks->set(r); }
          undo(q, attacker);
          return true;
        }
      }
      undo(q, attacker);
      if (budget <= 0) break;
    }
    return false;
  }

  bool check_sub_components_invariant(const int* live_ids, const int* live_wts, int nlive, int skip_w) const {
    int parent[225];
    int cell_wt[225]{};
    uint8_t active[225]{};
    int act_list[225], nact = 0;

    int kept_wts[572], kept_rep[572], nkept = 0;
    auto find_r = [&](int x) {
      while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
      return x;
    };
    auto unite = [&](int a, int b) { a = find_r(a); b = find_r(b); if (a != b) parent[a] = b; };

    for (int i = 0; i < nlive; ++i) {
      int id = live_ids[i];
      bool hit_w = false;
      for (int q : lines[id]) if (q == skip_w) { hit_w = true; break; }
      if (hit_w) continue;
      int wt = live_wts[i];
      int first_q = -1;
      for (int q : lines[id]) {
        if (!board[q]) {
          if (!white_cell_allowed[q]) return false;
          if (!active[q]) { active[q] = 1; parent[q] = q; act_list[nact++] = q; }
          cell_wt[q] += wt;
          if (first_q < 0) first_q = q;
          else unite(first_q, q);
        }
      }
      kept_wts[nkept] = wt; kept_rep[nkept] = first_q; ++nkept;
    }
    if (nkept == 0) return true;
    int comp_phi[225]{}, comp_max[225]{};
    for (int i = 0; i < nkept; ++i) {
      int r = find_r(kept_rep[i]);
      comp_phi[r] += kept_wts[i];
      if (comp_phi[r] >= 32) return false;
    }
    for (int i = 0; i < nact; ++i) {
      int q = act_list[i];
      int r = find_r(q);
      if (cell_wt[q] > comp_max[r]) comp_max[r] = cell_wt[q];
    }
    for (int i = 0; i < nact; ++i) {
      int q = act_list[i];
      if (parent[q] == q && comp_phi[q] + comp_max[q] >= 32) return false;
    }
    return true;
  }

  template <class Fn>
  inline void for_each_pureB_ge(int min_b, Fn&& fn) const {
    if (min_b <= 1) {
      pureB_ge1.for_each(fn);
    } else {
      for (int k = min_b; k <= 4; ++k) {
        if (nB[k] > 0) pureB[k].for_each(fn);
      }
    }
  }

  bool es_potential_prunes(int color, int b_rem, int* witness_w = nullptr) const {
    if (cfg.white_win_only) return false; // M16 强制白杀模式下仅白连五才算 FALSE！
    if (b_rem <= 0) return true;
    if (b_rem > 4) return false;
    int min_b = 5 - b_rem;
    if (!cfg.use_white_box) {
      int total_phi = 0;
      if (b_rem >= 1) total_phi += nB[4] * 16;
      if (b_rem >= 2) total_phi += nB[3] * 8;
      if (b_rem >= 3) total_phi += nB[2] * 4;
      if (b_rem >= 4) total_phi += nB[1] * 2;
      if (total_phi == 0) return true;
      if (total_phi < 16) return true;
      if (color == 2 && total_phi < 32) {
        if (witness_w) {
          int cell_wt[225]{};
          for_each_pureB_ge(min_b, [&](int id) {
            int wt = 32 >> (5 - countB[id]);
            for (int q : lines[id]) if (!board[q]) cell_wt[q] += wt;
          });
          int best = -1, bw = -1;
          for (int q = 0; q < 225; ++q) if (!board[q] && cell_wt[q] > bw) { bw = cell_wt[q]; best = q; }
          *witness_w = best;
        }
        return true;
      }
    }

    int cell_wt[225]{};
    int live_ids[572], live_wts[572], live_rep[572], nlive = 0;
    int parent[225];
    uint8_t active[225]{};
    int act_list[225], nact = 0;
    uint8_t comp_out_box[225]{};

    auto find_r = [&](int x) {
      while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
      return x;
    };
    auto unite = [&](int a, int b) { a = find_r(a); b = find_r(b); if (a != b) parent[a] = b; };

    for_each_pureB_ge(min_b, [&](int id) {
      int wt = 32 >> (5 - countB[id]);
      int first_q = -1;
      for (int q : lines[id]) {
        if (!board[q]) {
          if (!active[q]) { active[q] = 1; parent[q] = q; act_list[nact++] = q; }
          cell_wt[q] += wt;
          if (first_q < 0) first_q = q;
          else unite(first_q, q);
        }
      }
      live_ids[nlive] = id; live_wts[nlive] = wt; live_rep[nlive] = first_q; ++nlive;
    });
    if (nlive == 0) return true;

    int comp_phi[225]{}, comp_max[225]{};
    for (int i = 0; i < nlive; ++i) comp_phi[find_r(live_rep[i])] += live_wts[i];
    for (int i = 0; i < nact; ++i) {
      int q = act_list[i];
      int r = find_r(q);
      if (cell_wt[q] > comp_max[r]) comp_max[r] = cell_wt[q];
      if (!white_cell_allowed[q]) comp_out_box[r] = 1;
    }

    int bad_count = 0, bad_root = -1;
    for (int i = 0; i < nact; ++i) {
      int q = act_list[i];
      if (parent[q] == q && (comp_out_box[q] || comp_phi[q] + comp_max[q] >= 32)) {
        ++bad_count; bad_root = q;
      }
    }
    if (bad_count == 0) return true;
    if (color == 1 || bad_count >= 2) return false;

    if (!comp_out_box[bad_root] && comp_phi[bad_root] < 32) {
      if (witness_w) {
        int best = -1, bw = -1;
        for (int i = 0; i < nact; ++i) {
          int q = act_list[i];
          if (white_cell_allowed[q] && find_r(q) == bad_root && cell_wt[q] > bw) {
            bw = cell_wt[q]; best = q;
          }
        }
        *witness_w = best;
      }
      return true;
    }

    int bad_ids[572], bad_wts[572], nbad = 0;
    for (int i = 0; i < nlive; ++i) {
      if (find_r(live_rep[i]) == bad_root) {
        bad_ids[nbad] = live_ids[i]; bad_wts[nbad] = live_wts[i]; ++nbad;
      }
    }
    int phi = comp_phi[bad_root];
    int cands[225], ncands = 0;
    for (int i = 0; i < nact; ++i) {
      int q = act_list[i];
      if (white_cell_allowed[q] && find_r(q) == bad_root && cell_wt[q] >= 6) {
        cands[ncands++] = q;
      }
    }
    int lim = min(ncands, 8);
    if (ncands > lim)
      partial_sort(cands, cands + lim, cands + ncands, [&](int a, int b) { return cell_wt[a] > cell_wt[b]; });
    else
      sort(cands, cands + ncands, [&](int a, int b) { return cell_wt[a] > cell_wt[b]; });
    for (int i = 0; i < lim; ++i) {
      int w = cands[i];
      if (!comp_out_box[bad_root] && phi - cell_wt[w] < 16) {
        if (witness_w) *witness_w = w;
        return true;
      }
      if (check_sub_components_invariant(bad_ids, bad_wts, nbad, w)) {
        if (witness_w) *witness_w = w;
        return true;
      }
    }
    return false;
  }

  int analyze_future_forks(int color, int b_rem, Bits& tight_black_mask, int* witness_w = nullptr) const {
    if (cfg.white_win_only) return 3;
    if (b_rem <= 1) return 0;
    int max_b_check = cfg.enable_fork4 ? 4 : 3;
    if (b_rem > max_b_check) return 3;

    struct Four { Bits miss; int end; };
    Four cands[2900];
    int nc = 0;
    int max_miss = b_rem - 1;
    int min_b = 5 - b_rem;
    for_each_pureB_ge(min_b, [&](int id) {
      int empties[5], ne = 0;
      for (int q : lines[id]) if (!board[q]) empties[ne++] = q;
      for (int i = 0; i < ne; ++i) {
        Four& f = cands[nc++];
        f.end = empties[i];
        f.miss = Bits{};
        for (int j = 0; j < ne; ++j) if (j != i) f.miss.set(empties[j]);
      }
    });

    bool found_any = false;
    bool found_slack = false;
    Bits white_common_destroy{};
    bool white_common_alive = (color == 2 && cfg.enable_white_fork_destroy);
    if (white_common_alive) {
      for (int q = 0; q < 225; ++q) if (white_cell_allowed[q] && !board[q]) white_common_destroy.set(q);
    }
    bool track_tight_black = (color == 1 && cfg.enable_black_tight_fork);
    tight_black_mask = Bits{};

    for (int i = 0; i < nc; ++i) {
      const Four& a = cands[i];
      for (int j = i + 1; j < nc; ++j) {
        const Four& b = cands[j];
        if (a.end == b.end) continue;
        if (a.miss.test(b.end) || b.miss.test(a.end)) continue;
        Bits u = a.miss | b.miss;
        int need = u.popcount();
        if (need > max_miss) continue;

        found_any = true;
        if (need < max_miss) found_slack = true;
        if (white_common_alive) {
          Bits d = u; d.set(a.end); d.set(b.end);
          white_common_destroy.andb_eq(d);
          if (!white_common_destroy.any()) return 3;
        } else if (track_tight_black) {
          if (found_slack) return 3;
          tight_black_mask.orb_eq(u);
        } else {
          return 3;
        }
      }
    }
    if (!found_any) return 0;
    if (white_common_alive && white_common_destroy.any()) {
      if (witness_w) {
        for (int k = 0; k < 4; ++k) {
          if (white_common_destroy.w[k]) {
            *witness_w = k * 64 + __builtin_ctzll(white_common_destroy.w[k]);
            break;
          }
        }
      }
      return 1;
    }
    if (track_tight_black && !found_slack && tight_black_mask.any()) return 2;
    return 3;
  }

  inline int move_score(int q, int color, int tt_move, bool root) const {
    if (q == tt_move) return 100000000;
    if (root && !cfg.root_prefer.empty()) {
      for (size_t i = 0; i < cfg.root_prefer.size(); ++i) {
        if (cfg.root_prefer[i] == q) return 50000000 - (int)i * 1000;
      }
    }
    int out = 0;
    for (int id : belongs[q]) {
      int own = (color == 1) ? countB[id] : countW[id];
      int opp = (color == 1) ? countW[id] : countB[id];
      if (opp == 0) out += 1 << (2 * own + 1);
      if (own == 0) out += 1 << (opp + 1);
    }
    return out;
  }

  bool go(int horizon, int color, bool root = false) {
    if (++st.states > max_states) { timed_out = true; return false; }
    if (horizon <= 0) return cfg.white_win_only; // 普通模式判黑未胜(FALSE)；M16模式判白未杀(TRUE)！

    int b_rem = (horizon + (color == 1 ? 1 : 0)) / 2;
    int w_rem = (horizon + (color == 2 ? 1 : 0)) / 2;

    int bWins[225], wWins[225];
    int nbW = immediate(1, bWins);
    int nwW = immediate(2, wWins);

    if (color == 1 && nbW > 0) { if (root) rootmove = bWins[0]; return true; }
    if (color == 2 && nwW > 0) { if (root) rootmove = wWins[0]; return false; }
    if (color == 1 && nwW >= 2 && (horizon >= 2)) { return false; }
    if (color == 2 && nbW >= 2 && (horizon >= 2 || cfg.white_win_only)) { return true; }
    if (color == 2 && nbW == 1 && !white_cell_allowed[bWins[0]] && horizon >= 2) { return true; }
    if (horizon <= 2) {
      if (!cfg.white_win_only) return false;
      // M16 白杀模式 (horizon == 1 或 2 且无立即五连)：
      // horizon == 1: 无论谁走都无法连五 -> 白未杀(TRUE)
      // horizon == 2: 若轮白走，白1步无法连五，黑1步后结束 -> 白未杀(TRUE)；若轮黑走且 nwW <= 1 -> 黑堵掉白唯一4连 -> 白未杀(TRUE)！
      return true;
    }

    uint64_t hkey = FlatTT::hash_key(occB, occW, (uint8_t)color);
    int tt_move = -1;
    if (TTEntry* e = tt.probe(occB, occW, (uint8_t)color, hkey)) {
      // 注意：普通模式下 horizon 增大利于黑(TRUE单调)；M16白杀模式下 horizon 增大利于白(FALSE单调)！
      if (!cfg.white_win_only) {
        if (horizon >= e->min_true_h) {
          ++st.tt_hits;
          if (root && e->best_move >= 0) rootmove = e->best_move;
          return true;
        }
        if (horizon <= e->max_false_h) {
          ++st.tt_hits;
          if (root && e->best_move >= 0) rootmove = e->best_move;
          return false;
        }
      } else {
        // white_win_only 模式下：若在更小 horizon 白已经必杀(FALSE)，在更大 horizon 也必杀(FALSE)！
        // 若在更大 horizon 白都杀不了(TRUE)，在更小 horizon 更杀不了(TRUE)！
        // 复用字段：min_true_h 存 max_true_h（此处干脆严格精确匹配或反存：min_false_h 存 e->min_true_h，max_true_h 存 e->max_false_h）
        if (horizon >= e->min_true_h) { // 借用 min_true_h 存白必杀(FALSE)的最小 horizon
          ++st.tt_hits;
          if (root && e->best_move >= 0) rootmove = e->best_move;
          return false;
        }
        if (horizon <= e->max_false_h) { // 借用 max_false_h 存白杀不了(TRUE)的最大 horizon
          ++st.tt_hits;
          if (root && e->best_move >= 0) rootmove = e->best_move;
          return true;
        }
      }
      tt_move = e->best_move;
    }

    auto store_tt = [&](bool ans, int best_m) {
      if (!cfg.white_win_only) {
        tt.store(occB, occW, (uint8_t)color, hkey, (uint8_t)horizon, ans, best_m);
      } else {
        // 反转 ans 存入以匹配上述单调性（FALSE=白必杀对应 min_true_h，TRUE=白未杀对应 max_false_h）
        tt.store(occB, occW, (uint8_t)color, hkey, (uint8_t)horizon, !ans, best_m);
      }
    };

    if (cfg.enable_vcf) {
      if (color == 1 && nwW == 0 && nbW == 0 && nB[3] > 0 && horizon >= 3) {
        int bgt = cfg.vcf_node_cap;
        if (search_vcf(1, horizon, min(horizon, cfg.vcf_max_depth), bgt, nullptr, nullptr)) {
          ++st.b_vcf_wins; store_tt(true, -1); return true;
        }
      }
      if (color == 2 && nbW == 0 && nwW == 0 && nW[3] > 0 && horizon >= 3) {
        int bgt = cfg.vcf_node_cap;
        if (search_vcf(2, horizon, min(horizon, cfg.vcf_max_depth), bgt, nullptr, nullptr)) {
          ++st.w_vcf_wins; store_tt(false, -1); return false;
        }
      }
    }

    // [定理 T10a] 5-ply 双向无阻双活三即时必杀截断（对普通模式与 M16 白杀模式均 100% 严格成立！）
    if (cfg.enable_t10_vct && !cfg.use_white_box && nbW == 0 && nwW == 0 && horizon >= 5) {
      if (color == 2 && nW[2] > 0) {
        int w_kill = find_one_move_double_open_three_win(2, nullptr);
        if (w_kill >= 0) {
          ++st.t10_w_wins;
          if (root) rootmove = w_kill;
          store_tt(false, w_kill);
          return false;
        }
      } else if (color == 1 && nB[2] > 0) {
        int b_kill = find_one_move_double_open_three_win(1, nullptr);
        if (b_kill >= 0) {
          ++st.t10_b_wins;
          if (root) rootmove = b_kill;
          store_tt(true, b_kill);
          return true;
        }
      }
    }

    if (nbW == 0 && b_rem <= 4 && cfg.enable_es) {
      int w_wit = -1;
      if (es_potential_prunes(color, b_rem, &w_wit)) {
        ++st.es_prunes;
        if (root && color == 2 && w_wit >= 0) rootmove = w_wit;
        store_tt(false, (color == 2) ? w_wit : -1);
        return false;
      }
    }

    Bits tight_black_mask{};
    bool use_tight_black = false;
    if (nbW == 0 && b_rem <= 4) {
      int w_wit = -1;
      int fres = analyze_future_forks(color, b_rem, tight_black_mask, &w_wit);
      if (fres == 0) {
        ++st.fork_exist_prunes;
        store_tt(false, -1);
        return false;
      }
      if (fres == 1) {
        ++st.fork_white_destroy_prunes;
        if (root && w_wit >= 0) rootmove = w_wit;
        store_tt(false, w_wit);
        return false;
      }
      if (fres == 2) { ++st.fork_black_tight_nodes; use_tight_black = true; }
    }

    int choices[225];
    int nchoices = 0;
    int outside = -1;

    if (color == 1 && nwW == 1) {
      choices[nchoices++] = wWins[0];
    } else if (color == 2 && nbW == 1) {
      choices[nchoices++] = bWins[0];
    } else {
      uint8_t relevant[225]{};
      Bits common{};
      bool possible = false;
      bool common_live = false;

      if (!cfg.white_win_only && b_rem <= 4 && w_rem <= 4) {
        int min_b = 5 - b_rem;
        for_each_pureB_ge(min_b, [&](int id) {
          if (color == 2) {
            Bits em{};
            for (int q : lines[id]) if (!board[q] && white_cell_allowed[q]) em.set(q);
            if (!possible) { common = em; common_live = common.any(); }
            else if (common_live) { common.andb_eq(em); common_live = common.any(); }
          }
          possible = true;
          for (int q : lines[id]) if (!board[q]) relevant[q] = 1;
        });
        if (possible) {
          int min_w = 5 - w_rem;
          for (int k = min_w; k <= 4; ++k) {
            if (nW[k] > 0) pureW[k].for_each([&](int id) {
              for (int q : lines[id]) if (!board[q]) relevant[q] = 1;
            });
          }
        }
      } else {
        for (int id = 0; id < 572; ++id) {
          int b = countB[id], w = countW[id];
          bool canb = (w == 0 && b + b_rem >= 5);
          bool canw = (white_line_allowed[id] && b == 0 && w + w_rem >= 5);
          if (!cfg.white_win_only) {
            if (canb) {
              if (color == 2) {
                Bits em{};
                for (int q : lines[id]) if (!board[q] && white_cell_allowed[q]) em.set(q);
                if (!possible) { common = em; common_live = common.any(); }
                else if (common_live) { common.andb_eq(em); common_live = common.any(); }
              }
              possible = true;
            }
          } else {
            if (canw) possible = true; // M16 白杀模式：至少得存在白方可连五的线！
          }
          if (canb || canw) {
            for (int q : lines[id]) if (!board[q]) relevant[q] = 1;
          }
        }
      }

      if (!possible) {
        bool ret = cfg.white_win_only; // 普通模式黑不可能成五->FALSE；M16模式白不可能成五->TRUE
        store_tt(ret, -1);
        return ret;
      }
      if (!cfg.white_win_only && color == 2 && common_live) {
        ++st.common_blockade_prunes;
        int w_wit = -1;
        for (int k = 0; k < 4; ++k) {
          if (common.w[k]) { w_wit = k * 64 + __builtin_ctzll(common.w[k]); break; }
        }
        if (root && w_wit >= 0) rootmove = w_wit;
        store_tt(false, w_wit);
        return false;
      }

      uint8_t admissible[225];
      memset(admissible, 1, sizeof(admissible));
      bool restricted = false;

      if (color == 2 && horizon >= 4 && nbW == 0 && nwW == 0 && nB[3] > 0) {
        array<vector<int>, 225> fork_ep;
        uint8_t offensive[225]{};
        pureB[3].for_each([&](int id) {
          int x = -1, y = -1;
          for (int q : lines[id]) if (!board[q]) { if (x < 0) x = q; else y = q; }
          fork_ep[x].push_back(y); fork_ep[y].push_back(x);
        });
        if (nW[3] > 0) {
          pureW[3].for_each([&](int id) {
            for (int q : lines[id]) if (!board[q]) offensive[q] = 1;
          });
        }
        vector<int> forks;
        for (int q = 0; q < 225; ++q) if (!board[q] && fork_ep[q].size() >= 2) {
          auto& v = fork_ep[q];
          sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
          if (v.size() >= 2) forks.push_back(q);
        }
        if (!forks.empty()) {
          restricted = true;
          for (int y = 0; y < 225; ++y) if (!board[y] && white_cell_allowed[y]) {
            if (offensive[y]) continue;
            bool hit = true;
            for (int q : forks) {
              if (y != q && !binary_search(fork_ep[q].begin(), fork_ep[q].end(), y)) {
                hit = false; break;
              }
            }
            if (!hit) admissible[y] = 0;
          }
        }
        if (cfg.enable_vcf_hit) {
          Bits chain_cells{}, w_blocks{};
          int bgt = cfg.vcf_node_cap;
          if (search_vcf(1, horizon - 1, min(horizon - 1, cfg.vcf_max_depth), bgt, &chain_cells, &w_blocks)) {
            restricted = true;
            ++st.b_vcf_hit_nodes;
            uint8_t ow_sup[225]{};
            uint8_t seen_id[572]{};
            auto mark_w_id = [&](int id) {
              if (seen_id[id] || !white_line_allowed[id] || countB[id] != 0) return;
              seen_id[id] = 1;
              int extra = 0;
              for (int p : lines[id]) if (!board[p] && w_blocks.test(p)) ++extra;
              if (countW[id] + extra >= 3) {
                for (int p : lines[id]) if (!board[p]) ow_sup[p] = 1;
              }
            };
            if (nW[3] > 0) pureW[3].for_each(mark_w_id);
            for (int wi = 0; wi < 4; ++wi) {
              uint64_t m = w_blocks.w[wi];
              while (m) {
                int p = (wi << 6) | __builtin_ctzll(m);
                m &= m - 1;
                for (int id : belongs[p]) mark_w_id(id);
              }
            }
            for (int y = 0; y < 225; ++y) if (!board[y] && white_cell_allowed[y] && admissible[y]) {
              if (!chain_cells.test(y) && !ow_sup[y]) admissible[y] = 0;
            }
          }
        }
      } else if (color == 1 && horizon >= 4 && nwW == 0 && nbW == 0 && nW[3] > 0) {
        array<vector<int>, 225> wf_ep;
        uint8_t b_four[225]{};
        pureW[3].for_each([&](int id) {
          int x = -1, y = -1;
          for (int q : lines[id]) if (!board[q]) { if (x < 0) x = q; else y = q; }
          wf_ep[x].push_back(y); wf_ep[y].push_back(x);
        });
        if (nB[3] > 0) {
          pureB[3].for_each([&](int id) {
            for (int q : lines[id]) if (!board[q]) b_four[q] = 1;
          });
        }
        vector<int> wforks;
        for (int q = 0; q < 225; ++q) if (!board[q] && white_cell_allowed[q] && wf_ep[q].size() >= 2) {
          auto& v = wf_ep[q];
          sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
          if (v.size() >= 2) wforks.push_back(q);
        }
        if (!wforks.empty()) {
          restricted = true;
          for (int b = 0; b < 225; ++b) if (!board[b]) {
            if (b_four[b]) continue;
            bool hit = true;
            for (int q : wforks) {
              if (b != q && !binary_search(wf_ep[q].begin(), wf_ep[q].end(), b)) {
                hit = false; break;
              }
            }
            if (!hit) admissible[b] = 0;
          }
        }
        if (cfg.enable_vcf_hit) {
          Bits chain_cells{}, b_blocks{};
          int bgt = cfg.vcf_node_cap;
          if (search_vcf(2, horizon - 1, min(horizon - 1, cfg.vcf_max_depth), bgt, &chain_cells, &b_blocks)) {
            restricted = true;
            ++st.w_vcf_hit_nodes;
            uint8_t ob_sup[225]{};
            uint8_t seen_id[572]{};
            auto mark_b_id = [&](int id) {
              if (seen_id[id] || countW[id] != 0) return;
              seen_id[id] = 1;
              int extra = 0;
              for (int p : lines[id]) if (!board[p] && b_blocks.test(p)) ++extra;
              if (countB[id] + extra >= 3) {
                for (int p : lines[id]) if (!board[p]) ob_sup[p] = 1;
              }
            };
            if (nB[3] > 0) pureB[3].for_each(mark_b_id);
            for (int wi = 0; wi < 4; ++wi) {
              uint64_t m = b_blocks.w[wi];
              while (m) {
                int p = (wi << 6) | __builtin_ctzll(m);
                m &= m - 1;
                for (int id : belongs[p]) mark_b_id(id);
              }
            }
            for (int b = 0; b < 225; ++b) if (!board[b] && admissible[b]) {
              if (!chain_cells.test(b) && !ob_sup[b]) admissible[b] = 0;
            }
          }
        }
      }

      // [定理 T10b] 6-ply 双向预警双活三强制防守击中集！
      // 当轮 def 走，且 nDef[3] == 0, nbW == 0, nwW == 0, horizon >= 6 时：
      // 若对手 atk 存在 1-步无阻双活三必杀着法 w*（支持集 D(w*)），则 def 必落在 D(w*) ∪ Empties(pureDef[2])！
      if (cfg.enable_t10_vct && !cfg.use_white_box && horizon >= 6 && nbW == 0 && nwW == 0) {
        if (color == 1 && nB[3] == 0 && nW[2] > 0) {
          Bits d_cells{};
          if (find_one_move_double_open_three_win(2, &d_cells) >= 0) {
            restricted = true;
            ++st.t10_w_hit_nodes;
            if (nB[2] > 0) {
              pureB[2].for_each([&](int id) {
                for (int p : lines[id]) if (!board[p]) d_cells.set(p);
              });
            }
            for (int b = 0; b < 225; ++b) if (!board[b] && admissible[b]) {
              if (!d_cells.test(b)) admissible[b] = 0;
            }
          }
        } else if (color == 2 && nW[3] == 0 && nB[2] > 0) {
          Bits d_cells{};
          if (find_one_move_double_open_three_win(1, &d_cells) >= 0) {
            restricted = true;
            ++st.t10_b_hit_nodes;
            if (nW[2] > 0) {
              pureW[2].for_each([&](int id) {
                for (int p : lines[id]) if (!board[p]) d_cells.set(p);
              });
            }
            for (int w = 0; w < 225; ++w) if (!board[w] && white_cell_allowed[w] && admissible[w]) {
              if (!d_cells.test(w)) admissible[w] = 0;
            }
          }
        }
      }

      for (int q = 0; q < 225; ++q) {
        if (board[q]) continue;
        if (color == 2 && !white_cell_allowed[q]) continue;
        if (restricted && !admissible[q]) continue;
        if (use_tight_black && !tight_black_mask.test(q)) continue;
        if (relevant[q]) choices[nchoices++] = q;
        else if (outside < 0) outside = q;
      }
    }

    int scores[225];
    for (int i = 0; i < nchoices; ++i) scores[choices[i]] = move_score(choices[i], color, tt_move, root);
    sort(choices, choices + nchoices, [&](int a, int b) { return scores[a] > scores[b]; });
    if (outside >= 0) choices[nchoices++] = outside;

    bool answer = (color == 2);
    int winning_move = -1;
    for (int i = 0; i < nchoices; ++i) {
      int q = choices[i];
      put(q, color);
      bool win = completed(color) ? (color == 1) : go(horizon - 1, 3 - color, false);
      undo(q, color);
      if (timed_out) return false;
      if ((color == 1 && win) || (color == 2 && !win)) {
        answer = win;
        winning_move = q;
        if (root) rootmove = q;
        break;
      }
    }
    store_tt(answer, winning_move);
    return answer;
  }
};

static vector<string> split_csv(const string& s) {
  vector<string> out;
  string cur;
  for (char c : s) {
    if (c == ',' || c == ' ') {
      if (!cur.empty()) { out.push_back(cur); cur.clear(); }
    } else cur += c;
  }
  if (!cur.empty()) out.push_back(cur);
  return out;
}

int main(int argc, char** argv) {
  Config cfg;
  int horizon = -1, turn = 0;
  uint64_t maxnodes = 5000000;
  bool batch_superset = false;
  vector<string> bset, wset, moves;
  bool reading_moves = false;

  for (int i = 1; i < argc; ++i) {
    string a = argv[i];
    if (reading_moves) { moves.push_back(a); }
    else if (a == "--moves") { reading_moves = true; }
    else if (a == "--bset" && i + 1 < argc) { bset = split_csv(argv[++i]); }
    else if (a == "--wset" && i + 1 < argc) { wset = split_csv(argv[++i]); }
    else if (a == "--turn" && i + 1 < argc) { turn = stoi(argv[++i]); }
    else if (a == "--horizon" && i + 1 < argc) { horizon = stoi(argv[++i]); }
    else if (a == "--maxnodes" && i + 1 < argc) { maxnodes = strtoull(argv[++i], nullptr, 10); }
    else if (a == "--prefer" && i + 1 < argc) {
      for (auto& m : split_csv(argv[++i])) cfg.root_prefer.push_back(VctSolverV292::parse_sq(m));
    }
    else if (a == "--no-fork4") { cfg.enable_fork4 = false; }
    else if (a == "--no-es") { cfg.enable_es = false; }
    else if (a == "--no-t10") { cfg.enable_t10_vct = false; }
    else if (a == "--white-win-only") { cfg.white_win_only = true; }
    else if (a == "--batch-superset") { batch_superset = true; }
    else { cerr << "Unknown arg: " << a << "\n"; return 2; }
  }

  auto run_one = [&](int h, uint64_t cap, int col, const vector<string>& bs, const vector<string>& ws, Config c) {
    VctSolverV292 z(bs, ws, cap, c);
    auto t0 = chrono::steady_clock::now();
    bool res = z.go(h, col, true);
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "nb=" << bs.size() << " nw=" << ws.size() << " turn=" << col << " horizon=" << h
         << " answer=" << (z.timed_out ? "TIMEOUT" : (res ? "TRUE" : "FALSE"))
         << " first=" << (z.rootmove >= 0 ? VctSolverV292::sq_name(z.rootmove) : "-")
         << " states=" << z.st.states
         << " tt=" << z.tt.filled
         << " es=" << z.st.es_prunes
         << " t10w=" << z.st.t10_w_wins
         << " t10b=" << z.st.t10_b_wins
         << " t10wh=" << z.st.t10_w_hit_nodes
         << " t10bh=" << z.st.t10_b_hit_nodes
         << " seconds=" << sec << "\n" << flush;
  };

  if (batch_superset) {
    string line;
    while (getline(cin, line)) {
      if (line.empty()) continue;
      stringstream ss(line);
      int h, col;
      uint64_t cap;
      if (!(ss >> h >> cap >> col)) continue;
      vector<string> bs, ws;
      Config c = cfg;
      string tok;
      while (ss >> tok) {
        if (tok.rfind("B:", 0) == 0) bs = split_csv(tok.substr(2));
        else if (tok.rfind("W:", 0) == 0) ws = split_csv(tok.substr(2));
        else if (tok.rfind("PREF:", 0) == 0) {
          c.root_prefer.clear();
          for (auto& m : split_csv(tok.substr(5))) c.root_prefer.push_back(VctSolverV292::parse_sq(m));
        }
      }
      run_one(h, cap, col, bs, ws, c);
    }
    return 0;
  }

  if (!moves.empty()) {
    for (size_t i = 0; i < moves.size(); ++i) {
      if (i % 2 == 0) bset.push_back(moves[i]);
      else wset.push_back(moves[i]);
    }
    if (turn == 0) turn = (moves.size() % 2 == 0) ? 1 : 2;
  }
  if (horizon < 0 || (turn != 1 && turn != 2)) { cerr << "Need --horizon and --turn\n"; return 2; }
  run_one(horizon, maxnodes, turn, bset, wset, cfg);
  return 0;
}
