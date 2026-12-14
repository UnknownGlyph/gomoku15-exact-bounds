// ============================================================================
// Gomoku V298 极速精确双边数学求解器 (HyperSolver)
//
// 严格保持与不可变 V155 基线及 V292 100% 数学真值等价，引入 7 项核心底层与数学突破：
//   1. 64-byte 单缓存行、450-bit 零碰撞精确全盘编码、4-way 跨查询持久化置换表 (HyperTT)；
//   2. 增量 64-bit SplitMix64 Zobrist 哈希 + 全栈扁平数组（零 std::vector 堆分配）；
//   3. 预计算 572 条五连线位掩码 `line_mask[572]`，实现 O(1) 位图交集；
//   4. [定理 T11] horizon == 3 与 horizon == 4 零递归 O(n3) 精确解析终结；
//   5. [优化 T9] 按共享空格/双空位哈希分桶的线性化 `analyze_future_forks`；
//   6. [定理 M22] 树内在线动态定理 M9 批量超集剪枝（直接由 Lean 4 零 sorry 定理
//      `theorem_M9_superset_refute` 保证 100% 数学健全，一次反证 16~24 个外围弱黑着！）；
//   7. TT Move 优先免排 + 2-slot Killer Moves + History Heuristic + 延迟选择排序。
//
// 编译：g++ -std=c++20 -O3 -march=native -flto -DNDEBUG -static gomoku_v298_hyper_solver.cpp -o gomoku_v298_hyper_solver.exe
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
  inline int first_bit() const {
    for (int i = 0; i < 4; ++i)
      if (w[i]) return (i << 6) | __builtin_ctzll(w[i]);
    return -1;
  }
  inline Bits operator|(const Bits& o) const {
    return {{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2], w[3] | o.w[3]}};
  }
  inline Bits operator&(const Bits& o) const {
    return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
  }
  inline Bits andnot(const Bits& o) const {
    return {{w[0] & ~o.w[0], w[1] & ~o.w[1], w[2] & ~o.w[2], w[3] & ~o.w[3]}};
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
  template <class Fn>
  inline void for_each(Fn&& fn) const {
    for (int i = 0; i < 4; ++i) {
      uint64_t m = w[i];
      while (m) {
        int b = __builtin_ctzll(m);
        fn((i << 6) | b);
        m &= m - 1;
      }
    }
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

// 将 225-bit occB 与 225-bit occW 无损打包为 7 个 uint64_t (56 bytes, 450 bits 精确无碰撞！)
// occB: w[0](64), w[1](64), w[2](64), w[3]低33位 -> bit 0..224
// occW: w[0](64), w[1](64), w[2](64), w[3]低33位 -> bit 225..449
struct PackedBoard {
  uint64_t p[7];

  static inline PackedBoard pack(const Bits& b, const Bits& w) {
    PackedBoard pb;
    pb.p[0] = b.w[0];
    pb.p[1] = b.w[1];
    pb.p[2] = b.w[2];
    // b.w[3] 仅低 33 位有效 (bits 192..224)，高 31 位塞入 w.w[0] 的低 31 位
    pb.p[3] = (b.w[3] & 0x1FFFFFFFFULL) | (w.w[0] << 33);
    pb.p[4] = (w.w[0] >> 31) | (w.w[1] << 33);
    pb.p[5] = (w.w[1] >> 31) | (w.w[2] << 33);
    pb.p[6] = (w.w[2] >> 31) | ((w.w[3] & 0x1FFFFFFFFULL) << 33);
    return pb;
  }

  inline bool operator==(const PackedBoard& o) const {
    return ((p[0] ^ o.p[0]) | (p[1] ^ o.p[1]) | (p[2] ^ o.p[2]) |
            (p[3] ^ o.p[3]) | (p[4] ^ o.p[4]) | (p[5] ^ o.p[5]) |
            (p[6] ^ o.p[6])) == 0;
  }
};

// 严格对齐 64 bytes（精确 1 条 CPU 缓存行！零伪共享、零哈希碰撞！含 1-byte 查询代数防陈旧钉死！）
struct alignas(64) TTEntry {
  PackedBoard key{};    // 56 bytes
  uint8_t color = 0;    // 0=空, 1=黑, 2=白
  uint8_t min_true_h = 255;
  uint8_t max_false_h = 0;
  uint8_t max_depth_seen = 0;
  uint8_t best_move = 255; // 255=无
  uint8_t gen = 0;         // 代数标签（跨查询持久共享同时优先替换陈旧条目）
  uint8_t pad[2]{};
};
static_assert(sizeof(TTEntry) == 64, "TTEntry must be exactly 1 cache line (64 bytes)");

struct HyperTT {
  static constexpr int WAYS = 4;
  struct Bucket {
    TTEntry slot[WAYS];
  };
  vector<Bucket> buckets;
  size_t mask = 0;
  size_t filled = 0;
  uint8_t cur_gen = 1;

  explicit HyperTT(int bits = 19) {
    // 2^19 桶 × 4 路 × 64B = 128 MB（2,097,152 槽，支持跨查询持久化共享！）
    size_t n = 1ULL << bits;
    buckets.resize(n);
    mask = n - 1;
  }

  void clear() {
    memset(buckets.data(), 0, buckets.size() * sizeof(Bucket));
    filled = 0;
    cur_gen = 1;
  }

  inline void next_gen() {
    ++cur_gen;
    if (cur_gen == 0) cur_gen = 1;
  }

  inline TTEntry* probe(const PackedBoard& pb, uint8_t color, uint64_t h) {
    Bucket& bk = buckets[h & mask];
    for (int i = 0; i < WAYS; ++i) {
      if (bk.slot[i].color == color && bk.slot[i].key == pb) {
        bk.slot[i].gen = cur_gen;
        return &bk.slot[i];
      }
    }
    return nullptr;
  }

  inline void store(const PackedBoard& pb, uint8_t color, uint64_t h,
                    uint8_t horizon, bool ans, int best_m) {
    Bucket& bk = buckets[h & mask];
    TTEntry* e = nullptr;
    int victim = 0;
    int best_vic_score = 1000000;
    for (int i = 0; i < WAYS; ++i) {
      if (bk.slot[i].color == color && bk.slot[i].key == pb) {
        e = &bk.slot[i];
        break;
      }
      if (bk.slot[i].color == 0) {
        e = &bk.slot[i];
        ++filled;
        e->key = pb; e->color = color;
        e->min_true_h = 255; e->max_false_h = 0; e->max_depth_seen = 0; e->best_move = 255;
        break;
      }
      // 代数优先驱逐策略：陈旧代数(gen != cur_gen)始终先于当前代数被替换，同代优先替换最浅层
      int sc = (bk.slot[i].gen == cur_gen ? 256 : 0) + (int)bk.slot[i].max_depth_seen;
      if (sc < best_vic_score) {
        best_vic_score = sc;
        victim = i;
      }
    }
    if (!e) {
      e = &bk.slot[victim];
      e->key = pb; e->color = color;
      e->min_true_h = 255; e->max_false_h = 0; e->max_depth_seen = 0; e->best_move = 255;
    }
    e->gen = cur_gen;
    if (horizon > e->max_depth_seen) e->max_depth_seen = horizon;
    if (ans) {
      if (horizon < e->min_true_h) e->min_true_h = horizon;
    } else {
      if (horizon > e->max_false_h) e->max_false_h = horizon;
    }
    if (best_m >= 0) e->best_move = (uint8_t)best_m;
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
  bool enable_t11_exact = true;     // 定理 T11/T12：horizon<=4 及白末步零递归精确解析终结
  bool enable_m9_tree = false;      // 定理 M22：默认关闭（外层几何安全超集更优；可用 --m9-tree 开启浅层孤立零协同版）
  bool white_win_only = false;
  bool use_white_box = false;
  int wx0 = 0, wy0 = 0, wx1 = 14, wy1 = 14;
  int vcf_max_depth = 15;
  int vcf_node_cap = 1500;
  int tt_bits = 19;
  vector<int> root_prefer;
};

struct Stats {
  uint64_t states = 0;
  uint64_t tt_hits = 0;
  uint64_t t11_prunes = 0;
  uint64_t m9_batches_ok = 0;
  uint64_t m9_moves_skipped = 0;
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

static inline uint64_t splitmix64(uint64_t& x) {
  uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

struct HyperSolverV298 {
  // 静态预计算几何表（紧凑常驻 L1d 缓存）
  uint8_t lines[572][5]{};
  Bits line_mask[572]{};
  int16_t belongs_id[225][20]{};
  uint8_t belongs_len[225]{};
  uint64_t zobB[225]{}, zobW[225]{}, zobColor[3]{};

  uint8_t white_line_allowed[572]{};
  uint8_t white_cell_allowed[225]{};
  Bits white_allowed_mask{};
  Bits all_225_mask{};

  // 动态棋盘状态
  uint8_t board[225]{};
  uint8_t countB[572]{}, countW[572]{};
  int nB[6]{};
  int nW[6]{};
  LineBits pureB[6]{};
  LineBits pureW[6]{};
  LineBits pureB_ge1{};
  LineBits pureW_ge1{};
  Bits occB{}, occW{}, occAll{};
  uint64_t zob = 0;
  int total_stones = 0;

  // 着法排序启发表（Killers & History）
  int killer[64][2]{};
  uint32_t history[2][225]{};

  // 持久化无碰撞精确置换表
  HyperTT tt;

  uint64_t max_states = 5000000;
  bool timed_out = false;
  int rootmove = -1;
  Config cfg;
  Stats st;

  explicit HyperSolverV298(Config c) : tt(c.tt_bits), cfg(c) {
    uint64_t seed = 0x2026121429800001ULL;
    for (int q = 0; q < 225; ++q) {
      zobB[q] = splitmix64(seed);
      zobW[q] = splitmix64(seed);
      all_225_mask.set(q);
    }
    zobColor[1] = splitmix64(seed);
    zobColor[2] = splitmix64(seed);

    for (int y = 0; y < 15; ++y) {
      for (int x = 0; x < 15; ++x) {
        int q = y * 15 + x;
        bool ok = (!cfg.use_white_box) ||
                  (x >= cfg.wx0 && x <= cfg.wx1 && y >= cfg.wy0 && y <= cfg.wy1);
        white_cell_allowed[q] = ok ? 1 : 0;
        if (ok) white_allowed_mask.set(q);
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
          Bits lm{};
          for (int k = 0; k < 5; ++k) {
            int q = 15 * (y + k * d[1]) + (x + k * d[0]);
            lines[idx][k] = (uint8_t)q;
            lm.set(q);
            belongs_id[q][belongs_len[q]++] = (int16_t)idx;
            if (!white_cell_allowed[q]) w_ok = false;
          }
          line_mask[idx] = lm;
          white_line_allowed[idx] = w_ok ? 1 : 0;
          ++idx;
        }
      }
    }
    if (idx != 572) abort();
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

  // 重置棋盘用于下一笔查询（持久化保留 HyperTT 中全部精确结果！）
  void reset_board(const vector<string>& b_stones, const vector<string>& w_stones,
                   uint64_t cap, const vector<int>& pref) {
    memset(board, 0, sizeof(board));
    memset(countB, 0, sizeof(countB));
    memset(countW, 0, sizeof(countW));
    memset(nB, 0, sizeof(nB));
    memset(nW, 0, sizeof(nW));
    nB[0] = 572;
    for (int id = 0; id < 572; ++id) if (white_line_allowed[id]) ++nW[0];
    memset(pureB, 0, sizeof(pureB));
    memset(pureW, 0, sizeof(pureW));
    pureB_ge1 = LineBits{};
    pureW_ge1 = LineBits{};
    occB = Bits{}; occW = Bits{}; occAll = Bits{};
    zob = 0;
    total_stones = 0;

    for (int d = 0; d < 64; ++d) { killer[d][0] = -1; killer[d][1] = -1; }
    // 衰减历史表避免溢出同时保留热点先验
    for (int c = 0; c < 2; ++c)
      for (int q = 0; q < 225; ++q)
        history[c][q] >>= 2;

    max_states = cap;
    timed_out = false;
    rootmove = -1;
    cfg.root_prefer = pref;
    st = Stats{};
    tt.next_gen();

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
  }

  inline void put(int q, int color) {
    board[q] = (uint8_t)color;
    occAll.set(q);
    ++total_stones;
    const int len = belongs_len[q];
    const int16_t* ids = belongs_id[q];
    if (color == 1) {
      occB.set(q);
      zob ^= zobB[q];
      for (int k = 0; k < len; ++k) {
        int id = ids[k];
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
      zob ^= zobW[q];
      for (int k = 0; k < len; ++k) {
        int id = ids[k];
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
    occAll.clear(q);
    --total_stones;
    const int len = belongs_len[q];
    const int16_t* ids = belongs_id[q];
    if (color == 1) {
      occB.clear(q);
      zob ^= zobB[q];
      for (int k = 0; k < len; ++k) {
        int id = ids[k];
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
      zob ^= zobW[q];
      for (int k = 0; k < len; ++k) {
        int id = ids[k];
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
    Bits seen{};
    int cnt = 0;
    const LineBits& lb = (color == 1) ? pureB[4] : pureW[4];
    lb.for_each([&](int id) {
      Bits em = line_mask[id].andnot(occAll);
      int q = em.first_bit();
      if (q >= 0 && !seen.test(q)) { seen.set(q); out[cnt++] = q; }
    });
    return cnt;
  }

  inline int local_immediate_after(int q, int color, int out[16]) const {
    int cnt = 0;
    const int len = belongs_len[q];
    const int16_t* ids = belongs_id[q];
    for (int k = 0; k < len; ++k) {
      int id = ids[k];
      if (color == 1) {
        if (countB[id] != 4 || countW[id] != 0) continue;
      } else {
        if (!white_line_allowed[id] || countW[id] != 4 || countB[id] != 0) continue;
      }
      Bits em = line_mask[id].andnot(occAll);
      int p = em.first_bit();
      if (p >= 0) {
        bool dup = false;
        for (int j = 0; j < cnt; ++j) if (out[j] == p) { dup = true; break; }
        if (!dup) out[cnt++] = p;
      }
    }
    return cnt;
  }

  inline bool local_has_immediate(int q, int color) const {
    const int len = belongs_len[q];
    const int16_t* ids = belongs_id[q];
    for (int k = 0; k < len; ++k) {
      int id = ids[k];
      if (color == 1) {
        if (countB[id] == 4 && countW[id] == 0) return true;
      } else {
        if (white_line_allowed[id] && countW[id] == 4 && countB[id] == 0) return true;
      }
    }
    return false;
  }

  // [定理 T11 辅助] 在无立即五连点时，O(nB[3]) 精确判断黑方是否存在 1 步双四杀招
  // 若 nwW_only >= 0，则只检查唯一必须堵白四的点 nwW_only。
  inline int find_black_double_four_move(int forced_q = -1) const {
    if (nB[3] < 2) return -1;
    if (forced_q >= 0) {
      // 检查落 forced_q 后在 belongs[forced_q] 上有多少个不同另一端的 pureB[3] 线
      int first_e = -1;
      const int len = belongs_len[forced_q];
      const int16_t* ids = belongs_id[forced_q];
      for (int k = 0; k < len; ++k) {
        int id = ids[k];
        if (countB[id] == 3 && countW[id] == 0) {
          Bits em = line_mask[id].andnot(occAll);
          em.clear(forced_q);
          int e = em.first_bit();
          if (e >= 0) {
            if (first_e < 0) first_e = e;
            else if (first_e != e) return forced_q;
          }
        }
      }
      return -1;
    }
    int16_t first_ep[225];
    memset(first_ep, -1, sizeof(first_ep));
    int found = -1;
    for (int wi = 0; wi < 9 && found < 0; ++wi) {
      uint64_t m = pureB[3].w[wi];
      while (m) {
        int id = (wi << 6) | __builtin_ctzll(m);
        m &= m - 1;
        Bits em = line_mask[id].andnot(occAll);
        int a = em.first_bit();
        em.clear(a);
        int b = em.first_bit();
        if (first_ep[a] >= 0 && first_ep[a] != b) { found = a; break; }
        if (first_ep[b] >= 0 && first_ep[b] != a) { found = b; break; }
        first_ep[a] = (int16_t)b;
        first_ep[b] = (int16_t)a;
      }
    }
    return found;
  }

  // [定理 T11 精确解析 horizon == 4, color == 2]
  // 前提：!white_win_only && !use_white_box && nwW == 0 && nbW <= 1
  // 精确返回 true(黑必胜) 或 false(白必不败)，零递归！
  inline bool solve_h4_white_exact(int nbW, int bWin0, int& w_wit) {
    if (nbW == 1) {
      w_wit = bWin0;
      put(bWin0, 2);
      // 白堵 bWin0 后进入 horizon=3, color=1：若白反造双四则白胜(FALSE)，若白单四黑必堵之
      int wW[16];
      int nw2 = local_immediate_after(bWin0, 2, wW);
      bool black_wins = false;
      if (nw2 == 0) {
        black_wins = (find_black_double_four_move(-1) >= 0);
      } else if (nw2 == 1) {
        black_wins = (find_black_double_four_move(wW[0]) >= 0);
      }
      undo(bWin0, 2);
      return black_wins;
    }
    // nbW == 0：枚举黑方所有 1 步双四叉及其击中集总交集
    if (nB[3] < 2) {
      // 黑无任何 1 步双四威胁 -> 白任意走一空位即守住 4 ply！
      w_wit = all_225_mask.andnot(occAll).first_bit();
      return false;
    }
    uint8_t ep_cnt[225]{};
    uint8_t ep_list[225][24];
    int touched[225], ntouched = 0;
    pureB[3].for_each([&](int id) {
      Bits em = line_mask[id].andnot(occAll);
      int a = em.first_bit(); em.clear(a); int b = em.first_bit();
      if (ep_cnt[a] == 0) touched[ntouched++] = a;
      if (ep_cnt[b] == 0) touched[ntouched++] = b;
      if (ep_cnt[a] < 24) ep_list[a][ep_cnt[a]++] = (uint8_t)b;
      if (ep_cnt[b] < 24) ep_list[b][ep_cnt[b]++] = (uint8_t)a;
    });
    Bits common{};
    bool has_fork = false;
    for (int i = 0; i < ntouched; ++i) {
      int u = touched[i], c = ep_cnt[u];
      if (c < 2) continue;
      for (int p = 0; p < c; ++p) {
        int e1 = ep_list[u][p];
        for (int q = p + 1; q < c; ++q) {
          int e2 = ep_list[u][q];
          if (e1 == e2) continue;
          Bits d{}; d.set(u); d.set(e1); d.set(e2);
          if (!has_fork) { common = d; has_fork = true; }
          else { common.andb_eq(d); }
        }
      }
    }
    if (!has_fork) {
      w_wit = all_225_mask.andnot(occAll).first_bit();
      return false;
    }
    // 若存在公共击中点 w，白落 w 瞬间破坏全部黑双四叉 -> 白必不败(FALSE)！
    if (common.any()) {
      w_wit = common.first_bit();
      return false;
    }
    // 否则白方唯一翻盘机会：落在某条 pureW[3] 线上反冲四，迫使黑堵唯一点 r，且黑堵 r 后无法形成双四！
    if (nW[3] > 0) {
      Bits wcands{};
      pureW[3].for_each([&](int id) { wcands.orb_eq(line_mask[id].andnot(occAll)); });
      bool saved = false;
      int save_w = -1;
      wcands.for_each([&](int w) {
        if (saved) return;
        put(w, 2);
        int wW[16];
        int nw2 = local_immediate_after(w, 2, wW);
        if (nw2 >= 2) {
          saved = true; save_w = w;
        } else if (nw2 == 1) {
          if (find_black_double_four_move(wW[0]) < 0) {
            saved = true; save_w = w;
          }
        }
        undo(w, 2);
      });
      if (saved) { w_wit = save_w; return false; }
    }
    return true;
  }

  // [定理 T10 核心原语] 零堆分配位图版无阻双四检测
  bool has_unblockable_double_four_threats(int atk, Bits* witness_cells = nullptr) const {
    const int n3 = (atk == 1) ? nB[3] : nW[3];
    if (n3 < 2) return false;
    const LineBits& lb3 = (atk == 1) ? pureB[3] : pureW[3];

    uint8_t ep_cnt[225]{};
    uint8_t ep_list[225][24];
    int touched[225], ntouched = 0;

    lb3.for_each([&](int id) {
      Bits em = line_mask[id].andnot(occAll);
      int a = em.first_bit(); em.clear(a); int b = em.first_bit();
      if (ep_cnt[a] == 0) touched[ntouched++] = a;
      if (ep_cnt[b] == 0) touched[ntouched++] = b;
      if (ep_cnt[a] < 24) ep_list[a][ep_cnt[a]++] = (uint8_t)b;
      if (ep_cnt[b] < 24) ep_list[b][ep_cnt[b]++] = (uint8_t)a;
    });

    Bits common{};
    bool has_any = false;
    Bits used_witness{};

    for (int i = 0; i < ntouched; ++i) {
      int u = touched[i];
      int c = ep_cnt[u];
      if (c < 2) continue;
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

  // [定理 T10-Fast] 必要条件数学过滤（must_hit 交集 + cur_atk3 + deg2 >= 3）+ 5字节线性扫描，提速 >5x！
  int find_one_move_double_open_three_win(int atk, Bits* witness_cells = nullptr) {
    if (cfg.use_white_box) return -1;
    const int def = 3 - atk;
    const int cur_def3 = (def == 1) ? nB[3] : nW[3];
    if (cur_def3 > 4) return -1;
    const int cur_atk2 = (atk == 1) ? nB[2] : nW[2];
    if (cur_atk2 == 0) return -1;
    const int cur_atk3 = (atk == 1) ? nB[3] : nW[3];
    // 数学定理：要形成无公共击中点的双四威胁，落 w 后至少需 >= 3 条 atk 三连线
    if (cur_atk3 + cur_atk2 < 3) return -1;

    // 若对手已有 pureDef[3] 线，落点 w 必须同时落入所有对手 3 连线的空位交集（否则落完后 cur_def3 仍 > 0 必败！）
    bool has_must = false;
    Bits must_hit{};
    if (cur_def3 > 0) {
      has_must = true;
      bool first = true;
      const LineBits& def3 = (def == 1) ? pureB[3] : pureW[3];
      for (int wi = 0; wi < 9; ++wi) {
        uint64_t m = def3.w[wi];
        while (m) {
          int id = (wi << 6) | __builtin_ctzll(m);
          m &= m - 1;
          Bits em = line_mask[id].andnot(occAll);
          if (first) { must_hit = em; first = false; }
          else { must_hit.andb_eq(em); if (!must_hit.any()) return -1; }
        }
      }
      if (!must_hit.any()) return -1;
    }

    uint8_t deg2[225]{};
    int cands[225], ncand = 0;
    const LineBits& lb2 = (atk == 1) ? pureB[2] : pureW[2];
    if (has_must) {
      // 极速分支：仅需检查 must_hit 中的极少数点（通常 1~2 个！）
      must_hit.for_each([&](int w) {
        int d = 0;
        const int len = belongs_len[w];
        const int16_t* ids = belongs_id[w];
        for (int k = 0; k < len; ++k) {
          int id = ids[k];
          if (atk == 1 ? (countB[id] == 2 && countW[id] == 0) : (countW[id] == 2 && countB[id] == 0)) ++d;
        }
        if (d > 0 && cur_atk3 + d >= 3) cands[ncand++] = w;
      });
    } else {
      for (int wi = 0; wi < 9; ++wi) {
        uint64_t m = lb2.w[wi];
        while (m) {
          int id = (wi << 6) | __builtin_ctzll(m);
          m &= m - 1;
          const uint8_t* L = lines[id];
          for (int k = 0; k < 5; ++k) {
            int q = L[k];
            if (!board[q]) {
              if (deg2[q] == 0) cands[ncand++] = q;
              ++deg2[q];
            }
          }
        }
      }
    }

    for (int i = 0; i < ncand; ++i) {
      int w = cands[i];
      if (!has_must && cur_atk3 + deg2[w] < 3) continue;
      put(w, atk);
      bool ok = false;
      if ((def == 1 ? nB[3] : nW[3]) == 0) {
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
    int cands[225], ncand = 0;
    int16_t first_ep[225];
    memset(first_ep, -1, sizeof(first_ep));

    bool instant_win = false;
    const LineBits& lb3 = (attacker == 1) ? pureB[3] : pureW[3];
    for (int wi = 0; wi < 9 && !instant_win; ++wi) {
      uint64_t m = lb3.w[wi];
      while (m) {
        int id = (wi << 6) | __builtin_ctzll(m);
        m &= m - 1;
        Bits em = line_mask[id].andnot(occAll);
        int a = em.first_bit(); em.clear(a); int b = em.first_bit();
        if (first_ep[a] >= 0 && first_ep[a] != b) {
          if (chain_cells) { chain_cells->set(a); chain_cells->set(first_ep[a]); chain_cells->set(b); }
          instant_win = true; break;
        }
        if (first_ep[b] >= 0 && first_ep[b] != a) {
          if (chain_cells) { chain_cells->set(b); chain_cells->set(first_ep[b]); chain_cells->set(a); }
          instant_win = true; break;
        }
        first_ep[a] = (int16_t)b; first_ep[b] = (int16_t)a;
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
      if (line_mask[id].test(skip_w)) continue;
      int wt = live_wts[i];
      int first_q = -1;
      const uint8_t* L = lines[id];
      for (int k = 0; k < 5; ++k) {
        int q = L[k];
        if (board[q]) continue;
        if (!white_cell_allowed[q]) return false;
        if (!active[q]) { active[q] = 1; parent[q] = q; act_list[nact++] = q; }
        cell_wt[q] += wt;
        if (first_q < 0) first_q = q;
        else unite(first_q, q);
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
      int q = act_list[i], r = find_r(q);
      if (cell_wt[q] > comp_max[r]) comp_max[r] = cell_wt[q];
    }
    for (int i = 0; i < nact; ++i) {
      int q = act_list[i];
      if (parent[q] == q && comp_phi[q] + comp_max[q] >= 32) return false;
    }
    return true;
  }

  bool es_potential_prunes(int color, int b_rem, int* witness_w = nullptr) const {
    if (cfg.white_win_only) return false;
    if (b_rem <= 0) return true;
    if (b_rem > 4) return false;
    int min_b = 5 - b_rem;
    if (!cfg.use_white_box) {
      int total_phi = 0;
      if (b_rem >= 1) total_phi += nB[4] * 16;
      if (b_rem >= 2) total_phi += nB[3] * 8;
      if (b_rem >= 3) total_phi += nB[2] * 4;
      if (b_rem >= 4) total_phi += nB[1] * 2;
      if (total_phi < 16) return true;
      if (color == 2 && total_phi < 32) {
        if (witness_w) {
          int cell_wt[225]{};
          for_each_pureB_ge(min_b, [&](int id) {
            int wt = 32 >> (5 - countB[id]);
            const uint8_t* L = lines[id];
            for (int k = 0; k < 5; ++k) if (!board[L[k]]) cell_wt[L[k]] += wt;
          });
          int best = -1, bw = -1;
          for (int q = 0; q < 225; ++q) if (!board[q] && cell_wt[q] > bw) { bw = cell_wt[q]; best = q; }
          *witness_w = best;
        }
        return true;
      }
      // [性能剖析核弹] b_rem == 4 (min_b=1) 在中局常规盘面 total_phi 动辄 150~300，
      // 实测剪枝率 0.00% 却吃掉全程序 48% CPU 周期！总势能 > 80 时跳过无谓并查集（100% 保持精确！）
      if (b_rem == 4 && total_phi > 80) return false;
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
      const uint8_t* L = lines[id];
      for (int k = 0; k < 5; ++k) {
        int q = L[k];
        if (board[q]) continue;
        if (!active[q]) { active[q] = 1; parent[q] = q; act_list[nact++] = q; }
        cell_wt[q] += wt;
        if (first_q < 0) first_q = q;
        else unite(first_q, q);
      }
      live_ids[nlive] = id; live_wts[nlive] = wt; live_rep[nlive] = first_q; ++nlive;
    });
    if (nlive == 0) return true;

    int comp_phi[225]{}, comp_max[225]{};
    for (int i = 0; i < nlive; ++i) comp_phi[find_r(live_rep[i])] += live_wts[i];
    for (int i = 0; i < nact; ++i) {
      int q = act_list[i], r = find_r(q);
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
      if (white_cell_allowed[q] && find_r(q) == bad_root && cell_wt[q] >= 6) cands[ncands++] = q;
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

  // [优化 T9] 针对 b_rem == 3 (max_miss == 2) 做按 miss 键快速分桶，彻底消除平方爆炸！
  int analyze_future_forks(int color, int b_rem, Bits& tight_black_mask, int* witness_w = nullptr) const {
    if (cfg.white_win_only) return 3;
    if (b_rem <= 1) return 0;
    int max_b_check = cfg.enable_fork4 ? 4 : 3;
    if (b_rem > max_b_check) return 3;

    // 针对 b_rem == 3 (max_miss == 2) 的极速专用路径：
    // 任意一对准备四连 (a, b) 满足 |a.miss ∪ b.miss| <= 2 仅有两种可能：
    //   (i) 至少有一个来自 pureB[3] (|miss| == 1)：此时另一个可以是 pureB[3] (任意另一条！) 或 pureB[2] (其 miss 包含该单点！)；
    //   (ii) 两个都来自 pureB[2] (|miss| == 2)：必有 a.miss == b.miss（完全相同的 2 个空格！）。
    if (b_rem == 3) {
      struct Four1 { uint8_t m0; uint8_t end; };
      struct Four2 { uint8_t m0, m1, end; uint16_t pair_key; };
      Four1 f1[1200]; int nf1 = 0;
      Four2 f2[1800]; int nf2 = 0;
      if (nB[3] > 0) {
        pureB[3].for_each([&](int id) {
          Bits em = line_mask[id].andnot(occAll);
          int a = em.first_bit(); em.clear(a); int b = em.first_bit();
          f1[nf1++] = {(uint8_t)b, (uint8_t)a};
          f1[nf1++] = {(uint8_t)a, (uint8_t)b};
        });
      }
      if (nB[2] > 0) {
        pureB[2].for_each([&](int id) {
          Bits em = line_mask[id].andnot(occAll);
          int e0 = em.first_bit(); em.clear(e0);
          int e1 = em.first_bit(); em.clear(e1);
          int e2 = em.first_bit();
          // (e0,e1,e2) 有序：e0 < e1 < e2
          f2[nf2++] = {(uint8_t)e1, (uint8_t)e2, (uint8_t)e0, (uint16_t)(e1 * 225 + e2)};
          f2[nf2++] = {(uint8_t)e0, (uint8_t)e2, (uint8_t)e1, (uint16_t)(e0 * 225 + e2)};
          f2[nf2++] = {(uint8_t)e0, (uint8_t)e1, (uint8_t)e2, (uint16_t)(e0 * 225 + e1)};
        });
      }
      bool found_any = false;
      bool found_slack = false;
      Bits white_common_destroy = white_allowed_mask.andnot(occAll);
      bool white_common_alive = (color == 2 && cfg.enable_white_fork_destroy);
      bool track_tight_black = (color == 1 && cfg.enable_black_tight_fork);
      tight_black_mask = Bits{};

      auto record_pair = [&](int u0, int u1, int endA, int endB, int need) -> bool {
        found_any = true;
        if (need < 2) found_slack = true;
        if (white_common_alive) {
          Bits d{}; d.set(u0); if (u1 >= 0) d.set(u1); d.set(endA); d.set(endB);
          white_common_destroy.andb_eq(d);
          if (!white_common_destroy.any()) return true; // early exit -> 3
        } else if (track_tight_black) {
          if (found_slack) return true;
          tight_black_mask.set(u0);
          if (u1 >= 0) tight_black_mask.set(u1);
        } else {
          return true;
        }
        return false;
      };

      // (i-a) f1 × f1
      for (int i = 0; i < nf1; ++i) {
        for (int j = i + 1; j < nf1; ++j) {
          if (f1[i].end == f1[j].end) continue;
          if (f1[i].m0 == f1[j].end || f1[j].m0 == f1[i].end) continue;
          int need = (f1[i].m0 == f1[j].m0) ? 1 : 2;
          if (record_pair(f1[i].m0, (need == 2 ? f1[j].m0 : -1), f1[i].end, f1[j].end, need))
            return 3;
        }
      }
      // (i-b) f1 × f2 (要求 f1[i].m0 ∈ {f2[j].m0, f2[j].m1}，且 end 不交叉)
      if (nf1 > 0 && nf2 > 0) {
        for (int i = 0; i < nf1; ++i) {
          uint8_t m = f1[i].m0, ea = f1[i].end;
          for (int j = 0; j < nf2; ++j) {
            if (f2[j].m0 != m && f2[j].m1 != m) continue;
            if (f2[j].end == ea || f2[j].end == m || f2[j].m0 == ea || f2[j].m1 == ea) continue;
            if (record_pair(f2[j].m0, f2[j].m1, ea, f2[j].end, 2)) return 3;
          }
        }
      }
      // (ii) f2 × f2 (仅相等 pair_key！排序后线性扫相同组！)
      if (nf2 >= 2) {
        sort(f2, f2 + nf2, [](const Four2& a, const Four2& b) { return a.pair_key < b.pair_key; });
        int i = 0;
        while (i < nf2) {
          int j = i + 1;
          while (j < nf2 && f2[j].pair_key == f2[i].pair_key) ++j;
          for (int a = i; a < j; ++a) {
            for (int b = a + 1; b < j; ++b) {
              if (f2[a].end == f2[b].end) continue;
              if (record_pair(f2[a].m0, f2[a].m1, f2[a].end, f2[b].end, 2)) return 3;
            }
          }
          i = j;
        }
      }
      if (!found_any) return 0;
      if (white_common_alive && white_common_destroy.any()) {
        if (witness_w) *witness_w = white_common_destroy.first_bit();
        return 1;
      }
      if (track_tight_black && !found_slack && tight_black_mask.any()) return 2;
      return 3;
    }

    // 通用路径（b_rem == 2 或 b_rem == 4）
    struct Four { Bits miss; int end; };
    Four cands[2900];
    int nc = 0;
    int max_miss = b_rem - 1;
    int min_b = 5 - b_rem;
    for_each_pureB_ge(min_b, [&](int id) {
      int empties[5], ne = 0;
      line_mask[id].andnot(occAll).for_each([&](int q) { empties[ne++] = q; });
      for (int i = 0; i < ne; ++i) {
        Four& f = cands[nc++];
        f.end = empties[i];
        f.miss = Bits{};
        for (int j = 0; j < ne; ++j) if (j != i) f.miss.set(empties[j]);
      }
    });

    bool found_any = false, found_slack = false;
    Bits white_common_destroy = white_allowed_mask.andnot(occAll);
    bool white_common_alive = (color == 2 && cfg.enable_white_fork_destroy);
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
      if (witness_w) *witness_w = white_common_destroy.first_bit();
      return 1;
    }
    if (track_tight_black && !found_slack && tight_black_mask.any()) return 2;
    return 3;
  }

  inline int move_score(int q, int color, int tt_move, int ply, bool root) const {
    if (q == tt_move) return 200000000;
    if (root && !cfg.root_prefer.empty()) {
      for (size_t i = 0; i < cfg.root_prefer.size(); ++i) {
        if (cfg.root_prefer[i] == q) return 100000000 - (int)i * 1000;
      }
    }
    // 无分支常量查表：sc[own][opp] = (opp==0 ? 1<<(2*own+1) : 0) + (own==0 ? 1<<(opp+1) : 0)
    static constexpr uint16_t SC[6][6] = {
      {4, 4, 8, 16, 32, 64},
      {8, 0, 0,  0,  0,  0},
      {32, 0, 0, 0,  0,  0},
      {128, 0, 0, 0, 0,  0},
      {512, 0, 0, 0, 0,  0},
      {2048, 0, 0, 0, 0, 0},
    };
    int out = 0;
    const int len = belongs_len[q];
    const int16_t* ids = belongs_id[q];
    if (color == 1) {
      for (int k = 0; k < len; ++k) { int id = ids[k]; out += SC[countB[id]][countW[id]]; }
    } else {
      for (int k = 0; k < len; ++k) { int id = ids[k]; out += SC[countW[id]][countB[id]]; }
    }
    out <<= 4;
    if (ply < 64) {
      if (q == killer[ply][0]) out += 12;
      else if (q == killer[ply][1]) out += 6;
    }
    out += (int)min<uint32_t>(history[color - 1][q] >> 8, 5U);
    return out;
  }

  // [定理 M22 核心辅助] 递归二分批量反证一组弱黑着 tail[l..r)（由 Lean 4 theorem_M9_superset_refute 100% 保证健全！）
  // 若全部反证成功（均 FALSE），返回 false；若发现某个单着导致黑胜，设 winning_move 并返回 true！
  bool refute_black_tail_m9(int horizon, int ply, const int* tail, int n, int& winning_move) {
    // 只有剩余足够多空位且批大小 >= 6 时启用 M9 打包（每批最多附加 16 子，确保盘面远未填满，满足 Lean 4 无虚招单调性前提！）
    if (n < 6 || total_stones + 24 + horizon + 4 >= 225) {
      for (int i = 0; i < n; ++i) {
        int q = tail[i];
        put(q, 1);
        bool win = completed(1) ? true : go(horizon - 1, 2, ply + 1, false);
        undo(q, 1);
        if (timed_out) return false;
        if (win) { winning_move = q; return true; }
      }
      return false;
    }

    // 贪心构造零协同安全超集批次（每次最多装 12 个弱黑子）：
    // 关键优化：加入 q 时要求不产生任何新黑 5/4 连，且不产生任何新的 pureB[3] 活三威胁！
    // 这样避免多个近邻黑子拼出虚假协同攻势导致白方防守搜索树膨胀！
    int pos = 0;
    const int base_nB3 = nB[3];
    while (pos < n) {
      int batch[16], nb = 0;
      int leftovers[16], nl = 0;
      int limit = min(n, pos + 12);
      for (int i = pos; i < limit; ++i) {
        int q = tail[i];
        put(q, 1);
        if (nB[5] == 0 && nB[4] == 0 && nB[3] == base_nB3) {
          batch[nb++] = q;
        } else {
          undo(q, 1);
          leftovers[nl++] = q;
        }
      }

      bool batch_refuted = false;
      if (nb >= 3) {
        // 一次性对 B ∪ batch 调用白方防守：若返回 FALSE，则整批 nb 个黑着全部被定理 M9 严证 FALSE！
        bool super_win = go(horizon - 1, 2, ply + 1, false);
        if (!timed_out && !super_win) {
          batch_refuted = true;
          ++st.m9_batches_ok;
          st.m9_moves_skipped += (uint64_t)(nb - 1);
        }
      }
      // 必须先还原全部超集黑子
      for (int k = nb - 1; k >= 0; --k) undo(batch[k], 1);
      if (timed_out) return false;

      if (!batch_refuted && nb > 0) {
        if (nb >= 8) {
          int mid = nb / 2;
          if (refute_black_tail_m9(horizon, ply, batch, mid, winning_move)) return true;
          if (timed_out) return false;
          if (refute_black_tail_m9(horizon, ply, batch + mid, nb - mid, winning_move)) return true;
          if (timed_out) return false;
        } else {
          for (int k = 0; k < nb; ++k) {
            int q = batch[k];
            put(q, 1);
            bool win = completed(1) ? true : go(horizon - 1, 2, ply + 1, false);
            undo(q, 1);
            if (timed_out) return false;
            if (win) { winning_move = q; return true; }
          }
        }
      }

      // 处理本批中因可能造四/五而未纳入超集的 leftovers（逐一精查）
      for (int k = 0; k < nl; ++k) {
        int q = leftovers[k];
        put(q, 1);
        bool win = completed(1) ? true : go(horizon - 1, 2, ply + 1, false);
        undo(q, 1);
        if (timed_out) return false;
        if (win) { winning_move = q; return true; }
      }
      pos = limit;
    }
    return false;
  }

  bool go(int horizon, int color, int ply = 0, bool root = false) {
    if (++st.states > max_states) { timed_out = true; return false; }
    // [定理 T12] 普通模式下若末步归白方（黑先偶数 ply 或白先奇数 ply），末步白方无法助黑连五 -> 严格减 1 ply！
    if (!cfg.white_win_only && horizon > 0 && ((horizon & 1) == (color == 2 ? 1 : 0))) {
      --horizon;
    }
    if (horizon <= 0) return cfg.white_win_only;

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
      return cfg.white_win_only;
    }

    // [定理 T11] horizon == 3 与 horizon == 4 O(n3) 零递归精确解析终结！
    if (cfg.enable_t11_exact && !cfg.white_win_only && !cfg.use_white_box && horizon <= 4) {
      ++st.t11_prunes;
      if (horizon == 3) {
        if (color == 2) {
          if (root) rootmove = (nbW == 1) ? bWins[0] : all_225_mask.andnot(occAll).first_bit();
          return false;
        } else {
          int bm = find_black_double_four_move(nwW == 1 ? wWins[0] : -1);
          if (bm >= 0) { if (root) rootmove = bm; return true; }
          return false;
        }
      } else { // horizon == 4
        if (color == 1) {
          int bm = find_black_double_four_move(nwW == 1 ? wWins[0] : -1);
          if (bm >= 0) { if (root) rootmove = bm; return true; }
          return false;
        } else {
          int w_wit = -1;
          bool ans = solve_h4_white_exact(nbW, nbW == 1 ? bWins[0] : -1, w_wit);
          if (!ans && root && w_wit >= 0) rootmove = w_wit;
          return ans;
        }
      }
    }

    const uint64_t hkey = zob ^ zobColor[color];
    const PackedBoard pb = PackedBoard::pack(occB, occW);
    int tt_move = -1;
    if (TTEntry* e = tt.probe(pb, (uint8_t)color, hkey)) {
      if (!cfg.white_win_only) {
        if (horizon >= e->min_true_h) {
          ++st.tt_hits;
          if (root && e->best_move < 225) rootmove = e->best_move;
          return true;
        }
        if (horizon <= e->max_false_h) {
          ++st.tt_hits;
          if (root && e->best_move < 225) rootmove = e->best_move;
          return false;
        }
      } else {
        if (horizon >= e->min_true_h) {
          ++st.tt_hits;
          if (root && e->best_move < 225) rootmove = e->best_move;
          return false;
        }
        if (horizon <= e->max_false_h) {
          ++st.tt_hits;
          if (root && e->best_move < 225) rootmove = e->best_move;
          return true;
        }
      }
      if (e->best_move < 225) tt_move = e->best_move;
    }

    auto store_tt = [&](bool ans, int best_m) {
      if (!cfg.white_win_only) {
        tt.store(pb, (uint8_t)color, hkey, (uint8_t)horizon, ans, best_m);
      } else {
        tt.store(pb, (uint8_t)color, hkey, (uint8_t)horizon, !ans, best_m);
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

    // [定理 T10a] 5-ply 双向无阻双活三即时必杀截断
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

    // 快速路径：先直接尝试合法的 TT best_move（若非强制单解且无限制），命中即零候选生成瞬间返回！
    if (tt_move >= 0 && !board[tt_move] && (color == 1 || white_cell_allowed[tt_move]) &&
        !(color == 1 && nwW == 1 && tt_move != wWins[0]) &&
        !(color == 2 && nbW == 1 && tt_move != bWins[0])) {
      put(tt_move, color);
      bool win = completed(color) ? (color == 1) : go(horizon - 1, 3 - color, ply + 1, false);
      undo(tt_move, color);
      if (timed_out) return false;
      if ((color == 1 && win) || (color == 2 && !win)) {
        if (root) rootmove = tt_move;
        store_tt(win, tt_move);
        return win;
      }
    }

    int choices[225];
    int nchoices = 0;
    int outside = -1;
    bool restricted = false;

    if (color == 1 && nwW == 1) {
      if (wWins[0] != tt_move) choices[nchoices++] = wWins[0];
    } else if (color == 2 && nbW == 1) {
      if (bWins[0] != tt_move) choices[nchoices++] = bWins[0];
    } else {
      Bits relevant{};
      Bits common{};
      bool possible = false;
      bool common_live = false;

      if (!cfg.white_win_only && b_rem <= 4 && w_rem <= 4) {
        int min_b = 5 - b_rem;
        for_each_pureB_ge(min_b, [&](int id) {
          Bits em = line_mask[id].andnot(occAll);
          if (color == 2) {
            Bits wem = cfg.use_white_box ? (em & white_allowed_mask) : em;
            if (!possible) { common = wem; common_live = common.any(); }
            else if (common_live) { common.andb_eq(wem); common_live = common.any(); }
          }
          possible = true;
          relevant.orb_eq(em);
        });
        if (possible) {
          int min_w = 5 - w_rem;
          for (int k = min_w; k <= 4; ++k) {
            if (nW[k] > 0) pureW[k].for_each([&](int id) {
              relevant.orb_eq(line_mask[id].andnot(occAll));
            });
          }
        }
      } else {
        const Bits empty_all = all_225_mask.andnot(occAll);
        for (int id = 0; id < 572; ++id) {
          int b = countB[id], w = countW[id];
          if (b && w) continue; // 死线 O(1) 直接跳过！
          bool canb = (w == 0 && b + b_rem >= 5);
          bool canw = (white_line_allowed[id] && b == 0 && w + w_rem >= 5);
          if (!canb && !canw) continue;
          if (!cfg.white_win_only) {
            if (canb) {
              if (color == 2) {
                if (!possible) {
                  Bits em = line_mask[id].andnot(occAll);
                  common = cfg.use_white_box ? (em & white_allowed_mask) : em;
                  common_live = common.any();
                } else if (common_live) {
                  Bits em = line_mask[id].andnot(occAll);
                  common.andb_eq(cfg.use_white_box ? (em & white_allowed_mask) : em);
                  common_live = common.any();
                }
              }
              possible = true;
            }
          } else {
            if (canw) possible = true;
          }
          relevant.orb_eq(line_mask[id].andnot(occAll));
          if (possible && !common_live && relevant == empty_all) break;
        }
      }

      if (!possible) {
        bool ret = cfg.white_win_only;
        store_tt(ret, -1);
        return ret;
      }
      if (!cfg.white_win_only && color == 2 && common_live) {
        ++st.common_blockade_prunes;
        int w_wit = common.first_bit();
        if (root && w_wit >= 0) rootmove = w_wit;
        store_tt(false, w_wit);
        return false;
      }

      Bits admissible = (color == 2 ? white_allowed_mask : all_225_mask).andnot(occAll);

      // 零堆分配全栈版 F2 双四叉强制防守 + VCF 击中集
      if (color == 2 && horizon >= 4 && nbW == 0 && nwW == 0 && nB[3] > 0) {
        uint8_t ep_cnt[225]{};
        uint8_t ep_list[225][24];
        int touched[225], ntouched = 0;
        pureB[3].for_each([&](int id) {
          Bits em = line_mask[id].andnot(occAll);
          int x = em.first_bit(); em.clear(x); int y = em.first_bit();
          if (ep_cnt[x] == 0) touched[ntouched++] = x;
          if (ep_cnt[y] == 0) touched[ntouched++] = y;
          if (ep_cnt[x] < 24) ep_list[x][ep_cnt[x]++] = (uint8_t)y;
          if (ep_cnt[y] < 24) ep_list[y][ep_cnt[y]++] = (uint8_t)x;
        });
        Bits hit_all = admissible;
        bool any_fork = false;
        for (int i = 0; i < ntouched; ++i) {
          int u = touched[i], c = ep_cnt[u];
          if (c < 2) continue;
          // 去重端点
          Bits fmask{}; fmask.set(u);
          int uniq = 0;
          for (int k = 0; k < c; ++k) {
            int e = ep_list[u][k];
            if (!fmask.test(e)) { fmask.set(e); ++uniq; }
          }
          if (uniq >= 2) {
            any_fork = true;
            hit_all.andb_eq(fmask);
          }
        }
        if (any_fork) {
          restricted = true;
          Bits offensive{};
          if (nW[3] > 0) pureW[3].for_each([&](int id) { offensive.orb_eq(line_mask[id].andnot(occAll)); });
          admissible.andb_eq(hit_all | offensive);
        }
        if (cfg.enable_vcf_hit) {
          Bits chain_cells{}, w_blocks{};
          int bgt = cfg.vcf_node_cap;
          if (search_vcf(1, horizon - 1, min(horizon - 1, cfg.vcf_max_depth), bgt, &chain_cells, &w_blocks)) {
            restricted = true;
            ++st.b_vcf_hit_nodes;
            Bits ow_sup{};
            uint8_t seen_id[572]{};
            auto mark_w_id = [&](int id) {
              if (seen_id[id] || !white_line_allowed[id] || countB[id] != 0) return;
              seen_id[id] = 1;
              Bits em = line_mask[id].andnot(occAll);
              int extra = (em & w_blocks).popcount();
              if (countW[id] + extra >= 3) ow_sup.orb_eq(em);
            };
            if (nW[3] > 0) pureW[3].for_each(mark_w_id);
            w_blocks.for_each([&](int p) {
              int len = belongs_len[p];
              for (int k = 0; k < len; ++k) mark_w_id(belongs_id[p][k]);
            });
            admissible.andb_eq(chain_cells | ow_sup);
          }
        }
      } else if (color == 1 && horizon >= 4 && nwW == 0 && nbW == 0 && nW[3] > 0) {
        uint8_t ep_cnt[225]{};
        uint8_t ep_list[225][24];
        int touched[225], ntouched = 0;
        pureW[3].for_each([&](int id) {
          Bits em = line_mask[id].andnot(occAll);
          int x = em.first_bit(); em.clear(x); int y = em.first_bit();
          if (ep_cnt[x] == 0) touched[ntouched++] = x;
          if (ep_cnt[y] == 0) touched[ntouched++] = y;
          if (ep_cnt[x] < 24) ep_list[x][ep_cnt[x]++] = (uint8_t)y;
          if (ep_cnt[y] < 24) ep_list[y][ep_cnt[y]++] = (uint8_t)x;
        });
        Bits hit_all = admissible;
        bool any_fork = false;
        for (int i = 0; i < ntouched; ++i) {
          int u = touched[i], c = ep_cnt[u];
          if (c < 2 || !white_cell_allowed[u]) continue;
          Bits fmask{}; fmask.set(u);
          int uniq = 0;
          for (int k = 0; k < c; ++k) {
            int e = ep_list[u][k];
            if (!fmask.test(e)) { fmask.set(e); ++uniq; }
          }
          if (uniq >= 2) {
            any_fork = true;
            hit_all.andb_eq(fmask);
          }
        }
        if (any_fork) {
          restricted = true;
          Bits b_four{};
          if (nB[3] > 0) pureB[3].for_each([&](int id) { b_four.orb_eq(line_mask[id].andnot(occAll)); });
          admissible.andb_eq(hit_all | b_four);
        }
        if (cfg.enable_vcf_hit) {
          Bits chain_cells{}, b_blocks{};
          int bgt = cfg.vcf_node_cap;
          if (search_vcf(2, horizon - 1, min(horizon - 1, cfg.vcf_max_depth), bgt, &chain_cells, &b_blocks)) {
            restricted = true;
            ++st.w_vcf_hit_nodes;
            Bits ob_sup{};
            uint8_t seen_id[572]{};
            auto mark_b_id = [&](int id) {
              if (seen_id[id] || countW[id] != 0) return;
              seen_id[id] = 1;
              Bits em = line_mask[id].andnot(occAll);
              int extra = (em & b_blocks).popcount();
              if (countB[id] + extra >= 3) ob_sup.orb_eq(em);
            };
            if (nB[3] > 0) pureB[3].for_each(mark_b_id);
            b_blocks.for_each([&](int p) {
              int len = belongs_len[p];
              for (int k = 0; k < len; ++k) mark_b_id(belongs_id[p][k]);
            });
            admissible.andb_eq(chain_cells | ob_sup);
          }
        }
      }

      // [定理 T10b] 6-ply 双向预警双活三强制防守击中集
      if (cfg.enable_t10_vct && !cfg.use_white_box && horizon >= 6 && nbW == 0 && nwW == 0) {
        if (color == 1 && nB[3] == 0 && nW[2] > 0) {
          Bits d_cells{};
          if (find_one_move_double_open_three_win(2, &d_cells) >= 0) {
            restricted = true;
            ++st.t10_w_hit_nodes;
            if (nB[2] > 0) pureB[2].for_each([&](int id) { d_cells.orb_eq(line_mask[id].andnot(occAll)); });
            admissible.andb_eq(d_cells);
          }
        } else if (color == 2 && nW[3] == 0 && nB[2] > 0) {
          Bits d_cells{};
          if (find_one_move_double_open_three_win(1, &d_cells) >= 0) {
            restricted = true;
            ++st.t10_b_hit_nodes;
            if (nW[2] > 0) pureW[2].for_each([&](int id) { d_cells.orb_eq(line_mask[id].andnot(occAll)); });
            admissible.andb_eq(d_cells);
          }
        }
      }

      if (use_tight_black) admissible.andb_eq(tight_black_mask);
      if (tt_move >= 0) admissible.clear(tt_move);

      Bits rel_adm = admissible & relevant;
      rel_adm.for_each([&](int q) { choices[nchoices++] = q; });
      Bits out_adm = admissible.andnot(relevant);
      outside = out_adm.first_bit();
    }

    int scores[225];
    for (int i = 0; i < nchoices; ++i) {
      scores[i] = move_score(choices[i], color, tt_move, ply, root);
    }

    bool answer = (color == 2);
    int winning_move = -1;

    // 决定是否在本层启用 [定理 M22] 树内动态 M9 批量超集剪枝：
    // 仅在普通模式黑方非受限且候选较多的深节点 (horizon >= 7, nchoices >= 20) 触发！
    const bool use_m9_here =
        (cfg.enable_m9_tree && !cfg.white_win_only && !cfg.use_white_box &&
         color == 1 && horizon >= 7 && nbW == 0 && nwW == 0 &&
         !restricted && !use_tight_black && nchoices >= 20);
    const int head_limit = use_m9_here ? 14 : nchoices;

    // 延迟选择排序遍历前 head_limit 个高分着法（绝大多数 cut-node 在前 1~3 着即截断！）
    for (int i = 0; i < head_limit; ++i) {
      int best_idx = i;
      int best_sc = scores[i];
      for (int j = i + 1; j < nchoices; ++j) {
        if (scores[j] > best_sc) { best_sc = scores[j]; best_idx = j; }
      }
      if (best_idx != i) {
        swap(choices[i], choices[best_idx]);
        swap(scores[i], scores[best_idx]);
      }
      int q = choices[i];
      put(q, color);
      bool win = completed(color) ? (color == 1) : go(horizon - 1, 3 - color, ply + 1, false);
      undo(q, color);
      if (timed_out) return false;
      if ((color == 1 && win) || (color == 2 && !win)) {
        answer = win;
        winning_move = q;
        if (root) rootmove = q;
        if (ply < 64 && killer[ply][0] != q) {
          killer[ply][1] = killer[ply][0];
          killer[ply][0] = q;
        }
        history[color - 1][q] += (uint32_t)(horizon * horizon);
        store_tt(answer, winning_move);
        return answer;
      }
    }

    if (use_m9_here) {
      // 把剩余弱黑着（含 outside）一起交给定理 M22 批量超集反证！
      int tail_buf[225], nt = 0;
      for (int i = head_limit; i < nchoices; ++i) tail_buf[nt++] = choices[i];
      if (outside >= 0) tail_buf[nt++] = outside;
      if (refute_black_tail_m9(horizon, ply, tail_buf, nt, winning_move)) {
        answer = true;
        if (root) rootmove = winning_move;
      }
      if (timed_out) return false;
    } else if (outside >= 0) {
      put(outside, color);
      bool win = completed(color) ? (color == 1) : go(horizon - 1, 3 - color, ply + 1, false);
      undo(outside, color);
      if (timed_out) return false;
      if ((color == 1 && win) || (color == 2 && !win)) {
        answer = win;
        winning_move = outside;
        if (root) rootmove = outside;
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
  ios::sync_with_stdio(false);
  cin.tie(nullptr);

  Config cfg;
  int horizon = -1, turn = 0;
  uint64_t maxnodes = 5000000;
  bool batch_superset = false;
  bool clear_tt_each = false;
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
    else if (a == "--tt-bits" && i + 1 < argc) { cfg.tt_bits = stoi(argv[++i]); }
    else if (a == "--prefer" && i + 1 < argc) {
      for (auto& m : split_csv(argv[++i])) cfg.root_prefer.push_back(HyperSolverV298::parse_sq(m));
    }
    else if (a == "--no-fork4") { cfg.enable_fork4 = false; }
    else if (a == "--no-es") { cfg.enable_es = false; }
    else if (a == "--no-t10") { cfg.enable_t10_vct = false; }
    else if (a == "--no-t11") { cfg.enable_t11_exact = false; }
    else if (a == "--m9-tree") { cfg.enable_m9_tree = true; }
    else if (a == "--no-m9-tree") { cfg.enable_m9_tree = false; }
    else if (a == "--clear-tt-each") { clear_tt_each = true; }
    else if (a == "--white-win-only") { cfg.white_win_only = true; }
    else if (a == "--batch-superset") { batch_superset = true; }
    else { cerr << "Unknown arg: " << a << "\n"; return 2; }
  }

  HyperSolverV298 solver(cfg);

  auto run_one = [&](int h, uint64_t cap, int col, const vector<string>& bs, const vector<string>& ws,
                     const vector<int>& pref) {
    if (clear_tt_each) solver.tt.clear();
    solver.reset_board(bs, ws, cap, pref);
    auto t0 = chrono::steady_clock::now();
    bool res = solver.go(h, col, 0, true);
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "nb=" << bs.size() << " nw=" << ws.size() << " turn=" << col << " horizon=" << h
         << " answer=" << (solver.timed_out ? "TIMEOUT" : (res ? "TRUE" : "FALSE"))
         << " first=" << (solver.rootmove >= 0 ? HyperSolverV298::sq_name(solver.rootmove) : "-")
         << " states=" << solver.st.states
         << " tt=" << solver.tt.filled
         << " tthit=" << solver.st.tt_hits
         << " es=" << solver.st.es_prunes
         << " t11=" << solver.st.t11_prunes
         << " m9b=" << solver.st.m9_batches_ok
         << " m9sk=" << solver.st.m9_moves_skipped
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
      vector<int> pref = cfg.root_prefer;
      string tok;
      while (ss >> tok) {
        if (tok.rfind("B:", 0) == 0) bs = split_csv(tok.substr(2));
        else if (tok.rfind("W:", 0) == 0) ws = split_csv(tok.substr(2));
        else if (tok.rfind("PREF:", 0) == 0) {
          pref.clear();
          for (auto& m : split_csv(tok.substr(5))) pref.push_back(HyperSolverV298::parse_sq(m));
        }
      }
      run_one(h, cap, col, bs, ws, pref);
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
  run_one(horizon, maxnodes, turn, bset, wset, cfg.root_prefer);
  return 0;
}
