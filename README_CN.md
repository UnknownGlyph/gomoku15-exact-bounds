# gomoku15-exact-bounds

[English README](./README.md) · [V295 上界报告](./docs/V295_EMPTY_BOARD_W33_REPORT.md) · [V297 双边报告](./docs/V297_BILATERAL_PROOF_REPORT.md) · [密码学时间戳证明](./timestamps/VERIFY_TIMESTAMP.md)

**15×15 无禁手自由五子棋（Freestyle Gomoku）**（黑先交替落子、首次连成 $\ge 5$ 子即胜、无禁手、手数自空棋盘起计）的双边精确手数界计算机辅助证明、Lean 4 零 `sorry` 健全性形式化库与确定性对弈引擎。

---

## 核心已证界限

记 $T^*$ 为空棋盘双方最优应对下黑方最坏保证胜手，$T^*(\mathrm{H8})$ 为黑 1 天元 `H8` 下的最坏保证胜手，$T(S)$ 为固定局面 $S$ 下的最坏保证胜手；$W_T(S)=\mathrm{FALSE}$ 表示黑方无法在总手数 $\le T$ 内从 $S$ 强制取胜。

| 研究目标 | 严格界限 | 证明规模与覆盖 | 审计与交叉核验 | 证书记录 |
| :--- | :--- | :--- | :--- | :--- |
| 空棋盘全局上界 | $T^* \le 33$ | `35/35` $D_4$ 轨（`224/224` 白 2），`63,023` 树，`26,539,508` 节点 | 零信任全树审计 `PASS`；`V155` `308/308` 一致 | [`v295_full35_w33_total_audit.json`](./audits/v295_full35_w33_total_audit.json) |
| 空棋盘 31 手前沿 | `34/35` 轨 $\le 31$ | `220/224` 白 2（`98.21%`），直止 `222/222`，浦月 `221/222`（仅余 `W4=J8`），`84,960` 树，`27,578,529` 节点 | 零信任阶段审计 `PASS`；`V155` `328/328` 一致 | [`v296_stage_w31_total_audit.json`](./audits/v296_stage_w31_total_audit.json) |
| 空棋盘全局下界 | $T^* \ge 23$ | `225/225` 黑 1，`50,175/50,175` 三手根（$W_{21}=\mathrm{FALSE}$） | 零递归全盘审计 `PASS`（`V290`） | [`V297_BILATERAL_PROOF_REPORT.md`](./docs/V297_BILATERAL_PROOF_REPORT.md) |
| 天元开局 $B_1=\mathrm{H8}$ | $T^*(\mathrm{H8}) \ge 25$ | `118/118` 镜像轨（`223/223` 黑 3，`W2=H7`），`3,147` 事实，`1,009,462,000` 状态 | 零信任审计；`V155` `16/16`；Lean 结构/M9 核验 `3,413` 节点 | [`v297_h8_w23_audit.json`](./audits/v297_h8_w23_audit.json) |
| 浦月 `P5_I7` + `W6=G9` ($W_{29}$) | $T(S) \ge 31$ | `219/219` 黑 7，`1,096` 事实，`271,767,707` 状态 | 零信任审计；`V155` `16/16`；Lean 结构/M9 核验 `1,221` 节点 | [`v297_p5_puyue_i7_w29_audit.json`](./audits/v297_p5_puyue_i7_w29_audit.json) |
| 浦月 `P5_I7` + `W6=G9` ($W_{31}$) | $T(S) \ge 33$ | `219/219` 黑 7，`6,062` 事实，`1,169,745,369` 状态（`1259.2s`） | 零信任审计；`V155` `16/16`；Lean 结构/M9 核验 `6,521` 节点 | [`v297_p5_puyue_i7_w31_audit.json`](./audits/v297_p5_puyue_i7_w31_audit.json) |

- **当前无条件严格区间**：全盘 $23 \le T^* \le 33$，天元 $25 \le T^*(\mathrm{H8}) \le 33$；不可变 `V155` 累计交叉复核 `376 / 376` 零分歧。
- **逻辑边界说明**：全局 $T^* \le 33$（由斜止 `B3=I7` 路线给出）与固定分支 $S=(\mathrm{H8,G7,I8,J8,I7,G9})$ 的 $T(S) \ge 33$ 不能直接推出 $T(S)=33$；确定 $T(S)$ 精确值需单独为 $S$ 构造上界树。空棋盘全局白方 31 手不败（$T^* \ge 33$）仍为开放问题。

---

## 可信计算基（TCB）与验证边界

[`lean4/`](./lean4) 基于 **Lean `v4.36.0`** 构建，零外部依赖、零 `sorry`、零 `native_decide`，通过 `leanchecker-paranoid`，全部定理仅依赖 `[propext, Classical.choice, Quot.sound]`：

- **内核形式化定理**：572 条五连线（`Board.lean`）、$D_4$ 群与 35 轨 224 格分解（`Symmetry.lean`）、期限博弈与无虚招 **定理 M9**（`Game.lean`）、**定理 M18-Exact** 与 **定理 T10 (`AT10`)** 完备 `WinCert`/`DefCert` 健全性（`Verifier.lean`）、真实 15×15 `decide` 证人（`Witnesses.lean`）。
- **原生验证器（`gomoku_lean_checker`）显式边界**：

| 命令（`lean4/Main.lean`） | 实际验证内容 | 明确边界（未覆盖部分） |
| :--- | :--- | :--- |
| `verify-orbits` | 35/35 $D_4$ 轨覆盖（`224/224` 格）、声明手数、2,847 个 `B_BRANCH` 结构合法性 | Git 仓库不含 ~1.1 GB 全量底层叶树（完整归档请用 `verify-win-list` 校验） |
| `verify-win-certs` / `verify-win-list` | 调用已证健全的 `Gomoku.checkWinCert` 校验全部 8 类节点（`A5/A1/AD4/AT10/A/F1/F2/F3`）；内置 `500/500` 份 `Direct_H7_G7_W31` 证书（`max_total_ply=31`，`30.5s`）；本地实测 `2,000/2,000` 份（`147,552` 树节点，`143.1s`） | 尚未对全量 `63,023` + `84,960` 份外部归档执行完整批跑 |
| `verify-def-certs` | 调用已证健全的 `Gomoku.checkDefCert` 校验显式反证树（内置 `6/6` 涵盖全部 6 类构造子含全盘 221 格 `bAll` + `m9Superset`） | 样本级显式 `DefCert` |
| `verify-v297` | 全部 3 份 `V297` 树结构（`11,155` 节点）、无重叠、手数守恒、全空位/镜像轨覆盖与 M9 超集包含关系 | `LEAF_FALSE` 博弈真值未由 `checkDefCert` 重算，依赖单源码 `V292` + `V155` 双引擎复核 |

---

## 复现与运行

```bash
python tests/verify_lean4.py                      # Lean 4 编译 + 公理审计 + paranoid + 6 大数据集校验
python engine/build_engines.py                    # 编译 3 个纯 C++17 确定性求解器到 engine/bin/
python tests/run_all_tests.py                     # 41 局全 35 轨黑 33 必胜 + 白方已证 23/31 手压测
python app/play_gomoku.py --web --port 8765       # 启动本地 Web 棋盘 UI (http://127.0.0.1:8765/)
python app/play_gomoku.py --cli --mode black33    # 终端对弈: black33 | white_p5_w31 | white_h8_w23 | white_w31
```

- **黑方引擎**：全盘 35 轨策略书（`11.1 KB`）+ 确定性 C++17 VCT 求解器，保证 $\le 33$ 手必胜（`34/35` 轨 $\le 31$ 手）。
- **白方引擎**：每步显式标明证明状态——`PROVEN_WHITE_H8_W23`（已证 23 手不败）、`PROVEN_WHITE_P5_I7_W31`（已证 31 手不败）、`LIVE_VERIFIED_W31_SAFE`（实时 `V292` 确证安全）或 `DETERMINISTIC_FRONTIER_W31`（未闭合前沿确定性防反）。
