# gomoku15-exact-bounds

[English README](./README.md) · [V298 天元 $T^*(\mathrm{H8}) \ge 29$ 报告](./docs/V298_H8_T27_AND_T29_LOWER_BOUND_REPORT.md) · [V298 浦月 $T(\mathrm{H8,G7,I8})\ge 33$ 与上界压低报告](./docs/V298_PUYUE_W33_AND_UPPER_TIGHTENING_REPORT.md) · [V298 全局 $T^* \ge 25$ 报告](./docs/V298_GLOBAL_W25_LOWER_BOUND_REPORT.md) · [端到端 Lean 4 认证报告](./docs/E2E_LEAN4_CERTIFICATION_REPORT.md) · [V295 上界报告](./docs/V295_EMPTY_BOARD_W33_REPORT.md) · [V297 双边报告](./docs/V297_BILATERAL_PROOF_REPORT.md) · [密码学时间戳证明](./timestamps/VERIFY_TIMESTAMP.md)

**15×15 无禁手自由五子棋（Freestyle Gomoku）**（黑先交替落子、首次连成 $\ge 5$ 子即胜、无禁手、手数自空棋盘起计）的双边精确手数界计算机辅助证明、Lean 4 零 `sorry` 健全性形式化库与确定性对弈引擎。

---

## 核心已证界限

记 $T^*$ 为空棋盘双方最优应对下黑方最坏保证胜手，$T^*(\mathrm{H8})$ 为黑 1 天元 `H8` 下的最坏保证胜手，$T(S)$ 为固定局面 $S$ 下的最坏保证胜手；$W_T(S)=\mathrm{FALSE}$ 表示黑方无法在总手数 $\le T$ 内从 $S$ 强制取胜。

| 研究目标 | 严格界限 | 证明规模与覆盖 | 审计与交叉核验 | 证书记录 |
| :--- | :--- | :--- | :--- | :--- |
| 空棋盘全局上界（Lean 4 端到端认证，**`V298` 压低**） | $T^* \le 33$（**`30/35` $\le 25$**、**`33/35` $\le 29$**） | `35/35` $D_4$ 轨（`224/224` 白 2）：**`17/35` $\le 23$ (`51.79%`)**、**`30/35` $\le 25$ (`87.50%`)**、**`32/35` $\le 27$ (`92.86%`)**、**`33/35` $\le 29$ (`96.43%`)**、`34/35` $\le 31$ (`98.21%`)；基线 `91,328` 树（`1,770 万` 节点）+ **新增 9 条 2–5 环压缩轨**（`33,763` 树、`6,643,375` 节点） | **Lean 4 端到端全叶认证 `PASS`**（`fastCheckFull35Orbits_sound` + 9 轨 `fastCheckMacroCert_sound`） | [`e2e_full35_lean4_audit.json`](./audits/e2e_full35_lean4_audit.json) · [`v298_upper_tightening_lean4_e2e_audit.json`](./audits/v298_upper_tightening_lean4_e2e_audit.json) |
| 空棋盘历史参考归档（V295 / V296） | $T^* \le 33$ / `34/35` $\le 31$ | `V295` `63,023` 树（`26,539,508` 节点）；`V296` 直止 `222/222`、浦月 `221/222`（仅余 `W4=J8`），`84,960` 树（`27,578,529` 节点） | 零信任审计 `PASS`；`V155` `308/308` & `328/328` 一致 | [`v295_full35_w33_total_audit.json`](./audits/v295_full35_w33_total_audit.json) |
| 空棋盘全局下界（`V298`） | **$T^* \ge 25$** | **`36/36`** $D_4$ 轨（**`225/225`** 黑 1，`32` 树 + `H8`），`109,312` 条 `FALSE` 事实，**`277.84 亿`** 状态（7945HX 实测 `321 万 st/s`） | 零信任审计 `PASS`；`V292` **`150/150`** & `V155` **`81/81`** 零分歧；Lean 4 `verify-global-w23`（`2.17s`，`122,265` 节点） | [`v298_global_w23_audit.json`](./audits/v298_global_w23_audit.json) |
| 浦月 3-ply 开局 `(H8, G7, I8)`（**新突破 `V298`**） | **$T(\mathrm{H8, G7, I8}) \ge 33$** | `W4=J8` 下全盘 **`221/221`** 合法黑 5（`95` 树 + `I7` 定理 B），`112,244` 条 `FALSE` 事实，**`170.13 亿`** 状态 | 零信任审计 `PASS`；`V292` **`95/95`** & `V155` **`33/33`** 零分歧；Lean 4 `verify-puyue-w31`（`141,054` 节点、`31,407` M9） | [`v298_puyue_all_b5_w31_audit.json`](./audits/v298_puyue_all_b5_w31_audit.json) |
| 天元开局 $B_1=\mathrm{H8}$（**新突破 `V298`**） | **$T^*(\mathrm{H8}) \ge 29$**（$W_{27}=\mathrm{FALSE}$；同步归档 $W_{25}$） | 斜止 `W2=G7`，**`118/118`** `MIRROR_D` 轨（**`223/223`** 合法黑 3）：`W27` 共 `60` 树、`23,969` 条事实、**`100.71 亿`** 状态（`2h 02m`）；`W25` 共 `58` 树、`5,906` 条事实、`23.21 亿` 状态（`45.2m`） | 零信任审计 `PASS`；`V292` **`60/60`** & **`58/58`**、`V155` **`8/8`** & **`11/11`** 零分歧；Lean 4 `verify-h8-slant-lower`（`29,751` & `8,393` 节点） | [`v298_h8_w27_audit.json`](./audits/v298_h8_w27_audit.json) · [`v298_h8_w25_audit.json`](./audits/v298_h8_w25_audit.json) |
| 天元开局 $B_1=\mathrm{H8}$（`V297` 基线） | $T^*(\mathrm{H8}) \ge 25$ | `118/118` 镜像轨（`223/223` 黑 3，`W2=H7`），`3,147` 事实，`1,009,462,000` 状态 | 零信任审计；`V155` `16/16`；Lean 结构/M9 核验 `3,413` 节点 | [`v297_h8_w23_audit.json`](./audits/v297_h8_w23_audit.json) |
| 浦月 `P5_I7` + `W6=G9` ($W_{29}$ / $W_{31}$) | $T(S) \ge 31$ / $T(S) \ge 33$ | `219/219` 黑 7，`1,096` / `6,062` 事实，`2.72 亿` / `11.70 亿` 状态 | 零信任审计；`V155` 各 `16/16`；Lean 结构/M9 核验 `1,221` / `6,521` 节点 | [`v297_p5_puyue_i7_w31_audit.json`](./audits/v297_p5_puyue_i7_w31_audit.json) |

- **当前无条件严格区间**：全盘 **$25 \le T^* \le 33$**（其中 `30/35` 轨 = `87.50%` 的白 2 格已严格压低至 $\le 25$ 手与全局下界接轨）、天元 **$29 \le T^*(\mathrm{H8}) \le 33$**（精确值仅余 `{29, 31, 33}` 三个奇数！）、经典浦月 3-ply 开局 **$T(\mathrm{H8, G7, I8}) \ge 33$**（彻底排除浦月全部 `221/221` 黑 5 存在 31 手必胜解）；不可变 `V155` 累计交叉复核 **`509 / 509`** 零分歧（叠加独立 `V292` **`363 / 363`** 零分歧）。
- **逻辑边界说明**：全局 $T^* \le 33$（由斜止 `B3=I7` 路线给出）与 3-ply 浦月 $T(\mathrm{H8,G7,I8}) \ge 33$ 不能直接推出 $T(\mathrm{H8,G7,I8})=33$；确定浦月分支精确值需单独在 `(H8,G7,I8)` 下构造上界树。空棋盘全局白方 31 手不败（$T^* \ge 33$）仍为开放问题。

---

## 可信计算基（TCB）与验证边界

[`lean4/`](./lean4) 基于 **Lean `v4.36.0`** 构建，零外部依赖、零 `sorry`、零 `native_decide`，通过 `leanchecker-paranoid`，全部定理仅依赖 `[propext, Classical.choice, Quot.sound]`：

- **内核形式化定理（17 条主定理）**：572 条五连线（`Board.lean`）、$D_4$ 群与 35 轨 224 格分解（`Symmetry.lean`）、期限博弈与无虚招 **定理 M9**（`Game.lean`）、**定理 M18-Exact** 与 **定理 T10 (`AT10`)** 完备 `WinCert`/`DefCert` 健全性（`Verifier.lean`）、4×`UInt64` 位棋盘高速等价验证与端到端宏证书定理 `fastCheckFull35Orbits_sound`（`FastVerifier.lean`，提速 `48.7×`）、真实 15×15 `decide` 证人（`Witnesses.lean`）。
- **原生验证器（`gomoku_lean_checker`）显式边界**：

| 命令（`lean4/Main.lean`） | 实际验证内容 | 明确边界（剩余 TCB） |
| :--- | :--- | :--- |
| `verify-full35-e2e` / `verify-orbit-e2e` | **全盘 35/35 轨端到端认证**：覆盖 `224/224` 白 2（`34/35` $\le 31$、外四圈 $\le 27$），逐节点调用已证健全的 `fastCheckWinCert` 与 `m18SensBB` 验通 `91,328` 份树、`17,699,833` 节点、`3,231` M18 门控（`605,409` 免疫格 + `91,293` 敏感格）与 `3,196` `B_BRANCH`（单核 `375.51s`） | Lean 4 编译器/运行时 + `Main.lean` JSON 解析与流式 I/O 驱动（全量证书打包为独立 Zenodo 归档） |
| `verify-orbits` | 35/35 $D_4$ 轨覆盖（`224/224` 格）、声明手数、3,327 个 `B_BRANCH` 骨架合法性 | 仅核验 `14.7 KB` 内置策略骨架；全量叶树认证请用 `verify-full35-e2e` |
| `verify-win-certs` / `verify-win-list` | 调用已证健全的 `Gomoku.fastCheckWinCert` 校验全部 8 类节点；内置 `500/500` 份样本（`32,647` 节点，`0.85s`） | 样本/外部目录批跑模式 |
| `verify-def-certs` | 调用已证健全的 `Gomoku.checkDefCert` 校验显式反证树（内置 `6/6` 涵盖全部 6 类构造子含全盘 221 格 `bAll` + `m9Superset`） | 样本级显式 `DefCert` |
| `verify-v297` | 全部 3 份 `V297` 树结构（`11,155` 节点）、无重叠、手数守恒、全空位/镜像轨覆盖与 M9 超集包含关系 | `LEAF_FALSE` 博弈真值未由 `checkDefCert` 重算，依赖单源码 `V292` + `V155` 双引擎复核 |
| `verify-global-w23` | **空棋盘全局 $T^* \ge 25$**（`36/36` $D_4$ 轨 = `225/225` 黑 1，`32` 树 + `H8`，`122,265` 节点，`32,522` M9 超集）全树结构、对称等变、全 `B3`/空位覆盖与 M9 包含（内置 `2.50 MB` 包 `2.17s` 验通） | `LEAF_FALSE` / `M9_FAR_SUPERSET_FALSE` 博弈真值未由 `checkDefCert` 重算，依赖 `V298` (`SHA256` 锁定) + `V292` (`150/150`) + `V155` (`81/81`) 三引擎复核 |
| `verify-puyue-w31` | **浦月 3-ply $T(\mathrm{H8,G7,I8}) \ge 33$**（`W4=J8` 下 `221/221` 合法黑 5，`95` 树 + `I7`，`141,054` 节点，`31,407` M9 超集，`max_ply=19`）全树结构、全 `B5`/`B7`/空位覆盖与 M9 包含（内置 `3.02 MB` 包直接验通） | `LEAF_FALSE` / `M9_FAR_SUPERSET_FALSE` 博弈真值未由 `checkDefCert` 重算，依赖 `V298` (`SHA256` 锁定) + `V292` (`95/95`) + `V155` (`33/33`) 三引擎复核 |
| `verify-h8-slant-lower` | **天元开局 $T^*(\mathrm{H8}) \ge 29$**（`W27`，`60` 树、`29,751` 节点、`7,368` M9、`0.60 MB`）与 **$T^*(\mathrm{H8}) \ge 27$**（`W25`，`58` 树、`8,393` 节点、`2,457` M9、`0.14 MB`）：全部 `118/118` `MIRROR_D` 轨（`223/223` 合法黑 3）全树结构、手数守恒、全空位覆盖与 M9 包含 | `LEAF_FALSE` / `M9_FAR_SUPERSET_FALSE` 博弈真值未由 `checkDefCert` 重算，依赖 `V298` (`SHA256` 锁定) + `V292` (`60/60` & `58/58`) + `V155` (`8/8` & `11/11`) 三引擎复核 |

---

## 复现与运行

```bash
python tests/verify_lean4.py                      # Lean 4 编译 + 17 条主定理公理审计 + paranoid + 10 大数据集校验 (含天元 T*(H8)>=29/27、全局 T*>=25 & 浦月 T>=33)
# 从 Release v1.1.0 下载全量 35/35 轨端到端证书包 (31.57 MB, SHA256: 7cd81deec98255c76ecf22c79fccf36ebccf5b26a368350bcbcebbad3cb6a4b2)
python verify_zenodo_bundle.py                    # 一键端到端校验全盘 35/35 轨 (91,328 树 / 17,699,833 节点)
python engine/build_engines.py                    # 编译 4 个纯 C++ 确定性求解器 (V292/V295/V296/V298) 到 engine/bin/
python tests/run_all_tests.py                     # 41 局全 35 轨黑 33 必胜 + 白方已证 23/31 手压测
python app/play_gomoku.py --web --port 8765       # 启动本地 Web 棋盘 UI (http://127.0.0.1:8765/)
python app/play_gomoku.py --cli --mode black33    # 终端对弈: black33 | white_p5_w31 | white_h8_w23 | white_w31
```

- **黑方引擎**：全盘 35 轨策略书（`14.7 KB`）+ 确定性 C++17 VCT 求解器，保证 $\le 33$ 手必胜（`34/35` 轨 $\le 31$、`33/35` 轨 $\le 29$、`30/35` 轨 $\le 25$、`17/35` 轨 $\le 23$）。
- **白方引擎**：每步显式标明证明状态——`PROVEN_WHITE_H8_W23`（已证 23 手不败）、`PROVEN_WHITE_P5_I7_W31`（已证 31 手不败）、`LIVE_VERIFIED_W31_SAFE`（实时 `V292` 确证安全）或 `DETERMINISTIC_FRONTIER_W31`（未闭合前沿确定性防反）。
