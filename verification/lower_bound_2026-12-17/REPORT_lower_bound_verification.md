# gomoku15-exact-bounds 下界独立核验报告

- 核验对象：`UnknownGlyph/gomoku15-exact-bounds`，commit `56c1b0e`（2026-12-15 22:27 +0800）
- 核验日期：2026-12-17（UTC）
- 核验方式：只读下载，在独立目录里复跑和重算；没有改动仓库内容。
- 规则：15×15 无禁手五子棋，黑先，连成 $\ge 5$ 即胜。$W_T(S)=\mathrm{FALSE}$ 表示从局面 $S$ 起，黑方不能在总手数 $\le T$ 内强制取胜。

## 1. 结论摘要

| 仓库声称的下界 | 依据 | 证明树结构 | 叶子“黑不能胜” |
|---|---|---|---|
| 全局 $T^*\ge 25$ | $W_{23}(\varnothing)=\mathrm{FALSE}$ | 我独立复核：通过 | 抽样重算：全部复现 |
| 天元 $T^*(\mathrm{H8})\ge 27$ | $W_{25}(\mathrm{H8})=\mathrm{FALSE}$，W2=G7 | 我独立复核：通过 | 抽样重算：全部复现 |
| 天元 $T^*(\mathrm{H8})\ge 29$ | $W_{27}(\mathrm{H8})=\mathrm{FALSE}$，W2=G7 | 我独立复核：通过 | 抽样重算：全部复现 |
| 浦月 $T(\mathrm{H8},\mathrm{G7},\mathrm{I8})\ge 33$ | $W_{31}=\mathrm{FALSE}$，W4=J8，覆盖全部 221 个 B5 | 我独立复核：通过 | 抽样重算：全部复现 |

结合上界 $T^*\le 33$（不在本次核验范围），仓库给出的区间是 $25\le T^*\le 33$、$T^*(\mathrm{H8})\in\{29,31,33\}$。

一句话：**这四个下界的“证明骨架”我用自己写的检查器完整核过，没有发现漏分支或手数错误；叶子的真值（每个叶子“黑方不能取胜”）仍然只来自仓库的 C++ 引擎 V298。** 我逐条读了 V298 产生 FALSE 的剪枝规则，没找到不成立的；又用穷举对拍和抽样重算做了旁证，没有发现错误。但叶子总数在 5906 到 112072 之间，我只重算了抽样部分，所以这一层属于“高度可信、未完全复核”，不是独立的完整证明。

## 2. 我核验了什么

### 2.1 复跑仓库自带的 Lean 4 检查

- 工具链：Lean 4.36.0（与仓库 `lean4/lean-toolchain` 一致）。
- 命令：`python3 tests/verify_lean4.py`。
- 结果：`ALL LEAN 4 FORMAL VERIFICATION CHECKS PASSED 100%!`，包括 build、axiom 检查、leanchecker paranoid 模式、10 个数据集（如 H8 W27：29751 个节点，18659 个叶子）。

但读 `lean4/Main.lean` 后发现，Lean 实际只检查树的形状、覆盖、M9 超集包含和手数，以下几项**没有**在 Lean 里检查（见第 4 节）。所以“Lean 通过”本身不足以支撑全部结构论断，我用 2.2 的独立检查器补上了。

### 2.2 独立结构检查器（`tools/struct_check.py`，从零编写，不复用仓库代码）

对每个节点按真实局面 $(B, W, \text{轮次}, \text{剩余手数})$ 逐一验证：

- 叶子 `LEAF_FALSE`：$\text{bset}\supseteq B$、$\text{wset}=W$、轮次和剩余手数一致（用单调性：多加黑子不会让黑更难赢，所以超集 FALSE 可推出子集 FALSE）。
- 白方分支 `W_BRANCH`：落点为空位。
- 黑方强制节点 F1/F2：树里省略的每个黑着都要被我自己的模拟驳倒（黑没有五连点时，白要么立即成五，要么一步造出两个成五点）。
- `WD4`、`W5_WIN`、`HORIZON_ZERO` 节点：实际验证白四/白五和手数耗尽。
- `FULL_B_M9` 超集打包：超集的轮次为白、剩余手数为 $r-1$、白子不变，且所有空位都被打包或单独子树覆盖。
- 顶层远端超集：$|\text{wset}|=|W|+1$、轮到黑、剩余 $r-2$、覆盖着法都在 bset 里。
- B1/B3/B5 候选的覆盖，包括对称映射（MIRROR_X、MIRROR_D、D4 轨道）。
- 内部节点黑方不能已经成五。

结果：

| 数据集 | 结果 | 去重后的叶子局面数 | 说明 |
|---|---|---|---|
| H8 W25 | PASS | 5906 | 58 个包，223/223 个 B3 |
| H8 W27 | PASS | 23969 | 与 Lean 报告的叶子结构一致，F2 节点 5 个 |
| 全局 W23 | PASS | 109311（仓库写 109312） | B1 覆盖 225/225，H8 轨道由 V297 树覆盖 |
| 浦月 W31 | PASS | 112072（仓库写 112244） | 221/221 个 B5，F2 102 个、F1 4 个 |

叶子数和仓库写的略有出入，我按 $(B,W,\text{轮次},\text{剩余手数})$ 去重，仓库可能按别的口径计数，不影响结论。

### 2.3 叶子真值：“黑方不能取胜”

叶子在剩余 19–21 手的深度上，我自己写的保守求解器（`tools/ivsolve.cpp`，规则 R1–R7 全部可证，与穷举对拍 2 万局 0 错）对随机抽取的 20 个叶子在 200 万节点内一个也证不出来。所以改用三条旁证：

**(a) 逐条审查 V298 的剪枝规则。** 用于下界的引擎是 `engine/gomoku_v298_hyper_solver.cpp`（sha256 `147970ff…10b7`，与仓库声明一致），默认参数（M22 树内打包默认关闭）。判断要点：限制**白方**着法只会让证 FALSE 更难，因此总是安全的；需要审查的是“直接判 FALSE”和“限制黑方着法”的规则。我逐条推了一遍，结论都成立：

- T12：最后一手归白时去掉，白的最后一手不可能帮黑成五。
- 剩余 $\le 2$ 手、白有两个成五点、黑有两个成五点等终局判断。
- T11：剩余 3/4 手的精确解（黑只能靠一步双四取胜；白的解法是击中所有双四叉的公共点，或反冲四）。
- 白方 VCF 直接判 FALSE（检查了黑方每次挡点都不会造出黑四）。
- T10a：白一步造出“无公共击中点的双四叉”，且黑方没有三子线可反击。
- Erdős–Selfridge 势函数剪枝：$\Phi=\sum 2^{c_B}$（只计黑方还能完成的纯黑线），黑先 $\Phi<16$、白先 $\Phi<32$ 时判 FALSE，以及分量细化。
- 未来叉检查：黑要在剩余 $b$ 手内获胜，最后一手前必须有两条终点不同的“四”，两线合计缺子数 $\le b-1$；找不到这样的线对即 FALSE；白有公共破坏点即 FALSE；“紧”情形把黑着限制在线对缺子格内（我推了一遍：黑走别处后不会产生新的合格线对）。
- 共同封锁点：所有可完成的黑线有公共空格时，白落该点即 FALSE。
- 黑方受限的几处：白有双四叉时黑必须击中或冲四；白有 VCF 时黑必须落在链上或能借挡点成四的线上；T10b 白一步双三必杀时黑必须击中见证格或造三；无关格只试一个代表（这些格子既不在可完成的黑线上也不挡可完成的白线，彼此等价）。
- 置换表：整盘无损打包做键，FALSE 结果按剩余手数单调复用。
- M22 批量超集反证：多个弱黑着同时放上、白先、剩余 $r-1$ 判 FALSE，由单调性推出每一着 FALSE。

**(b) 与穷举对拍。** 用自己的生成器在局部留 8–22 个空位的随机稠密局面上，以完全穷举（minimax）算出真值，再让 V298 算同一局面，剩余手数 3–9。有效局面共 70405 个（其中黑胜 33114 个）：**V298 错判 FALSE 0 次，错判 TRUE 0 次。** 注：我的生成器起初有个 bug，会偶尔留下盘面上已有五连的局面，造成 5 个假“差异”；修好后重跑，并在统计时剔除所有已有五连的局面。

**(c) 抽样重算真实叶子。** 从四份证明的叶子里各随机抽 300 个（种子 2026），用我从仓库源码重新编译的 V298 逐个重算，每个局面清空置换表：

| 数据集 | 抽样数 | V298 复现 FALSE | 仓库记录的状态数合计 | 我重算的状态数合计 | 用时（秒，4 进程并行时） |
|---|---|---|---|---|---|
| H8 W25 | 300 | 300 | $1.06\times10^{8}$ | $1.03\times10^{8}$ | 1039 |
| H8 W27 | 300 | 300 | $1.08\times10^{8}$ | $1.08\times10^{8}$ | 1099 |
| 全局 W23 | 300 | 300 | $8.2\times10^{7}$ | $8.8\times10^{7}$ | 1017 |
| 浦月 W31 | 300 | 300 | $4.5\times10^{7}$ | $4.7\times10^{7}$ | 469 |

1200 个抽样叶子全部重算为 FALSE，没有超时；状态数与仓库记录相差在几个百分点内（仓库原始计算在批量模式下共享置换表，所以不会完全相同）。

另用同作者的旧引擎 V292 抽查浦月 60 个、H8 W25 60 个，全部也是 FALSE。V292 和 V298 出自同一作者，只能算可复现性证据，不算独立。

## 3. 没有核验的部分及原因

- **全部叶子的完整重算**：仓库自报总计算量约 $2.3\times10^9$（W25）、$1.0\times10^{10}$（W27）、$2.8\times10^{10}$（全局）、$1.7\times10^{10}$（浦月）个状态。本机 4 核约 $4\times10^5$ 状态/秒，W25 全量约 1.6 小时、W27 约 7 小时、其余两份各需一天左右，本次只做了抽样。W25 和 W27 全量重算是可行的，如需要我可以单独跑。
- **完全独立的叶子求解器**：我的独立求解器在这个深度太弱，证不出任何叶子。叶子真值目前只来自 V298 这一个实现，旁证是规则审查、对拍和抽样。
- **V298 代码逐行审计**：我审查的是每条剪枝规则的数学正确性和主要实现，没有逐行审计位运算细节；这部分由对拍和抽样兜底。
- **上界 $T^*\le 33$**：不在本次范围。

## 4. 发现的问题

1. **Lean 检查范围比 README 说的窄。** `auditLowerNode` / `auditV297Node` 中：
   - F1/F2 节点的子节点没有检查是不是“真正的强制应手集合”（README 写的是 Lean 检查了 “F1/F2/WD4 forced rule legality”）；
   - `WD4`、`W5_WIN` 节点直接接受，没有验证白四/白五；
   - `HORIZON_ZERO` 没有检查五连；
   - M9 超集的 `turn` 字段没有检查；
   - V297 天元树的远端超集没有检查 `turn` 和 $|\text{wset}|$；
   - 命令行开关 `--reuse-puyue-i8` 会把 I8 直接记为已覆盖（测试脚本没有用它）。
   
   仓库里的 Python 审计脚本 `audits/audit_v298_h8_slant_lower.py` 确实检查 F1/F2/WD4，但它依赖未随仓库发布的 facts 文件和 Windows 路径，无法直接复跑。我的独立检查器把以上各项都补查了，全部通过，所以这些缺口**没有导致结论错误**，但 README 的措辞应改为“Python 审计检查，Lean 不检查”。
2. **叶子数口径不一致**：全局 109311 对 109312，浦月 112072 对 112244。可能是去重口径不同，建议在文档中说明。
3. **已有时间戳只覆盖 v1.0.0**：`timestamps/` 里的 DigiCert、Sectigo 时间戳我验证通过（2026-12-13 17:42/17:43 GMT），但它们锁定的是 commit `2c9f865` 时的文件清单；当前 HEAD 有 12 个文件已改动，新的下界证明数据不在那次时间戳里。
4. **信任边界**：仓库自己也写明叶子真值只来自 V298，Lean 不证叶子。这一点本报告确认属实，读者引用这些下界时应注明。

## 5. 复现方法

```
# 结构检查（数据从仓库的 tar 包解出）
python3 -I tools/struct_check.py h8_slant   <h8_w27 数据目录> facts_h8_w27.jsonl
python3 -I tools/struct_check.py global_w23 <global_w23 数据目录> facts_global_w23.jsonl <V297 H8 树文件>
python3 -I tools/struct_check.py puyue_w31  <puyue 数据目录> facts_puyue_w31.jsonl

# 自写求解器与穷举对拍
g++ -O2 -march=native -std=c++17 -o ivsolve tools/ivsolve.cpp
./ivsolve selftest 20000
g++ -O3 -march=native -std=c++17 -o v298 engine/gomoku_v298_hyper_solver.cpp
tools/diffrun.sh 20000 21 10 16 7 3e7      # 生成、穷举、V298 对拍
python3 -I tools/hasfive.py gen_21.txt v298_21.txt

# 抽样重算叶子
python3 -I tools/mkv298.py facts_h8_w27.jsonl 300 2026 2000000000 leaf_h8_w27
./v298 --batch-superset --clear-tt-each < leaf_h8_w27.in
```

原始输出在 `results/` 目录。

## 6. 时间戳

`timestamps/LOWER_VERIFY_MANIFEST.sha256` 列出本核验包每个文件的 SHA-256，并记下所核验仓库的 commit。核验环境的网络不允许连接时间戳服务（DigiCert、Sectigo、OpenTimestamps 均被拒绝），所以清单已备好，但时间戳需在能联网的机器上打：

```
cd timestamps
openssl ts -query -data LOWER_VERIFY_MANIFEST.sha256 -sha256 -cert -no_nonce -out LOWER_VERIFY_MANIFEST.tsq
curl -H "Content-Type: application/timestamp-query" --data-binary @LOWER_VERIFY_MANIFEST.tsq -o digicert.tsr http://timestamp.digicert.com
curl -H "Content-Type: application/timestamp-query" --data-binary @LOWER_VERIFY_MANIFEST.tsq -o sectigo.tsr  https://timestamp.sectigo.com
ots stamp LOWER_VERIFY_MANIFEST.sha256
# 验证
openssl ts -verify -in digicert.tsr -data LOWER_VERIFY_MANIFEST.sha256 -CAfile /etc/ssl/certs/ca-certificates.crt
openssl ts -verify -in sectigo.tsr  -data LOWER_VERIFY_MANIFEST.sha256 -CAfile /etc/ssl/certs/ca-certificates.crt
ots upgrade LOWER_VERIFY_MANIFEST.sha256.ots && ots verify LOWER_VERIFY_MANIFEST.sha256.ots
```
