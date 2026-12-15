# V298 Bilateral Breakthrough: Unconditional $T(\mathrm{H8, G7, I8}) \ge 33$ (Puyue All-221 $B_5$) & Inner-Ring Upper-Bound Tightening (9 Orbits, 100% Lean 4 E2E Certified)

> **Engine**: `V298 HyperSolver` (`engine/gomoku_v298_hyper_solver.cpp`, SHA256 `147970ffcd4bae6b30cb55e8b13541cb16623d1c497114fd7d5dd4c46fbb10b7`) & `V296 Fast VCT+M18 Server` (`engine/gomoku_v296_fast_srv_v2.cpp`)  
> **Verification**: Zero-Trust Python Auditor + Dual-Engine Cross-Check (`V292` `95/95`, Immutable `V155` `33/33`, Project Cumulative `V155` `490/490`, 0 Mismatch) + Native Lean 4 Checker (`verify-puyue-w31` & `verify-orbit-e2e`)

---

## 1. Executive Summary

Following the global empty-board lower bound $T^* \ge 25$ ([`V298_GLOBAL_W25_LOWER_BOUND_REPORT.md`](V298_GLOBAL_W25_LOWER_BOUND_REPORT.md)), this release delivers two major bilateral advances:

1. **Lower Bound (Priority S) — Complete 3-Ply Puyue Refutation at 31 Ply**:  
   Against the canonical Puyue opening `(H8, G7, I8)`, White's response `W4 = J8` refutes **every single one of the `221/221` legal Black 5th moves** within 31 plies ($W_{31} = \mathrm{FALSE}$), establishing the unconditional 3-ply lower bound:
   $$T(\mathrm{H8, G7, I8}) \ge 33.$$
   Consequently, any hypothetical 31-ply winning strategy for Black on the empty 15×15 board **must avoid the classical Puyue 3-ply mainline** `(H8, G7, I8)`.

2. **Upper Bound — 9 Inner/Mid-Ring Orbits Tightened & 100% Lean 4 E2E Certified**:  
   All 5 previously $\le 27$-ply orbits (`D3, E4, F4, H5, F5`) and all 4 previously $\le 31$-ply ring 2–3 orbits (`F6, G5, H6, G6`, totaling `60/224` cells) were tightened by `2` to `6` plies (`D3: 27→23`, `F6: 31→25`, `E4/F4/H5/F5: 27→25`, `G5/H6: 31→27`, `G6: 31→29`) and merged into `data/black33_book.json.gz`. Every tightened orbit (`33,763` explicit leaf JSON certificates, `6,643,375` tree nodes, `163,084` M18-immune white moves) passed native Lean 4 end-to-end leaf certification (`verify-orbit-e2e`, theorem `Gomoku.fastCheckMacroCert_sound`).
   - **$\le 25$-ply coverage** (matching the unconditional global lower bound $T^* \ge 25$) jumps from `24/35 (69.64%)` to **`30/35 (196/224 = 87.50%)`**.
   - **$\le 29$-ply coverage** reaches **`33/35 (216/224 = 96.43%)`** — every orbit outside the innermost 1-ring (`H7 ≤ 31`, `G7 ≤ 33`) is now strictly $\le 29$ plies.

---

## 2. Theorem I (Lower Bound): $T(\mathrm{H8, G7, I8}) \ge 33$

### 2.1 Proof Architecture

Fix the 4-ply Puyue stem $P_4 = (B_0=\{\mathrm{H8, I8}\}, W_0=\{\mathrm{G7, J8}\})$. To prove $W_{31}(\mathrm{H8, G7, I8}) = \mathrm{FALSE}$, it suffices to prove $W_{27}(B_0 \cup \{b_5\}, W_0, \text{White}) = \mathrm{FALSE}$ for all `221` legal empty squares $b_5 \notin \{\mathrm{H8, G7, I8, J8}\}$:

- **Mainline $B_5 = \mathrm{I7}$ (`1/221`)**: Covered by audited V297 Theorem B (`data/v297_p5_i7_w31_proof.json.gz`, `audits/v297_p5_puyue_i7_w31_audit.json`, `219/219` $B_7$, `1,169,745,369` states).
- **Remaining `220/221` Legal $B_5$ Squares**: Covered by `95` pure proof trees packaged in `data/v298_puyue_all_b5_w31_proof.tar.gz` (`3.02 MB`), using three algorithmic accelerations:
  1. **Counter-Attack Anchor `W6 = I7`**: For all outer/mid-ring and non-critical inner $B_5$ squares, `W6 = I7` creates a double threat (`G7–(H7)–I7` jump-two + `I7–J8` diagonal) where `W8 ∈ {H7, H6}` enforces immediate open-three counter-threats, sweeping ~160–195 of the `212–219` legal $B_7$ replies in seconds via 4-round non-collinear M9 superset sweeps.
  2. **Layered M9 Packing + Adaptive Binary Split**: Outer $d \ge 4$ squares are packed up to `8` stones per superset; mid-ring $d = 3$ up to `2` antipodal stones; inner $d \le 2$ solved as singletons. Any multi-stone pack triggering `depth=1` or a `65s` wall-clock cap automatically splits into halves to eliminate multi-front false synergy.
  3. **Core Singleton Defense with Auto-Fallback**: Critical inner fifth moves (`H9, F9, F7, J7, G6, G8, J9, G9, H7, H6, F8, E9, G10, K6, K9`) use high-depth Rapfi priors (`2000ms`, used strictly as move ordering — never for truth) with automatic `W6` fallback (`B5=G6` automatically switched from `W6=I7` to `W6=H7`; `B5=G8` closed in `151.7s` via `W6=F8`).

### 2.2 Zero-Trust Audit, Cross-Checks & Lean 4 Verification

| Metric | Value | Source |
|---|---:|---|
| Legal $B_5$ coverage | **`221 / 221` (`100.00%`)** | `95` V298 packs + `I7` (V297 Thm B) |
| Deduplicated V298 `FALSE` facts | **`106,182`** | `audits/v298_puyue_all_b5_w31_audit.json` |
| V298 search states (`220` $B_5$) | **`15,843,241,645`** (`15.84B`) | `T11` exact cuts: `2,647,488,523` |
| Combined Puyue 3-ply states (incl. `I7`) | **`17,012,987,014`** (`17.01B`) | V298 + V297 Thm B |
| Independent `V292` cross-check | **`95 / 95 MATCH` (`0` mismatch)** | Stratified across all `95` packs |
| Immutable `V155` baseline cross-check | **`33 / 33 MATCH` (`0` mismatch)** | Cumulative `V155`: **`490 / 490`** |
| Native Lean 4 `verify-puyue-w31` | **`PASS`** (`221/221` $B_5$, `141,054` nodes, `31,407` M9 supersets, `max_ply=19`) | `tests/verify_lean4.py` |

> **Honest TCB Boundary (Lower Bound)**: Lean 4 (`verify-puyue-w31`) certifies complete `221/221` $B_5$ coverage, full `B7` and empty-cell coverage, M9 superset subset inclusion (`theorem_M9_superset_refute`), disjointness, and horizon conservation. The game-theoretic truth of `LEAF_FALSE` nodes rests on external SHA256-locked `V298` runs cross-checked against `V292` and immutable `V155`.

---

## 3. Theorem II (Upper Bound): 9 Tightened Orbits (100% Lean 4 E2E Certified)

Every tightened orbit below was proved from scratch using `gomoku_v296_fast_srv_v2` (with `gomoku_v295_dfpn_vct` endgame support) and verified **end-to-end down to every explicit `WinCert` leaf and M18-immune white square** by `gomoku_lean_checker verify-orbit-e2e` (backed by Lean 4 theorem `Gomoku.fastCheckMacroCert_sound`, zero `sorry`, zero `ofReduceBool`, `leanchecker-paranoid` passed).

| $D_4$ Orbit | Ring (Cells) | `B3` | Old Upper | **New Upper** | Reduction | Cert Files | Win Nodes | M18 Immune | Lean 4 E2E Time |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| **`D3`** | 5 (`8`) | `I9` | 27 | **23** | **-4** | `1,592` | `376,632` | `6,077` | `7.04s` |
| **`E4`** | 4 (`8`) | `I9` | 27 | **25** | **-2** | `2,371` | `509,640` | `10,098` | `9.09s` |
| **`F4`** | 4 (`8`) | `I9` | 27 | **25** | **-2** | `2,508` | `614,738` | `9,761` | `10.73s` |
| **`H5`** | 3 (`4`) | `I9` | 27 | **25** | **-2** | `2,245` | `589,051` | `8,284` | `9.89s` |
| **`F5`** | 3 (`8`) | `I9` | 27 | **25** | **-2** | `2,659` | `732,208` | `12,878` | `12.60s` |
| **`F6`** | 2 (`4`) | `I9` | 31 | **25** | **-6** | `4,184` | `886,368` | `23,907` | `14.52s` |
| **`G5`** | 3 (`8`) | `I9` | 31 | **27** | **-4** | `3,014` | `776,221` | `12,517` | `13.65s` |
| **`H6`** | 2 (`4`) | `I9` | 31 | **27** | **-4** | `4,443` | `815,466` | `26,948` | `14.21s` |
| **`G6`** | 2 (`8`) | `I9` | 31 | **29** | **-2** | `10,747` | `1,343,051` | `52,614` | `23.15s` |
| **Total** | **9 orbits (`60` cells)** | — | — | — | **2–6 ply** | **`33,763`** | **`6,643,375`** | **`163,084`** | **`114.88s`** |

### Updated Full 35-Orbit Distribution (`data/black33_book.json.gz`, `224` Legal $W_2$)

| Upper-Bound Threshold | Previous Orbits (Cells / %) | **Updated Orbits (Cells / %)** |
|---|---:|---:|
| $\le 21$ ply | `3 / 35` (`16 / 224`, `7.14%`) | **`3 / 35` (`16 / 224`, `7.14%`)** |
| $\le 23$ ply | `16 / 35` (`108 / 224`, `48.21%`) | **`17 / 35` (`116 / 224`, `51.79%`)** |
| $\le 25$ ply | `24 / 35` (`156 / 224`, `69.64%`) | **`30 / 35` (`196 / 224`, `87.50%`)** |
| $\le 27$ ply | `29 / 35` (`192 / 224`, `85.71%`) | **`32 / 35` (`208 / 224`, `92.86%`)** |
| $\le 29$ ply | `29 / 35` (`192 / 224`, `85.71%`) | **`33 / 35` (`216 / 224`, `96.43%`)** |
| $\le 31$ ply | `34 / 35` (`220 / 224`, `98.21%`) | **`34 / 35` (`220 / 224`, `98.21%`)** |
| $\le 33$ ply | `35 / 35` (`224 / 224`, `100.00%`) | **`35 / 35` (`224 / 224`, `100.00%`)** |

---

## 4. Reproducibility

```bash
# 1. Build all 4 C++ solvers (V298 HyperSolver, V296 Fast VCT, V295 DF-PN, V292 Refute)
python engine/build_engines.py

# 2. Run full Lean 4 build, axiom audit, leanchecker-paranoid, and all 8 built-in proof datasets
#    (includes verify-global-w23 and verify-puyue-w31)
python tests/verify_lean4.py

# 3. Run deterministic engine tests enforcing exact per-orbit upper bounds across all 35 orbits
python tests/run_all_tests.py
```

Audit records:
- [`audits/v298_puyue_all_b5_w31_audit.json`](../audits/v298_puyue_all_b5_w31_audit.json)
- [`audits/v298_upper_tightening_lean4_e2e_audit.json`](../audits/v298_upper_tightening_lean4_e2e_audit.json)
- [`data/v298_puyue_all_b5_w31_proof.tar.gz`](../data/v298_puyue_all_b5_w31_proof.tar.gz)
