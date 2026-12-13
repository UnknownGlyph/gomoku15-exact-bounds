# Exact Bilateral Move-Length Bounds for 15×15 Freestyle Gomoku — with Lean 4 Formal Soundness Verification & Deterministic Engines

[![Lean 4.36.0](https://img.shields.io/badge/Lean_4-v4.36.0_Zero_Sorry-22c55e.svg)](#2-lean-4-formal-verification--3-tier-tcb)
[![Paranoid Kernel](https://img.shields.io/badge/leanchecker--paranoid-PASS-10b981.svg)](#2-lean-4-formal-verification--3-tier-tcb)
[![Upper Bound](https://img.shields.io/badge/Empty_Board_Upper_Bound-T*%20%E2%89%A4%2033%20ply-0284c7.svg)](#1-summary-of-exact-mathematical-results)
[![Lower Bound](https://img.shields.io/badge/Center_H8_Lower_Bound-T*(H8)%20%E2%89%A5%2025%20ply-f59e0b.svg)](#1-summary-of-exact-mathematical-results)
[![Dual Engine Cross-Check](https://img.shields.io/badge/Immutable_V155_Cross--Check-376%2F376_Zero_Mismatch-8b5cf6.svg)](#1-summary-of-exact-mathematical-results)

> **[简体中文完整文档 (README_CN.md)](./README_CN.md)** · **[V295 Upper-Bound Report](./docs/V295_EMPTY_BOARD_W33_REPORT.md)** · **[V297 Bilateral Proof Report](./docs/V297_BILATERAL_PROOF_REPORT.md)**

This repository presents reproducible computer-assisted proofs, the **first Lean 4 formal soundness verification framework** for **15×15 Freestyle Gomoku** (unrestricted connect-five, overlines win, Black moves first, ply counted from the empty board), and **100% deterministic, neural-network-free playing engines** extracted directly from the audited strategies.

---

## 1. Summary of Exact Mathematical Results

Let $T^*$ denote the exact worst-case guaranteed winning length (in total plies from the empty 15×15 board) for Black under optimal play by both sides, and let $T^*(H8)$ denote the analogous value conditioned on the center opening $B_1 = \text{H8}$. Let $W_T(S) = \mathrm{FALSE}$ mean that Black cannot force a win from position $S$ within total ply $\le T$ (equivalently, White has a deterministic non-losing defense through ply $T$).

### Bilateral Quantitative Bounds & Comparison with Prior Literature

| Result | Scope & Exact Statement | Comparison to Prior Literature | Verification Scale & Cross-Check |
| :--- | :--- | :--- | :--- |
| **Global Empty-Board Upper Bound (`V295`)** | **$T^* \le 33$ ply** (Black forces a win from the empty board in at most 33 plies against all 224 legal White 2nd moves) | Tightens L. V. Allis's classical 1993/1994 *Victoria* solution (35-ply reference line) to an explicit, zero-trust audited global worst-case bound of **33 plies** (`-2 ply`) | All **35 / 35** $D_4$ orbits (**224 / 224** cells), `63,023` explicit trees, `26,539,508` zero-trust audited nodes; `V155` `308/308` zero mismatch |
| **34/35-Orbit Tight Upper Bound (`V296`)** | **34 / 35 $D_4$ orbits** (**220 / 224** cells, including the full Direct `W2=H7` orbit `222/222` and `221/222` cells of Slant Puyue `H8-G7-I8`) strictly satisfy **$\le 31$ ply** | Isolates the entire 31-ply upper-bound frontier down to a single 4th-move bottleneck (`W2=G7, B3=I8, W4=J8`) | `84,960` trees (`920.24 MB`, `27,578,529` nodes) zero-trust audited; `V155` `328/328` zero mismatch |
| **Global Empty-Board Lower Bound (`V290`)** | **$T^* \ge 23$ ply** ($W_{21} = \mathrm{FALSE}$ for every first move $B_1 \in \{1,\dots,225\}$) | First published unconditional empty-board move-length lower bound for 15×15 Freestyle Gomoku | `225/225` $B_1$, `50,175/50,175` 3-ply roots zero-recursion audited `PASS` |
| **Center-Opening Lower Bound (`V297` Thm C)** | **$T^*(H8) \ge 25$ ply** ($W_{23} = \mathrm{FALSE}$ for $B_1=\text{H8}, W_2=\text{H7}$ against all `223/223` legal Black 3rd moves) | Strictly advances the center-opening lower bound by `+2 ply` over `V290` (`23 → 25`) | `118/118` mirror orbits (`223/223` $B_3$), `3,147` unique `FALSE` facts, `1,009,462,000` states; Lean 4 native-checked (`3,413` nodes) & `V155` `16/16` |
| **Puyue Mainline 5-Ply Lower Bounds (`V297` Thm A & B)** | For `P5_I7 = (H8, G7, I8, J8, I7)` vs. `W6 = G9`, all `219/219` legal $B_7$ satisfy **$W_{29} = \mathrm{FALSE}$ ($\ge 31$ ply)** AND **$W_{31} = \mathrm{FALSE}$ ($\ge 33$ ply)** | Mathematically refutes any 31-ply winning strategy on the primary Puyue `B5=I7 -> W6=G9` branch (fixing its exact optimal worst-case length at $\ge 33$ ply) | `W31`: `6,062` unique `FALSE` facts, `1,169,745,369` states; Lean 4 native-checked (`6,521` nodes) & `V155` `16/16`; cumulative `V288–V297` **`376/376` zero mismatch** |

### Scientific Integrity & Open Frontier Notice

> **Important Honesty Statement on Global White 31-Ply Defense:**
> - **Globally proven unconditional bounds:** $23 \le T^* \le 33$ (arbitrary $B_1$) and **$25 \le T^*(H8) \le 33$** ($B_1 = \text{H8}$).
> - **What IS mathematically proven for White:**
>   1. Arbitrary empty board: White survives unconditionally through **21 plies** ($T^* \ge 23$, `V290`).
>   2. Center opening `B1 = H8`: White survives unconditionally through **23 plies** ($T^*(H8) \ge 25$, `V297` Thm C, `PROVEN_WHITE_H8_W23`).
>   3. Puyue mainline 5-ply `H8-G7-I8-J8-I7`: White survives unconditionally through **31 plies** ($W_{31} = \mathrm{FALSE}$, `V297` Thm B, `PROVEN_WHITE_P5_I7_W31`).
> - **What is NOT yet globally proven:** A global empty-board proof of $W_{31} = \mathrm{FALSE}$ (i.e., $T^* \ge 33$ for *all* Black openings such as `B5=H9`, other slant $B_3$, or off-center $B_1$) remains an **open research frontier** (`T* ∈ {23, 25, 27, 29, 31, 33}`, `T*(H8) ∈ {25, 27, 29, 31, 33}`).
> - Accordingly, our deterministic White engine **explicitly tags every move** as either mathematically proven (`PROVEN_WHITE_H8_W23`, `PROVEN_WHITE_P5_I7_W31`), live-verified by exact `V292` (`LIVE_VERIFIED_W31_SAFE`), or deterministic frontier defense (`DETERMINISTIC_FRONTIER_W31`)—never conflating proven theorems with open-frontier heuristics.

---

## 2. Lean 4 Formal Verification & 3-Tier TCB

All Lean 4 proofs live in [`lean4/`](./lean4/) using **Lean `v4.36.0`** with **zero external library dependencies (no Mathlib required)**, **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**.

### Transparent 3-Tier Trusted Computing Base (TCB)

| Tier | Verification Mechanism | What Is Formally Verified | Axioms / Trust Assumptions |
| :--- | :--- | :--- | :--- |
| **Tier 1: Pure Lean 4 Kernel + `leanchecker-paranoid`** | Machine-checked inside the Lean 4.36.0 kernel and independently re-checked by `leanchecker-paranoid` | • `Gomoku/Board.lean`: 15×15 board, 572 winning lines (`allLines5List_length = 572`, pairwise cell distinctness)<br>• `Gomoku/Symmetry.lean`: Dihedral group $D_4$ bijectivity, `H8` fixed point, invariance of all 572 lines (`hasFive_actSet_iff`), exact partition of all **224** legal $W_2$ squares into **35** canonical orbits (`orbits35_cover_all_224_w2`)<br>• `Gomoku/Game.lean`: Horizon-bounded game semantics, horizon monotonicity, $D_4$ game equivalence (`blackWinsWithin_d4_iff`), 35-orbit global reduction (`empty_board_win_of_orbits35`), strict no-pass Black-stone monotonicity (`blackWinsWithin_mono_black`), and **Theorem M9 Superset Refutation** (`theorem_M9_superset_refute`)<br>• `Gomoku/Verifier.lean`: **Theorem M18-Exact** per-line white-step advancement immunity (`checkWinCert_immune_white`), **Win-Tree Soundness** (`checkWinCert_sound` covering `A5/A1/AD4/A/F1/F2/F3-M18/WAll`), and **Defense-Tree Soundness** (`checkDefCert_sound` covering `zero/whiteWin/wMove/bAll/m9Superset`)<br>• `Gomoku/Witnesses.lean`: Pure kernel `decide` proofs of real 15×15 `Direct_H7_G7_W31` 5-ply & 7-ply winning certificates + M9 31-ply defense witness | Only standard Lean foundations: `[propext, Classical.choice, Quot.sound]`. **Zero `sorryAx`**, **zero `Lean.ofReduceBool`** |
| **Tier 2: Lean 4 Verified-Source Native Checker** | Native executable `gomoku_lean_checker` compiled directly from the Tier-1 verified Lean 4 source (`lean4/Main.lean`) | • Full 35/35 $D_4$ orbit strategy book (`224/224` cells, `34/35` $\le 31$ ply, `2,847` `B_BRANCH` nodes)<br>• `60/60` real 15×15 `V296` explicit winning certificates (including `F2` & `F3/M18-Exact` nodes) checked directly by `Gomoku.checkWinCert`<br>• All 3 full `V297` refutation trees (`h8_w23`: `3,413` nodes / `223/223` $B_3$; `p5_i7_w29`: `1,221` nodes; `p5_i7_w31`: `6,521` nodes — `11,155` total nodes checked for board legality, horizon conservation, full empty-cell coverage, and M9 superset inclusion) | Lean 4 compiler & runtime + JSON parser |
| **Tier 3: Deterministic C++17 Solvers & Dual-Engine Cross-Check** | Single-source exact C++17 solvers (`V292`, `V295`, `V296`) audited by zero-trust Python verifiers + immutable legacy baseline `v155_baseline.exe` | Full `V295` (`26.5M` nodes), `V296` (`27.6M` nodes), and `V297` (`10,305` unique `FALSE` leaf facts across `2.45B` exact states), with **`376/376` zero-mismatch cross-check** against immutable `V155` | C++17 compiler (`g++ -O3`) & independent dual-engine consistency |

### Reproducing All Lean 4 Proofs Locally

```bash
python tests/verify_lean4.py
```

Or step-by-step inside `lean4/`:
```bash
cd lean4
lake build Gomoku gomoku_lean_checker
lake env leanchecker-paranoid Gomoku
```

---

## 3. Deterministic Playing & Verification Program

All playing engines are **100% deterministic** (zero randomness, zero neural networks):

1. **`Black33DeterministicEngine`** (`app/deterministic_engine.py`):
   - Loads the compact `11.1 KB` 35-orbit audited opening skeleton [`data/black33_book.json.gz`](./data/black33_book.json.gz) (`34/35` orbits $\le 31$ ply, `35/35` orbits $\le 33$ ply).
   - Maps any of White's 224 legal 2nd moves via $D_4$ symmetry into its canonical orbit, follows the audited `B_BRANCH` tree, and switches to the compiled deterministic C++17 exact VCT solver (`gomoku_v296_fast_srv_v2` / `gomoku_v295_dfpn_vct`) at leaf/M18-immune nodes to export and execute an explicit winning VCT tree in milliseconds—guaranteeing a forced Black win in **$\le 33$ plies** (and $\le 31$ plies on 34/35 orbits).
2. **`WhiteDefenseEngine`** (`app/deterministic_engine.py`):
   - **`proven_h8_w23` (`PROVEN_WHITE_H8_W23`)**: Loads `data/v297_h8_w23_proof.json.gz` + exact `V292` leaf defender — mathematically guaranteed **non-losing through 23 plies** against all 223 Black 3rd moves after `B1=H8`.
   - **`proven_p5_i7_w31` (`PROVEN_WHITE_P5_I7_W31`)**: Loads `data/v297_p5_i7_w31_proof.json.gz` + exact `V292` leaf defender — mathematically guaranteed **non-losing through 31 plies** from `H8-G7-I8-J8-I7` against all 219 Black 7th moves.
   - **`frontier_w31` (`DETERMINISTIC_FRONTIER_W31`)**: Full-board deterministic slant defense (`W2=G7`, `W4=J8`), automatically locking into `PROVEN_WHITE_P5_I7_W31` whenever Black enters `B5=I7`, and running live exact `V292` refutation checks (`LIVE_VERIFIED_W31_SAFE`) plus deterministic tactical defense on unproven frontier branches.

### Quick Start

```bash
# 1. Compile the three pure C++17 deterministic solvers into engine/bin/
python engine/build_engines.py

# 2. Run the full automated test suite (all 35 D4 orbits + symmetry + White proven defenses)
python tests/run_all_tests.py

# 3. Launch the interactive local Web Board UI (http://127.0.0.1:8765/)
python app/play_gomoku.py --web --port 8765

# Or play in the terminal CLI:
python app/play_gomoku.py --cli --mode black33
python app/play_gomoku.py --cli --mode white_p5_w31
python app/play_gomoku.py --cli --mode white_h8_w23
```

### Verified End-to-End Test Results (`tests/run_all_tests.py`)

- **TEST 1 (`Black33DeterministicEngine`, all 35 canonical $D_4$ orbits + 6 rotated/reflected $W_2$)**: `41 / 41` Black wins (`100%`), `worst_ply = 23 <= 33`, deterministic replay `EXACT_MATCH` (`21.96s`).
- **TEST 2 (`WhiteDefenseEngine`, `proven_h8_w23`, `V297` Thm C)**: `8 / 8` center-opening attacks (`G7, G8, G9, I9, I7, H9, F8, A3`) held strictly non-losing through ply 23 (`0` Black wins).
- **TEST 3 (`WhiteDefenseEngine`, `proven_p5_i7_w31`, `V297` Thm B)**: `6 / 6` primary Puyue `P5_I7` attacks (including `B7=H9 -> W8=H10 -> B9=F8`, `F7, G8, J9, F8, A1`) held strictly non-losing through ply 31 (`0` Black wins).
- **TEST 4 (`Black33` vs. `WhiteFrontier31` self-play)**: Black wins deterministically at ply 23 (`<= 33`).

---

## 4. Repository Structure

```text
gomoku15-exact-bounds/
├── lean4/                          # Zero-sorry Lean 4.36.0 formalization & native checker
│   ├── lean-toolchain              # leanprover/lean4:v4.36.0
│   ├── lakefile.toml
│   ├── Gomoku.lean
│   ├── Main.lean                   # Verified-source native checker (gomoku_lean_checker)
│   └── Gomoku/
│       ├── Board.lean              # 15x15 board & 572 winning lines
│       ├── Symmetry.lean           # D4 group, H8 fixed point, 35 orbits = 224 cells
│       ├── Game.lean               # Bounded game semantics, D4 invariance, Theorem M9
│       ├── Verifier.lean           # Theorem M18-Exact, WinCert & DefCert Soundness
│       └── Witnesses.lean          # Pure-kernel `decide` theorems on real 15x15 certs
├── engine/                         # Pure C++17 deterministic exact solvers (no external deps)
│   ├── build_engines.py            # Cross-platform one-click build script
│   ├── gomoku_v292_vct_solver.cpp  # Exact refutation / lower-bound solver (SHA256 locked)
│   ├── gomoku_v295_dfpn_vct.cpp    # Deterministic DF-PN + VCT solver
│   └── gomoku_v296_fast_srv_v2.cpp # High-speed M18-Exact VCT proof-tree server
├── app/                            # 100% deterministic playing & verification app (stdlib only)
│   ├── gomoku_core.py              # Board rules, D4 symmetry, explicit WinTreePlayer
│   ├── deterministic_engine.py     # Black33DeterministicEngine & WhiteDefenseEngine
│   └── play_gomoku.py              # Interactive Web UI + CLI + demo runner
├── data/                           # Compact gzip-compressed audited strategy & proof trees
│   ├── black33_book.json.gz        # 11.1 KB: All 35/35 D4 orbits (2,847 B_BRANCH nodes)
│   ├── sample_v296_win_certs.json.gz # 60 real V296 explicit trees verified by Lean 4 checkWinCert
│   ├── v297_h8_w23_proof.json.gz   # Full V297 Thm C proof tree (T*(H8) >= 25)
│   ├── v297_p5_i7_w29_proof.json.gz# Full V297 Thm A proof tree (P5_I7 W29 = FALSE)
│   └── v297_p5_i7_w31_proof.json.gz# Full V297 Thm B proof tree (P5_I7 W31 = FALSE)
├── audits/                         # Complete zero-trust JSON audit certificates & V155 cross-checks
├── docs/                           # Full technical proof reports (V295 & V297)
└── tests/                          # End-to-end Lean 4 & deterministic engine verification suites
```

---

## 5. Citation & License

Released under the [MIT License](./LICENSE). If you use this Lean 4 formalization, exact bilateral bounds, or deterministic solvers in research, please cite this repository along with L. V. Allis, H. J. van den Herik, and M. P. H. Huntjens (1996), *"Go-Moku and Threat-Space Search"*.
