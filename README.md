# gomoku15-exact-bounds

[![Lean 4.36.0](https://img.shields.io/badge/Lean_4-v4.36.0-blue.svg)](./lean4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard_Only-brightgreen.svg)](#trusted-computing-base--verification-boundaries)
[![Release](https://img.shields.io/badge/Release-v1.1.0_E2E_Corpus-informational.svg)](https://github.com/UnknownGlyph/gomoku15-exact-bounds/releases/tag/v1.1.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-lightgrey.svg)](./LICENSE)

[中文文档](./README_CN.md) · [V298 Center $T^*(\mathrm{H8}) \ge 29$ Report](./docs/V298_H8_T27_AND_T29_LOWER_BOUND_REPORT.md) · [V298 Puyue $T(\mathrm{H8,G7,I8})\ge 33$ & Upper Tightening Report](./docs/V298_PUYUE_W33_AND_UPPER_TIGHTENING_REPORT.md) · [V298 Global $T^* \ge 25$ Report](./docs/V298_GLOBAL_W25_LOWER_BOUND_REPORT.md) · [End-to-End Lean 4 Report](./docs/E2E_LEAN4_CERTIFICATION_REPORT.md) · [V295 Report](./docs/V295_EMPTY_BOARD_W33_REPORT.md) · [V297 Report](./docs/V297_BILATERAL_PROOF_REPORT.md) · [Cryptographic Timestamps](./timestamps/VERIFY_TIMESTAMP.md)

Computer-assisted bilateral move-length bounds, a Lean 4 formal soundness verification library, and deterministic playing engines for **15×15 Freestyle Gomoku** (Black moves first; first line of $\ge 5$ stones wins; no restrictions; all plies counted from the empty board).

---

## Exact Bounds

Let $T^*$ be the worst-case guaranteed winning ply for Black from the empty board under optimal play, $T^*(\mathrm{H8})$ the value conditioned on $B_1 = \mathrm{H8}$, and $T(S)$ the value from a fixed position $S$. Write $W_T(S) = \mathrm{FALSE}$ if Black cannot force a win from $S$ within total ply $\le T$.

| Target | Bound | Scope / Proof Scale | Audit & Cross-Check | Artifact |
| :--- | :--- | :--- | :--- | :--- |
| Empty board (global upper, E2E Lean 4) | $T^* \le 33$ (**`30/35` $\le 25$**, **`33/35` $\le 29$**) | `35/35` $D_4$ orbits (`224/224` $W_2$): **`17/35` $\le 23$ (`51.79%`)**, **`30/35` $\le 25$ (`87.50%`)**, **`32/35` $\le 27$ (`92.86%`)**, **`33/35` $\le 29$ (`96.43%`)**, `34/35` $\le 31$ (`98.21%`); baseline `91,328` certs (`17.70M` nodes) + **NEW** `9` tightened ring 2–5 orbits (`33,763` certs, `6,643,375` nodes) | **Lean 4 E2E verified** (`fastCheckFull35Orbits_sound` + `fastCheckMacroCert_sound` on all 9 tightened orbits) | [`e2e_full35_lean4_audit.json`](./audits/e2e_full35_lean4_audit.json) · [`v298_upper_tightening_lean4_e2e_audit.json`](./audits/v298_upper_tightening_lean4_e2e_audit.json) |
| Empty board (V295/V296 reference archives) | $T^* \le 33$ / `34/35` $\le 31$ | `V295`: `63,023` trees (`26,539,508` nodes); `V296`: Direct `H7` `222/222`, Puyue `I8` `221/222` (only `W4=J8` open), `84,960` trees (`27,578,529` nodes) | Zero-trust audited; `V155` `308/308` & `328/328` match | [`v295_full35_w33_total_audit.json`](./audits/v295_full35_w33_total_audit.json) |
| Empty board (global lower, `V298`) | **$T^* \ge 25$** | **`36/36`** $D_4$ orbits (**`225/225`** $B_1$, `32` packs + `H8`), `109,312` `FALSE` facts (`106,165` `V298` + `3,147` `H8`), **`27.78B`** states (`3.21M st/s` on 7945HX) | Zero-trust audited; `V292` **`150/150`** & `V155` **`81/81`** match; Lean 4 `verify-global-w23` (`2.17s`, `122,265` nodes) | [`v298_global_w23_audit.json`](./audits/v298_global_w23_audit.json) |
| Puyue 3-ply opening `(H8, G7, I8)` (**NEW `V298`**) | **$T(\mathrm{H8, G7, I8}) \ge 33$** | **`221/221`** legal $B_5$ under `W4=J8` (`95` `V298` packs + `I7` Thm B), `112,244` `FALSE` facts (`106,182` `V298` + `6,062` `I7`), **`17.01B`** states | Zero-trust audited; `V292` **`95/95`** & `V155` **`33/33`** match; Lean 4 `verify-puyue-w31` (`141,054` nodes, `31,407` M9) | [`v298_puyue_all_b5_w31_audit.json`](./audits/v298_puyue_all_b5_w31_audit.json) |
| Center opening $B_1=\mathrm{H8}$ (**NEW `V298`**) | **$T^*(\mathrm{H8}) \ge 29$** ($W_{27}=\mathrm{FALSE}$; also $W_{25}$ archived) | Slant `W2=G7`, **`118/118`** `MIRROR_D` orbits (**`223/223`** legal $B_3$): `W27` = `60` packs, `23,969` `FALSE` facts, **`10.07B`** states (`2h 02m`); `W25` = `58` packs, `5,906` facts, `2.32B` states (`45.2m`) | Zero-trust audited; `V292` **`60/60`** (`W27`) & **`58/58`** (`W25`), `V155` **`8/8`** & **`11/11`** match; Lean 4 `verify-h8-slant-lower` (`29,751` & `8,393` nodes) | [`v298_h8_w27_audit.json`](./audits/v298_h8_w27_audit.json) · [`v298_h8_w25_audit.json`](./audits/v298_h8_w25_audit.json) |
| Center opening $B_1=\mathrm{H8}$ (`V297` baseline) | $T^*(\mathrm{H8}) \ge 25$ | `118/118` mirror orbits (`223/223` $B_3$, $W_2=\mathrm{H7}$), `3,147` `FALSE` facts, `1,009,462,000` states | Audited; `V155` `16/16`; Lean structure/M9 checked (`3,413` nodes) | [`v297_h8_w23_audit.json`](./audits/v297_h8_w23_audit.json) |
| Puyue `P5_I7` + `W6=G9` ($W_{29}$ / $W_{31}$) | $T(S) \ge 31$ / $T(S) \ge 33$ | `219/219` $B_7$, `1,096` / `6,062` `FALSE` facts, `271.8M` / `1,169.7M` states | Audited; `V155` `16/16` each; Lean structure/M9 checked (`1,221` / `6,521` nodes) | [`v297_p5_puyue_i7_w31_audit.json`](./audits/v297_p5_puyue_i7_w31_audit.json) |

- **Current unconditional intervals**: **$25 \le T^* \le 33$** (empty board; `30/35` orbits = `87.50%` of $W_2$ cells already matched at $\le 25$ ply), **$29 \le T^*(\mathrm{H8}) \le 33$** (center opening — only `{29, 31, 33}` remain!), and **$T(\mathrm{H8, G7, I8}) \ge 33$** (complete 3-ply Puyue refutation at 31 ply — any hypothetical 31-ply Black win must bypass Puyue).
- **Cumulative multi-engine cross-check**: **`509 / 509`** zero mismatch vs. immutable `v155_baseline.exe` (`V288–V298`), plus **`363 / 363`** zero mismatch (`V298` vs. `V292`).
- **Note on fixed-branch bounds**: Global $T^* \le 33$ (achieved via Slant `B3=I7`) and local $T(\mathrm{H8,G7,I8}) \ge 33$ do **not** automatically imply $T(\mathrm{H8,G7,I8}) = 33$; establishing an upper bound inside Puyue requires a dedicated winning tree rooted at `(H8,G7,I8)`.
- **Note on global White 31-ply defense**: Global $W_{31} = \mathrm{FALSE}$ ($T^* \ge 33$) remains open. Proven non-losing White bounds are **$W_{23}$ (global, all 225 $B_1$)** and **$W_{31}$ (entire 3-ply Puyue opening `(H8,G7,I8)` via `W4=J8`, all 221 $B_5$)**.

---

## Trusted Computing Base & Verification Boundaries

The [`lean4/`](./lean4) project builds on **Lean `v4.36.0`** with zero external dependencies, zero `sorry`, zero `native_decide`, and passes `leanchecker-paranoid`. All theorems depend solely on `[propext, Classical.choice, Quot.sound]`.

### Formalized Theorems (Lean 4 Kernel)

| Module | Proved Theorems |
| :--- | :--- |
| [`Board.lean`](./lean4/Gomoku/Board.lean) | `allLines5List_length` (`= 572`), `allLines5_all_distinct`, `hasFive_insert_false_of_no_pure_four` |
| [`Symmetry.lean`](./lean4/Gomoku/Symmetry.lean) | `D4` bijectivity, `D4.apply_centerH8`, `D4.hasFive_actSet_iff`, `canonicalOrbits35_length` (`= 35`), `orbits35_cover_all_224_w2` (`= 224`) |
| [`Game.lean`](./lean4/Gomoku/Game.lean) | `blackWinsWithin_mono_rem`, `blackWinsWithin_d4_iff`, `empty_board_win_of_orbits35`, `blackWinsWithin_mono_black` (no-pass), `theorem_M9_superset_refute` |
| [`Verifier.lean`](./lean4/Gomoku/Verifier.lean) | `checkWinCert_immune_white` (Theorem M18-Exact per-line advancement), `checkWinCert_sound` (full `A5/A1/AD4/AT10/A/F1/F2/F3/WAll`), `checkDefCert_sound` (`zero/whiteAlreadyFive/whiteWin/wMove/bAll/m9Superset`) |
| [`FastVerifier.lean`](./lean4/Gomoku/FastVerifier.lean) | 4×`UInt64` bitboard `BB`, inverted-loop `f2ReqBB`/`m18SensBB` (`48.7×` speedup, `~50k nodes/s` single core), `fastCheckWinCert_sound`, `fastCheckMacroCert_sound`, `fastCheckFull35Orbits_sound` |
| [`Witnesses.lean`](./lean4/Gomoku/Witnesses.lean) | Pure-kernel `decide` theorems on real 15×15 `Direct_H7_G7_W31` 5-ply/7-ply certificates and M9 31-ply defense witness |

### Native Checker (`gomoku_lean_checker`) Explicit Trust Boundaries

The global upper bound ($T^* \le 33$, `34/35` orbits $\le 31$) is verified **end-to-end across all 35 canonical orbits** by `gomoku_lean_checker verify-full35-e2e` compiled from zero-`sorry` Lean 4 source (`Main.lean` + `FastVerifier.lean`); lower-bound leaf truth remains anchored to `V292`/`V155`:

| Command (`lean4/Main.lean`) | Verified by Lean 4 Binary | Explicit Remaining Trust Boundary |
| :--- | :--- | :--- |
| `verify-full35-e2e` / `verify-orbit-e2e` | **Full end-to-end upper-bound certification**: all `35/35` $D_4$ orbits (`224/224` $W_2$, `34/35` $\le 31$, outer 26 $\le 27$), `91,328` cert files, `17,699,833` `WinCert` nodes, `3,231` M18 gates (`605,409` immune + `91,293` sensitive moves), `3,196` `B_BRANCH` nodes in `375.51s` via `fastCheckWinCert` & `m18SensBB` (`fastCheckFull35Orbits_sound`) | Lean 4 compiler/runtime + `Main.lean` JSON parser and streaming I/O driver (corpus archived separately for Zenodo DOI) |
| `verify-orbits` | `35/35` $D_4$ canonical orbit coverage (`224/224` $W_2$), declared bounds, `3,327` `B_BRANCH` skeleton legality on bundled `14.7 KB` book | Skeleton-only check; use `verify-full35-e2e` on the Zenodo proof corpus for leaf certification |
| `verify-win-certs` / `verify-win-list` | Invokes soundness-proved `Gomoku.fastCheckWinCert` across all 8 production node types (`A5/A1/AD4/AT10/A/F1/F2/F3`). Bundled sample: **`500/500`** `Direct_H7_G7_W31` certs (`32,647` nodes, `0.85s`) | Sample/directory verification mode |
| `verify-def-certs` | Invokes soundness-proved `Gomoku.checkDefCert` on explicit defense trees (`6/6` bundled covering all 6 constructors incl. full 221-cell `bAll` + `m9Superset`) | Sample-level explicit `DefCert` trees |
| `verify-v297` | Full `V297` tree topology (`11,155` nodes), board disjointness, horizon conservation, 100% empty-cell / 223-orbit coverage, and Theorem M9 superset inclusion | `LEAF_FALSE` game-theoretic truth is **not** re-proved by `checkDefCert`; it relies on single-source `V292` (`SHA256` locked) + `V155` dual-engine cross-check |
| `verify-global-w23` | Full empty-board **$T^* \ge 25$** (`36/36` $D_4$ orbits = `225/225` $B_1$, `32` packs + `H8`, `122,265` nodes, `32,522` M9 supersets) topology, mirror-axis equivariance, 100% $B_3$/empty-cell coverage, and M9 inclusion in `2.17s` on bundled `2.50 MB` proof archive | `LEAF_FALSE` / `M9_FAR_SUPERSET_FALSE` truth is **not** re-proved by `checkDefCert`; it relies on single-source `V298` (`SHA256` locked) + `V292` (`150/150`) + immutable `V155` (`81/81`) cross-check |
| `verify-puyue-w31` | Full 3-ply Puyue **$T(\mathrm{H8,G7,I8}) \ge 33$** (`221/221` legal $B_5$ under `W4=J8`, `95` packs + `I7`, `141,054` nodes, `31,407` M9 supersets, `max_ply=19`) topology, 100% $B_5$/$B_7$/empty-cell coverage, and M9 inclusion on bundled `3.02 MB` proof archive | `LEAF_FALSE` / `M9_FAR_SUPERSET_FALSE` truth is **not** re-proved by `checkDefCert`; it relies on single-source `V298` (`SHA256` locked) + `V292` (`95/95`) + immutable `V155` (`33/33`) cross-check |
| `verify-h8-slant-lower` | Center opening **$T^*(\mathrm{H8}) \ge 29$** (`W27`, `60` packs, `29,751` nodes, `7,368` M9, `0.60 MB`) and **$T^*(\mathrm{H8}) \ge 27$** (`W25`, `58` packs, `8,393` nodes, `2,457` M9, `0.14 MB`): full `118/118` `MIRROR_D` orbits (`223/223` legal $B_3$), topology, horizon conservation, 100% empty-cell coverage, and M9 inclusion | `LEAF_FALSE` / `M9_FAR_SUPERSET_FALSE` truth is **not** re-proved by `checkDefCert`; it relies on single-source `V298` (`SHA256` locked) + `V292` (`60/60` & `58/58`) + immutable `V155` (`8/8` & `11/11`) cross-check |

---

## Reproducibility

```bash
# 1. Lean 4 build, #print axioms audit (17 core theorems), leanchecker-paranoid, and native checker on all 10 bundled datasets (incl. T*(H8)>=29, T*(H8)>=27, global T*>=25 & Puyue T>=33)
python tests/verify_lean4.py

# 2. Full 35/35 orbits end-to-end certification on the Release v1.1.0 / Zenodo proof corpus (31.57 MB, ~6.3 min, 1 core)
#    Download gomoku15_exact_bounds_zenodo_v1.1.0.tar.gz (SHA256: 7cd81deec98255c76ecf22c79fccf36ebccf5b26a368350bcbcebbad3cb6a4b2)
lean4/.lake/build/bin/gomoku_lean_checker verify-full35-e2e <extracted_corpus_dir>
#    Or run the full bundle reproduction script inside the extracted archive:
python verify_zenodo_bundle.py

# 3. Compile pure C++ deterministic solvers (V292, V295, V296, V298 HyperSolver) into engine/bin/
python engine/build_engines.py

# 4. Run end-to-end deterministic engine verification (41 Black games across all 35 orbits + proven White defenses)
python tests/run_all_tests.py
```

### Deterministic Playing Engines (`app/`)

- **Black (`Black33DeterministicEngine`)**: Uses `data/black33_book.json.gz` (`14.7 KB`, all 35 $D_4$ orbits) + deterministic C++17 VCT solver (`V296`/`V295`). Guaranteed win in $\le 33$ plies (`34/35` $\le 31$, `33/35` $\le 29$, `30/35` $\le 25$, `17/35` $\le 23$). Tested `41/41` wins strictly within per-orbit bounds with exact deterministic replay.
- **White (`WhiteDefenseEngine`)**: Explicitly tags every move:
  - `PROVEN_WHITE_H8_W23`: Exact `V297` Thm C tree + `V292` leaf defense (proven non-losing through ply 23 after `B1=H8`; tested `8/8`).
  - `PROVEN_WHITE_P5_I7_W31`: Exact `V297` Thm B tree + `V292` leaf defense (proven non-losing through ply 31 from `H8-G7-I8-J8-I7`; tested `6/6`).
  - `LIVE_VERIFIED_W31_SAFE` / `DETERMINISTIC_FRONTIER_W31`: Deterministic slant opening + live `V292` checks on unproven global 31-ply branches.

```bash
python app/play_gomoku.py --web --port 8765       # Local Web UI (http://127.0.0.1:8765/)
python app/play_gomoku.py --cli --mode black33    # Terminal CLI: black33 | white_p5_w31 | white_h8_w23 | white_w31
```

---

## Repository Structure

```text
├── lean4/          # Lean 4.36.0 formalization (Gomoku/*.lean) & native checker (Main.lean)
├── engine/         # Pure C++ deterministic solvers (V292, V295, V296, V298 HyperSolver) & build_engines.py
├── app/            # Deterministic Black-33 / White-defense engines, CLI & local Web UI
├── data/           # Compact book (14.7 KB), 500 WinCerts, 6 DefCerts, 3 V297 trees, global T*>=25 (2.50 MB), Puyue T>=33 (3.02 MB), H8 T*>=27 (0.14 MB) & H8 T*>=29 (0.60 MB)
├── audits/         # Zero-trust audit JSONs, Lean 4 E2E audits, V155/V292 cross-checks (509/509 + 363/363), and audit scripts
├── timestamps/     # Release v1.0.0 manifest, DigiCert & Sectigo RFC 3161 .tsr, Bitcoin .ots, SWH receipt
├── docs/           # Technical proof reports (E2E Lean 4, V295, V297, V298 Global T*>=25, Puyue T>=33, Center T*(H8)>=27/29)
└── tests/          # Automated Lean 4 and deterministic engine verification suites
```

---

## Research Roadmap

| Priority | Objective |
| :---: | :--- |
| **S** | Search alternative Black 3rd moves (bypassing the now-refuted Puyue `B3=I8`) for a $\le 31$-ply win on Slant `W2=G7`, or refute remaining Slant $B_3$ candidates at $W_{31}$ |
| **A** | Extend unconditional lower bounds ($T^*(\mathrm{H8}) \ge 27$ / global $W_{25} \to W_{27}$); export explicit `DefCert` trees for lower-bound leaves; publish Zenodo DOI archive |
| **B** | Distributed multi-machine proof-tree verification targeting $10^{11}$–$10^{12}$ states on `V298` (`~3.21M st/s` per 16-core node) |

---

## Citation

```bibtex
@misc{gomoku15_exact_bounds_2026,
  author       = {UnknownGlyph},
  title        = {Exact Bilateral Move-Length Bounds and Lean 4 Formal Soundness Verification for 15x15 Freestyle Gomoku},
  year         = {2026},
  howpublished = {\url{https://github.com/UnknownGlyph/gomoku15-exact-bounds}},
  note         = {Release v1.0.0 (commit 2c9f865), RFC 3161 & OpenTimestamps anchored}
}
```
