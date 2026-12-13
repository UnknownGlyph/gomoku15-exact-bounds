# gomoku15-exact-bounds

[![Lean 4.36.0](https://img.shields.io/badge/Lean_4-v4.36.0-blue.svg)](./lean4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard_Only-brightgreen.svg)](#trusted-computing-base--verification-boundaries)
[![Release](https://img.shields.io/badge/Release-v1.1.0_E2E_Corpus-informational.svg)](https://github.com/UnknownGlyph/gomoku15-exact-bounds/releases/tag/v1.1.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-lightgrey.svg)](./LICENSE)

[中文文档](./README_CN.md) · [End-to-End Lean 4 Report](./docs/E2E_LEAN4_CERTIFICATION_REPORT.md) · [V295 Report](./docs/V295_EMPTY_BOARD_W33_REPORT.md) · [V297 Report](./docs/V297_BILATERAL_PROOF_REPORT.md) · [Cryptographic Timestamps](./timestamps/VERIFY_TIMESTAMP.md)

Computer-assisted bilateral move-length bounds, a Lean 4 formal soundness verification library, and deterministic playing engines for **15×15 Freestyle Gomoku** (Black moves first; first line of $\ge 5$ stones wins; no restrictions; all plies counted from the empty board).

---

## Exact Bounds

Let $T^*$ be the worst-case guaranteed winning ply for Black from the empty board under optimal play, $T^*(\mathrm{H8})$ the value conditioned on $B_1 = \mathrm{H8}$, and $T(S)$ the value from a fixed position $S$. Write $W_T(S) = \mathrm{FALSE}$ if Black cannot force a win from $S$ within total ply $\le T$.

| Target | Bound | Scope / Proof Scale | Audit & Cross-Check | Artifact |
| :--- | :--- | :--- | :--- | :--- |
| Empty board (global upper, E2E Lean 4) | $T^* \le 33$ | `35/35` $D_4$ orbits (`224/224` $W_2$), `34/35` orbits $\le 31$ (`220/224`, `98.21%`), outer 26 orbits $\le 27$; `91,328` certs, `17,699,833` `WinCert` nodes, `3,231` M18 gates | **Single-binary Lean 4 E2E verified** (`375.51s`, `fastCheckFull35Orbits_sound`) | [`e2e_full35_lean4_audit.json`](./audits/e2e_full35_lean4_audit.json) |
| Empty board (V295/V296 reference archives) | $T^* \le 33$ / `34/35` $\le 31$ | `V295`: `63,023` trees (`26,539,508` nodes); `V296`: Direct `H7` `222/222`, Puyue `I8` `221/222` (only `W4=J8` open), `84,960` trees (`27,578,529` nodes) | Zero-trust audited; `V155` `308/308` & `328/328` match | [`v295_full35_w33_total_audit.json`](./audits/v295_full35_w33_total_audit.json) |
| Empty board (global lower) | $T^* \ge 23$ | `225/225` $B_1$, `50,175/50,175` 3-ply roots ($W_{21}=\mathrm{FALSE}$) | Zero-recursion audited (`V290`) | [`V297_BILATERAL_PROOF_REPORT.md`](./docs/V297_BILATERAL_PROOF_REPORT.md) |
| Center opening $B_1=\mathrm{H8}$ | $T^*(\mathrm{H8}) \ge 25$ | `118/118` mirror orbits (`223/223` $B_3$, $W_2=\mathrm{H7}$), `3,147` `FALSE` facts, `1,009,462,000` states | Audited; `V155` `16/16`; Lean structure/M9 checked (`3,413` nodes) | [`v297_h8_w23_audit.json`](./audits/v297_h8_w23_audit.json) |
| Puyue `P5_I7` + `W6=G9` ($W_{29}$) | $T(S) \ge 31$ | `219/219` $B_7$, `1,096` `FALSE` facts, `271,767,707` states | Audited; `V155` `16/16`; Lean structure/M9 checked (`1,221` nodes) | [`v297_p5_puyue_i7_w29_audit.json`](./audits/v297_p5_puyue_i7_w29_audit.json) |
| Puyue `P5_I7` + `W6=G9` ($W_{31}$) | $T(S) \ge 33$ | `219/219` $B_7$, `6,062` `FALSE` facts, `1,169,745,369` states (`1259.2s`) | Audited; `V155` `16/16`; Lean structure/M9 checked (`6,521` nodes) | [`v297_p5_puyue_i7_w31_audit.json`](./audits/v297_p5_puyue_i7_w31_audit.json) |

- **Current unconditional intervals**: $23 \le T^* \le 33$ (empty board), $25 \le T^*(\mathrm{H8}) \le 33$ (center opening).
- **Cumulative dual-engine cross-check** (`V288–V297` vs. immutable `v155_baseline.exe`): `376 / 376` zero mismatch.
- **Note on fixed-branch bounds**: Global $T^* \le 33$ (achieved via Slant `B3=I7`) and local $T(S) \ge 33$ for $S=(\mathrm{H8,G7,I8,J8,I7,G9})$ do **not** imply $T(S) = 33$; proving an upper bound on $T(S)$ requires a dedicated winning tree rooted at $S$.
- **Note on global White 31-ply defense**: Global $W_{31} = \mathrm{FALSE}$ ($T^* \ge 33$) remains open. Proven non-losing White bounds are $W_{21}$ (global), $W_{23}$ (`B1=H8`), and $W_{31}$ (fixed branch $S$).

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
| `verify-orbits` | `35/35` $D_4$ canonical orbit coverage (`224/224` $W_2$), declared bounds, `2,847` `B_BRANCH` skeleton legality on bundled `11 KB` book | Skeleton-only check; use `verify-full35-e2e` on the Zenodo proof corpus for leaf certification |
| `verify-win-certs` / `verify-win-list` | Invokes soundness-proved `Gomoku.fastCheckWinCert` across all 8 production node types (`A5/A1/AD4/AT10/A/F1/F2/F3`). Bundled sample: **`500/500`** `Direct_H7_G7_W31` certs (`32,647` nodes, `0.85s`) | Sample/directory verification mode |
| `verify-def-certs` | Invokes soundness-proved `Gomoku.checkDefCert` on explicit defense trees (`6/6` bundled covering all 6 constructors incl. full 221-cell `bAll` + `m9Superset`) | Sample-level explicit `DefCert` trees |
| `verify-v297` | Full `V297` tree topology (`11,155` nodes), board disjointness, horizon conservation, 100% empty-cell / 223-orbit coverage, and Theorem M9 superset inclusion | `LEAF_FALSE` game-theoretic truth is **not** re-proved by `checkDefCert`; it relies on single-source `V292` (`SHA256` locked) + `V155` dual-engine cross-check |

---

## Reproducibility

```bash
# 1. Lean 4 build, #print axioms audit (17 core theorems), leanchecker-paranoid, and native checker on all 6 bundled datasets
python tests/verify_lean4.py

# 2. Full 35/35 orbits end-to-end certification on the Release v1.1.0 / Zenodo proof corpus (31.57 MB, ~6.3 min, 1 core)
#    Download gomoku15_exact_bounds_zenodo_v1.1.0.tar.gz (SHA256: 7cd81deec98255c76ecf22c79fccf36ebccf5b26a368350bcbcebbad3cb6a4b2)
lean4/.lake/build/bin/gomoku_lean_checker verify-full35-e2e <extracted_corpus_dir>
#    Or run the full bundle reproduction script inside the extracted archive:
python verify_zenodo_bundle.py

# 3. Compile pure C++17 deterministic solvers (V292, V295, V296) into engine/bin/
python engine/build_engines.py

# 4. Run end-to-end deterministic engine verification (41 Black games across all 35 orbits + proven White defenses)
python tests/run_all_tests.py
```

### Deterministic Playing Engines (`app/`)

- **Black (`Black33DeterministicEngine`)**: Uses `data/black33_book.json.gz` (`11.1 KB`, all 35 $D_4$ orbits) + deterministic C++17 VCT solver (`V296`/`V295`). Guaranteed win in $\le 33$ plies (`34/35` orbits $\le 31$). Tested `41/41` wins (`worst_ply = 23`, exact deterministic replay).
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
├── engine/         # Pure C++17 deterministic solvers (V292, V295, V296) & build_engines.py
├── app/            # Deterministic Black-33 / White-defense engines, CLI & local Web UI
├── data/           # Compact gzipped strategy book (11 KB), 500 WinCerts, 6 DefCerts, 3 full V297 trees
├── audits/         # Zero-trust audit JSONs, V155 cross-checks (376/376), and V297 audit scripts
├── timestamps/     # Release v1.0.0 manifest, DigiCert & Sectigo RFC 3161 .tsr, Bitcoin .ots, SWH receipt
├── docs/           # Technical proof reports (V295, V297)
└── tests/          # Automated Lean 4 and deterministic engine verification suites
```

---

## Research Roadmap

| Priority | Objective |
| :---: | :--- |
| **S** | Close remaining Black 5th moves (e.g., `B5=H9`, `F9`) under `H8-G7-I8-J8` at $W_{31}$, or find an alternative Black 3rd move achieving $\le 31$ ply on the Slant `W2=G7` orbit |
| **A** | Extend unconditional global lower bounds ($W_{23} \to W_{25} \to W_{27}$); export explicit `DefCert` trees for `V297` leaves; publish `gomoku15_exact_bounds_zenodo_v1.1.0.tar.gz` on Zenodo for permanent DOI |
| **B** | Persistent transposition tables & distributed proof-tree verification targeting $10^{11}$–$10^{12}$ states |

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
