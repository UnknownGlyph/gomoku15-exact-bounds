# End-to-End Lean 4 Certification Report (35/35 Canonical $D_4$ Orbits, $T^* \le 33$)

- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero `sorry`, zero `native_decide`, `leanchecker-paranoid`: `PASS`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Soundness Chain**: `Gomoku.checkWinCert_immune_white` -> `Gomoku.checkWinCert_sound` -> `Gomoku.fastCheckWinCert_sound` -> `Gomoku.fastCheckMacroCert_sound` -> `Gomoku.fastCheckFull35Orbits_sound` -> `BlackWinsWithin StoneSet.empty StoneSet.empty true 33`
- **Single-Binary End-to-End Command**: `gomoku_lean_checker verify-full35-e2e <corpus_dir>`
- **Single-Binary Wall Time (1 core)**: `375.51s`

## Summary

| Metric | Verified Value |
| :--- | :--- |
| Canonical $D_4$ Orbits Verified | `35 / 35` (`224 / 224` legal White 2nd moves, `100%`) |
| Global Worst-Case Total Ply | `<= 33` (`T* <= 33`) |
| Orbits Strictly `<= 31` Ply | `34 / 35` (`220 / 224` cells, `98.21%`, incl. Direct `H7` `222/222`) |
| Outer 26 Orbits (`176/224` cells) | Strictly `<= 27` ply |
| Explicit JSON Certificate Files | `91,328` (`622.75 MB` uncompressed) |
| Verified `WinCert` Tree Nodes | `17,699,833` (all 8 production types: `A5/A1/AD4/AT10/A/F1/F2/F3`) |
| Verified `M18_WHITE_TURN` Gates | `3,231` (`91,293` sensitive + `605,409` Theorem M18-Exact immune moves) |
| Verified `B_BRANCH` Nodes | `3,196` |

## Single-Binary Verifier Output

```text
LEAN4_FULL35_E2E_PASS | orbits=35/35 | w2_cells=224/224 | worst_total_ply=33 | le31_orbits=34/35 | le31_cells=220/224 | cert_files=91328 | win_nodes=17699833 | m18_nodes=3231 | b_branches=3196 | sens_moves=91293 | immune_moves=605409 | theorem=Gomoku.fastCheckFull35Orbits_sound
```

## Explicit Trusted Computing Base (TCB)

For the global empty-board upper bound $T^* \le 33$ (`34/35` orbits $\le 31$):
- **Verified inside the Lean 4 kernel (`leanchecker-paranoid` PASS)**: all 15x15 board/572-line rules (`Board.lean`), $D_4$ symmetry and 35-orbit 224-cell completeness (`Symmetry.lean`), finite-horizon game semantics (`Game.lean`), Theorem M18-Exact immunity and 8-node `WinCert` soundness (`Verifier.lean`), 4x`UInt64` bitboard equivalence (`FastVerifier.lean`), and end-to-end macro-tree theorem `fastCheckFull35Orbits_sound`.
- **Remaining TCB for this execution**: the Lean 4 compiler/runtime plus the streaming JSON-to-`WinCert` parser and recursive I/O driver in `lean4/Main.lean` (`verifyMacroNodeIO` / `cmdVerifyFull35E2E`), which directly invokes `Gomoku.fastCheckWinCert`, `Gomoku.m18SensBB`, `Gomoku.hasFiveBB`, `Gomoku.hasPureFourBB`, and `Gomoku.isEmptyBB` on every node of all 35 orbits.
- **Lower-bound TCB (unchanged)**: `V297` lower bounds remain verified for tree topology, coverage, and Theorem M9 inclusion via `verify-v297`, while `LEAF_FALSE` game-theoretic truth relies on single-source `V292` (`SHA256` locked) and `V155` dual-engine cross-checks (`376/376`).

## Per-Orbit Verified Breakdown (All 35 Canonical $D_4$ Orbits)

| Orbit `W2` | `B3` | $D_4$ Cells | Verified Max Ply | Cert Files | `WinCert` Nodes | `M18` Gates | `B_BRANCH` | Immune Moves | Lean 4 Time | Manifest SHA256 (prefix) |
| :---: | :---: | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `A1` | `I9` | 4 | `<= 21` | 557 | 219,445 | 21 | 20 | 4,034 | 5.47s | `74ab036c705bf357` |
| `B1` | `I9` | 8 | `<= 21` | 676 | 221,614 | 24 | 23 | 4,575 | 5.61s | `8659f6e9a0c95ac6` |
| `B2` | `I9` | 4 | `<= 21` | 932 | 253,210 | 30 | 29 | 5,639 | 6.49s | `b474339798931a76` |
| `C1` | `I9` | 8 | `<= 23` | 425 | 246,952 | 11 | 10 | 1,990 | 5.90s | `623eff834228672a` |
| `C2` | `I9` | 8 | `<= 23` | 687 | 286,370 | 17 | 16 | 3,048 | 6.85s | `28c2ece0d6429e0f` |
| `C3` | `G9` | 4 | `<= 23` | 802 | 326,155 | 20 | 19 | 3,591 | 8.12s | `d5c35026a58d837c` |
| `D1` | `I9` | 8 | `<= 23` | 572 | 281,067 | 15 | 14 | 2,717 | 6.83s | `77e100ade65ccc08` |
| `D2` | `I9` | 8 | `<= 23` | 850 | 299,258 | 21 | 20 | 3,759 | 7.36s | `e5eab7d19dc2a619` |
| `E1` | `I9` | 8 | `<= 23` | 769 | 301,957 | 20 | 19 | 3,608 | 7.34s | `85401137cb673f38` |
| `E2` | `I9` | 8 | `<= 23` | 1,223 | 336,038 | 32 | 31 | 5,788 | 8.71s | `1e5788718d1da393` |
| `F1` | `I9` | 8 | `<= 23` | 684 | 301,491 | 17 | 16 | 3,043 | 8.01s | `3b2e59c0bd03c7ac` |
| `F2` | `I9` | 8 | `<= 23` | 1,091 | 338,152 | 26 | 25 | 4,616 | 9.31s | `65c04a73aae23a12` |
| `G1` | `I9` | 8 | `<= 23` | 685 | 305,795 | 17 | 16 | 3,042 | 8.06s | `dd9a6414bdd4e424` |
| `G2` | `I9` | 8 | `<= 23` | 1,132 | 327,601 | 27 | 26 | 4,795 | 8.61s | `3123174e433996a2` |
| `H1` | `I9` | 4 | `<= 23` | 686 | 308,239 | 17 | 16 | 3,041 | 8.56s | `2ec838823863f8b2` |
| `H2` | `I9` | 4 | `<= 23` | 1,167 | 324,198 | 26 | 25 | 4,540 | 9.35s | `4911ab865c68dc48` |
| `D4` | `G9` | 4 | `<= 25` | 1,158 | 449,891 | 23 | 22 | 3,897 | 11.63s | `d7cf1ea03be324bf` |
| `E3` | `I9` | 8 | `<= 25` | 1,392 | 388,923 | 28 | 27 | 4,755 | 10.85s | `f64076e50a93bed1` |
| `E5` | `G9` | 4 | `<= 25` | 1,715 | 466,048 | 42 | 41 | 7,500 | 13.21s | `e019b2b17c08f8e0` |
| `F3` | `I9` | 8 | `<= 25` | 1,612 | 410,367 | 37 | 36 | 6,493 | 12.11s | `44be417670635b6a` |
| `G3` | `I9` | 8 | `<= 25` | 1,436 | 377,233 | 32 | 31 | 5,575 | 10.16s | `3ba44302fe6e3c67` |
| `G4` | `G9` | 8 | `<= 25` | 1,182 | 465,037 | 26 | 25 | 4,535 | 12.34s | `276d8bb907795ba9` |
| `H3` | `I9` | 4 | `<= 25` | 1,439 | 409,884 | 31 | 30 | 5,354 | 11.71s | `2e538ef084ff63f6` |
| `D3` | `I9` | 8 | `<= 27` | 1,392 | 359,433 | 34 | 33 | 6,055 | 9.63s | `427f4f6cc196c61b` |
| `E4` | `I9` | 8 | `<= 27` | 1,638 | 460,200 | 40 | 39 | 7,123 | 12.84s | `12c34ad52f051f34` |
| `F4` | `I9` | 8 | `<= 27` | 1,849 | 485,598 | 38 | 37 | 6,492 | 13.87s | `0f936f340cc00e9c` |
| `H4` | `I9` | 4 | `<= 27` | 1,441 | 395,453 | 28 | 27 | 4,710 | 10.35s | `9dce7ccb5ab83164` |
| `F5` | `I9` | 8 | `<= 31` | 2,370 | 685,693 | 53 | 52 | 9,239 | 18.71s | `88606694a68fab53` |
| `F6` | `I9` | 4 | `<= 31` | 2,170 | 587,039 | 61 | 60 | 11,165 | 16.55s | `f5b4f80df18e2589` |
| `G5` | `I9` | 8 | `<= 31` | 2,425 | 580,652 | 49 | 48 | 8,306 | 16.33s | `8da043029d40e3d9` |
| `G6` | `I9` | 8 | `<= 31` | 4,513 | 825,326 | 126 | 125 | 22,890 | 22.18s | `23316d9c86646726` |
| `H5` | `I9` | 4 | `<= 31` | 2,111 | 541,189 | 42 | 41 | 7,102 | 14.77s | `f9ec5005b5d6dbe3` |
| `H6` | `I9` | 4 | `<= 31` | 3,329 | 624,565 | 75 | 74 | 13,050 | 16.56s | `5be97e9a5abcaaca` |
| `H7` | `G7` | 4 | `<= 31` | 35,936 | 3,123,141 | 1,759 | 1,758 | 340,027 | 77.25s | `a6d5f9d78aa2fec0` |
| `G7` | `I7` | 4 | `<= 33` | 9,282 | 1,386,619 | 366 | 365 | 69,315 | 34.90s | `35d36fe667621591` |

## Independent Reproduction (GitHub Release v1.1.0 / Zenodo Corpus)

- **Archive**: `gomoku15_exact_bounds_zenodo_v1.1.0.tar.gz` (`33,105,759` bytes / `31.57 MB`)
- **SHA256**: `7cd81deec98255c76ecf22c79fccf36ebccf5b26a368350bcbcebbad3cb6a4b2`
- **Download**: [GitHub Release v1.1.0](https://github.com/UnknownGlyph/gomoku15-exact-bounds/releases/tag/v1.1.0) (Zenodo DOI deposit ready via bundled `zenodo.json`)

Extract `gomoku15_exact_bounds_zenodo_v1.1.0.tar.gz` and run:

```bash
python verify_zenodo_bundle.py
```

The script verifies `MANIFEST.sha256`, compiles `Gomoku` and `gomoku_lean_checker` from source, audits `#print axioms` across all 17 core theorems, runs `leanchecker-paranoid Gomoku`, runs `gomoku_lean_checker verify-full35-e2e .` across all 35 orbits, and checks `DefCert` plus all three `V297` trees.
