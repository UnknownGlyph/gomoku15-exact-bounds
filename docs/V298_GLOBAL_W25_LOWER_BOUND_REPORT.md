# V298 HyperSolver & Unconditional Empty-Board Global Lower Bound $T^* \ge 25$

## 1. Main Theorem

For **15×15 Freestyle Gomoku** from the empty board (Black moves first; first line of $\ge 5$ stones wins; no restrictions; all plies counted from the empty board):

> **Theorem G25 (Unconditional Empty-Board Global Lower Bound)**:
> For every legal opening move $B_1 \in \{0,\dots,224\}$ on the empty 15×15 board (all **`36 / 36`** $D_4$-symmetry orbits = **`225 / 225`** squares), there exists a legal White reply $W_2(B_1) \neq B_1$ such that Black cannot force a win within total ply $\le 23$:
> $$W_{23}(\varnothing) = \mathrm{FALSE} \implies T^* \ge 25.$$

Combined with the Lean 4 end-to-end certified global upper bound $T^* \le 33$ (`34/35` $W_2$-orbits $\le 31$, Release `v1.1.0`), the unconditional exact winning-distance interval for empty-board 15×15 Freestyle Gomoku is narrowed from $[23, 33]$ to:

$$25 \le T^* \le 33.$$

---

## 2. Engine Engineering & Mathematical Acceleration (`V298 HyperSolver`)

Source: [`engine/gomoku_v298_hyper_solver.cpp`](../engine/gomoku_v298_hyper_solver.cpp) (`SHA256 = 147970ffcd4bae6b30cb55e8b13541cb16623d1c497114fd7d5dd4c46fbb10b7`).

Profiling `V292` (`130k–160k states/s` single core) via `__rdtsc` cycle counters revealed that `87%` of search runtime was consumed by three bottlenecks: `es_potential_prunes` at `b_rem = 4` (`48%` of cycles with `0.00%` pruning rate on midgame positions), `find_one_move_double_open_three_win` (`27%`), and branched `move_score` evaluation (`12%`), plus per-query `150 MB` TT reallocation.

`V298` resolves these while preserving exact mathematical equivalence with immutable `V155` and `V292`:

1. **64-byte Cache-Line Generation-Aware 4-Way Persistent TT (`HyperTT`)**: Lossless 450-bit board packing (`PackedBoard`, 7×`uint64_t`, zero hash collisions) + incremental SplitMix64 Zobrist hashing + 1-byte query generation counter to share verified bounds across `--batch-superset` queries without stale-entry pinning.
2. **Zero-Heap Flat Stack Layout**: Replaced per-node `array<vector<int>, 225>` heap allocations in F2/VCF hit-set computation with flat stack buffers and precomputed `line_mask[572]`.
3. **Theorem T11 & T12 (Exact Zero-Recursion Horizon Termination)**:
   - **T12**: In Black-win search, whenever the final ply belongs to White (`(horizon % 2 == 0 && color == 1)` or `(horizon % 2 == 1 && color == 2)`), White's final move cannot create a Black five-in-a-row, so `horizon` strictly reduces by `1`.
   - **T11**: Exact $O(n_3)$ zero-recursion resolution of `horizon == 3` and `horizon == 4` (double-four existence, common fork-hitting intersection, and White counter-four verification).
4. **ES Potential Gating & Linearized `b_rem = 3` Fork Bucketing (T9)**: Skips futile full-board DSU union-find at `b_rem = 4` when `total_phi > 80` (a pure sufficient-condition gate that preserves 100% soundness) and replaces $O(n^2)$ `b_rem = 3` pair checks with `pair_key` bucket sorting.
5. **T10-Fast Necessary-Condition Filtering**: Enforces `cur_atk3 + deg2[w] >= 3` and `must_hit` intersection over all opponent pure-3 lines before speculative `put`/`undo`, cutting `T10a/b` cost by >80%.
6. **Branchless `SC[6][6]` Lookup & Early-Exit `relevant` Scan**: Eliminates branching in move scoring and terminates full-line scanning once `possible && !common_live && relevant == empty_all`.

### 2.1 Zero-Mismatch Verification & Ablation Benchmark

| Suite | Scope | Mismatches vs `V155`/`V292` | `V292` Wall / Speed | `V298` Wall / Speed | Speedup |
| :--- | :--- | :---: | :--- | :--- | :---: |
| Phase 1 (Adversarial) | 150 dense midgame positions (`h=3..8`, 36 `TRUE`, 114 `FALSE`) | `0 / 150` | `4.325s` | `0.398s` | **`10.86×`** |
| Phase 2 (TT Timeout Isolation) | Forced small-budget `TIMEOUT` followed by full re-query | `0` pollution | — | — | — |
| Phase 3 (Real V297 Nodes) | 97 real `H8_W23` & `P5_I7_W31` nodes (`TRUE` & `FALSE`) | `0 / 97` | `44.551s` (`158,656 st/s`) | `15.865s` (`599,129 st/s`) | **`2.81×`** (`3.78×` st/s) |
| Phase 4 (25 Hardest `FALSE` Leaves) | 25 million-node leaves (`37.14M` `V292` states, `h>=13`) | `0 / 25` | `284.256s` (`130,670 st/s`) | `79.937s` (`519,357 st/s`) | **`3.56×`** (`3.97×` st/s) |
| Full Production Run (24 Workers) | 32 packs, `26,774,385,931` states on AMD Ryzen 9 7945HX | `0` | `~929,000 st/s` (`V297`) | **`3,207,819 st/s`** (`8,346.6s`) | **`3.45×`** cluster |

---

## 3. Mathematical Proof Architecture for All 36 $D_4$ Orbits

1. **Orbit #1 (`H8`, center)**: Reuses the audited `V297` Theorem C proof (`118/118` mirror orbits, `223/223` $B_3$, `W2 = H7`, `1,009,462,000` states).
2. **Remaining 35 $D_4$ Orbits (`32` Disjoint Packs)**:
   - **Geometry-Optimal White Reply $W_2(B_1)$**:
     - For active interior / mid-board orbits ($\min(x, y) \ge 1$ except edge row 1, `y >= 1`), White plays the adjacent centripetal blocking reply $W_2(x, y) = (x + \mathbf{1}_{x < 7}, y + \mathbf{1}_{y < 7})$ (e.g., `H7 -> H8`, `F6 -> G7`, `E5 -> F6`, `G6 -> H7`, `D2 -> E3`), neutralizing immediate open-two threats and preserving exact mirror symmetry on all axis orbits (`MIRROR_X` on column `H`, `MIRROR_D` on main diagonal `x = y`).
     - For outer boundary row-1 orbits (`B1..G1`) and corner/diagonal `C3`, White occupies center `W2 = H8`, seizing global initiative while edge attacks hit the board border.
   - **Symmetry-Equivariant Corner Piggybacking (Theorem M9)**: On 3 axis orbits (`AX_G7_A1`, `AX_H6_H1`, `AX_F6_B2`), an opposite extreme corner/edge orbit (`cheb >= 8`, invariant under the same mirror axis) is packed into $B_0$, simultaneously proving both $D_4$ orbits in one mirror-halved (`117`-orbit) tree via Lean-proved `theorem_M9_superset_refute`.
   - **3-Round Multi-Anchor Non-Collinear Phase 1 Sweep**: Automatically selects the top-2 fastest `W4` anchors via Rapfi prior + `V298` race, then packs non-collinear far $B_3$ squares (`k = 7, 4, 2`) to eliminate `60%–82%` of all $B_3$ replies in ~60–90 seconds per orbit before LPT (Longest-Processing-Time-First) concurrent closure of remaining local $B_3$ moves.

### 3.1 Verification & Cross-Check Summary

| Verification Layer | Result | Scope & Details |
| :--- | :---: | :--- |
| Zero-Trust Audit (`audits/audit_global_w23.py`) | **`PASS`** | `36/36` $D_4$ orbits (`225/225` empty-board $B_1$ squares); `106,165` unique `V298` `FALSE` facts (`13,749` `TIMEOUT` & `3,103` `TRUE` strictly rejected); `26,774,385,931` `V298` states (`8,451,825,521` ES prunes, `2,136,601,782` T11/T12 prunes) + `1,009,462,000` `H8` states = **`27,783,847,931` total states** |
| Independent Historical Engine `V292` Cross-Check | **`150 / 150 MATCH`** | Stratified across all 32 new proof packs (including multi-stone M9 superset leaves), `0` mismatch |
| Immutable Baseline Engine `V155` Cross-Check | **`81 / 81 MATCH`** | Stratified across all 32 new proof packs (bringing cumulative project-wide `V155` cross-check to **`457 / 457` zero mismatch**) |
| Native Lean 4 Checker (`verify-global-w23`) | **`PASS` (`2.17s`)** | Verifies all `36/36` $D_4$ orbits (`225/225` $B_1$), `32` packs + `H8`, `122,265` tree nodes (`83,754` external `FALSE` leaves, `4,726` `W_BRANCH`, `1,262` `FULL_B_M9`, `32,522` M9 supersets), mirror equivariance, 100% $B_3$/empty-cell coverage, and M9 superset inclusion |

### 3.2 Explicit Trust Boundary Disclosure

Consistent with the repository's layered TCB policy:
- `gomoku_lean_checker verify-global-w23` formally validates the complete global 36-orbit proof topology, $D_4$ 225-square coverage, mirror-axis equivariance, horizon conservation, full $B_3$/empty-cell coverage, and Theorem M9 superset inclusion on the bundled proof archive [`data/v298_global_w23_proof.tar.gz`](../data/v298_global_w23_proof.tar.gz) (`2.50 MB`) + [`data/v297_h8_w23_proof.json.gz`](../data/v297_h8_w23_proof.json.gz).
- Individual `LEAF_FALSE` / `M9_FAR_SUPERSET_FALSE` game-theoretic truth values are **not** re-proved by `checkDefCert` inside Lean 4; their trust rests on single-source `V298` (`SHA256`-locked) + `V292` (`150/150`) + immutable `V155` (`81/81`) three-engine zero-mismatch verification.
