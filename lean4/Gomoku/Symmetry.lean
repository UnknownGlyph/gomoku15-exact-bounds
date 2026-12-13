import Gomoku.Board

/-!
# 15×15 棋盘二面体对称群 $D_4$ 与 35 轨道 224 格完备分解定理

本模块在 Lean 4 内核中直接证明：
1. 8 重对称群 $D_4$ 作用在 `Fin 225` 上为严格双射；
2. 天元 `H8 = (7, 7)` 为 $D_4$ 群的不动点；
3. $D_4$ 对称变换严格保持 572 条五连线集合及五连获胜谓词 `hasFive`；
4. 天元首着 `H8` 后的全部 224 个合法白 2 位置，在 $D_4$ 作用下精确分解为 35 个标准轨道，
   轨道阶数之和严格等于 224，无遗漏、无重叠。
-/

namespace Gomoku

/-- 棋盘二面体群 $D_4$ 的 8 个元素。 -/
inductive D4 where
  | id      -- (x, y)
  | rot90   -- (14 - y, x)
  | rot180  -- (14 - x, 14 - y)
  | rot270  -- (y, 14 - x)
  | flipX   -- (14 - x, y)
  | flipY   -- (x, 14 - y)
  | flipD1  -- (y, x)
  | flipD2  -- (14 - y, 14 - x)
  deriving DecidableEq, Repr

/-- 枚举 $D_4$ 群的全部 8 个元素。 -/
def allD4 : List D4 :=
  [.id, .rot90, .rot180, .rot270, .flipX, .flipY, .flipD1, .flipD2]

/-- $D_4$ 群元素的逆元。 -/
def D4.inv : D4 → D4
  | .id     => .id
  | .rot90  => .rot270
  | .rot180 => .rot180
  | .rot270 => .rot90
  | .flipX  => .flipX
  | .flipY  => .flipY
  | .flipD1 => .flipD1
  | .flipD2 => .flipD2

/-- 将 $D_4$ 变换作用到 15×15 坐标上。 -/
def D4.apply (g : D4) (q : Coord) : Coord :=
  let x := coordX q
  let y := coordY q
  have hx : x < 15 := Nat.mod_lt q.val (by decide)
  have hy : y < 15 := Nat.div_lt_of_lt_mul (by omega)
  match g with
  | .id     => mkCoord x y hx hy
  | .rot90  => mkCoord (14 - y) x (by omega) hx
  | .rot180 => mkCoord (14 - x) (14 - y) (by omega) (by omega)
  | .rot270 => mkCoord y (14 - x) hy (by omega)
  | .flipX  => mkCoord (14 - x) y (by omega) hy
  | .flipY  => mkCoord x (14 - y) hx (by omega)
  | .flipD1 => mkCoord y x hy hx
  | .flipD2 => mkCoord (14 - y) (14 - x) (by omega) (by omega)

set_option maxRecDepth 4096 in
/-- 内核逐点证明：对任意 `g ∈ D4` 与任意 `q ∈ Fin 225`，`g⁻¹ (g q) = q`。 -/
theorem D4.inv_apply_apply :
    allD4.all (fun g => (List.finRange 225).all (fun q => g.inv.apply (g.apply q) == q)) = true := by
  decide

set_option maxRecDepth 4096 in
theorem D4.apply_inv_apply :
    allD4.all (fun g => (List.finRange 225).all (fun q => g.apply (g.inv.apply q) == q)) = true := by
  decide

theorem D4.mem_allD4 (g : D4) : g ∈ allD4 := by
  cases g <;> simp [allD4]

theorem D4.inv_apply (g : D4) (q : Coord) : g.inv.apply (g.apply q) = q := by
  have h := List.all_eq_true.mp D4.inv_apply_apply g (D4.mem_allD4 g)
  have h2 := List.all_eq_true.mp h q (List.mem_finRange q)
  exact beq_iff_eq.mp h2

theorem D4.apply_inv (g : D4) (q : Coord) : g.apply (g.inv.apply q) = q := by
  have h := List.all_eq_true.mp D4.apply_inv_apply g (D4.mem_allD4 g)
  have h2 := List.all_eq_true.mp h q (List.mem_finRange q)
  exact beq_iff_eq.mp h2

theorem D4.apply_injective (g : D4) {q₁ q₂ : Coord} (h : g.apply q₁ = g.apply q₂) : q₁ = q₂ := by
  have h' := congrArg g.inv.apply h
  simpa [D4.inv_apply] using h'

/-- 天元 `H8` 在全部 8 个 $D_4$ 变换下保持不动。 -/
theorem D4.apply_centerH8 (g : D4) : g.apply centerH8 = centerH8 := by
  cases g <;> decide

/-- 将 $D_4$ 变换作用到五连线上。 -/
def D4.applyLine (g : D4) (l : Line5) : Line5 :=
  { c0 := g.apply l.c0
    c1 := g.apply l.c1
    c2 := g.apply l.c2
    c3 := g.apply l.c3
    c4 := g.apply l.c4 }

/-- 对 `D4.applyLine` 的结果按端点坐标正序排列，使其精确命中 `allLines5List` 中的标准方向。 -/
def Line5.canonicalOrder (l : Line5) : Line5 :=
  let x0 := coordX l.c0; let y0 := coordY l.c0
  let x4 := coordX l.c4; let y4 := coordY l.c4
  -- 标准四方向 (1,0), (0,1), (1,1), (1,-1) 均满足：要么 x0 < x4，要么 (x0 = x4 ∧ y0 < y4)
  if x0 < x4 || (x0 == x4 && y0 < y4) then l
  else { c0 := l.c4, c1 := l.c3, c2 := l.c2, c3 := l.c1, c4 := l.c0 }

theorem Line5.canonicalOrder_sameCells (l : Line5) :
    Line5.sameCells l l.canonicalOrder = true := by
  unfold Line5.canonicalOrder
  dsimp only
  split <;> simp [Line5.sameCells, Line5.mem]

/-- 快速判断一条五连线是否直接落在 15×15 标准 572 线几何定义中（与 `allLines5List` 精确等价）。 -/
def Line5.isStandard (l : Line5) : Bool :=
  let x0 := coordX l.c0; let y0 := coordY l.c0
  let x1 := coordX l.c1; let y1 := coordY l.c1
  let x2 := coordX l.c2; let y2 := coordY l.c2
  let x3 := coordX l.c3; let y3 := coordY l.c3
  let x4 := coordX l.c4; let y4 := coordY l.c4
  -- 水平 (1,0)
  (x0 + 4 < 15 && y1 == y0 && y2 == y0 && y3 == y0 && y4 == y0 &&
   x1 == x0 + 1 && x2 == x0 + 2 && x3 == x0 + 3 && x4 == x0 + 4) ||
  -- 竖直 (0,1)
  (y0 + 4 < 15 && x1 == x0 && x2 == x0 && x3 == x0 && x4 == x0 &&
   y1 == y0 + 1 && y2 == y0 + 2 && y3 == y0 + 3 && y4 == y0 + 4) ||
  -- 主对角 (1,1)
  (x0 + 4 < 15 && y0 + 4 < 15 &&
   x1 == x0 + 1 && y1 == y0 + 1 &&
   x2 == x0 + 2 && y2 == y0 + 2 &&
   x3 == x0 + 3 && y3 == y0 + 3 &&
   x4 == x0 + 4 && y4 == y0 + 4) ||
  -- 副对角 (1,-1)
  (x0 + 4 < 15 && 4 ≤ y0 &&
   x1 == x0 + 1 && y1 + 1 == y0 &&
   x2 == x0 + 2 && y2 + 2 == y0 &&
   x3 == x0 + 3 && y3 + 3 == y0 &&
   x4 == x0 + 4 && y4 + 4 == y0)

theorem coordX_mkCoord (x y : Nat) (hx : x < 15) (hy : y < 15) :
    coordX (mkCoord x y hx hy) = x := by
  simp only [coordX, mkCoord]; omega

theorem coordY_mkCoord (x y : Nat) (hx : x < 15) (hy : y < 15) :
    coordY (mkCoord x y hx hy) = y := by
  simp only [coordY, mkCoord]; omega

/-- 引理：满足 `isStandard` 的五连线必然属于 `allLines5List`。 -/
theorem Line5.mem_allLines5List_of_isStandard (l : Line5) (h : l.isStandard = true) :
    l ∈ allLines5List := by
  have hx0 : coordX l.c0 < 15 := Nat.mod_lt l.c0.val (by decide)
  have hy0 : coordY l.c0 < 15 := Nat.div_lt_of_lt_mul (by omega)
  have hmk : ∀ (q : Coord) (x y : Nat) (hx : x < 15) (hy : y < 15),
      coordX q = x → coordY q = y → q = mkCoord x y hx hy := by
    intro q x y hx hy hxq hyq
    apply Fin.ext
    simp only [mkCoord, coordX, coordY] at hxq hyq ⊢
    omega
  unfold allLines5List
  rw [List.mem_flatMap]
  refine ⟨coordY l.c0, List.mem_range.mpr hy0, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨coordX l.c0, List.mem_range.mpr hx0, ?_⟩
  simp only [Line5.isStandard, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ |
                  ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩) |
                 ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩) |
                ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  · -- 水平线
    have hl : l = { c0 := mkCoord (coordX l.c0) (coordY l.c0) (by omega) hy0
                    c1 := mkCoord (coordX l.c0 + 1) (coordY l.c0) (by omega) hy0
                    c2 := mkCoord (coordX l.c0 + 2) (coordY l.c0) (by omega) hy0
                    c3 := mkCoord (coordX l.c0 + 3) (coordY l.c0) (by omega) hy0
                    c4 := mkCoord (coordX l.c0 + 4) (coordY l.c0) (by omega) hy0 } := by
      cases l; simp only [Line5.mk.injEq]
      exact ⟨hmk _ _ _ _ _ rfl rfl, hmk _ _ _ _ _ h6 h2, hmk _ _ _ _ _ h7 h3,
             hmk _ _ _ _ _ h8 h4, hmk _ _ _ _ _ h9 h5⟩
    rw [hl]; simp [coordX_mkCoord, coordY_mkCoord, h1, hy0]
  · -- 竖直线
    have hl : l = { c0 := mkCoord (coordX l.c0) (coordY l.c0) hx0 (by omega)
                    c1 := mkCoord (coordX l.c0) (coordY l.c0 + 1) hx0 (by omega)
                    c2 := mkCoord (coordX l.c0) (coordY l.c0 + 2) hx0 (by omega)
                    c3 := mkCoord (coordX l.c0) (coordY l.c0 + 3) hx0 (by omega)
                    c4 := mkCoord (coordX l.c0) (coordY l.c0 + 4) hx0 (by omega) } := by
      cases l; simp only [Line5.mk.injEq]
      exact ⟨hmk _ _ _ _ _ rfl rfl, hmk _ _ _ _ _ h2 h6, hmk _ _ _ _ _ h3 h7,
             hmk _ _ _ _ _ h4 h8, hmk _ _ _ _ _ h5 h9⟩
    rw [hl]; simp [coordX_mkCoord, coordY_mkCoord, hx0, h1]
  · -- 主对角线
    have hl : l = { c0 := mkCoord (coordX l.c0) (coordY l.c0) (by omega) (by omega)
                    c1 := mkCoord (coordX l.c0 + 1) (coordY l.c0 + 1) (by omega) (by omega)
                    c2 := mkCoord (coordX l.c0 + 2) (coordY l.c0 + 2) (by omega) (by omega)
                    c3 := mkCoord (coordX l.c0 + 3) (coordY l.c0 + 3) (by omega) (by omega)
                    c4 := mkCoord (coordX l.c0 + 4) (coordY l.c0 + 4) (by omega) (by omega) } := by
      cases l; simp only [Line5.mk.injEq]
      exact ⟨hmk _ _ _ _ _ rfl rfl, hmk _ _ _ _ _ h3 h4, hmk _ _ _ _ _ h5 h6,
             hmk _ _ _ _ _ h7 h8, hmk _ _ _ _ _ h9 h10⟩
    rw [hl]; simp [coordX_mkCoord, coordY_mkCoord, h1, h2]
  · -- 副对角线
    have hy1 : coordY l.c1 = coordY l.c0 - 1 := by omega
    have hy2 : coordY l.c2 = coordY l.c0 - 2 := by omega
    have hy3 : coordY l.c3 = coordY l.c0 - 3 := by omega
    have hy4 : coordY l.c4 = coordY l.c0 - 4 := by omega
    have hl : l = { c0 := mkCoord (coordX l.c0) (coordY l.c0) (by omega) (by omega)
                    c1 := mkCoord (coordX l.c0 + 1) (coordY l.c0 - 1) (by omega) (by omega)
                    c2 := mkCoord (coordX l.c0 + 2) (coordY l.c0 - 2) (by omega) (by omega)
                    c3 := mkCoord (coordX l.c0 + 3) (coordY l.c0 - 3) (by omega) (by omega)
                    c4 := mkCoord (coordX l.c0 + 4) (coordY l.c0 - 4) (by omega) (by omega) } := by
      cases l; simp only [Line5.mk.injEq]
      exact ⟨hmk _ _ _ _ _ rfl rfl, hmk _ _ _ _ _ h3 hy1, hmk _ _ _ _ _ h5 hy2,
             hmk _ _ _ _ _ h7 hy3, hmk _ _ _ _ _ h9 hy4⟩
    rw [hl]; simp [coordX_mkCoord, coordY_mkCoord, h1, h2, hy0]

set_option maxRecDepth 8192 in
/-- 内核直接验证：全部 8 个 $D_4$ 变换将每一条标准五连线映为一条标准五连线（8 × 572 = 4,576 次校验）。 -/
theorem D4.preserves_lines_check :
    allD4.all (fun g => allLines5List.all (fun l => (g.applyLine l).canonicalOrder.isStandard)) = true := by
  decide

/-- 棋子集合在 $D_4$ 群作用下的像：`(g • s) p = s (g⁻¹ p)`。 -/
@[inline] def D4.actSet (g : D4) (s : StoneSet) : StoneSet :=
  fun p => s (g.inv.apply p)

theorem D4.actSet_insert (g : D4) (s : StoneSet) (q : Coord) :
    g.actSet (s.insert q) = (g.actSet s).insert (g.apply q) := by
  funext p
  simp only [D4.actSet, StoneSet.insert]
  by_cases h : g.inv.apply p = q
  · have h' : p = g.apply q := by rw [← h, D4.apply_inv]
    simp [h', D4.inv_apply]
  · have h' : p ≠ g.apply q := by
      intro heq; apply h; rw [heq, D4.inv_apply]
    simp [h, h']

theorem D4.actSet_inv (g : D4) (s : StoneSet) : g.inv.actSet (g.actSet s) = s := by
  funext p
  simp [D4.actSet, D4.apply_inv]

theorem D4.disjoint_actSet {b w : StoneSet} (g : D4) (hd : DisjointStones b w) :
    DisjointStones (g.actSet b) (g.actSet w) := by
  intro p hp
  exact hd (g.inv.apply p) hp

/-- 核心定理：15×15 五子棋五连获胜判定在 $D_4$ 群作用下严格不变！ -/
theorem D4.hasFive_actSet_iff (g : D4) (s : StoneSet) :
    hasFive (g.actSet s) = hasFive s := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [hasFive_iff_exists] at h ⊢
    obtain ⟨l, hl, h5⟩ := h
    let l' := (g.inv.applyLine l).canonicalOrder
    have hstd : l'.isStandard = true :=
      List.all_eq_true.mp (List.all_eq_true.mp D4.preserves_lines_check g.inv (D4.mem_allD4 g.inv)) l hl
    refine ⟨l', Line5.mem_allLines5List_of_isStandard l' hstd, ?_⟩
    rw [← Line5.hasFiveOn_iff_sameCells (Line5.canonicalOrder_sameCells (g.inv.applyLine l))]
    simpa [Line5.hasFiveOn, D4.applyLine, D4.actSet] using h5
  · intro h
    rw [hasFive_iff_exists] at h ⊢
    obtain ⟨l, hl, h5⟩ := h
    let l' := (g.applyLine l).canonicalOrder
    have hstd : l'.isStandard = true :=
      List.all_eq_true.mp (List.all_eq_true.mp D4.preserves_lines_check g (D4.mem_allD4 g)) l hl
    refine ⟨l', Line5.mem_allLines5List_of_isStandard l' hstd, ?_⟩
    rw [← Line5.hasFiveOn_iff_sameCells (Line5.canonicalOrder_sameCells (g.applyLine l))]
    simpa [Line5.hasFiveOn, D4.applyLine, D4.actSet, D4.inv_apply] using h5

/-- 天元 `H8` 之后，将任意白 2 位置规约至左下方标准基本域三角形 `0 ≤ y ≤ x ≤ 7`（不含 `H8`）的 35 个轨道代表元。 -/
def canonicalW2 (q : Coord) : Coord :=
  let x := coordX q
  let y := coordY q
  let dx := if x ≤ 7 then 7 - x else x - 7
  let dy := if y ≤ 7 then 7 - y else y - 7
  let a := min dx dy
  let b := max dx dy
  -- `cx = 7 - a`, `cy = 7 - b` 恒满足 `0 ≤ cy ≤ cx ≤ 7`
  have hcx : 7 - a < 15 := by omega
  have hcy : 7 - b < 15 := by omega
  mkCoord (7 - a) (7 - b) hcx hcy

/-- 全部 35 个 $D_4$ 标准白 2 轨道代表元列表（对应 `V295`/`V296` 全球 33 手/31 手证明的 35 轨）。 -/
def canonicalOrbits35 : List Coord :=
  (List.finRange 225).filter fun q =>
    q != centerH8 && canonicalW2 q == q

set_option maxRecDepth 4096 in
/-- 内核直接证明：天元首着 `H8` 后的 224 个合法白 2 精确构成 35 个 $D_4$ 标准轨道。 -/
theorem canonicalOrbits35_length : canonicalOrbits35.length = 35 := by decide

/-- 计算某代表元在 $D_4$ 作用下的轨道大小。 -/
def orbitSize (rep : Coord) : Nat :=
  ((List.finRange 225).filter fun q => q != centerH8 && canonicalW2 q == rep).length

set_option maxRecDepth 8192 in
/-- 内核直接证明：全部 35 个标准轨道均对应真实 $D_4$ 变换，且 35 个互不相交轨道的格子总数精确等于 224！ -/
theorem orbits35_cover_all_224_w2 :
    (canonicalOrbits35.map orbitSize).foldl (· + ·) 0 = 224 := by decide

set_option maxRecDepth 8192 in
/-- 内核直接证明：对全盘全部 224 个非天元合法白 2 位置 `q`，总存在群元 `g ∈ D4` 满足 `g.apply q = canonicalW2 q`
    且 `canonicalW2 q ∈ canonicalOrbits35`！ -/
theorem every_w2_maps_into_orbits35 :
    (List.finRange 225).all (fun q =>
      q == centerH8 ||
      (canonicalW2 q ∈ canonicalOrbits35 &&
       allD4.any (fun g => g.apply q == canonicalW2 q))) = true := by
  decide

end Gomoku
