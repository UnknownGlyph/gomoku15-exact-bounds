/-!
# 15×15 无禁手自由五子棋（Freestyle Gomoku）棋盘与五连线形式化模型

本模块在 Lean 4 内核中从零定义 15×15 棋盘坐标系、全部 572 条合法五连线，
以及棋盘状态、落子、纯线计数与五连获胜判定，不依赖任何外部库或公理。
-/

namespace Gomoku

/-- 15×15 棋盘上的合法坐标，编码为 `q = y * 15 + x ∈ {0, ..., 224}`。 -/
abbrev Coord := Fin 225

/-- 列号 `x ∈ {0, ..., 14}`（对应棋盘 `A..O`）。 -/
@[inline] def coordX (q : Coord) : Nat := q.val % 15

/-- 行号 `y ∈ {0, ..., 14}`（对应棋盘 `1..15`）。 -/
@[inline] def coordY (q : Coord) : Nat := q.val / 15

/-- 由合法 `(x, y)` 构造棋盘坐标。 -/
@[inline] def mkCoord (x y : Nat) (hx : x < 15) (hy : y < 15) : Coord :=
  ⟨y * 15 + x, by omega⟩

/-- 天元中心格 `H8 = (7, 7) = 112`。 -/
def centerH8 : Coord := ⟨112, by decide⟩

/-- 棋盘上的石子集合（特征函数表示）。 -/
abbrev StoneSet := Coord → Bool

/-- 空石子集合。 -/
def StoneSet.empty : StoneSet := fun _ => false

/-- 在集合中添加一颗位于 `q` 的石子。 -/
@[inline] def StoneSet.insert (s : StoneSet) (q : Coord) : StoneSet :=
  fun p => if p == q then true else s p

/-- 石子集合包含关系：`s₁ ⊆ s₂`。 -/
def StoneSet.Subset (s₁ s₂ : StoneSet) : Prop :=
  ∀ q : Coord, s₁ q = true → s₂ q = true

theorem StoneSet.subset_refl (s : StoneSet) : s.Subset s :=
  fun _ h => h

theorem StoneSet.subset_insert (s : StoneSet) (q : Coord) : s.Subset (s.insert q) := by
  intro p hp
  simp only [StoneSet.insert]
  split
  · rfl
  · exact hp

theorem StoneSet.insert_self (s : StoneSet) (q : Coord) : (s.insert q) q = true := by
  simp [StoneSet.insert]

theorem StoneSet.insert_ne (s : StoneSet) {q p : Coord} (hne : p ≠ q) :
    (s.insert q) p = s p := by
  have h : (p == q) = false := beq_false_of_ne hne
  simp [StoneSet.insert, h]

theorem StoneSet.insert_comm (s : StoneSet) (q₁ q₂ : Coord) :
    (s.insert q₁).insert q₂ = (s.insert q₂).insert q₁ := by
  funext p
  simp only [StoneSet.insert]
  by_cases h1 : p = q₁ <;> by_cases h2 : p = q₂ <;> simp [h1, h2]

theorem StoneSet.subset_insert_mono {s₁ s₂ : StoneSet} (h : s₁.Subset s₂) (q : Coord) :
    (s₁.insert q).Subset (s₂.insert q) := by
  intro p hp
  simp only [StoneSet.insert] at hp ⊢
  split at hp
  · simp_all
  · split
    · rfl
    · exact h p hp

/-- 15×15 棋盘上的一条连续 5-格线。 -/
structure Line5 where
  c0 : Coord
  c1 : Coord
  c2 : Coord
  c3 : Coord
  c4 : Coord
  deriving DecidableEq, Repr

/-- 判断坐标 `q` 是否属于五连线 `l`。 -/
@[inline] def Line5.mem (l : Line5) (q : Coord) : Bool :=
  q == l.c0 || q == l.c1 || q == l.c2 || q == l.c3 || q == l.c4

/-- 任意一条合法五连线的 5 个格点两两互异判定。 -/
def Line5.distinct (l : Line5) : Bool :=
  l.c0 != l.c1 && l.c0 != l.c2 && l.c0 != l.c3 && l.c0 != l.c4 &&
  l.c1 != l.c2 && l.c1 != l.c3 && l.c1 != l.c4 &&
  l.c2 != l.c3 && l.c2 != l.c4 &&
  l.c3 != l.c4

/-- 判断石子集 `s` 是否在五连线 `l` 上形成五连（含长连）。 -/
@[inline] def Line5.hasFiveOn (s : StoneSet) (l : Line5) : Bool :=
  s l.c0 && s l.c1 && s l.c2 && s l.c3 && s l.c4

/-- 统计石子集 `s` 在五连线 `l` 上的子数（0..5）。 -/
@[inline] def Line5.countOn (s : StoneSet) (l : Line5) : Nat :=
  (if s l.c0 then 1 else 0) +
  (if s l.c1 then 1 else 0) +
  (if s l.c2 then 1 else 0) +
  (if s l.c3 then 1 else 0) +
  (if s l.c4 then 1 else 0)

/-- 两条五连线是否包含完全相同的 5 个格点集合（允许端点顺序反转）。 -/
def Line5.sameCells (l₁ l₂ : Line5) : Bool :=
  l₂.mem l₁.c0 && l₂.mem l₁.c1 && l₂.mem l₁.c2 && l₂.mem l₁.c3 && l₂.mem l₁.c4 &&
  l₁.mem l₂.c0 && l₁.mem l₂.c1 && l₁.mem l₂.c2 && l₁.mem l₂.c3 && l₁.mem l₂.c4

theorem Line5.hasFiveOn_of_mem {s : StoneSet} {l : Line5}
    (h : l.hasFiveOn s = true) {q : Coord} (hq : l.mem q = true) : s q = true := by
  simp only [Line5.hasFiveOn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  simp only [Line5.mem, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with (((rfl | rfl) | rfl) | rfl) | rfl <;> assumption

theorem Line5.hasFiveOn_iff_sameCells {s : StoneSet} {l₁ l₂ : Line5}
    (h : Line5.sameCells l₁ l₂ = true) : l₁.hasFiveOn s = l₂.hasFiveOn s := by
  simp only [Line5.sameCells, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, m4⟩, n0⟩, n1⟩, n2⟩, n3⟩, n4⟩ := h
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h1
    simp only [Line5.hasFiveOn, Bool.and_eq_true]
    exact ⟨⟨⟨⟨hasFiveOn_of_mem h1 n0, hasFiveOn_of_mem h1 n1⟩,
              hasFiveOn_of_mem h1 n2⟩, hasFiveOn_of_mem h1 n3⟩,
              hasFiveOn_of_mem h1 n4⟩
  · intro h2
    simp only [Line5.hasFiveOn, Bool.and_eq_true]
    exact ⟨⟨⟨⟨hasFiveOn_of_mem h2 m0, hasFiveOn_of_mem h2 m1⟩,
              hasFiveOn_of_mem h2 m2⟩, hasFiveOn_of_mem h2 m3⟩,
              hasFiveOn_of_mem h2 m4⟩

theorem Line5.hasFiveOn_mono {s₁ s₂ : StoneSet} (hsub : s₁.Subset s₂) (l : Line5)
    (h : l.hasFiveOn s₁ = true) : l.hasFiveOn s₂ = true := by
  simp only [Line5.hasFiveOn, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨⟨hsub _ h0, hsub _ h1⟩, hsub _ h2⟩, hsub _ h3⟩, hsub _ h4⟩

theorem Line5.countOn_eq_five_iff (s : StoneSet) (l : Line5) :
    l.countOn s = 5 ↔ l.hasFiveOn s = true := by
  simp only [Line5.countOn, Line5.hasFiveOn, Bool.and_eq_true]
  cases s l.c0 <;> cases s l.c1 <;> cases s l.c2 <;> cases s l.c3 <;> cases s l.c4 <;> simp

theorem Line5.countOn_insert_not_mem (s : StoneSet) (l : Line5) (q : Coord)
    (hnm : l.mem q = false) : l.countOn (s.insert q) = l.countOn s := by
  simp only [Line5.mem, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hnm
  simp only [Line5.countOn, StoneSet.insert_ne s (Ne.symm h0), StoneSet.insert_ne s (Ne.symm h1),
    StoneSet.insert_ne s (Ne.symm h2), StoneSet.insert_ne s (Ne.symm h3),
    StoneSet.insert_ne s (Ne.symm h4)]

theorem Line5.countOn_insert_le (s : StoneSet) {l : Line5} (hdist : l.distinct = true) (q : Coord) :
    l.countOn (s.insert q) ≤ l.countOn s + 1 := by
  simp only [Line5.distinct, Bool.and_eq_true, bne_iff_ne] at hdist
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩ := hdist
  unfold Line5.countOn StoneSet.insert
  by_cases h0 : l.c0 = q
  · subst h0
    have e1 : (l.c1 == l.c0) = false := beq_false_of_ne (Ne.symm h01)
    have e2 : (l.c2 == l.c0) = false := beq_false_of_ne (Ne.symm h02)
    have e3 : (l.c3 == l.c0) = false := beq_false_of_ne (Ne.symm h03)
    have e4 : (l.c4 == l.c0) = false := beq_false_of_ne (Ne.symm h04)
    simp only [beq_self_eq_true, ↓reduceIte, e1, e2, e3, e4, Bool.false_eq_true]
    cases s l.c0 <;> simp <;> omega
  · by_cases h1 : l.c1 = q
    · subst h1
      have e0 : (l.c0 == l.c1) = false := beq_false_of_ne h01
      have e2 : (l.c2 == l.c1) = false := beq_false_of_ne (Ne.symm h12)
      have e3 : (l.c3 == l.c1) = false := beq_false_of_ne (Ne.symm h13)
      have e4 : (l.c4 == l.c1) = false := beq_false_of_ne (Ne.symm h14)
      simp only [beq_self_eq_true, ↓reduceIte, e0, e2, e3, e4, Bool.false_eq_true]
      cases s l.c1 <;> simp <;> omega
    · by_cases h2 : l.c2 = q
      · subst h2
        have e0 : (l.c0 == l.c2) = false := beq_false_of_ne h02
        have e1 : (l.c1 == l.c2) = false := beq_false_of_ne h12
        have e3 : (l.c3 == l.c2) = false := beq_false_of_ne (Ne.symm h23)
        have e4 : (l.c4 == l.c2) = false := beq_false_of_ne (Ne.symm h24)
        simp only [beq_self_eq_true, ↓reduceIte, e0, e1, e3, e4, Bool.false_eq_true]
        cases s l.c2 <;> simp <;> omega
      · by_cases h3 : l.c3 = q
        · subst h3
          have e0 : (l.c0 == l.c3) = false := beq_false_of_ne h03
          have e1 : (l.c1 == l.c3) = false := beq_false_of_ne h13
          have e2 : (l.c2 == l.c3) = false := beq_false_of_ne h23
          have e4 : (l.c4 == l.c3) = false := beq_false_of_ne (Ne.symm h34)
          simp only [beq_self_eq_true, ↓reduceIte, e0, e1, e2, e4, Bool.false_eq_true]
          cases s l.c3 <;> simp <;> omega
        · by_cases h4 : l.c4 = q
          · subst h4
            have e0 : (l.c0 == l.c4) = false := beq_false_of_ne h04
            have e1 : (l.c1 == l.c4) = false := beq_false_of_ne h14
            have e2 : (l.c2 == l.c4) = false := beq_false_of_ne h24
            have e3 : (l.c3 == l.c4) = false := beq_false_of_ne h34
            simp only [beq_self_eq_true, ↓reduceIte, e0, e1, e2, e3, Bool.false_eq_true]
            cases s l.c4 <;> simp <;> omega
          · have e0 : (l.c0 == q) = false := beq_false_of_ne h0
            have e1 : (l.c1 == q) = false := beq_false_of_ne h1
            have e2 : (l.c2 == q) = false := beq_false_of_ne h2
            have e3 : (l.c3 == q) = false := beq_false_of_ne h3
            have e4 : (l.c4 == q) = false := beq_false_of_ne h4
            simp only [e0, e1, e2, e3, e4, Bool.false_eq_true, ↓reduceIte]
            omega

/-- 构造 15×15 全盘全部 572 条合法五连线（顺序与 C++ / Python 零信任审计器严格一致）：
    外层遍历 `y = 0..14`, `x = 0..14`，内层按四方向 `(1,0), (0,1), (1,1), (1,-1)` 枚举。 -/
def allLines5List : List Line5 :=
  (List.range 15).flatMap fun y =>
    (List.range 15).flatMap fun x =>
      let hLine : List Line5 :=
        if hx : x + 4 < 15 then
          if hy : y < 15 then
            [{ c0 := mkCoord x y (by omega) hy
               c1 := mkCoord (x + 1) y (by omega) hy
               c2 := mkCoord (x + 2) y (by omega) hy
               c3 := mkCoord (x + 3) y (by omega) hy
               c4 := mkCoord (x + 4) y (by omega) hy }]
          else []
        else []
      let vLine : List Line5 :=
        if hx : x < 15 then
          if hy : y + 4 < 15 then
            [{ c0 := mkCoord x y hx (by omega)
               c1 := mkCoord x (y + 1) hx (by omega)
               c2 := mkCoord x (y + 2) hx (by omega)
               c3 := mkCoord x (y + 3) hx (by omega)
               c4 := mkCoord x (y + 4) hx (by omega) }]
          else []
        else []
      let d1Line : List Line5 :=
        if hx : x + 4 < 15 then
          if hy : y + 4 < 15 then
            [{ c0 := mkCoord x y (by omega) (by omega)
               c1 := mkCoord (x + 1) (y + 1) (by omega) (by omega)
               c2 := mkCoord (x + 2) (y + 2) (by omega) (by omega)
               c3 := mkCoord (x + 3) (y + 3) (by omega) (by omega)
               c4 := mkCoord (x + 4) (y + 4) (by omega) (by omega) }]
          else []
        else []
      let d2Line : List Line5 :=
        if hx : x + 4 < 15 then
          if hy : 4 ≤ y ∧ y < 15 then
            [{ c0 := mkCoord x y (by omega) (by omega)
               c1 := mkCoord (x + 1) (y - 1) (by omega) (by omega)
               c2 := mkCoord (x + 2) (y - 2) (by omega) (by omega)
               c3 := mkCoord (x + 3) (y - 3) (by omega) (by omega)
               c4 := mkCoord (x + 4) (y - 4) (by omega) (by omega) }]
          else []
        else []
      hLine ++ vLine ++ d1Line ++ d2Line

/-- 数组形式的全盘 572 条五连线（用于 O(1) 按线 ID 检索）。 -/
def allLines5 : Array Line5 := allLines5List.toArray

set_option maxRecDepth 4096 in
/-- 内核直接验证：15×15 棋盘共有精确 572 条五连线（165 + 165 + 121 + 121）。 -/
theorem allLines5List_length : allLines5List.length = 572 := by decide

/-- 数组版长度定理。 -/
theorem allLines5_size : allLines5.size = 572 := by
  simp [allLines5, allLines5List_length]

set_option maxRecDepth 4096 in
theorem allLines5_all_distinct : allLines5List.all Line5.distinct = true := by decide

theorem Line5.countOn_insert_le_all {s : StoneSet} {l : Line5} (hl : l ∈ allLines5List) (q : Coord) :
    l.countOn (s.insert q) ≤ l.countOn s + 1 := by
  have hdist : l.distinct = true := List.all_eq_true.mp allLines5_all_distinct l hl
  exact Line5.countOn_insert_le s hdist q

/-- 判断石子集 `s` 是否已在 15×15 棋盘上达成五连（或长连）。 -/
def hasFive (s : StoneSet) : Bool :=
  allLines5List.any (fun l => l.hasFiveOn s)

theorem hasFive_iff_exists (s : StoneSet) :
    hasFive s = true ↔ ∃ l ∈ allLines5List, l.hasFiveOn s = true := by
  simp [hasFive]

theorem hasFive_of_line_index {s : StoneSet} (lid : Fin 572)
    (h : (allLines5[lid.val]'(by rw [allLines5_size]; exact lid.isLt)).hasFiveOn s = true) :
    hasFive s = true := by
  rw [hasFive_iff_exists]
  refine ⟨allLines5[lid.val]'(by rw [allLines5_size]; exact lid.isLt), ?_, h⟩
  simp [allLines5]

theorem hasFive_mono {s₁ s₂ : StoneSet} (hsub : s₁.Subset s₂) (h : hasFive s₁ = true) :
    hasFive s₂ = true := by
  rw [hasFive_iff_exists] at h ⊢
  obtain ⟨l, hl, h5⟩ := h
  exact ⟨l, hl, Line5.hasFiveOn_mono hsub l h5⟩

/-- 棋盘合法性：黑子与白子互不重叠。 -/
def DisjointStones (b w : StoneSet) : Prop :=
  ∀ q : Coord, ¬(b q = true ∧ w q = true)

theorem disjoint_empty : DisjointStones StoneSet.empty StoneSet.empty := by
  intro q h; simp [StoneSet.empty] at h

theorem disjoint_insert_black {b w : StoneSet} (hd : DisjointStones b w)
    {q : Coord} (hw : w q = false) : DisjointStones (b.insert q) w := by
  intro p ⟨hb, hwp⟩
  by_cases h : p = q
  · subst h; simp [hw] at hwp
  · rw [StoneSet.insert_ne b h] at hb
    exact hd p ⟨hb, hwp⟩

theorem disjoint_insert_white {b w : StoneSet} (hd : DisjointStones b w)
    {q : Coord} (hb : b q = false) : DisjointStones b (w.insert q) := by
  intro p ⟨hbp, hw⟩
  by_cases h : p = q
  · subst h; simp [hb] at hbp
  · rw [StoneSet.insert_ne w h] at hw
    exact hd p ⟨hbp, hw⟩

/-- 位置 `q` 是否为空格。 -/
@[inline] def isEmptyCell (b w : StoneSet) (q : Coord) : Bool :=
  !b q && !w q

/-- 五连线 `l` 上是否存在恰好 4 颗 `s` 方的棋子且无对手棋子（立即成五威胁）。 -/
@[inline] def isPureFour (atk defn : StoneSet) (l : Line5) : Bool :=
  l.countOn atk == 4 && l.countOn defn == 0

/-- 棋盘上 `atk` 方是否存在至少一条纯四线（即下一步可立即连五）。 -/
def hasPureFour (atk defn : StoneSet) : Bool :=
  allLines5List.any (fun l => isPureFour atk defn l)

/-- 关键引理：若 `l` 的 5 个格点两两互异且 `countOn s l ≤ 3`，则再落一子绝不可能达成 `hasFiveOn`。 -/
theorem Line5.hasFiveOn_insert_false_of_count_le_three
    {s : StoneSet} {l : Line5} (hdist : l.distinct = true)
    (hle : l.countOn s ≤ 3) (q : Coord) :
    l.hasFiveOn (s.insert q) = false := by
  cases h : l.hasFiveOn (s.insert q)
  · rfl
  · exfalso
    have h5 : l.countOn (s.insert q) = 5 := (Line5.countOn_eq_five_iff _ _).mpr h
    have hle' : l.countOn (s.insert q) ≤ l.countOn s + 1 := Line5.countOn_insert_le s hdist q
    omega

/-- 关键引理：若某条五连线上防方已有 `0` 子且攻方无 4 子（更一般地，若 `hasPureFour defn atk = false` 且 `hasFive defn = false`），
    则防方任意单步合法落子都不可能立即连五！ -/
theorem hasFive_insert_false_of_no_pure_four
    {atk defn : StoneSet} (hdisj : DisjointStones atk defn)
    (hno5 : hasFive defn = false) (hno4 : hasPureFour defn atk = false)
    {q : Coord} (hbq : atk q = false) :
    hasFive (defn.insert q) = false := by
  cases h : hasFive (defn.insert q)
  · rfl
  · exfalso
    rw [hasFive_iff_exists] at h
    obtain ⟨l, hl, h5⟩ := h
    have hcnt5 : l.countOn (defn.insert q) = 5 := (Line5.countOn_eq_five_iff _ _).mpr h5
    have hcnt_le : l.countOn (defn.insert q) ≤ l.countOn defn + 1 := Line5.countOn_insert_le_all hl q
    -- 由此知 `l.countOn defn ≥ 4`
    have hge4 : l.countOn defn ≥ 4 := by omega
    -- 若 `countOn defn = 5`，则与 `hasFive defn = false` 矛盾
    have hne5 : l.countOn defn ≠ 5 := by
      intro heq
      have h5old : l.hasFiveOn defn = true := (Line5.countOn_eq_five_iff _ _).mp heq
      have hhas : hasFive defn = true := (hasFive_iff_exists defn).mpr ⟨l, hl, h5old⟩
      simp [hno5] at hhas
    -- 故 `countOn defn = 4`
    have hle5 : l.countOn defn ≤ 5 := by
      simp only [Line5.countOn]
      cases defn l.c0 <;> cases defn l.c1 <;> cases defn l.c2 <;> cases defn l.c3 <;> cases defn l.c4 <;> simp
    have heq4 : l.countOn defn = 4 := by omega
    -- 又因为 `l.hasFiveOn (defn.insert q) = true`，`l` 的每个格点要么在 `defn` 中，要么等于 `q`，均不在 `atk` 中！
    have hatk0 : l.countOn atk = 0 := by
      have hall : ∀ p, l.mem p = true → atk p = false := by
        intro p hp
        have hd_ins : (defn.insert q) p = true := Line5.hasFiveOn_of_mem h5 hp
        by_cases hpq : p = q
        · subst hpq; exact hbq
        · rw [StoneSet.insert_ne defn hpq] at hd_ins
          cases hap : atk p
          · rfl
          · exfalso; exact hdisj p ⟨hap, hd_ins⟩
      have m0 : l.mem l.c0 = true := by simp [Line5.mem]
      have m1 : l.mem l.c1 = true := by simp [Line5.mem]
      have m2 : l.mem l.c2 = true := by simp [Line5.mem]
      have m3 : l.mem l.c3 = true := by simp [Line5.mem]
      have m4 : l.mem l.c4 = true := by simp [Line5.mem]
      simp [Line5.countOn, hall _ m0, hall _ m1, hall _ m2, hall _ m3, hall _ m4]
    -- 于是 `isPureFour defn atk l = true`，与 `hasPureFour defn atk = false` 矛盾！
    have hp4 : hasPureFour defn atk = true := by
      simp only [hasPureFour, List.any_eq_true]
      exact ⟨l, hl, by simp [isPureFour, heq4, hatk0]⟩
    simp [hno4] at hp4

end Gomoku
