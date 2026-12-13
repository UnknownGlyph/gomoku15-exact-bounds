import Gomoku.Board
import Gomoku.Symmetry
import Gomoku.Game
import Gomoku.Verifier

/-!
# 15×15 五子棋位棋盘高速证明树验证器与端到端宏证书健全性定理 (`FastVerifier`)

本模块在不引入任何新公理、零 `sorry`、零 `native_decide` 的前提下，构造：
1. **4×`UInt64` 位棋盘 `BB`**：取代 `StoneSet` 的嵌套闭包链，实现 $O(1)$ 寄存器级查子与落子；
2. **反演循环敏感集预计算**：
   - `f2ReqBB`：将 `F2` 节点的 $225 \times 572$ 扫描降至单次 $572$ 线扫描；
   - `m18SensBB`：将 `F3`/`M18_WHITE_TURN` 节点的 $225 \times 572$ 次 `pass.lineWhiteSteps` 重复遍历降至单遍预扫描 + 单次 $572$ 线扫描；
3. **高速必胜证书验证器 `fastCheckWinCert`** 及零 `sorry` 健全性定理 `fastCheckWinCert_sound`；
4. **顶层端到端宏证书 `MacroCert`**（覆盖 `CERT_FILE` / `B_BRANCH` / `M18_WHITE_TURN`）及零 `sorry` 端到端定理：
   - `fastCheckMacroCert_sound`：`fastCheckMacroCert = true → BlackWinsWithin`；
   - `fastCheckFull35Orbits_sound`：全盘 35 个 $D_4$ 轨道全部通过 `fastCheckMacroCert`（且 `rem ≤ 31`）$\implies$ 空棋盘严格满足 `BlackWinsWithin StoneSet.empty StoneSet.empty true 33`！
-/

namespace Gomoku

/-! ## 1. 4×`UInt64` 位棋盘 `BB` 与零 `sorry` 等价性引理 -/

/-- 64 位字的位读取辅助函数。 -/
@[inline] def u64BitAt (w : UInt64) (k : Nat) : Bool :=
  ((w >>> UInt64.ofNat k) &&& 1) != 0

/-- 64 位字的置位辅助函数。 -/
@[inline] def u64SetBit (w : UInt64) (k : Nat) : UInt64 :=
  w ||| (1 <<< UInt64.ofNat k)

theorem u64BitAt_eq_testBit (x : UInt64) (m : Nat) (hm : m < 64) :
    u64BitAt x m = x.toNat.testBit m := by
  unfold u64BitAt
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj]
  have hmod : (UInt64.ofNat m).toNat % 64 = m := by
    have : (UInt64.ofNat m).toNat = m % 2 ^ 64 := UInt64.toNat_ofNat'
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, h1, h0, hmod,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  omega

theorem u64BitAt_zero (m : Nat) (hm : m < 64) : u64BitAt 0 m = false := by
  rw [u64BitAt_eq_testBit 0 m hm]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [h0]
  simp

theorem u64BitAt_setBit (w : UInt64) (k j : Nat) (hk : k < 64) (hj : j < 64) :
    u64BitAt (u64SetBit w k) j = (if j == k then true else u64BitAt w j) := by
  unfold u64SetBit
  rw [u64BitAt_eq_testBit _ j hj, u64BitAt_eq_testBit _ j hj]
  have hmod : (UInt64.ofNat k).toNat % 64 = k := by
    have : (UInt64.ofNat k).toNat = k % 2 ^ 64 := UInt64.toNat_ofNat'
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, h1, hmod,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk
    simp [hj]
  · simp [hjk, hj, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega

theorem u64BitAt_or (a b : UInt64) (j : Nat) (hj : j < 64) :
    u64BitAt (a ||| b) j = (u64BitAt a j || u64BitAt b j) := by
  rw [u64BitAt_eq_testBit _ j hj, u64BitAt_eq_testBit _ j hj, u64BitAt_eq_testBit _ j hj]
  simp [UInt64.toNat_or, Nat.testBit_or]

/-- 256 位紧凑位棋盘（4 个原生 `UInt64`，零堆分配覆盖 15×15 全盘 225 格）。 -/
structure BB where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr

/-- 空位棋盘。 -/
def BB.empty : BB := ⟨0, 0, 0, 0⟩

/-- O(1) 读取格点 `q` 是否置位。 -/
@[inline] def BB.get (s : BB) (q : Coord) : Bool :=
  if q.val < 64 then u64BitAt s.w0 q.val
  else if q.val < 128 then u64BitAt s.w1 (q.val - 64)
  else if q.val < 192 then u64BitAt s.w2 (q.val - 128)
  else u64BitAt s.w3 (q.val - 192)

/-- O(1) 置位格点 `q`。 -/
@[inline] def BB.set (s : BB) (q : Coord) : BB :=
  if q.val < 64 then { s with w0 := u64SetBit s.w0 q.val }
  else if q.val < 128 then { s with w1 := u64SetBit s.w1 (q.val - 64) }
  else if q.val < 192 then { s with w2 := u64SetBit s.w2 (q.val - 128) }
  else { s with w3 := u64SetBit s.w3 (q.val - 192) }

/-- 位棋盘并集。 -/
@[inline] def BB.union (a b : BB) : BB :=
  ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3⟩

/-- 将整条五连线的 5 个格点一次性置入位棋盘。 -/
@[inline] def BB.setLine (s : BB) (l : Line5) : BB :=
  ((((s.set l.c0).set l.c1).set l.c2).set l.c3).set l.c4

/-- 判断位棋盘 `s` 是否与五连线 `l` 相交（至少包含其中一格）。 -/
@[inline] def BB.touchesLine (s : BB) (l : Line5) : Bool :=
  s.get l.c0 || s.get l.c1 || s.get l.c2 || s.get l.c3 || s.get l.c4

/-- 位棋盘 `s` 忠实表示抽象石子集 `ss`。 -/
def BB.models (s : BB) (ss : StoneSet) : Prop :=
  ∀ q : Coord, s.get q = ss q

theorem BB.get_empty (q : Coord) : BB.empty.get q = false := by
  unfold BB.get BB.empty
  have hq : q.val < 225 := q.isLt
  by_cases h1 : q.val < 64
  · simp only [h1, ↓reduceIte]; exact u64BitAt_zero _ h1
  · by_cases h2 : q.val < 128
    · simp only [h1, h2, ↓reduceIte]; exact u64BitAt_zero _ (by omega)
    · by_cases h3 : q.val < 192
      · simp only [h1, h2, h3, ↓reduceIte]; exact u64BitAt_zero _ (by omega)
      · simp only [h1, h2, h3, ↓reduceIte]; exact u64BitAt_zero _ (by omega)

theorem BB.empty_models : BB.empty.models StoneSet.empty := fun q => BB.get_empty q

theorem BB.get_set (s : BB) (q p : Coord) :
    (s.set q).get p = (if p == q then true else s.get p) := by
  have hq : q.val < 225 := q.isLt
  have hp : p.val < 225 := p.isLt
  unfold BB.get BB.set
  by_cases hq1 : q.val < 64
  · simp only [hq1, ↓reduceIte]
    by_cases hp1 : p.val < 64
    · simp only [hp1, ↓reduceIte]
      rw [u64BitAt_setBit _ _ _ hq1 hp1]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hv : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        simp [hpq, hv]
    · have hne : p ≠ q := fun h => hp1 (h ▸ hq1)
      simp only [hp1, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
  · by_cases hq2 : q.val < 128
    · simp only [hq1, hq2, ↓reduceIte]
      by_cases hp1 : p.val < 64
      · have hne : p ≠ q := fun h => hq1 (h ▸ hp1)
        simp only [hp1, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
      · by_cases hp2 : p.val < 128
        · simp only [hp1, hp2, ↓reduceIte]
          rw [u64BitAt_setBit _ _ _ (by omega) (by omega)]
          by_cases hpq : p = q
          · subst hpq; simp
          · have hv : p.val - 64 ≠ q.val - 64 := by intro h; apply hpq; apply Fin.ext; omega
            simp [hpq, hv]
        · have hne : p ≠ q := fun h => hp2 (h ▸ hq2)
          simp only [hp1, hp2, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
    · by_cases hq3 : q.val < 192
      · simp only [hq1, hq2, hq3, ↓reduceIte]
        by_cases hp1 : p.val < 64
        · have hne : p ≠ q := fun h => hq1 (h ▸ hp1)
          simp only [hp1, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
        · by_cases hp2 : p.val < 128
          · have hne : p ≠ q := fun h => hq2 (h ▸ hp2)
            simp only [hp1, hp2, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
          · by_cases hp3 : p.val < 192
            · simp only [hp1, hp2, hp3, ↓reduceIte]
              rw [u64BitAt_setBit _ _ _ (by omega) (by omega)]
              by_cases hpq : p = q
              · subst hpq; simp
              · have hv : p.val - 128 ≠ q.val - 128 := by intro h; apply hpq; apply Fin.ext; omega
                simp [hpq, hv]
            · have hne : p ≠ q := fun h => hp3 (h ▸ hq3)
              simp only [hp1, hp2, hp3, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
      · simp only [hq1, hq2, hq3, ↓reduceIte]
        by_cases hp1 : p.val < 64
        · have hne : p ≠ q := fun h => hq1 (h ▸ hp1)
          simp only [hp1, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
        · by_cases hp2 : p.val < 128
          · have hne : p ≠ q := fun h => hq2 (h ▸ hp2)
            simp only [hp1, hp2, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
          · by_cases hp3 : p.val < 192
            · have hne : p ≠ q := fun h => hq3 (h ▸ hp3)
              simp only [hp1, hp2, hp3, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
            · simp only [hp1, hp2, hp3, ↓reduceIte]
              rw [u64BitAt_setBit _ _ _ (by omega) (by omega)]
              by_cases hpq : p = q
              · subst hpq; simp
              · have hv : p.val - 192 ≠ q.val - 192 := by intro h; apply hpq; apply Fin.ext; omega
                simp [hpq, hv]

theorem BB.get_set_self (s : BB) (q : Coord) : (s.set q).get q = true := by
  rw [BB.get_set]; simp

theorem BB.get_set_mono {s : BB} {q p : Coord} (h : s.get p = true) :
    (s.set q).get p = true := by
  rw [BB.get_set]
  split <;> simp [h]

theorem BB.set_models {s : BB} {ss : StoneSet} (hm : s.models ss) (q : Coord) :
    (s.set q).models (ss.insert q) := by
  intro p
  rw [BB.get_set, StoneSet.insert, hm p]

theorem BB.get_union (a b : BB) (q : Coord) :
    (a.union b).get q = (a.get q || b.get q) := by
  unfold BB.get BB.union
  have hq : q.val < 225 := q.isLt
  by_cases h1 : q.val < 64
  · simp only [h1, ↓reduceIte]; exact u64BitAt_or _ _ _ h1
  · by_cases h2 : q.val < 128
    · simp only [h1, h2, ↓reduceIte]; exact u64BitAt_or _ _ _ (by omega)
    · by_cases h3 : q.val < 192
      · simp only [h1, h2, h3, ↓reduceIte]; exact u64BitAt_or _ _ _ (by omega)
      · simp only [h1, h2, h3, ↓reduceIte]; exact u64BitAt_or _ _ _ (by omega)

theorem BB.get_setLine_mono {s : BB} {l : Line5} {p : Coord} (h : s.get p = true) :
    (s.setLine l).get p = true := by
  unfold BB.setLine
  exact BB.get_set_mono (BB.get_set_mono (BB.get_set_mono (BB.get_set_mono (BB.get_set_mono h))))

theorem BB.get_setLine_of_mem (s : BB) (l : Line5) {p : Coord} (hmem : l.mem p = true) :
    (s.setLine l).get p = true := by
  unfold BB.setLine
  simp only [Line5.mem, Bool.or_eq_true, beq_iff_eq] at hmem
  rcases hmem with (((rfl | rfl) | rfl) | rfl) | rfl
  · exact BB.get_set_mono (BB.get_set_mono (BB.get_set_mono (BB.get_set_mono (BB.get_set_self _ _))))
  · exact BB.get_set_mono (BB.get_set_mono (BB.get_set_mono (BB.get_set_self _ _)))
  · exact BB.get_set_mono (BB.get_set_mono (BB.get_set_self _ _))
  · exact BB.get_set_mono (BB.get_set_self _ _)
  · exact BB.get_set_self _ _

/-- 从坐标列表构建位棋盘。 -/
def BB.ofList (qs : List Coord) : BB :=
  qs.foldl BB.set BB.empty

/-! ## 2. 零分配索引循环等价定理（572 线 & 225 格） -/

/-- 不展开 `allLines5List` 列表本体的轻量下标等价引理。 -/
theorem getLine5_eq_list_getElem (idx : Nat) (hlt : idx < 572) :
    getLine5 ⟨idx, hlt⟩ = allLines5List[idx]'(by rw [allLines5List_length]; exact hlt) := by
  unfold getLine5 allLines5
  exact List.getElem_toArray _

/-- 对 `allLines5[i..571]` 执行零分配尾递归 `any`。 -/
def anyLine5From (p : Line5 → Bool) (i : Nat) : Bool :=
  if h : i < 572 then
    if p (getLine5 ⟨i, h⟩) then true else anyLine5From p (i + 1)
  else false
termination_by 572 - i

/-- 检查 572 条标准五连线中是否存在满足 `p` 的线。 -/
@[inline] def anyLine5 (p : Line5 → Bool) : Bool :=
  anyLine5From p 0

theorem anyLine5From_iff (p : Line5 → Bool) (i : Nat) :
    anyLine5From p i = true ↔ ∃ (j : Fin 572), i ≤ j.val ∧ p (getLine5 j) = true := by
  unfold anyLine5From
  split
  · rename_i hi
    by_cases hp : p (getLine5 ⟨i, hi⟩) = true
    · simp only [hp, ↓reduceIte, true_iff]
      exact ⟨⟨i, hi⟩, Nat.le_refl i, hp⟩
    · have hpf : p (getLine5 ⟨i, hi⟩) = false := by cases h : p (getLine5 ⟨i, hi⟩) <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      rw [anyLine5From_iff p (i + 1)]
      constructor
      · rintro ⟨j, hj, hpj⟩; exact ⟨j, by omega, hpj⟩
      · rintro ⟨j, hj, hpj⟩
        by_cases heq : j.val = i
        · have hj' : j = ⟨i, hi⟩ := Fin.ext heq
          subst hj'; simp [hpf] at hpj
        · exact ⟨j, by omega, hpj⟩
  · rename_i hi
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj
    omega
termination_by 572 - i

theorem anyLine5_eq_list_any (p : Line5 → Bool) :
    anyLine5 p = allLines5List.any p := by
  apply Bool.eq_iff_iff.mpr
  rw [anyLine5, anyLine5From_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hpj⟩
    exact ⟨getLine5 j, getLine5_mem j, hpj⟩
  · rintro ⟨l, hl, hpl⟩
    rw [List.mem_iff_getElem] at hl
    obtain ⟨idx, hidx, rfl⟩ := hl
    have hlt : idx < 572 := by rw [← allLines5List_length]; exact hidx
    refine ⟨⟨idx, hlt⟩, Nat.zero_le _, ?_⟩
    rw [getLine5_eq_list_getElem idx hlt]
    exact hpl

/-- 对全盘 225 格 `i..224` 执行零分配尾递归 `all`。 -/
def allCoordsFrom (p : Coord → Bool) (i : Nat) : Bool :=
  if h : i < 225 then
    if p ⟨i, h⟩ then allCoordsFrom p (i + 1) else false
  else true
termination_by 225 - i

@[inline] def allCoords225 (p : Coord → Bool) : Bool :=
  allCoordsFrom p 0

theorem allCoordsFrom_iff (p : Coord → Bool) (i : Nat) :
    allCoordsFrom p i = true ↔ ∀ (q : Coord), i ≤ q.val → p q = true := by
  unfold allCoordsFrom
  split
  · rename_i hi
    by_cases hp : p ⟨i, hi⟩ = true
    · simp only [hp, ↓reduceIte]
      rw [allCoordsFrom_iff p (i + 1)]
      constructor
      · intro h q hq
        by_cases heq : q.val = i
        · have hq' : q = ⟨i, hi⟩ := Fin.ext heq
          subst hq'; exact hp
        · exact h q (by omega)
      · intro h q hq
        exact h q (by omega)
    · have hpf : p ⟨i, hi⟩ = false := by cases h : p ⟨i, hi⟩ <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have h1 := hall ⟨i, hi⟩ (Nat.le_refl i)
      simp [hpf] at h1
  · rename_i hi
    simp only [true_iff]
    intro q hq
    omega
termination_by 225 - i

theorem allCoords225_iff (p : Coord → Bool) :
    allCoords225 p = true ↔ ∀ q : Coord, p q = true := by
  rw [allCoords225, allCoordsFrom_iff]
  constructor
  · intro h q; exact h q (Nat.zero_le _)
  · intro h q _; exact h q

/-! ## 3. 位棋盘基础谓词与等价引理 -/

@[inline] def Line5.hasFiveBB (s : BB) (l : Line5) : Bool :=
  s.get l.c0 && s.get l.c1 && s.get l.c2 && s.get l.c3 && s.get l.c4

@[inline] def Line5.countBB (s : BB) (l : Line5) : Nat :=
  (if s.get l.c0 then 1 else 0) +
  (if s.get l.c1 then 1 else 0) +
  (if s.get l.c2 then 1 else 0) +
  (if s.get l.c3 then 1 else 0) +
  (if s.get l.c4 then 1 else 0)

@[inline] def isEmptyBB (b w : BB) (q : Coord) : Bool :=
  !b.get q && !w.get q

@[inline] def isPureFourBB (atk defn : BB) (l : Line5) : Bool :=
  l.countBB atk == 4 && l.countBB defn == 0

@[inline] def isPureThreeBB (atk defn : BB) (l : Line5) : Bool :=
  l.countBB atk == 3 && l.countBB defn == 0

@[inline] def hasFiveBB (s : BB) : Bool :=
  anyLine5 (fun l => l.hasFiveBB s)

@[inline] def hasPureFourBB (atk defn : BB) : Bool :=
  anyLine5 (fun l => isPureFourBB atk defn l)

@[inline] def hasPureThreeBB (atk defn : BB) : Bool :=
  anyLine5 (fun l => isPureThreeBB atk defn l)

@[inline] def isReadyFourAtBB (atk defn : BB) (l : Line5) (q : Coord) : Bool :=
  l.mem q && isEmptyBB atk defn q && l.hasFiveBB (atk.set q) && (l.countBB defn == 0)

@[inline] def ForkWitness.validBB (b w : BB) (fw : ForkWitness) : Bool :=
  isEmptyBB b w fw.u &&
  (fw.v1 != fw.v2) &&
  (fw.u != fw.v1) &&
  (fw.u != fw.v2) &&
  isReadyFourAtBB (b.set fw.u) w (getLine5 fw.l1) fw.v1 &&
  isReadyFourAtBB (b.set fw.u) w (getLine5 fw.l2) fw.v2

theorem Line5.hasFiveBB_eq {s : BB} {ss : StoneSet} (hm : s.models ss) (l : Line5) :
    l.hasFiveBB s = l.hasFiveOn ss := by
  unfold Line5.hasFiveBB Line5.hasFiveOn
  rw [hm l.c0, hm l.c1, hm l.c2, hm l.c3, hm l.c4]

theorem Line5.countBB_eq {s : BB} {ss : StoneSet} (hm : s.models ss) (l : Line5) :
    l.countBB s = l.countOn ss := by
  unfold Line5.countBB Line5.countOn
  rw [hm l.c0, hm l.c1, hm l.c2, hm l.c3, hm l.c4]

theorem isEmptyBB_eq {b w : BB} {bs ws : StoneSet} (hb : b.models bs) (hw : w.models ws) (q : Coord) :
    isEmptyBB b w q = isEmptyCell bs ws q := by
  unfold isEmptyBB isEmptyCell
  rw [hb q, hw q]

theorem hasFiveBB_eq {s : BB} {ss : StoneSet} (hm : s.models ss) :
    hasFiveBB s = hasFive ss := by
  unfold hasFiveBB hasFive
  rw [anyLine5_eq_list_any]
  have hfun : (fun (l : Line5) => l.hasFiveBB s) = (fun (l : Line5) => l.hasFiveOn ss) := by
    funext l; exact Line5.hasFiveBB_eq hm l
  rw [hfun]

theorem hasPureFourBB_eq {a d : BB} {as ds : StoneSet} (ha : a.models as) (hd : d.models ds) :
    hasPureFourBB a d = hasPureFour as ds := by
  unfold hasPureFourBB hasPureFour
  rw [anyLine5_eq_list_any]
  have hfun : (fun l => isPureFourBB a d l) = (fun l => isPureFour as ds l) := by
    funext l
    unfold isPureFourBB isPureFour
    rw [Line5.countBB_eq ha l, Line5.countBB_eq hd l]
  rw [hfun]

theorem hasPureThreeBB_eq {a d : BB} {as ds : StoneSet} (ha : a.models as) (hd : d.models ds) :
    hasPureThreeBB a d = hasPureThree as ds := by
  unfold hasPureThreeBB hasPureThree
  rw [anyLine5_eq_list_any]
  have hfun : (fun l => isPureThreeBB a d l) = (fun l => isPureThree as ds l) := by
    funext l
    unfold isPureThreeBB isPureThree
    rw [Line5.countBB_eq ha l, Line5.countBB_eq hd l]
  rw [hfun]

theorem isReadyFourAtBB_eq {a d : BB} {as ds : StoneSet} (ha : a.models as) (hd : d.models ds)
    (l : Line5) (q : Coord) :
    isReadyFourAtBB a d l q = isReadyFourAt as ds l q := by
  unfold isReadyFourAtBB isReadyFourAt
  rw [isEmptyBB_eq ha hd q, Line5.hasFiveBB_eq (BB.set_models ha q) l, Line5.countBB_eq hd l]

theorem ForkWitness.validBB_eq {b w : BB} {bs ws : StoneSet} (hb : b.models bs) (hw : w.models ws)
    (fw : ForkWitness) :
    fw.validBB b w = fw.valid bs ws := by
  unfold ForkWitness.validBB ForkWitness.valid
  rw [isEmptyBB_eq hb hw fw.u,
    isReadyFourAtBB_eq (BB.set_models hb fw.u) hw (getLine5 fw.l1) fw.v1,
    isReadyFourAtBB_eq (BB.set_models hb fw.u) hw (getLine5 fw.l2) fw.v2]

/-! ## 4. 单遍预计算 `F2` 必需防守集与 `F3`/`M18` 敏感集 -/

/-- 将全盘 225 格中击中全部 `forks` 的点置入位棋盘。 -/
def markForkHitsFrom (forks : List ForkWitness) (i : Nat) (acc : BB) : BB :=
  if h : i < 225 then
    let q : Coord := ⟨i, h⟩
    let acc' := if forks.all (fun fw => fw.hits q) then acc.set q else acc
    markForkHitsFrom forks (i + 1) acc'
  else acc
termination_by 225 - i

theorem markForkHitsFrom_mono (forks : List ForkWitness) (i : Nat) (acc : BB) {p : Coord}
    (h : acc.get p = true) :
    (markForkHitsFrom forks i acc).get p = true := by
  unfold markForkHitsFrom
  split
  · rename_i hi
    apply markForkHitsFrom_mono
    by_cases hhit : forks.all (fun fw => fw.hits ⟨i, hi⟩) = true
    · simp only [hhit]; exact BB.get_set_mono h
    · simp only [hhit]; exact h
  · exact h
termination_by 225 - i

theorem markForkHitsFrom_covers (forks : List ForkWitness) (i : Nat) (acc : BB) {q : Coord}
    (hle : i ≤ q.val) (hhit : forks.all (fun fw => fw.hits q) = true) :
    (markForkHitsFrom forks i acc).get q = true := by
  unfold markForkHitsFrom
  split
  · rename_i hi
    by_cases heq : q.val = i
    · have hq : q = ⟨i, hi⟩ := Fin.ext heq
      subst hq
      apply markForkHitsFrom_mono
      simp only [hhit]
      exact BB.get_set_self acc _
    · exact markForkHitsFrom_covers forks (i + 1) _ (by omega) hhit
  · omega
termination_by 225 - i

/-- 单遍扫描 572 条五连线：把所有纯白三线的 5 格置入 `acc`。 -/
def markPureWhiteThreeLinesFrom (b w : BB) (i : Nat) (acc : BB) : BB :=
  if h : i < 572 then
    let l := getLine5 ⟨i, h⟩
    let acc' := if isPureThreeBB w b l then acc.setLine l else acc
    markPureWhiteThreeLinesFrom b w (i + 1) acc'
  else acc
termination_by 572 - i

theorem markPureWhiteThreeLinesFrom_mono (b w : BB) (i : Nat) (acc : BB) {p : Coord}
    (h : acc.get p = true) :
    (markPureWhiteThreeLinesFrom b w i acc).get p = true := by
  unfold markPureWhiteThreeLinesFrom
  split
  · rename_i hi
    apply markPureWhiteThreeLinesFrom_mono
    by_cases hp3 : isPureThreeBB w b (getLine5 ⟨i, hi⟩) = true
    · simp only [hp3]; exact BB.get_setLine_mono h
    · simp only [hp3]; exact h
  · exact h
termination_by 572 - i

theorem markPureWhiteThreeLinesFrom_covers (b w : BB) (i : Nat) (acc : BB)
    {j : Fin 572} (hle : i ≤ j.val) (hp3 : isPureThreeBB w b (getLine5 j) = true)
    {p : Coord} (hmem : (getLine5 j).mem p = true) :
    (markPureWhiteThreeLinesFrom b w i acc).get p = true := by
  unfold markPureWhiteThreeLinesFrom
  split
  · rename_i hi
    by_cases heq : j.val = i
    · have hj : j = ⟨i, hi⟩ := Fin.ext heq
      subst hj
      apply markPureWhiteThreeLinesFrom_mono
      simp only [hp3]
      exact BB.get_setLine_of_mem acc (getLine5 ⟨i, hi⟩) hmem
    · exact markPureWhiteThreeLinesFrom_covers b w (i + 1) _ (by omega) hp3 hmem
  · omega
termination_by 572 - i

/-- 一次性预计算 `F2` 节点的全部必需防守白着位棋盘（将 $225 \times 572$ 压缩为单次 $572$ 线扫描！）。 -/
def f2ReqBB (b w : BB) (forks : List ForkWitness) : BB :=
  let m1 := markForkHitsFrom forks 0 BB.empty
  markPureWhiteThreeLinesFrom b w 0 m1

theorem isF2RequiredDefense_imp_f2ReqBB {b w : BB} {bs ws : StoneSet}
    (hb : b.models bs) (hw : w.models ws) (forks : List ForkWitness) {d : Coord}
    (hreq : isF2RequiredDefense bs ws forks d = true) :
    (f2ReqBB b w forks).get d = true := by
  unfold f2ReqBB
  simp only [isF2RequiredDefense, Bool.or_eq_true] at hreq
  rcases hreq with hhit | hcf
  · apply markPureWhiteThreeLinesFrom_mono
    exact markForkHitsFrom_covers forks 0 BB.empty (Nat.zero_le _) hhit
  · simp only [isWhiteCounterFourMove, List.any_eq_true, Bool.and_eq_true] at hcf
    obtain ⟨l, hl, hmem, hp3⟩ := hcf
    rw [List.mem_iff_getElem] at hl
    obtain ⟨idx, hidx, rfl⟩ := hl
    have hlt : idx < 572 := by rw [allLines5List_length] at hidx; exact hidx
    have hget : getLine5 ⟨idx, hlt⟩ = allLines5List[idx]'(by rw [allLines5List_length]; exact hlt) :=
      getLine5_eq_list_getElem idx hlt
    have hp3bb : isPureThreeBB w b (getLine5 ⟨idx, hlt⟩) = true := by
      rw [hget]
      unfold isPureThreeBB
      rw [Line5.countBB_eq hw, Line5.countBB_eq hb]
      exact hp3
    exact markPureWhiteThreeLinesFrom_covers b w 0 _ (Nat.zero_le _) hp3bb (by rw [hget]; exact hmem)

/- 单遍收集 `WinCert` 支持集位棋盘（`pass.usesCell` 的精确位图表示）。 -/
mutual
def collectPassUsed (cert : WinCert) (acc : BB) : BB :=
  match cert with
  | .a5 lid => acc.setLine (getLine5 lid)
  | .a1 m lid => (acc.set m).setLine (getLine5 lid)
  | .ad4 l1 l2 e1 e2 => (((acc.set e1).set e2).setLine (getLine5 l1)).setLine (getLine5 l2)
  | .at10 m forks => collectForksUsed forks (acc.set m)
  | .atk m c => collectPassUsed c (acc.set m)
  | .f1 lid d c => collectPassUsed c ((acc.set d).setLine (getLine5 lid))
  | .f2 forks ch => collectPassUsedList ch (collectForksUsed forks acc)
  | .f3 pass ch => collectPassUsedList ch (collectPassUsed pass acc)
  | .wAll ch => collectPassUsedList ch acc

def collectPassUsedList (ch : List (Coord × WinCert)) (acc : BB) : BB :=
  match ch with
  | [] => acc
  | (k, c) :: rest => collectPassUsedList rest (collectPassUsed c (acc.set k))

def collectForksUsed (forks : List ForkWitness) (acc : BB) : BB :=
  match forks with
  | [] => acc
  | fw :: rest =>
      let acc1 := ((((acc.set fw.u).set fw.v1).set fw.v2).setLine (getLine5 fw.l1)).setLine (getLine5 fw.l2)
      collectForksUsed rest acc1
end

theorem collectForksUsed_mono (forks : List ForkWitness) (acc : BB) {q : Coord}
    (h : acc.get q = true) : (collectForksUsed forks acc).get q = true := by
  induction forks generalizing acc with
  | nil => exact h
  | cons fw rest ih =>
    unfold collectForksUsed
    exact ih _ (BB.get_setLine_mono (BB.get_setLine_mono (BB.get_set_mono (BB.get_set_mono (BB.get_set_mono h)))))

theorem collectForksUsed_covers (forks : List ForkWitness) (acc : BB) {q : Coord}
    (h : forks.any (fun fw => fw.hits q) = true) :
    (collectForksUsed forks acc).get q = true := by
  induction forks generalizing acc with
  | nil => simp at h
  | cons fw rest ih =>
    unfold collectForksUsed
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with hfw | hrest
    · apply collectForksUsed_mono
      simp only [ForkWitness.hits, Bool.or_eq_true, beq_iff_eq] at hfw
      rcases hfw with (((rfl | rfl) | rfl) | hl1) | hl2
      · exact BB.get_setLine_mono (BB.get_setLine_mono (BB.get_set_mono (BB.get_set_mono (BB.get_set_self _ _))))
      · exact BB.get_setLine_mono (BB.get_setLine_mono (BB.get_set_mono (BB.get_set_self _ _)))
      · exact BB.get_setLine_mono (BB.get_setLine_mono (BB.get_set_self _ _))
      · exact BB.get_setLine_mono (BB.get_setLine_of_mem _ _ hl1)
      · exact BB.get_setLine_of_mem _ _ hl2
    · exact ih _ hrest

mutual
theorem collectPassUsed_mono (cert : WinCert) (acc : BB) {q : Coord}
    (h : acc.get q = true) : (collectPassUsed cert acc).get q = true := by
  match cert with
  | .a5 lid => exact BB.get_setLine_mono h
  | .a1 m lid => exact BB.get_setLine_mono (BB.get_set_mono h)
  | .ad4 l1 l2 e1 e2 => exact BB.get_setLine_mono (BB.get_setLine_mono (BB.get_set_mono (BB.get_set_mono h)))
  | .at10 m forks => exact collectForksUsed_mono forks _ (BB.get_set_mono h)
  | .atk m c => exact collectPassUsed_mono c _ (BB.get_set_mono h)
  | .f1 lid d c => exact collectPassUsed_mono c _ (BB.get_setLine_mono (BB.get_set_mono h))
  | .f2 forks ch => exact collectPassUsedList_mono ch _ (collectForksUsed_mono forks acc h)
  | .f3 pass ch => exact collectPassUsedList_mono ch _ (collectPassUsed_mono pass acc h)
  | .wAll ch => exact collectPassUsedList_mono ch acc h
termination_by sizeOf cert

theorem collectPassUsedList_mono (ch : List (Coord × WinCert)) (acc : BB) {q : Coord}
    (h : acc.get q = true) : (collectPassUsedList ch acc).get q = true := by
  match ch with
  | [] => exact h
  | (k, c) :: rest =>
    exact collectPassUsedList_mono rest _ (collectPassUsed_mono c _ (BB.get_set_mono h))
termination_by sizeOf ch
end

mutual
theorem usesCell_imp_collectPassUsed (cert : WinCert) (acc : BB) {q : Coord}
    (h : cert.usesCell q = true) : (collectPassUsed cert acc).get q = true := by
  match cert with
  | .a5 lid =>
    simp only [WinCert.usesCell] at h
    exact BB.get_setLine_of_mem acc (getLine5 lid) h
  | .a1 m lid =>
    simp only [WinCert.usesCell, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hl
    · exact BB.get_setLine_mono (BB.get_set_self acc q)
    · exact BB.get_setLine_of_mem _ (getLine5 lid) hl
  | .ad4 l1 l2 e1 e2 =>
    simp only [WinCert.usesCell, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | hl1) | hl2
    · exact BB.get_setLine_mono (BB.get_setLine_mono (BB.get_set_mono (BB.get_set_self acc q)))
    · exact BB.get_setLine_mono (BB.get_setLine_mono (BB.get_set_self _ q))
    · exact BB.get_setLine_mono (BB.get_setLine_of_mem _ _ hl1)
    · exact BB.get_setLine_of_mem _ _ hl2
  | .at10 m forks =>
    simp only [WinCert.usesCell, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hf
    · exact collectForksUsed_mono forks _ (BB.get_set_self acc q)
    · exact collectForksUsed_covers forks _ hf
  | .atk m c =>
    simp only [WinCert.usesCell, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hc
    · exact collectPassUsed_mono c _ (BB.get_set_self acc q)
    · exact usesCell_imp_collectPassUsed c _ hc
  | .f1 lid d c =>
    simp only [WinCert.usesCell, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | hl) | hc
    · exact collectPassUsed_mono c _ (BB.get_setLine_mono (BB.get_set_self acc q))
    · exact collectPassUsed_mono c _ (BB.get_setLine_of_mem _ _ hl)
    · exact usesCell_imp_collectPassUsed c _ hc
  | .f2 forks ch =>
    simp only [WinCert.usesCell, Bool.or_eq_true] at h
    rcases h with hf | hch
    · exact collectPassUsedList_mono ch _ (collectForksUsed_covers forks acc hf)
    · exact usesCellList_imp_collectPassUsedList ch _ hch
  | .f3 pass ch =>
    simp only [WinCert.usesCell, Bool.or_eq_true] at h
    rcases h with hp | hch
    · exact collectPassUsedList_mono ch _ (usesCell_imp_collectPassUsed pass acc hp)
    · exact usesCellList_imp_collectPassUsedList ch _ hch
  | .wAll ch =>
    simp only [WinCert.usesCell] at h
    exact usesCellList_imp_collectPassUsedList ch acc h
termination_by sizeOf cert

theorem usesCellList_imp_collectPassUsedList (ch : List (Coord × WinCert)) (acc : BB) {q : Coord}
    (h : usesCellList ch q = true) : (collectPassUsedList ch acc).get q = true := by
  match ch with
  | [] => simp [usesCellList] at h
  | (k, c) :: rest =>
    simp only [usesCellList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | hc) | hr
    · exact collectPassUsedList_mono rest _ (collectPassUsed_mono c _ (BB.get_set_self acc q))
    · exact collectPassUsedList_mono rest _ (usesCell_imp_collectPassUsed c _ hc)
    · exact usesCellList_imp_collectPassUsedList rest _ hr
termination_by sizeOf ch
end

/- 单遍检测 `pass` 中是否存在嵌套 `f3` 并收集 `pass` 中所有显式白子落点（跳过 95% 无关五连线的 `lineWhiteSteps` 计算！）。 -/
mutual
def collectPassWhiteInfo (cert : WinCert) (hasF3 : Bool) (wbb : BB) : Bool × BB :=
  match cert with
  | .a5 _ => (hasF3, wbb)
  | .a1 _ _ => (hasF3, wbb)
  | .ad4 _ _ _ _ => (hasF3, wbb)
  | .at10 _ _ => (hasF3, wbb)
  | .atk _ c => collectPassWhiteInfo c hasF3 wbb
  | .f1 _ d c => collectPassWhiteInfo c hasF3 (wbb.set d)
  | .f2 _ ch => collectPassWhiteInfoList ch hasF3 wbb
  | .f3 pass ch =>
      let (_, w1) := collectPassWhiteInfo pass true wbb
      collectPassWhiteInfoList ch true w1
  | .wAll ch => collectPassWhiteInfoList ch hasF3 wbb

def collectPassWhiteInfoList (ch : List (Coord × WinCert)) (hasF3 : Bool) (wbb : BB) : Bool × BB :=
  match ch with
  | [] => (hasF3, wbb)
  | (d, c) :: rest =>
      let (hf1, w1) := collectPassWhiteInfo c hasF3 (wbb.set d)
      collectPassWhiteInfoList rest hf1 w1
end

mutual
theorem collectPassWhiteInfo_mono (cert : WinCert) (hf : Bool) (wbb : BB) :
    (hf = true → (collectPassWhiteInfo cert hf wbb).1 = true) ∧
    (∀ q, wbb.get q = true → (collectPassWhiteInfo cert hf wbb).2.get q = true) := by
  cases cert with
  | a5 _ | a1 _ _ | ad4 _ _ _ _ | at10 _ _ =>
    exact ⟨fun h => h, fun _ h => h⟩
  | atk _ c =>
    exact collectPassWhiteInfo_mono c hf wbb
  | f1 _ d c =>
    have ih := collectPassWhiteInfo_mono c hf (wbb.set d)
    exact ⟨ih.1, fun q hq => ih.2 q (BB.get_set_mono hq)⟩
  | f2 _ ch =>
    exact collectPassWhiteInfoList_mono ch hf wbb
  | f3 pass ch =>
    have h1 := collectPassWhiteInfo_mono pass true wbb
    have h2 := collectPassWhiteInfoList_mono ch true (collectPassWhiteInfo pass true wbb).2
    exact ⟨fun _ => h2.1 rfl, fun q hq => h2.2 q (h1.2 q hq)⟩
  | wAll ch =>
    exact collectPassWhiteInfoList_mono ch hf wbb

theorem collectPassWhiteInfoList_mono (ch : List (Coord × WinCert)) (hf : Bool) (wbb : BB) :
    (hf = true → (collectPassWhiteInfoList ch hf wbb).1 = true) ∧
    (∀ q, wbb.get q = true → (collectPassWhiteInfoList ch hf wbb).2.get q = true) := by
  cases ch with
  | nil => exact ⟨fun h => h, fun _ h => h⟩
  | cons kv rest =>
    obtain ⟨d, c⟩ := kv
    have h1 := collectPassWhiteInfo_mono c hf (wbb.set d)
    have h2 := collectPassWhiteInfoList_mono rest (collectPassWhiteInfo c hf (wbb.set d)).1
      (collectPassWhiteInfo c hf (wbb.set d)).2
    exact ⟨fun h => h2.1 (h1.1 h), fun q hq => h2.2 q (h1.2 q (BB.get_set_mono hq))⟩
end

/- 关键加速引理：若 `pass` 中既无嵌套 `f3`、且 `l` 与 `pass` 的全部白着位图无交集，则 `pass.lineWhiteSteps l = 0`！ -/
mutual
theorem lineWhiteSteps_eq_zero_of_no_touch (cert : WinCert) (hf : Bool) (wbb : BB) (l : Line5)
    (hnof3 : (collectPassWhiteInfo cert hf wbb).1 = false)
    (hnotouch : (collectPassWhiteInfo cert hf wbb).2.touchesLine l = false) :
    cert.lineWhiteSteps l = 0 := by
  have hnot_mem : ∀ q, (collectPassWhiteInfo cert hf wbb).2.get q = true → l.mem q = false := by
    intro q hq
    simp only [BB.touchesLine, Bool.or_eq_false_iff] at hnotouch
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hnotouch
    simp only [Line5.mem, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (intro heq; subst heq; simp_all)
  cases cert with
  | a5 _ | a1 _ _ | ad4 _ _ _ _ | at10 _ _ => rfl
  | atk _ c =>
    exact lineWhiteSteps_eq_zero_of_no_touch c hf wbb l hnof3 hnotouch
  | f1 lid d c =>
    have hmono := collectPassWhiteInfo_mono c hf (wbb.set d)
    have hd_in : (collectPassWhiteInfo (.f1 lid d c) hf wbb).2.get d = true :=
      hmono.2 d (BB.get_set_self wbb d)
    have hdm : l.mem d = false := hnot_mem d hd_in
    have hc0 : c.lineWhiteSteps l = 0 :=
      lineWhiteSteps_eq_zero_of_no_touch c hf (wbb.set d) l hnof3 hnotouch
    simp [WinCert.lineWhiteSteps, hdm, hc0]
  | f2 _ ch =>
    exact lineWhiteStepsList_eq_zero_of_no_touch ch hf wbb l hnof3 hnotouch
  | f3 pass ch =>
    have h2 := collectPassWhiteInfoList_mono ch true (collectPassWhiteInfo pass true wbb).2
    have htrue : (collectPassWhiteInfo (.f3 pass ch) hf wbb).1 = true := h2.1 rfl
    simp [htrue] at hnof3
  | wAll ch =>
    exact lineWhiteStepsList_eq_zero_of_no_touch ch hf wbb l hnof3 hnotouch

theorem lineWhiteStepsList_eq_zero_of_no_touch (ch : List (Coord × WinCert)) (hf : Bool) (wbb : BB) (l : Line5)
    (hnof3 : (collectPassWhiteInfoList ch hf wbb).1 = false)
    (hnotouch : (collectPassWhiteInfoList ch hf wbb).2.touchesLine l = false) :
    lineWhiteStepsList ch l = 0 := by
  cases ch with
  | nil => rfl
  | cons kv rest =>
    obtain ⟨d, c⟩ := kv
    let res1 := collectPassWhiteInfo c hf (wbb.set d)
    have hmono1 := collectPassWhiteInfo_mono c hf (wbb.set d)
    have hmono2 := collectPassWhiteInfoList_mono rest res1.1 res1.2
    have hnof3_1 : res1.1 = false := by
      cases h : res1.1
      · rfl
      · exfalso
        have ht : (collectPassWhiteInfoList ((d, c) :: rest) hf wbb).1 = true := hmono2.1 h
        simp [ht] at hnof3
    have hnotouch_1 : res1.2.touchesLine l = false := by
      simp only [BB.touchesLine, Bool.or_eq_false_iff] at hnotouch ⊢
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hnotouch
      have sub : ∀ q, (collectPassWhiteInfoList ((d, c) :: rest) hf wbb).2.get q = false → res1.2.get q = false := by
        intro q hqf
        cases hq : res1.2.get q
        · rfl
        · exfalso
          have ht : (collectPassWhiteInfoList ((d, c) :: rest) hf wbb).2.get q = true := hmono2.2 q hq
          rw [ht] at hqf; cases hqf
      exact ⟨⟨⟨⟨sub _ h0, sub _ h1⟩, sub _ h2⟩, sub _ h3⟩, sub _ h4⟩
    have hdm : l.mem d = false := by
      have hd_in : (collectPassWhiteInfoList ((d, c) :: rest) hf wbb).2.get d = true :=
        hmono2.2 d (hmono1.2 d (BB.get_set_self wbb d))
      simp only [BB.touchesLine, Bool.or_eq_false_iff] at hnotouch
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hnotouch
      simp only [Line5.mem, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (intro heq; subst heq; simp_all)
    have hc0 : c.lineWhiteSteps l = 0 :=
      lineWhiteSteps_eq_zero_of_no_touch c hf (wbb.set d) l hnof3_1 hnotouch_1
    have hr0 : lineWhiteStepsList rest l = 0 :=
      lineWhiteStepsList_eq_zero_of_no_touch rest res1.1 res1.2 l hnof3 hnotouch
    unfold lineWhiteStepsList
    rw [hdm, hc0, hr0]
    rfl
end

/-- 单条线上的 M18 更新辅助函数（单分支扁平化，零心跳开销）。 -/
@[inline] def markM18OneLine (b w : BB) (pass : WinCert) (hasF3 : Bool) (wbb : BB) (l : Line5) (acc : BB) : BB :=
  if (l.countBB b == 0) &&
    (decide (l.countBB w ≥ 2) ||
      ((hasF3 || wbb.touchesLine l) && !decide (l.countBB w + 1 + pass.lineWhiteSteps l < 3))) then
    acc.setLine l
  else acc

theorem markM18OneLine_mono (b w : BB) (pass : WinCert) (hasF3 : Bool) (wbb : BB) (l : Line5) (acc : BB)
    {p : Coord} (h : acc.get p = true) :
    (markM18OneLine b w pass hasF3 wbb l acc).get p = true := by
  unfold markM18OneLine
  split
  · exact BB.get_setLine_mono h
  · exact h

/-- 单遍扫描 572 条五连线：标记所有使 `countOn w + 1 + pass.lineWhiteSteps l ≥ 3` 的纯白线 5 格。 -/
def markM18LinesFrom (b w : BB) (pass : WinCert) (hasF3 : Bool) (wbb : BB) (i : Nat) (acc : BB) : BB :=
  if h : i < 572 then
    markM18LinesFrom b w pass hasF3 wbb (i + 1) (markM18OneLine b w pass hasF3 wbb (getLine5 ⟨i, h⟩) acc)
  else acc
termination_by 572 - i

theorem markM18LinesFrom_mono (b w : BB) (pass : WinCert) (hasF3 : Bool) (wbb : BB)
    (i : Nat) (acc : BB) {p : Coord} (h : acc.get p = true) :
    (markM18LinesFrom b w pass hasF3 wbb i acc).get p = true := by
  unfold markM18LinesFrom
  split
  · rename_i hi
    exact markM18LinesFrom_mono b w pass hasF3 wbb (i + 1) _ (markM18OneLine_mono b w pass hasF3 wbb _ acc h)
  · exact h
termination_by 572 - i

theorem markM18LinesFrom_covers (b w : BB) (pass : WinCert)
    (i : Nat) (acc : BB) {j : Fin 572} (hle : i ≤ j.val)
    (hb0 : (getLine5 j).countBB b = 0)
    (hge : ¬((getLine5 j).countBB w + 1 + pass.lineWhiteSteps (getLine5 j) < 3))
    {p : Coord} (hmem : (getLine5 j).mem p = true) :
    let info := collectPassWhiteInfo pass false BB.empty
    (markM18LinesFrom b w pass info.1 info.2 i acc).get p = true := by
  intro info
  unfold markM18LinesFrom
  split
  · rename_i hi
    by_cases heq : j.val = i
    · have hj : j = ⟨i, hi⟩ := Fin.ext heq
      subst hj
      apply markM18LinesFrom_mono
      unfold markM18OneLine
      have hcond : ((getLine5 ⟨i, hi⟩).countBB b == 0 &&
          (decide ((getLine5 ⟨i, hi⟩).countBB w ≥ 2) ||
            ((info.1 || info.2.touchesLine (getLine5 ⟨i, hi⟩)) &&
              !decide ((getLine5 ⟨i, hi⟩).countBB w + 1 + pass.lineWhiteSteps (getLine5 ⟨i, hi⟩) < 3)))) = true := by
        simp only [hb0, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        by_cases hcw : (getLine5 ⟨i, hi⟩).countBB w ≥ 2
        · exact Or.inl hcw
        · right
          refine ⟨?_, hge⟩
          cases ht : (info.1 || info.2.touchesLine (getLine5 ⟨i, hi⟩))
          · exfalso
            simp only [Bool.or_eq_false_iff] at ht
            have hlws0 : pass.lineWhiteSteps (getLine5 ⟨i, hi⟩) = 0 :=
              lineWhiteSteps_eq_zero_of_no_touch pass false BB.empty (getLine5 ⟨i, hi⟩) ht.1 ht.2
            omega
          · exact Bool.or_eq_true _ _ |>.mp ht
      simp only [hcond, ↓reduceIte]
      exact BB.get_setLine_of_mem acc _ hmem
    · exact markM18LinesFrom_covers b w pass (i + 1) _ (by omega) hb0 hge hmem
  · omega
termination_by 572 - i

/-- 一次性预计算定理 M18-Exact 精确敏感白着位棋盘。 -/
def m18SensBB (b w : BB) (pass : WinCert) : BB :=
  let used := collectPassUsed pass BB.empty
  let info := collectPassWhiteInfo pass false BB.empty
  markM18LinesFrom b w pass info.1 info.2 0 used

theorem isM18Sensitive_imp_m18SensBB {b w : BB} {bs ws : StoneSet}
    (hb : b.models bs) (hw : w.models ws) (pass : WinCert) {d : Coord}
    (hs : isM18Sensitive bs ws pass d = true) :
    (m18SensBB b w pass).get d = true := by
  unfold m18SensBB
  simp only [isM18Sensitive, Bool.or_eq_true] at hs
  rcases hs with hused | hline
  · apply markM18LinesFrom_mono
    exact usesCell_imp_collectPassUsed pass BB.empty hused
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hline
    obtain ⟨l, hl, ⟨hmem, hb0⟩, hge⟩ := hline
    rw [List.mem_iff_getElem] at hl
    obtain ⟨idx, hidx, rfl⟩ := hl
    have hlt : idx < 572 := by rw [allLines5List_length] at hidx; exact hidx
    have hget : getLine5 ⟨idx, hlt⟩ = allLines5List[idx]'(by rw [allLines5List_length]; exact hlt) :=
      getLine5_eq_list_getElem idx hlt
    have hb0' : (getLine5 ⟨idx, hlt⟩).countBB b = 0 := by
      rw [hget, Line5.countBB_eq hb]; exact hb0
    have hge' : ¬((getLine5 ⟨idx, hlt⟩).countBB w + 1 + pass.lineWhiteSteps (getLine5 ⟨idx, hlt⟩) < 3) := by
      rw [hget, Line5.countBB_eq hw]; exact hge
    exact markM18LinesFrom_covers b w pass 0 _ (Nat.zero_le _) hb0' hge' (by rw [hget]; exact hmem)

/-! ## 5. 高速 `fastCheckWinCert` 及零 `sorry` 健全性定理 -/

/-- 基于位棋盘 `BB` 与反演循环敏感集的高速必胜证书验证器。 -/
def fastCheckWinCert (b w : BB) (blackTurn : Bool) (rem : Nat) (cert : WinCert) : Bool :=
  if hasFiveBB w then false
  else
    match cert with
    | .a5 lid =>
        (getLine5 lid).hasFiveBB b
    | .a1 m lid =>
        blackTurn && (rem ≥ 1) && isReadyFourAtBB b w (getLine5 lid) m
    | .ad4 l1 l2 e1 e2 =>
        (!blackTurn) && (rem ≥ 2) &&
        (!hasPureFourBB w b) &&
        (e1 != e2) &&
        isReadyFourAtBB b w (getLine5 l1) e1 &&
        isReadyFourAtBB b w (getLine5 l2) e2
    | .at10 m forks =>
        match rem with
        | 0 | 1 | 2 | 3 | 4 => false
        | _ + 5 =>
            let b' := b.set m
            blackTurn && (!hasPureFourBB w b) && isEmptyBB b w m &&
            (!hasPureFourBB w b') && (!hasPureThreeBB w b') &&
            (!forks.isEmpty) &&
            forks.all (ForkWitness.validBB b' w) &&
            allCoords225 fun d =>
              if isEmptyBB b' w d then forks.any (fun fw => !fw.hits d) else true
    | .atk m c =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            blackTurn && isEmptyBB b w m &&
            fastCheckWinCert (b.set m) w false rem' c
    | .f1 lid d c =>
        match rem with
        | 0 | 1 => false
        | rem' + 2 =>
            (!blackTurn) && (!hasPureFourBB w b) &&
            isReadyFourAtBB b w (getLine5 lid) d &&
            fastCheckWinCert b (w.set d) true (rem' + 1) c
    | .f2 forks ch =>
        match rem with
        | 0 | 1 | 2 | 3 => false
        | rem' + 4 =>
            (!blackTurn) && (!hasPureFourBB w b) &&
            (!forks.isEmpty) &&
            forks.all (ForkWitness.validBB b w) &&
            let req := f2ReqBB b w forks
            allCoords225 fun d =>
              if isEmptyBB b w d && req.get d then
                match lookupChild ch d with
                | some ⟨c, _⟩ => fastCheckWinCert b (w.set d) true (rem' + 3) c
                | none => false
              else true
    | .f3 pass ch =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            (!blackTurn) && (!hasPureFourBB w b) &&
            fastCheckWinCert b w true rem' pass &&
            let sens := m18SensBB b w pass
            allCoords225 fun d =>
              if isEmptyBB b w d && sens.get d then
                match lookupChild ch d with
                | some ⟨c, _⟩ => fastCheckWinCert b (w.set d) true rem' c
                | none => false
              else true
    | .wAll ch =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            (!blackTurn) &&
            allCoords225 fun d =>
              if isEmptyBB b w d then
                match lookupChild ch d with
                | some ⟨c, _⟩ => fastCheckWinCert b (w.set d) true rem' c
                | none => false
              else true
termination_by sizeOf cert

/-- 零 `sorry` 桥接定理：`fastCheckWinCert = true` 严格蕴含规范校验器 `checkWinCert = true`！ -/
theorem fastCheckWinCert_imp_checkWinCert
    (b w : BB) (bs ws : StoneSet) (blackTurn : Bool) (rem : Nat) (cert : WinCert)
    (hb : b.models bs) (hw : w.models ws)
    (hok : fastCheckWinCert b w blackTurn rem cert = true) :
    checkWinCert bs ws blackTurn rem cert = true := by
  unfold fastCheckWinCert at hok
  unfold checkWinCert
  rw [hasFiveBB_eq hw] at hok
  cases hw5 : hasFive ws
  · simp only [hw5, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    match hcert : cert with
    | .a5 lid =>
      subst hcert; simpa [Line5.hasFiveBB_eq hb] using hok
    | .a1 m lid =>
      subst hcert; simpa [isReadyFourAtBB_eq hb hw] using hok
    | .ad4 l1 l2 e1 e2 =>
      subst hcert; simpa [hasPureFourBB_eq hw hb, isReadyFourAtBB_eq hb hw] using hok
    | .at10 m forks =>
      subst hcert
      match rem with
      | 0 | 1 | 2 | 3 | 4 => simp at hok
      | r + 5 =>
        dsimp only at hok ⊢
        have hb' := BB.set_models hb m
        have hvalid : forks.all (ForkWitness.validBB (b.set m) w) =
            forks.all (ForkWitness.valid (bs.insert m) ws) := by
          congr 1; funext fw; exact ForkWitness.validBB_eq hb' hw fw
        simp only [Bool.and_eq_true, hasPureFourBB_eq hw hb, isEmptyBB_eq hb hw,
          hasPureFourBB_eq hw hb', hasPureThreeBB_eq hw hb', hvalid, allCoords225_iff] at hok ⊢
        obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hall⟩ := hok
        refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ?_⟩
        rw [List.all_eq_true]
        intro d _
        have hd := hall d
        simpa [isEmptyBB_eq hb' hw] using hd
    | .atk m c =>
      subst hcert
      match rem with
      | 0 => simp at hok
      | r + 1 =>
        dsimp only at hok ⊢
        simp only [Bool.and_eq_true, isEmptyBB_eq hb hw] at hok ⊢
        obtain ⟨⟨hbt, hemp⟩, hrec⟩ := hok
        exact ⟨⟨hbt, hemp⟩, fastCheckWinCert_imp_checkWinCert (b.set m) w (bs.insert m) ws false r c
          (BB.set_models hb m) hw hrec⟩
    | .f1 lid d c =>
      subst hcert
      match rem with
      | 0 | 1 => simp at hok
      | r + 2 =>
        dsimp only at hok ⊢
        simp only [Bool.and_eq_true, hasPureFourBB_eq hw hb, isReadyFourAtBB_eq hb hw] at hok ⊢
        obtain ⟨⟨⟨hbt, hno4⟩, hr4⟩, hrec⟩ := hok
        exact ⟨⟨⟨hbt, hno4⟩, hr4⟩, fastCheckWinCert_imp_checkWinCert b (w.set d) bs (ws.insert d) true (r + 1) c
          hb (BB.set_models hw d) hrec⟩
    | .f2 forks ch =>
      subst hcert
      match rem with
      | 0 | 1 | 2 | 3 => simp at hok
      | r + 4 =>
        dsimp only at hok ⊢
        have hvalid : forks.all (ForkWitness.validBB b w) = forks.all (ForkWitness.valid bs ws) := by
          congr 1; funext fw; exact ForkWitness.validBB_eq hb hw fw
        simp only [Bool.and_eq_true, hasPureFourBB_eq hw hb, hvalid, allCoords225_iff] at hok ⊢
        obtain ⟨⟨⟨⟨hbt, hno4⟩, hne⟩, hval⟩, hall⟩ := hok
        refine ⟨⟨⟨⟨hbt, hno4⟩, hne⟩, hval⟩, ?_⟩
        rw [List.all_eq_true]
        intro d _
        by_cases hcond : isEmptyCell bs ws d = true ∧ isF2RequiredDefense bs ws forks d = true
        · simp only [hcond]
          have hreq_bb : (f2ReqBB b w forks).get d = true :=
            isF2RequiredDefense_imp_f2ReqBB hb hw forks hcond.2
          have hd := hall d
          rw [isEmptyBB_eq hb hw d, hcond.1, hreq_bb] at hd
          simp at hd
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at hd
          | some vc =>
            simp only [hlook] at hd ⊢
            have hlt : sizeOf vc.1 < sizeOf (WinCert.f2 forks ch) := by
              have := vc.2; simp_wf; omega
            exact fastCheckWinCert_imp_checkWinCert b (w.set d) bs (ws.insert d) true (r + 3) vc.1
              hb (BB.set_models hw d) hd
        · simp [hcond]
    | .f3 pass ch =>
      subst hcert
      match rem with
      | 0 => simp at hok
      | r + 1 =>
        dsimp only at hok ⊢
        simp only [Bool.and_eq_true, hasPureFourBB_eq hw hb, allCoords225_iff] at hok ⊢
        obtain ⟨⟨⟨hbt, hno4⟩, hpass⟩, hall⟩ := hok
        have hpass_spec : checkWinCert bs ws true r pass = true :=
          fastCheckWinCert_imp_checkWinCert b w bs ws true r pass hb hw hpass
        refine ⟨⟨⟨hbt, hno4⟩, hpass_spec⟩, ?_⟩
        rw [List.all_eq_true]
        intro d _
        by_cases hcond : isEmptyCell bs ws d = true ∧ isM18Sensitive bs ws pass d = true
        · simp only [hcond]
          have hsens_bb : (m18SensBB b w pass).get d = true :=
            isM18Sensitive_imp_m18SensBB hb hw pass hcond.2
          have hd := hall d
          rw [isEmptyBB_eq hb hw d, hcond.1, hsens_bb] at hd
          simp at hd
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at hd
          | some vc =>
            simp only [hlook] at hd ⊢
            have hlt : sizeOf vc.1 < sizeOf (WinCert.f3 pass ch) := by
              have := vc.2; simp_wf; omega
            exact fastCheckWinCert_imp_checkWinCert b (w.set d) bs (ws.insert d) true r vc.1
              hb (BB.set_models hw d) hd
        · simp [hcond]
    | .wAll ch =>
      subst hcert
      match rem with
      | 0 => simp at hok
      | r + 1 =>
        dsimp only at hok ⊢
        simp only [Bool.and_eq_true, allCoords225_iff] at hok ⊢
        obtain ⟨hbt, hall⟩ := hok
        refine ⟨hbt, ?_⟩
        rw [List.all_eq_true]
        intro d _
        by_cases hemp : isEmptyCell bs ws d = true
        · simp only [hemp, ↓reduceIte]
          have hd := hall d
          rw [isEmptyBB_eq hb hw d, hemp] at hd
          simp only [↓reduceIte] at hd
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at hd
          | some vc =>
            simp only [hlook] at hd ⊢
            have hlt : sizeOf vc.1 < sizeOf (WinCert.wAll ch) := by
              have := vc.2; simp_wf; omega
            exact fastCheckWinCert_imp_checkWinCert b (w.set d) bs (ws.insert d) true r vc.1
              hb (BB.set_models hw d) hd
        · simp [hemp]
  · simp [hw5] at hok
termination_by sizeOf cert
decreasing_by
  all_goals
    simp_wf
    try (rw [hcert]; first | exact hlt | (simp_wf; omega))
    try omega

/-- 高速必胜验证器健全性主定理（直接推出精确期限博弈真值 `BlackWinsWithin`！）。 -/
theorem fastCheckWinCert_sound
    (b w : BB) (bs ws : StoneSet) (blackTurn : Bool) (rem : Nat) (cert : WinCert)
    (hb : b.models bs) (hw : w.models ws) (hdisj : DisjointStones bs ws)
    (hok : fastCheckWinCert b w blackTurn rem cert = true) :
    BlackWinsWithin bs ws blackTurn rem :=
  checkWinCert_sound cert bs ws blackTurn rem hdisj
    (fastCheckWinCert_imp_checkWinCert b w bs ws blackTurn rem cert hb hw hok)

/-! ## 6. 顶层端到端宏证书 `MacroCert` 与全盘 35 轨端到端定理 -/

/--
全盘策略树端到端宏证书 `MacroCert`：
直接统一建模 `CERT_FILE`（底层叶必胜树 `WinCert`）、`B_BRANCH`（黑方显式分支着法）与
`M18_WHITE_TURN`（定理 M18-Exact 免疫区门控 + 全敏感白着递归子树）。
-/
inductive MacroCert where
  | leaf (c : WinCert)
  | bBranch (m : Coord) (child : MacroCert)
  | m18White (pass : WinCert) (ch : List (Coord × MacroCert))
  deriving Repr

/-- 高速端到端宏证书校验器 `fastCheckMacroCert`。 -/
def fastCheckMacroCert (b w : BB) (blackTurn : Bool) (rem : Nat) (mc : MacroCert) : Bool :=
  if hasFiveBB w then false
  else
    match mc with
    | .leaf c =>
        fastCheckWinCert b w blackTurn rem c
    | .bBranch m child =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            blackTurn && isEmptyBB b w m &&
            fastCheckMacroCert (b.set m) w false rem' child
    | .m18White pass ch =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            (!blackTurn) && (!hasPureFourBB w b) &&
            fastCheckWinCert b w true rem' pass &&
            let sens := m18SensBB b w pass
            allCoords225 fun d =>
              if isEmptyBB b w d && sens.get d then
                match lookupChild ch d with
                | some ⟨child, _⟩ => fastCheckMacroCert b (w.set d) true rem' child
                | none => false
              else true
termination_by sizeOf mc

/-- **端到端宏证书健全性定理**：任何通过 `fastCheckMacroCert` 的整轨策略树严格保证 `BlackWinsWithin`！ -/
theorem fastCheckMacroCert_sound
    (b w : BB) (bs ws : StoneSet) (blackTurn : Bool) (rem : Nat) (mc : MacroCert)
    (hb : b.models bs) (hw : w.models ws) (hdisj : DisjointStones bs ws)
    (hok : fastCheckMacroCert b w blackTurn rem mc = true) :
    BlackWinsWithin bs ws blackTurn rem := by
  unfold fastCheckMacroCert at hok
  rw [hasFiveBB_eq hw] at hok
  cases hw5 : hasFive ws
  · simp only [hw5, Bool.false_eq_true, ↓reduceIte] at hok
    match hmc : mc with
    | .leaf c =>
      subst hmc
      exact fastCheckWinCert_sound b w bs ws blackTurn rem c hb hw hdisj hok
    | .bBranch m child =>
      subst hmc
      match rem with
      | 0 => simp at hok
      | r + 1 =>
        dsimp only at hok
        simp only [Bool.and_eq_true, isEmptyBB_eq hb hw, isEmptyCell, Bool.not_eq_true'] at hok
        obtain ⟨⟨hbt, ⟨hbm, hwm⟩⟩, hrec⟩ := hok
        subst hbt
        exact BlackWinsWithin.blackMove hw5 m hbm hwm
          (fastCheckMacroCert_sound (b.set m) w (bs.insert m) ws false r child
            (BB.set_models hb m) hw (disjoint_insert_black hdisj hwm) hrec)
    | .m18White pass ch =>
      subst hmc
      match rem with
      | 0 => simp at hok
      | r + 1 =>
        dsimp only at hok
        simp only [Bool.and_eq_true, Bool.not_eq_true', hasPureFourBB_eq hw hb, allCoords225_iff] at hok
        obtain ⟨⟨⟨hbt, hno4⟩, hpass⟩, hall⟩ := hok
        subst hbt
        have hpass_spec : checkWinCert bs ws true r pass = true :=
          fastCheckWinCert_imp_checkWinCert b w bs ws true r pass hb hw hpass
        refine BlackWinsWithin.whiteAll hw5 ?_
        intro d hbd hwd
        by_cases hs : isM18Sensitive bs ws pass d = true
        · have hsens_bb : (m18SensBB b w pass).get d = true :=
            isM18Sensitive_imp_m18SensBB hb hw pass hs
          have hd := hall d
          have hemp : isEmptyBB b w d = true := by
            rw [isEmptyBB_eq hb hw]; simp [isEmptyCell, hbd, hwd]
          rw [hemp, hsens_bb] at hd
          simp only [and_self, ↓reduceIte] at hd
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at hd
          | some vc =>
            simp only [hlook] at hd
            have hlt : sizeOf vc.1 < sizeOf (MacroCert.m18White pass ch) := by
              have := vc.2; simp_wf; omega
            exact fastCheckMacroCert_sound b (w.set d) bs (ws.insert d) true r vc.1
              hb (BB.set_models hw d) (disjoint_insert_white hdisj hbd) hd
        · have hsf : isM18Sensitive bs ws pass d = false := by
            cases h : isM18Sensitive bs ws pass d <;> simp_all
          simp only [isM18Sensitive, Bool.or_eq_false_iff] at hsf
          have hsafe : ∀ l ∈ allLines5List, l.mem d = true → l.countOn bs = 0 →
              l.countOn ws + 1 + pass.lineWhiteSteps l < 3 := by
            intro l hl hmem hb0
            have hall_f := List.any_eq_false.mp hsf.2 l hl
            simp [hmem, hb0] at hall_f
            exact hall_f
          have hemp_d : isEmptyCell bs ws d = true := by simp [isEmptyCell, hbd, hwd]
          have hpass_imm : checkWinCert bs (ws.insert d) true r pass = true :=
            checkWinCert_immune_white pass bs ws true r d hdisj hemp_d hsf.1 hsafe hpass_spec
          exact checkWinCert_sound pass bs (ws.insert d) true r
            (disjoint_insert_white hdisj hbd) hpass_imm
  · simp [hw5] at hok
termination_by sizeOf mc
decreasing_by
  all_goals
    simp_wf
    try (rw [hmc]; first | exact hlt | (simp_wf; omega))
    try omega

set_option maxRecDepth 4096 in
theorem canonicalOrbits35_ne_centerH8 : ∀ q ∈ canonicalOrbits35, q ≠ centerH8 := by decide

/--
**全盘 35 轨端到端定理**：
只要对全盘 35 个 $D_4$ 规范白 2 轨道 `w2 ∈ canonicalOrbits35`，均存在宏证书 `mc` 在对应期限 `rem ≤ deadline`
通过 `fastCheckMacroCert`（从 `B1 = H8, W2 = w2` 起算），则空棋盘严格满足
`BlackWinsWithin StoneSet.empty StoneSet.empty true (deadline + 2)`！
（特别取 `deadline = 31` 即得全盘空棋盘无条件全局上界 **$T^* \le 33$**！）
-/
theorem fastCheckFull35Orbits_sound (deadline : Nat)
    (h35 : ∀ w2 ∈ canonicalOrbits35, ∃ (r : Nat) (mc : MacroCert),
      r ≤ deadline ∧
      fastCheckMacroCert (BB.empty.set centerH8) (BB.empty.set w2) true r mc = true) :
    BlackWinsWithin StoneSet.empty StoneSet.empty true (deadline + 2) := by
  apply empty_board_win_of_orbits35
  intro w2 hw2
  obtain ⟨r, mc, hle, hok⟩ := h35 w2 hw2
  have hne : w2 ≠ centerH8 := canonicalOrbits35_ne_centerH8 w2 hw2
  have hdisj : DisjointStones (StoneSet.empty.insert centerH8) (StoneSet.empty.insert w2) := by
    apply disjoint_insert_white
    · exact disjoint_insert_black disjoint_empty rfl
    · rw [StoneSet.insert_ne _ hne]; rfl
  have hwin : BlackWinsWithin (StoneSet.empty.insert centerH8) (StoneSet.empty.insert w2) true r :=
    fastCheckMacroCert_sound
      (BB.empty.set centerH8) (BB.empty.set w2)
      (StoneSet.empty.insert centerH8) (StoneSet.empty.insert w2)
      true r mc
      (BB.set_models BB.empty_models centerH8)
      (BB.set_models BB.empty_models w2)
      hdisj hok
  exact blackWinsWithin_mono_rem hwin hle

end Gomoku
