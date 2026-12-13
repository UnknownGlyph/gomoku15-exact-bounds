import Gomoku.Board
import Gomoku.Symmetry

/-!
# 15×15 无禁手自由五子棋期限博弈语义与核心组合剪枝定理

本模块严格定义期限博弈谓词 `BlackWinsWithin`（黑方在至多 `rem` ply 内无条件必胜）
与 `WhiteSurvivesWithin`（白方在 `rem` ply 内无条件必不败），并零 `sorry` 证明以下核心定理：
1. `blackWinsWithin_mono_rem`：期限单调性；
2. `blackWinsWithin_d4_iff`：$D_4$ 8重对称群下的严格博弈等价性；
3. `empty_board_win_of_orbits35`：空棋盘黑 1 落天元 `H8` 后，35 个标准轨道完备归约全局 224 格白 2；
4. `blackWinsWithin_mono_black`：严格无虚招规则下的黑子单调性（增黑不弱）；
5. `theorem_M9_superset_refute`：定理 M9（黑子超集反证剪枝定理，为 `V290`/`V297` 下界证明的数学基石）；
6. `whiteSurvives_of_exists_move` 与 `whiteSurvives_of_white_five`：白方存在量词防守剪枝与立即成五终结定理。
-/

namespace Gomoku

/-- 棋盘当前总落子数（精确计算 `Fin 225` 上特征函数为 `true` 的点数）。 -/
def stoneCount (s : StoneSet) : Nat :=
  ((List.finRange 225).filter fun q => s q).length

theorem stoneCount_insert_le (s : StoneSet) (q : Coord) :
    stoneCount (s.insert q) ≤ stoneCount s + 1 := by
  unfold stoneCount
  suffices ∀ (l : List Coord), l.Nodup →
      (l.filter (fun p => (s.insert q) p)).length ≤ (l.filter (fun p => s p)).length + 1 from
    this (List.finRange 225) (List.nodup_finRange 225)
  intro l hnd
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not_in, hnd_xs⟩ := hnd
    have ih' := ih hnd_xs
    by_cases hxq : x = q
    · subst hxq
      -- `x = q` 不在 `xs` 中，故在 `xs` 上 `s.insert x` 与 `s` 完全一致
      have hfilt : xs.filter (fun p => (s.insert x) p) = xs.filter (fun p => s p) := by
        apply List.filter_congr
        intro p hp
        have hne : p ≠ x := fun h => hx_not_in (h ▸ hp)
        simp [StoneSet.insert_ne s hne]
      simp only [List.filter_cons, StoneSet.insert_self, hfilt]
      cases s x <;> simp <;> omega
    · simp only [List.filter_cons, StoneSet.insert_ne s hxq]
      cases s x <;> simp <;> omega

/-- 引理：若黑白棋子总数 `< 225`，则棋盘上必存在至少一个合法空位 `q`（完全构造性证明，无需经典排中律）。 -/
theorem exists_empty_of_count_lt {b w : StoneSet}
    (hlt : stoneCount b + stoneCount w < 225) :
    ∃ q : Coord, b q = false ∧ w q = false := by
  -- 利用鸽巢原理：`b` 占用的格与 `w` 占用的格若覆盖全盘，则两列表长度之和 ≥ 225
  have hsum : ∀ (l : List Coord),
      (∀ q ∈ l, b q = true ∨ w q = true) →
      (l.filter (fun q => b q)).length + (l.filter (fun q => w q)).length ≥ l.length := by
    intro l hcov
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := hcov x (List.mem_cons_self ..)
      have hxs := ih (fun q hq => hcov q (List.mem_cons_of_mem _ hq))
      simp only [List.filter_cons, List.length_cons]
      rcases hx with hb | hw
      · rw [hb]; cases w x <;> simp <;> omega
      · rw [hw]; cases b x <;> simp <;> omega
  cases hfind : (List.finRange 225).find? (fun q => !b q && !w q) with
  | some q =>
    have hq := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact ⟨q, hq.1, hq.2⟩
  | none =>
    exfalso
    have hall : ∀ q ∈ List.finRange 225, b q = true ∨ w q = true := by
      intro q hq
      have hf := List.find?_eq_none.mp hfind q hq
      cases hb : b q
      · cases hw : w q
        · simp [hb, hw] at hf
        · exact Or.inr rfl
      · exact Or.inl rfl
    have hge := hsum (List.finRange 225) hall
    rw [List.length_finRange] at hge
    unfold stoneCount at hlt
    omega

/--
15×15 无禁手自由五子棋的严格期限博弈归纳语义：
`BlackWinsWithin b w blackTurn rem` 表示从当前互不重叠的棋盘局面 `(b, w)` 出发，
轮到 `blackTurn` 方（`true` 为黑、`false` 为白）行棋时，黑方存在确定性必胜策略，
保证在至多 `rem` ply 内率先达成五连（且白方在黑方连五之前从未达成五连）。
-/
inductive BlackWinsWithin : StoneSet → StoneSet → Bool → Nat → Prop where
  /-- 黑方已经达成五连且白方尚未达成五连：0 ply 立即胜。 -/
  | blackAlreadyFive {b w : StoneSet} {t : Bool} {rem : Nat}
      (hb5 : hasFive b = true) (hw5 : hasFive w = false) :
      BlackWinsWithin b w t rem
  /-- 黑方回合（`rem ≥ 1`）：白方尚未成五，黑方存在合法空位落子 `m` 使后续局面在 `rem` ply 内必胜。 -/
  | blackMove {b w : StoneSet} {rem : Nat}
      (hw5 : hasFive w = false)
      (m : Coord) (hbm : b m = false) (hwm : w m = false)
      (hnext : BlackWinsWithin (b.insert m) w false rem) :
      BlackWinsWithin b w true (rem + 1)
  /-- 白方回合（`rem ≥ 1`）：白方尚未成五，且对白方全部合法空位落子 `d`，黑方均在 `rem` ply 内必胜
      （注意若白方某着 `d` 立即连五，则 `BlackWinsWithin b (w.insert d) true rem` 必为假，故该条自动排除白方立即成五！）。 -/
  | whiteAll {b w : StoneSet} {rem : Nat}
      (hw5 : hasFive w = false)
      (hall : ∀ d : Coord, b d = false → w d = false →
        BlackWinsWithin b (w.insert d) true rem) :
      BlackWinsWithin b w false (rem + 1)

/-- 白方在期限 `rem` ply 内无条件必不败（黑方不可能在 `rem` ply 内强制取胜）。 -/
def WhiteSurvivesWithin (b w : StoneSet) (blackTurn : Bool) (rem : Nat) : Prop :=
  ¬ BlackWinsWithin b w blackTurn rem

/-- 基本事实：若白方已经五连，黑方在任何回合、任何期限下都不可能必胜。 -/
theorem not_blackWinsWithin_of_whiteFive {b w : StoneSet} {t : Bool} {rem : Nat}
    (hw5 : hasFive w = true) : WhiteSurvivesWithin b w t rem := by
  intro h
  cases h with
  | blackAlreadyFive _ hw => simp [hw5] at hw
  | blackMove hw _ _ _ _ => simp [hw5] at hw
  | whiteAll hw _ => simp [hw5] at hw

/-- 定理 1（期限单调性）：若黑方在 `rem₁` ply 内必胜，且 `rem₁ ≤ rem₂`，则黑方在 `rem₂` ply 内必胜。 -/
theorem blackWinsWithin_mono_rem {b w : StoneSet} {t : Bool} {rem₁ rem₂ : Nat}
    (h : BlackWinsWithin b w t rem₁) (hle : rem₁ ≤ rem₂) :
    BlackWinsWithin b w t rem₂ := by
  induction h generalizing rem₂ with
  | blackAlreadyFive hb5 hw5 =>
    exact BlackWinsWithin.blackAlreadyFive hb5 hw5
  | blackMove hw5 m hbm hwm _ ih =>
    cases rem₂ with
    | zero => omega
    | succ r2 =>
      exact BlackWinsWithin.blackMove hw5 m hbm hwm (ih (by omega))
  | whiteAll hw5 _ ih =>
    cases rem₂ with
    | zero => omega
    | succ r2 =>
      exact BlackWinsWithin.whiteAll hw5 (fun d hbd hwd => ih d hbd hwd (by omega))

/-- 定理 2（$D_4$ 对称不变性）：棋盘经任意 $D_4$ 群元变换后，黑方在 `rem` ply 内的必胜性严格保持。 -/
theorem blackWinsWithin_d4 {b w : StoneSet} {t : Bool} {rem : Nat} (g : D4)
    (h : BlackWinsWithin b w t rem) :
    BlackWinsWithin (g.actSet b) (g.actSet w) t rem := by
  induction h with
  | blackAlreadyFive hb5 hw5 =>
    exact BlackWinsWithin.blackAlreadyFive
      (by rw [D4.hasFive_actSet_iff]; exact hb5)
      (by rw [D4.hasFive_actSet_iff]; exact hw5)
  | blackMove hw5 m hbm hwm _ ih =>
    refine BlackWinsWithin.blackMove
      (by rw [D4.hasFive_actSet_iff]; exact hw5)
      (g.apply m)
      (by simp [D4.actSet, D4.inv_apply, hbm])
      (by simp [D4.actSet, D4.inv_apply, hwm])
      ?_
    rw [← D4.actSet_insert]
    exact ih
  | @whiteAll b w _ hw5 _ ih =>
    refine BlackWinsWithin.whiteAll
      (by rw [D4.hasFive_actSet_iff]; exact hw5)
      ?_
    intro d hbd hwd
    let d₀ := g.inv.apply d
    have hbd₀ : b d₀ = false := by simpa [D4.actSet, d₀] using hbd
    have hwd₀ : w d₀ = false := by simpa [D4.actSet, d₀] using hwd
    have hstep := ih d₀ hbd₀ hwd₀
    rw [D4.actSet_insert] at hstep
    simpa [d₀, D4.apply_inv] using hstep

theorem blackWinsWithin_d4_iff (g : D4) (b w : StoneSet) (t : Bool) (rem : Nat) :
    BlackWinsWithin (g.actSet b) (g.actSet w) t rem ↔ BlackWinsWithin b w t rem := by
  constructor
  · intro h
    have h' := blackWinsWithin_d4 g.inv h
    simpa [D4.actSet_inv] using h'
  · exact blackWinsWithin_d4 g

/--
定理 3（35 轨完备归约全球空棋盘定理）：
若天元首着 `H8` 后，对全部 35 个 $D_4$ 标准白 2 轨道代表元 `rep ∈ canonicalOrbits35`，
黑方均能在剩余 `rem` ply 内必胜，则从空棋盘出发黑方必在 `rem + 2` ply 内无条件必胜！
（令 `rem = 31` 即对应 `V295` 全球空棋盘 $T^* \le 33$ 归约架构！）
-/
theorem empty_board_win_of_orbits35 {rem : Nat}
    (horbits : ∀ rep ∈ canonicalOrbits35,
      BlackWinsWithin (StoneSet.empty.insert centerH8) (StoneSet.empty.insert rep) true rem) :
    BlackWinsWithin StoneSet.empty StoneSet.empty true (rem + 2) := by
  have hempty5 : hasFive StoneSet.empty = false := by
    simp [hasFive, StoneSet.empty, Line5.hasFiveOn]
  refine BlackWinsWithin.blackMove hempty5 centerH8 rfl rfl ?_
  refine BlackWinsWithin.whiteAll hempty5 ?_
  intro w2 hbw2 _
  have hw2_ne : w2 ≠ centerH8 := by
    intro heq; subst heq; simp [StoneSet.insert_self] at hbw2
  have hcov := List.all_eq_true.mp every_w2_maps_into_orbits35 w2 (List.mem_finRange w2)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov
  rcases hcov with heq | ⟨hrep_mem, ⟨g, _, hg_eq⟩⟩
  · exact absurd heq hw2_ne
  · -- 利用 `g ∈ D4` 将 `(H8, w2)` 精确映到 `(H8, canonicalW2 w2)`
    have hwin_rep := horbits (canonicalW2 w2) hrep_mem
    have hwin_inv := blackWinsWithin_d4 g.inv hwin_rep
    have hact_empty : g.inv.actSet StoneSet.empty = StoneSet.empty := by
      funext p; rfl
    have hb_eq : g.inv.actSet (StoneSet.empty.insert centerH8) = StoneSet.empty.insert centerH8 := by
      rw [D4.actSet_insert, hact_empty, D4.apply_centerH8]
    have hw_eq : g.inv.actSet (StoneSet.empty.insert (canonicalW2 w2)) = StoneSet.empty.insert w2 := by
      rw [D4.actSet_insert, hact_empty, ← hg_eq, D4.inv_apply]
    rwa [hb_eq, hw_eq] at hwin_inv

/--
定理 4（严格无虚招规则下的黑子单调性——增黑不弱）：
设 `b₁ ⊆ b₂` 且 `b₂` 与 `w` 不重叠，且棋盘总子数加上剩余手数不超过 225（`stoneCount b₂ + stoneCount w + rem ≤ 225`）。
若黑方在 `(b₁, w)` 上能在 `rem` ply 内必胜，则黑方在增加额外黑子后的超集局面 `(b₂, w)` 上同样在 `rem` ply 内必胜！
-/
theorem blackWinsWithin_mono_black {b₁ b₂ w : StoneSet} {t : Bool} {rem : Nat}
    (hwin : BlackWinsWithin b₁ w t rem)
    (hsub : b₁.Subset b₂)
    (hdisj : DisjointStones b₂ w)
    (hcap : stoneCount b₂ + stoneCount w + rem ≤ 225) :
    BlackWinsWithin b₂ w t rem := by
  induction hwin generalizing b₂ with
  | blackAlreadyFive hb5 hw5 =>
    exact BlackWinsWithin.blackAlreadyFive (hasFive_mono hsub hb5) hw5
  | @blackMove b w rem hw5 m hbm hwm _ ih =>
    by_cases h5 : hasFive b₂ = true
    · exact BlackWinsWithin.blackAlreadyFive h5 hw5
    · by_cases hm2 : b₂ m = false
      · -- 情况 A：`m` 在超集 `b₂` 中依然为空，直接沿用原招 `m`
        refine BlackWinsWithin.blackMove hw5 m hm2 hwm ?_
        have hcap' : stoneCount (b₂.insert m) + stoneCount w + rem ≤ 225 := by
          have := stoneCount_insert_le b₂ m; omega
        exact ih (StoneSet.subset_insert_mono hsub m) (disjoint_insert_black hdisj hwm) hcap'
      · -- 情况 B：`m` 在超集 `b₂` 中已预先落有黑子！因 `stoneCount b₂ + stoneCount w < 225`，
        -- 黑方任取棋盘上一个空位 `q'` 落子后依然满足 `b.insert m ⊆ b₂ ⊆ b₂.insert q'`！
        have hm_true : b₂ m = true := by cases h : b₂ m <;> simp_all
        have hlt : stoneCount b₂ + stoneCount w < 225 := by omega
        obtain ⟨q', hbq', hwq'⟩ := exists_empty_of_count_lt hlt
        refine BlackWinsWithin.blackMove hw5 q' hbq' hwq' ?_
        have hsub' : (b.insert m).Subset (b₂.insert q') := by
          intro p hp
          by_cases hpm : p = m
          · rw [hpm]; exact StoneSet.subset_insert b₂ q' m hm_true
          · rw [StoneSet.insert_ne b hpm] at hp
            exact StoneSet.subset_insert b₂ q' p (hsub p hp)
        have hcap' : stoneCount (b₂.insert q') + stoneCount w + rem ≤ 225 := by
          have := stoneCount_insert_le b₂ q'; omega
        exact ih hsub' (disjoint_insert_black hdisj hwq') hcap'
  | @whiteAll b w rem hw5 _ ih =>
    refine BlackWinsWithin.whiteAll hw5 ?_
    intro d hbd2 hwd
    have hbd1 : b d = false := by
      cases h : b d
      · rfl
      · exfalso; have := hsub d h; simp [hbd2] at this
    have hcap' : stoneCount b₂ + stoneCount (w.insert d) + rem ≤ 225 := by
      have := stoneCount_insert_le w d; omega
    exact ih d hbd1 hwd hsub (disjoint_insert_white hdisj hbd2) hcap'

/--
定理 5（定理 M9：黑子超集反证剪枝定理）：
若较大黑子集合 `b₂ ⊇ b₁`（与 `w` 不重叠且总子数 + 期限 ≤ 225）已被证明白方在 `rem` ply 内必不败
（`WhiteSurvivesWithin b₂ w t rem`），则较小的原局面 `(b₁, w)` 必然满足白方在 `rem` ply 内必不败！
-/
theorem theorem_M9_superset_refute {b₁ b₂ w : StoneSet} {t : Bool} {rem : Nat}
    (hsub : b₁.Subset b₂)
    (hdisj : DisjointStones b₂ w)
    (hcap : stoneCount b₂ + stoneCount w + rem ≤ 225)
    (href : WhiteSurvivesWithin b₂ w t rem) :
    WhiteSurvivesWithin b₁ w t rem := by
  intro hwin
  exact href (blackWinsWithin_mono_black hwin hsub hdisj hcap)

/-- 定理 6（白方存在量词防守定理）：在白方回合（`rem ≥ 1`），只要黑方尚未五连且存在至少一个合法白着 `d`
    使白方在后续 `rem` ply 内必不败，则当前局面下白方在 `rem + 1` ply 内必不败！ -/
theorem whiteSurvives_of_exists_move {b w : StoneSet} {rem : Nat}
    (hnoB5 : hasFive b = false)
    (d : Coord) (hbd : b d = false) (hwd : w d = false)
    (hsurv : WhiteSurvivesWithin b (w.insert d) true rem) :
    WhiteSurvivesWithin b w false (rem + 1) := by
  intro hwin
  cases hwin with
  | blackAlreadyFive hb5 _ => simp [hnoB5] at hb5
  | whiteAll _ hall => exact hsurv (hall d hbd hwd)

/-- 定理 7（黑方全称遍历反证定理）：在黑方回合（`rem ≥ 1`），若黑方尚未五连，且对黑方全部合法空位落子 `m`，
    白方均在后续 `rem` ply 内必不败，则当前局面下白方在 `rem + 1` ply 内必不败！ -/
theorem whiteSurvives_of_all_black_moves {b w : StoneSet} {rem : Nat}
    (hnoB5 : hasFive b = false)
    (hall : ∀ m : Coord, b m = false → w m = false →
      WhiteSurvivesWithin (b.insert m) w false rem) :
    WhiteSurvivesWithin b w true (rem + 1) := by
  intro hwin
  cases hwin with
  | blackAlreadyFive hb5 _ => simp [hnoB5] at hb5
  | blackMove _ m hbm hwm hnext => exact hall m hbm hwm hnext

/-- 定理 8（零步反证终结定理）：剩余期限为 0 ply 且黑方尚未连五，白方无条件必不败！ -/
theorem whiteSurvives_zero {b w : StoneSet} {t : Bool} (hnoB5 : hasFive b = false) :
    WhiteSurvivesWithin b w t 0 := by
  intro hwin
  cases hwin with
  | blackAlreadyFive hb5 _ => simp [hnoB5] at hb5

/-- 定理 9（白方一步立即成五终结定理）：白方回合，若黑方尚未成五且存在合法空位 `d` 使白方落子即成五，
    则白方在任意期限 `rem + 1` 内均必不败！ -/
theorem whiteSurvives_of_white_immediate_five {b w : StoneSet} {rem : Nat}
    (hnoB5 : hasFive b = false)
    (d : Coord) (hbd : b d = false) (hwd : w d = false)
    (hw5 : hasFive (w.insert d) = true) :
    WhiteSurvivesWithin b w false (rem + 1) :=
  whiteSurvives_of_exists_move hnoB5 d hbd hwd (not_blackWinsWithin_of_whiteFive hw5)

end Gomoku
