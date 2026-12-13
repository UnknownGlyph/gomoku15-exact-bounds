import Gomoku.Board
import Gomoku.Symmetry
import Gomoku.Game

/-!
# 15×15 五子棋显式证明树校验器与零 `sorry` 健全性定理（含定理 M18 与定理 M9）

本模块形式化定义了两类显式博弈证明树与纯函数式校验器：
1. **黑方必胜证明树 `WinCert`**：覆盖 `A5` / `A1` / `AD4` / `A` / `F1` / `F2`（活三双四叉） / `F3`（定理 M18 免疫区剪枝） / `WAll`；
   - 严格证明 **定理 M18 免疫区不变性引理** (`checkWinCert_immune_white`)；
   - 严格证明 **黑方必胜健全性定理** (`checkWinCert_sound`)：`checkWinCert b w t rem cert = true → BlackWinsWithin b w t rem`！
2. **白方必不败反证树 `DefCert`**：覆盖 `zero` / `whiteAlreadyFive` / `whiteWin` / `wMove` / `bAll` / `m9Superset`（定理 M9 黑子超集剪枝）；
   - 严格证明 **白方防守健全性定理** (`checkDefCert_sound`)：`checkDefCert b w t rem cert = true → WhiteSurvivesWithin b w t rem`！
-/

namespace Gomoku

/-- 检索第 `lid` 条标准五连线。 -/
@[inline] def getLine5 (lid : Fin 572) : Line5 :=
  allLines5[lid.val]'(by rw [allLines5_size]; exact lid.isLt)

theorem getLine5_mem (lid : Fin 572) : getLine5 lid ∈ allLines5List := by
  simp [getLine5, allLines5]

/-- 判断线 `l` 上除 `q` 以外其余 4 格均已被 `atk` 占据，且 `l` 不含对手子、`q` 为空（精准一步成五见证）。 -/
@[inline] def isReadyFourAt (atk defn : StoneSet) (l : Line5) (q : Coord) : Bool :=
  l.mem q && isEmptyCell atk defn q && l.hasFiveOn (atk.insert q) && (l.countOn defn == 0)

theorem hasFive_insert_of_isReadyFourAt {atk defn : StoneSet} {lid : Fin 572} {q : Coord}
    (h : isReadyFourAt atk defn (getLine5 lid) q = true) :
    hasFive (atk.insert q) = true := by
  simp only [isReadyFourAt, Bool.and_eq_true] at h
  exact hasFive_of_line_index lid h.1.2

theorem isReadyFourAt_preserved_ne {atk defn : StoneSet} {l : Line5} {q d : Coord}
    (h : isReadyFourAt atk defn l q = true) (hne : d ≠ q) (hnm : l.mem d = false) :
    isReadyFourAt atk (defn.insert d) l q = true := by
  simp only [isReadyFourAt, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨hm, ⟨hbq, hwq⟩⟩, h5⟩, hcd0⟩ := h
  refine ⟨⟨⟨hm, ⟨hbq, ?_⟩⟩, h5⟩, ?_⟩
  · rw [StoneSet.insert_ne defn (Ne.symm hne)]; exact hwq
  · rw [Line5.countOn_insert_not_mem defn l d hnm]; exact hcd0

theorem isReadyFourAt_preserved_not_mem {atk defn : StoneSet} {l : Line5} {q d : Coord}
    (h : isReadyFourAt atk defn l q = true) (hnm : l.mem d = false) :
    isReadyFourAt atk (defn.insert d) l q = true := by
  have hne : d ≠ q := by
    intro heq; subst heq
    simp only [isReadyFourAt, Bool.and_eq_true] at h
    rw [h.1.1.1] at hnm; cases hnm
  exact isReadyFourAt_preserved_ne h hne hnm

/-- 判断石子集 `atk` 在 `l` 上是否构成纯三线（即下一步可反冲四）。 -/
@[inline] def isPureThree (atk defn : StoneSet) (l : Line5) : Bool :=
  l.countOn atk == 3 && l.countOn defn == 0

/-- 棋盘上 `atk` 方是否存在至少一条纯三线（即下一步可反冲四）。 -/
def hasPureThree (atk defn : StoneSet) : Bool :=
  allLines5List.any (fun l => isPureThree atk defn l)

/-- 单个活三双四叉见证：落点 `u` 与两条纯攻三线 `l1, l2` 及其另外两个空端点 `v1 ≠ v2`。
    若白方未落入 `{u, v1, v2}` 且未制造反冲四，则黑方下 `u` 后在 `l1, l2` 上形成以 `v1 ≠ v2` 为空位的双冲四 `AD4`！ -/
structure ForkWitness where
  u  : Coord
  l1 : Fin 572
  l2 : Fin 572
  v1 : Coord
  v2 : Coord
  deriving DecidableEq, Repr

/-- 检查 `ForkWitness` 在局面 `(b, w)` 上是否构成合法黑方双四叉。 -/
def ForkWitness.valid (b w : StoneSet) (fw : ForkWitness) : Bool :=
  isEmptyCell b w fw.u &&
  (fw.v1 != fw.v2) &&
  (fw.u != fw.v1) &&
  (fw.u != fw.v2) &&
  isReadyFourAt (b.insert fw.u) w (getLine5 fw.l1) fw.v1 &&
  isReadyFourAt (b.insert fw.u) w (getLine5 fw.l2) fw.v2

/-- 格点 `d` 是否击中双四叉 `fw`（落在 `l1` 或 `l2` 上，或等于 `u, v1, v2`）。 -/
def ForkWitness.hits (fw : ForkWitness) (d : Coord) : Bool :=
  d == fw.u || d == fw.v1 || d == fw.v2 ||
  (getLine5 fw.l1).mem d || (getLine5 fw.l2).mem d

/-- 在 `ch : List (Coord × α)` 中按坐标 `q` 查找对应子树，并携带严格的 `sizeOf` 递减证明。 -/
def lookupChild {α : Type} [SizeOf α] (ch : List (Coord × α)) (q : Coord) :
    Option { v : α // sizeOf v < sizeOf ch } :=
  match ch with
  | [] => none
  | (k, v) :: rest =>
    if k == q then
      some ⟨v, by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega⟩
    else
      match lookupChild rest q with
      | none => none
      | some ⟨v', hlt⟩ =>
        some ⟨v', by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega⟩

/-- 显式黑方必胜证明树证书类型（直接映射 `V294/V295/V296` 证书规范）。 -/
inductive WinCert where
  /-- 黑方已在 `lid` 上连五（0 ply）。 -/
  | a5 (lid : Fin 572)
  /-- 黑方回合一步落子 `m` 在 `lid` 上立即连五（1 ply）。 -/
  | a1 (m : Coord) (lid : Fin 572)
  /-- 白方回合双冲四/活四终结：白无立即五连，黑有两条纯攻 4 线 `l1, l2` 唯一空位 `e1 ≠ e2`（2 ply）。 -/
  | ad4 (l1 l2 : Fin 572) (e1 e2 : Coord)
  /-- 定理 T10（双向活三/双四叉无阻必杀）：黑落 `m` 后白无纯四/纯三，且黑双四叉族的共同击中集为空（5 ply）。 -/
  | at10 (m : Coord) (forks : List ForkWitness)
  /-- 黑方回合进攻落子 `m` 后进入白方回合子树 `c`。 -/
  | atk (m : Coord) (c : WinCert)
  /-- 白方回合唯一冲四强制防守：黑在 `lid` 上有唯一成五点 `d`，白不堵 `d` 则黑立胜，白堵 `d` 进 `c`。 -/
  | f1 (lid : Fin 572) (d : Coord) (c : WinCert)
  /-- 白方回合活三双四叉剪枝：若白既不击中所有叉、又不走入纯白三反冲四线，则黑下未破叉点成双四胜；否则查 `ch`。 -/
  | f2 (forks : List ForkWitness) (ch : List (Coord × WinCert))
  /-- 白方回合定理 M18 免疫区剪枝节点：非敏感白着复用 `pass` 子树，敏感白着查 `ch`。 -/
  | f3 (pass : WinCert) (ch : List (Coord × WinCert))
  /-- 白方回合全空位显式展开节点。 -/
  | wAll (ch : List (Coord × WinCert))
  deriving Repr

mutual
/-- 检查格点 `q` 是否位于证书 `cert` 的任何进攻落点、胜线或强制关键点支持集中。 -/
def WinCert.usesCell (cert : WinCert) (q : Coord) : Bool :=
  match cert with
  | .a5 lid => (getLine5 lid).mem q
  | .a1 m lid => (q == m) || (getLine5 lid).mem q
  | .ad4 l1 l2 e1 e2 =>
      (q == e1) || (q == e2) || (getLine5 l1).mem q || (getLine5 l2).mem q
  | .at10 m forks =>
      (q == m) || forks.any (fun fw => fw.hits q)
  | .atk m c => (q == m) || c.usesCell q
  | .f1 lid d c => (q == d) || (getLine5 lid).mem q || c.usesCell q
  | .f2 forks ch => forks.any (fun fw => fw.hits q) || usesCellList ch q
  | .f3 pass ch => pass.usesCell q || usesCellList ch q
  | .wAll ch => usesCellList ch q

def usesCellList (ch : List (Coord × WinCert)) (q : Coord) : Bool :=
  match ch with
  | [] => false
  | (k, c) :: rest => (q == k) || c.usesCell q || usesCellList rest q
end

theorem usesCell_of_lookupChild_false {ch : List (Coord × WinCert)} {q d : Coord}
    {v : { c : WinCert // sizeOf c < sizeOf ch }}
    (hfalse : usesCellList ch q = false) (hlook : lookupChild ch d = some v) :
    v.1.usesCell q = false := by
  induction ch with
  | nil => simp [lookupChild] at hlook
  | cons kv rest ih =>
    obtain ⟨k, c'⟩ := kv
    simp only [usesCellList, Bool.or_eq_false_iff] at hfalse
    simp only [lookupChild] at hlook
    by_cases hkd : k = d
    · subst hkd
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      exact hfalse.1.2
    · have hne : (k == d) = false := beq_false_of_ne hkd
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hlook
      cases hrec : lookupChild rest d with
      | none => simp [hrec] at hlook
      | some v' =>
        simp only [hrec, Option.some.injEq] at hlook
        subst hlook
        exact ih hfalse.2 hrec

mutual
/-- 计算证书 `cert` 沿任意分支在指定五连线 `l` 上最多新落入的白子推进度 `Δ(cert, l)`（定理 M18-Exact 精确公式！）。 -/
def WinCert.lineWhiteSteps (cert : WinCert) (l : Line5) : Nat :=
  match cert with
  | .a5 _ => 0
  | .a1 _ _ => 0
  | .ad4 _ _ _ _ => 0
  | .at10 _ _ => 0
  | .atk _ c => c.lineWhiteSteps l
  | .f1 _ d c => (if l.mem d then 1 else 0) + c.lineWhiteSteps l
  | .f2 _ ch => lineWhiteStepsList ch l
  | .f3 pass ch => max (1 + pass.lineWhiteSteps l) (lineWhiteStepsList ch l)
  | .wAll ch => lineWhiteStepsList ch l

def lineWhiteStepsList (ch : List (Coord × WinCert)) (l : Line5) : Nat :=
  match ch with
  | [] => 0
  | (d, c) :: rest =>
      max ((if l.mem d then 1 else 0) + c.lineWhiteSteps l) (lineWhiteStepsList rest l)
end

theorem lineWhiteSteps_le_list {ch : List (Coord × WinCert)} {d : Coord} {l : Line5}
    {v : { c : WinCert // sizeOf c < sizeOf ch }}
    (hlook : lookupChild ch d = some v) :
    (if l.mem d then 1 else 0) + v.1.lineWhiteSteps l ≤ lineWhiteStepsList ch l := by
  induction ch with
  | nil => simp [lookupChild] at hlook
  | cons kv rest ih =>
    obtain ⟨k, c'⟩ := kv
    simp only [lookupChild] at hlook
    simp only [lineWhiteStepsList]
    by_cases hkd : k = d
    · subst hkd
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      exact Nat.le_max_left _ _
    · have hne : (k == d) = false := beq_false_of_ne hkd
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hlook
      cases hrec : lookupChild rest d with
      | none => simp [hrec] at hlook
      | some v' =>
        simp only [hrec, Option.some.injEq] at hlook
        subst hlook
        exact Nat.le_trans (ih hrec) (Nat.le_max_right _ _)

/--
**定理 M18-Exact 精确敏感性判定（与 `v294_bi_m18_auditor.py` 数学上 100% 逐项等价！）**：
在白方局面 `(b, w)`，白着 `d` 对 `pass` 子树是非敏感（免疫）的，当且仅当：
1. `pass.usesCell d = false`（不阻挡 `pass` 树的任何黑方落点或进攻线）；
2. 对全盘包含 `d` 且无黑子的任意五连线 `l`，满足 `l.countOn w + 1 + pass.lineWhiteSteps l < 3`
   （从而在 `pass` 树执行全程中，`d` 所在白线永远达不到纯白 3、纯白 4 或白五连！）。
-/
def isM18Sensitive (b w : StoneSet) (pass : WinCert) (d : Coord) : Bool :=
  pass.usesCell d ||
  allLines5List.any fun l =>
    l.mem d && (l.countOn b == 0) && !(l.countOn w + 1 + pass.lineWhiteSteps l < 3)

/-- 在 `F2` 节点判断白着 `d` 是否可能反冲四（落在某条纯白三线上）。 -/
def isWhiteCounterFourMove (b w : StoneSet) (d : Coord) : Bool :=
  allLines5List.any fun l => l.mem d && isPureThree w b l

/-- 在 `F2` 节点判断白着 `d` 是否必须显式展开（击中全部 `forks` 或属于白方反冲四格）。 -/
def isF2RequiredDefense (b w : StoneSet) (forks : List ForkWitness) (d : Coord) : Bool :=
  forks.all (fun fw => fw.hits d) || isWhiteCounterFourMove b w d

/-- 纯函数式黑方必胜证书校验器 `checkWinCert`。 -/
def checkWinCert (b w : StoneSet) (blackTurn : Bool) (rem : Nat) (cert : WinCert) : Bool :=
  if hasFive w then false
  else
    match cert with
    | .a5 lid =>
        (getLine5 lid).hasFiveOn b
    | .a1 m lid =>
        blackTurn && (rem ≥ 1) && isReadyFourAt b w (getLine5 lid) m
    | .ad4 l1 l2 e1 e2 =>
        (!blackTurn) && (rem ≥ 2) &&
        (!hasPureFour w b) &&
        (e1 != e2) &&
        isReadyFourAt b w (getLine5 l1) e1 &&
        isReadyFourAt b w (getLine5 l2) e2
    | .at10 m forks =>
        match rem with
        | 0 => false
        | 1 => false
        | 2 => false
        | 3 => false
        | 4 => false
        | _ + 5 =>
            let b' := b.insert m
            blackTurn && (!hasPureFour w b) && isEmptyCell b w m &&
            (!hasPureFour w b') && (!hasPureThree w b') &&
            (!forks.isEmpty) &&
            forks.all (ForkWitness.valid b' w) &&
            (List.finRange 225).all fun d =>
              if isEmptyCell b' w d then forks.any (fun fw => !fw.hits d) else true
    | .atk m c =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            blackTurn && isEmptyCell b w m &&
            checkWinCert (b.insert m) w false rem' c
    | .f1 lid d c =>
        match rem with
        | 0 => false
        | 1 => false
        | rem' + 2 =>
            (!blackTurn) && (!hasPureFour w b) &&
            isReadyFourAt b w (getLine5 lid) d &&
            checkWinCert b (w.insert d) true (rem' + 1) c
    | .f2 forks ch =>
        match rem with
        | 0 => false
        | 1 => false
        | 2 => false
        | 3 => false
        | rem' + 4 =>
            (!blackTurn) && (!hasPureFour w b) &&
            (!forks.isEmpty) &&
            forks.all (ForkWitness.valid b w) &&
            (List.finRange 225).all fun d =>
              if isEmptyCell b w d && isF2RequiredDefense b w forks d then
                match lookupChild ch d with
                | some ⟨c, _⟩ => checkWinCert b (w.insert d) true (rem' + 3) c
                | none => false
              else true
    | .f3 pass ch =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            (!blackTurn) && (!hasPureFour w b) &&
            checkWinCert b w true rem' pass &&
            (List.finRange 225).all fun d =>
              if isEmptyCell b w d && isM18Sensitive b w pass d then
                match lookupChild ch d with
                | some ⟨c, _⟩ => checkWinCert b (w.insert d) true rem' c
                | none => false
              else true
    | .wAll ch =>
        match rem with
        | 0 => false
        | rem' + 1 =>
            (!blackTurn) &&
            (List.finRange 225).all fun d =>
              if isEmptyCell b w d then
                match lookupChild ch d with
                | some ⟨c, _⟩ => checkWinCert b (w.insert d) true rem' c
                | none => false
              else true
termination_by sizeOf cert

/-- 辅助引理：若 `w` 在所有经过 `q` 的纯白线上满足 `countOn w l + 1 + k l < 3`，
    则插入白子 `q` 后不会产生白方五连！ -/
theorem hasFive_insert_false_of_safe_white {b w : StoneSet} {q : Coord} {k : Line5 → Nat}
    (hno5 : hasFive w = false)
    (hsafe : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 → l.countOn w + 1 + k l < 3)
    (hbq : b q = false) (hdisj : DisjointStones b w) :
    hasFive (w.insert q) = false := by
  cases h : hasFive (w.insert q)
  · rfl
  · exfalso
    rw [hasFive_iff_exists] at h
    obtain ⟨l, hl, h5⟩ := h
    by_cases hmq : l.mem q = true
    · have hb0 : l.countOn b = 0 := by
        have hall : ∀ p, l.mem p = true → b p = false := by
          intro p hp
          have hw' : (w.insert q) p = true := Line5.hasFiveOn_of_mem h5 hp
          by_cases hpq : p = q
          · subst hpq; exact hbq
          · rw [StoneSet.insert_ne w hpq] at hw'
            cases hbp : b p
            · rfl
            · exfalso; exact hdisj p ⟨hbp, hw'⟩
        have m0 : l.mem l.c0 = true := by simp [Line5.mem]
        have m1 : l.mem l.c1 = true := by simp [Line5.mem]
        have m2 : l.mem l.c2 = true := by simp [Line5.mem]
        have m3 : l.mem l.c3 = true := by simp [Line5.mem]
        have m4 : l.mem l.c4 = true := by simp [Line5.mem]
        simp [Line5.countOn, hall l.c0 m0, hall l.c1 m1, hall l.c2 m2, hall l.c3 m3, hall l.c4 m4]
      have hs := hsafe l hl hmq hb0
      have hc5 : l.countOn (w.insert q) = 5 := (Line5.countOn_eq_five_iff _ _).mpr h5
      have hle := Line5.countOn_insert_le_all hl (s := w) q
      omega
    · have hmqf : l.mem q = false := by cases hm : l.mem q <;> simp_all
      have hc5 : l.countOn (w.insert q) = 5 := (Line5.countOn_eq_five_iff _ _).mpr h5
      rw [Line5.countOn_insert_not_mem w l q hmqf] at hc5
      have h5old : l.hasFiveOn w = true := (Line5.countOn_eq_five_iff _ _).mp hc5
      have hhas : hasFive w = true := (hasFive_iff_exists w).mpr ⟨l, hl, h5old⟩
      simp [hno5] at hhas

theorem hasPureFour_insert_false_of_safe_white {b w : StoneSet} {q : Coord} {k : Line5 → Nat}
    (hno4 : hasPureFour w b = false)
    (hsafe : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 → l.countOn w + 1 + k l < 3) :
    hasPureFour (w.insert q) b = false := by
  cases h : hasPureFour (w.insert q) b
  · rfl
  · exfalso
    simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨l, hl, ⟨hc4, hb0⟩⟩ := h
    by_cases hmq : l.mem q = true
    · have hs := hsafe l hl hmq hb0
      have hle := Line5.countOn_insert_le_all hl (s := w) q
      omega
    · have hmqf : l.mem q = false := by cases hm : l.mem q <;> simp_all
      rw [Line5.countOn_insert_not_mem w l q hmqf] at hc4
      have h4old : hasPureFour w b = true := by
        simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq]
        exact ⟨l, hl, ⟨hc4, hb0⟩⟩
      simp [hno4] at h4old

theorem hasPureThree_insert_false_of_safe_white {b w : StoneSet} {q : Coord} {k : Line5 → Nat}
    (hno3 : hasPureThree w b = false)
    (hsafe : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 → l.countOn w + 1 + k l < 3) :
    hasPureThree (w.insert q) b = false := by
  cases h : hasPureThree (w.insert q) b
  · rfl
  · exfalso
    simp only [hasPureThree, List.any_eq_true, isPureThree, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨l, hl, ⟨hc3, hb0⟩⟩ := h
    by_cases hmq : l.mem q = true
    · have hs := hsafe l hl hmq hb0
      have hle := Line5.countOn_insert_le_all hl (s := w) q
      omega
    · have hmqf : l.mem q = false := by cases hm : l.mem q <;> simp_all
      rw [Line5.countOn_insert_not_mem w l q hmqf] at hc3
      have h3old : hasPureThree w b = true := by
        simp only [hasPureThree, List.any_eq_true, isPureThree, Bool.and_eq_true, beq_iff_eq]
        exact ⟨l, hl, ⟨hc3, hb0⟩⟩
      simp [hno3] at h3old

theorem isWhiteCounterFourMove_preserved_of_safe_white {b w : StoneSet} {q d : Coord} {k : Line5 → Nat}
    (hsafe : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 → l.countOn w + 1 + k l < 3)
    (h : isWhiteCounterFourMove b (w.insert q) d = true) :
    isWhiteCounterFourMove b w d = true := by
  simp only [isWhiteCounterFourMove, List.any_eq_true, isPureThree, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨l, hl, ⟨hmd, ⟨hc3, hb0⟩⟩⟩ := h
  refine ⟨l, hl, ⟨hmd, ?_, hb0⟩⟩
  by_cases hmq : l.mem q = true
  · exfalso
    have hs := hsafe l hl hmq hb0
    have hle := Line5.countOn_insert_le_all hl (s := w) q
    omega
  · have hmqf : l.mem q = false := by cases hm : l.mem q <;> simp_all
    rwa [Line5.countOn_insert_not_mem w l q hmqf] at hc3

/-- 关键精确推进引理：在五连线 `l` 上，插入白子 `d` 至多使 `countOn w l` 增加 `if l.mem d then 1 else 0`！ -/
theorem Line5.countOn_insert_exact_le {s : StoneSet} {l : Line5} (hl : l ∈ allLines5List) (d : Coord) :
    l.countOn (s.insert d) ≤ l.countOn s + (if l.mem d then 1 else 0) := by
  cases hmd : l.mem d
  · simp [Line5.countOn_insert_not_mem s l d hmd]
  · simp [Line5.countOn_insert_le_all hl d]

/-- 引理：若 `countOn (s.insert m) l = 0`，则原石子集在 `l` 上的计数必为 `0`。 -/
theorem countOn_insert_zero_imp {s : StoneSet} {l : Line5} {m : Coord}
    (h : l.countOn (s.insert m) = 0) : l.countOn s = 0 := by
  have hzero : ∀ p, (s.insert m) p = false → s p = false := by
    intro p hp
    by_cases hpm : p = m
    · subst hpm; simp [StoneSet.insert_self] at hp
    · rwa [StoneSet.insert_ne s hpm] at hp
  simp only [Line5.countOn] at h ⊢
  have h0 : (s.insert m) l.c0 = false := by cases hc : (s.insert m) l.c0 <;> simp_all
  have h1 : (s.insert m) l.c1 = false := by cases hc : (s.insert m) l.c1 <;> simp_all
  have h2 : (s.insert m) l.c2 = false := by cases hc : (s.insert m) l.c2 <;> simp_all
  have h3 : (s.insert m) l.c3 = false := by cases hc : (s.insert m) l.c3 <;> simp_all
  have h4 : (s.insert m) l.c4 = false := by cases hc : (s.insert m) l.c4 <;> simp_all
  simp [hzero l.c0 h0, hzero l.c1 h1, hzero l.c2 h2, hzero l.c3 h3, hzero l.c4 h4]

/--
**定理 M18 核心不变性引理（零 `sorry` 形式化证明！）**：
若证书 `cert` 在合法局面 `(b, w)` 上通过 `checkWinCert`，且额外白子 `q` 满足：
1. `q` 为空且 `cert.usesCell q = false`（不碰 `cert` 的任何进攻落点、胜线与分支格）；
2. 对所有含 `q` 的纯白线 `l`，满足 `l.countOn w + 1 + cert.maxWhiteSteps < 3`；
则将白子 `q` 加入棋盘后，**同一棵证书 `cert` 在新局面 `(b, w.insert q)` 上依然 100% 通过 `checkWinCert`！**
-/
theorem checkWinCert_immune_white : (cert : WinCert) →
    (b w : StoneSet) → (t : Bool) → (rem : Nat) → (q : Coord) →
    DisjointStones b w →
    isEmptyCell b w q = true →
    cert.usesCell q = false →
    (∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 →
      l.countOn w + 1 + cert.lineWhiteSteps l < 3) →
    checkWinCert b w t rem cert = true →
    checkWinCert b (w.insert q) t rem cert = true
  | .a5 lid, b, w, t, rem, q, hdisj, hemp, _, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      simpa [hw5'] using hchk
    · simp [hw5] at hchk
  | .a1 m lid, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      simp only [Bool.and_eq_true] at hchk ⊢
      exact ⟨hchk.1, isReadyFourAt_preserved_not_mem hchk.2 huse.2⟩
    · simp [hw5] at hchk
  | .ad4 l1 l2 e1 e2, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk ⊢
      obtain ⟨⟨⟨⟨⟨ht, hr⟩, hno4⟩, hne⟩, hr1⟩, hr2⟩ := hchk
      exact ⟨⟨⟨⟨⟨ht, hr⟩, hasPureFour_insert_false_of_safe_white hno4 hsafe⟩, hne⟩,
              isReadyFourAt_preserved_not_mem hr1 huse.1.2⟩,
              isReadyFourAt_preserved_not_mem hr2 huse.2⟩
    · simp [hw5] at hchk
  | .at10 m forks, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false] at huse
    obtain ⟨hneqm, huse_f⟩ := huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      match rem with
      | 0 => simp at hchk
      | 1 => simp at hchk
      | 2 => simp at hchk
      | 3 => simp at hchk
      | 4 => simp at hchk
      | _ + 5 =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk ⊢
        obtain ⟨⟨⟨⟨⟨⟨⟨ht, hno4⟩, hm_emp⟩, hno4'⟩, hno3'⟩, hne_f⟩, hval_f⟩, hall_d⟩ := hchk
        have hsafe_bm : ∀ l ∈ allLines5List, l.mem q = true → l.countOn (b.insert m) = 0 →
            l.countOn w + 1 + (WinCert.at10 m forks).lineWhiteSteps l < 3 := by
          intro l hl hmq hb0
          exact hsafe l hl hmq (countOn_insert_zero_imp hb0)
        simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hm_emp
        have hm_emp' : isEmptyCell b (w.insert q) m = true := by
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨hm_emp.1, by rw [StoneSet.insert_ne w (Ne.symm hneqm)]; exact hm_emp.2⟩
        have hval_f' : forks.all (ForkWitness.valid (b.insert m) (w.insert q)) = true := by
          rw [List.all_eq_true] at hval_f ⊢
          intro fw hfw
          have hv := hval_f fw hfw
          have hnh : fw.hits q = false := by
            have := huse_f fw hfw
            cases hh : fw.hits q <;> simp_all
          simp only [ForkWitness.hits, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnh
          simp only [ForkWitness.valid, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hv ⊢
          obtain ⟨⟨⟨⟨⟨⟨hbu, hwu⟩, hv12⟩, huv1⟩, huv2⟩, hr1⟩, hr2⟩ := hv
          exact ⟨⟨⟨⟨⟨⟨hbu, by rw [StoneSet.insert_ne w (Ne.symm hnh.1.1.1.1)]; exact hwu⟩,
                    hv12⟩, huv1⟩, huv2⟩,
                  isReadyFourAt_preserved_not_mem hr1 hnh.1.2⟩,
                  isReadyFourAt_preserved_not_mem hr2 hnh.2⟩
        refine ⟨⟨⟨⟨⟨⟨⟨ht, hasPureFour_insert_false_of_safe_white hno4 hsafe⟩, hm_emp'⟩,
                   hasPureFour_insert_false_of_safe_white hno4' hsafe_bm⟩,
                  hasPureThree_insert_false_of_safe_white hno3' hsafe_bm⟩,
                 hne_f⟩, hval_f'⟩, ?_⟩
        rw [List.all_eq_true] at hall_d ⊢
        intro d hd_mem
        by_cases hempd : isEmptyCell (b.insert m) (w.insert q) d = true
        · simp only [hempd, ↓reduceIte]
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hempd
          obtain ⟨hbd', hwd'⟩ := hempd
          have hdq : d ≠ q := by
            intro heq; subst heq; simp [StoneSet.insert_self] at hwd'
          have hwd : w d = false := by rwa [StoneSet.insert_ne w hdq] at hwd'
          have horig := hall_d d hd_mem
          have hemp0 : isEmptyCell (b.insert m) w d = true := by simp [isEmptyCell, hbd', hwd]
          simp only [hemp0, ↓reduceIte] at horig
          exact horig
        · simp [hempd]
    · simp [hw5] at hchk
  | .atk m c, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      cases rem with
      | zero => simp at hchk
      | succ rem' =>
        simp only [Bool.and_eq_true] at hchk ⊢
        obtain ⟨⟨ht, hm_emp⟩, hsub⟩ := hchk
        simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hm_emp
        have hm_emp' : isEmptyCell b (w.insert q) m = true := by
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨hm_emp.1, by rw [StoneSet.insert_ne w (Ne.symm huse.1)]; exact hm_emp.2⟩
        refine ⟨⟨ht, hm_emp'⟩, ?_⟩
        have hemp_bm : isEmptyCell (b.insert m) w q = true := by
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨by rw [StoneSet.insert_ne b huse.1]; exact hemp.1, hemp.2⟩
        have hsafe' : ∀ l ∈ allLines5List, l.mem q = true → l.countOn (b.insert m) = 0 →
            l.countOn w + 1 + c.lineWhiteSteps l < 3 := by
          intro l hl hmq hb0
          have hb0' := countOn_insert_zero_imp hb0
          simpa [WinCert.lineWhiteSteps] using hsafe l hl hmq hb0'
        exact checkWinCert_immune_white c (b.insert m) w false rem' q
          (disjoint_insert_black hdisj hm_emp.2) hemp_bm huse.2 hsafe' hsub
    · simp [hw5] at hchk
  | .f1 lid d c, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      match rem with
      | 0 => simp at hchk
      | 1 => simp at hchk
      | rem' + 2 =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk ⊢
        obtain ⟨⟨⟨ht, hno4⟩, hr⟩, hsub⟩ := hchk
        have hr_emp : b d = false ∧ w d = false := by
          simp only [isReadyFourAt, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hr
          exact hr.1.1.2
        refine ⟨⟨⟨ht, hasPureFour_insert_false_of_safe_white hno4 hsafe⟩,
                isReadyFourAt_preserved_not_mem hr huse.1.2⟩, ?_⟩
        rw [StoneSet.insert_comm w q d]
        have hemp_wd : isEmptyCell b (w.insert d) q = true := by
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨hemp.1, by rw [StoneSet.insert_ne w huse.1.1]; exact hemp.2⟩
        have hsafe' : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 →
            l.countOn (w.insert d) + 1 + c.lineWhiteSteps l < 3 := by
          intro l hl hmq hb0
          have hs := hsafe l hl hmq hb0
          have hle := Line5.countOn_insert_exact_le hl (s := w) d
          simp only [WinCert.lineWhiteSteps] at hs
          omega
        exact checkWinCert_immune_white c b (w.insert d) true (rem' + 1) q
          (disjoint_insert_white hdisj hr_emp.1) hemp_wd huse.2 hsafe' hsub
    · simp [hw5] at hchk
  | .f2 forks ch, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell, Bool.or_eq_false_iff, List.any_eq_false] at huse
    obtain ⟨huse_f, huse_ch⟩ := huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      match rem with
      | 0 => simp at hchk
      | 1 => simp at hchk
      | 2 => simp at hchk
      | 3 => simp at hchk
      | rem' + 4 =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk ⊢
        obtain ⟨⟨⟨⟨ht, hno4⟩, hne_f⟩, hvalid_f⟩, hall_d⟩ := hchk
        have hvalid_f' : forks.all (ForkWitness.valid b (w.insert q)) = true := by
          rw [List.all_eq_true] at hvalid_f ⊢
          intro fw hfw
          have hv := hvalid_f fw hfw
          have hnh : fw.hits q = false := by
            have := huse_f fw hfw
            cases hh : fw.hits q <;> simp_all
          simp only [ForkWitness.hits, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnh
          simp only [ForkWitness.valid, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hv ⊢
          obtain ⟨⟨⟨⟨⟨⟨hbu, hwu⟩, hv12⟩, huv1⟩, huv2⟩, hr1⟩, hr2⟩ := hv
          exact ⟨⟨⟨⟨⟨⟨hbu, by rw [StoneSet.insert_ne w (Ne.symm hnh.1.1.1.1)]; exact hwu⟩,
                    hv12⟩, huv1⟩, huv2⟩,
                  isReadyFourAt_preserved_not_mem hr1 hnh.1.2⟩,
                  isReadyFourAt_preserved_not_mem hr2 hnh.2⟩
        refine ⟨⟨⟨⟨ht, hasPureFour_insert_false_of_safe_white hno4 hsafe⟩, hne_f⟩, hvalid_f'⟩, ?_⟩
        rw [List.all_eq_true] at hall_d ⊢
        intro d hd_mem
        by_cases hcond : isEmptyCell b (w.insert q) d = true ∧ isF2RequiredDefense b (w.insert q) forks d = true
        · simp only [hcond, and_self, ↓reduceIte]
          obtain ⟨hemp_d', hreq'⟩ := hcond
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp_d'
          obtain ⟨hbd, hwd'⟩ := hemp_d'
          have hdq : d ≠ q := by
            intro heq; subst heq; simp [StoneSet.insert_self] at hwd'
          have hwd : w d = false := by rwa [StoneSet.insert_ne w hdq] at hwd'
          have hreq : isF2RequiredDefense b w forks d = true := by
            simp only [isF2RequiredDefense, Bool.or_eq_true] at hreq' ⊢
            rcases hreq' with hh | hc4
            · exact Or.inl hh
            · exact Or.inr (isWhiteCounterFourMove_preserved_of_safe_white hsafe hc4)
          have horig := hall_d d hd_mem
          have hcond_orig : isEmptyCell b w d = true ∧ isF2RequiredDefense b w forks d = true :=
            ⟨by simp [isEmptyCell, hbd, hwd], hreq⟩
          simp only [hcond_orig, and_self, ↓reduceIte] at horig
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at horig
          | some v =>
            obtain ⟨c, hlt⟩ := v
            simp only [hlook] at horig ⊢
            have hnot_use_c := usesCell_of_lookupChild_false huse_ch hlook
            rw [StoneSet.insert_comm w q d]
            have hemp_wd : isEmptyCell b (w.insert d) q = true := by
              simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨hemp.1, by rw [StoneSet.insert_ne w (Ne.symm hdq)]; exact hemp.2⟩
            have hsafe' : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 →
                l.countOn (w.insert d) + 1 + c.lineWhiteSteps l < 3 := by
              intro l hl hmq hb0
              have hs := hsafe l hl hmq hb0
              have hle := Line5.countOn_insert_exact_le hl (s := w) d
              have hstep : (if l.mem d then 1 else 0) + c.lineWhiteSteps l ≤ (WinCert.f2 forks ch).lineWhiteSteps l := by
                simp only [WinCert.lineWhiteSteps]
                exact lineWhiteSteps_le_list hlook
              omega
            exact checkWinCert_immune_white c b (w.insert d) true (rem' + 3) q
              (disjoint_insert_white hdisj hbd) hemp_wd hnot_use_c hsafe' horig
        · simp only [hcond, ↓reduceIte]
    · simp [hw5] at hchk
  | .f3 pass ch, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell, Bool.or_eq_false_iff] at huse
    obtain ⟨huse_p, huse_ch⟩ := huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      cases rem with
      | zero => simp at hchk
      | succ rem' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk ⊢
        obtain ⟨⟨⟨ht, hno4⟩, hpass⟩, hall_d⟩ := hchk
        have hsafe_p : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 →
            l.countOn w + 1 + pass.lineWhiteSteps l < 3 := by
          intro l hl hmq hb0
          have hs := hsafe l hl hmq hb0
          simp only [WinCert.lineWhiteSteps] at hs
          omega
        have hpass' := checkWinCert_immune_white pass b w true rem' q hdisj
          (by simp [isEmptyCell, hemp.1, hemp.2]) huse_p hsafe_p hpass
        refine ⟨⟨⟨ht, hasPureFour_insert_false_of_safe_white hno4 hsafe⟩, hpass'⟩, ?_⟩
        rw [List.all_eq_true] at hall_d ⊢
        intro d hd_mem
        by_cases hcond : isEmptyCell b (w.insert q) d = true ∧ isM18Sensitive b (w.insert q) pass d = true
        · simp only [hcond, and_self, ↓reduceIte]
          obtain ⟨hemp_d', hsens'⟩ := hcond
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp_d'
          obtain ⟨hbd, hwd'⟩ := hemp_d'
          have hdq : d ≠ q := by
            intro heq; subst heq; simp [StoneSet.insert_self] at hwd'
          have hwd : w d = false := by rwa [StoneSet.insert_ne w hdq] at hwd'
          have hsens : isM18Sensitive b w pass d = true := by
            simp only [isM18Sensitive, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
              beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hsens' ⊢
            rcases hsens' with hu | ⟨l, hl, ⟨⟨hmd, hb0⟩, hge⟩⟩
            · exact Or.inl hu
            · refine Or.inr ⟨l, hl, ⟨⟨hmd, hb0⟩, ?_⟩⟩
              by_cases hmq : l.mem q = true
              · exfalso
                have hs := hsafe l hl hmq hb0
                have hle := Line5.countOn_insert_le_all hl (s := w) q
                simp only [WinCert.lineWhiteSteps] at hs
                omega
              · have hmqf : l.mem q = false := by cases hm : l.mem q <;> simp_all
                rwa [Line5.countOn_insert_not_mem w l q hmqf] at hge
          have horig := hall_d d hd_mem
          have hcond_orig : isEmptyCell b w d = true ∧ isM18Sensitive b w pass d = true :=
            ⟨by simp [isEmptyCell, hbd, hwd], hsens⟩
          simp only [hcond_orig, and_self, ↓reduceIte] at horig
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at horig
          | some v =>
            obtain ⟨c, hlt⟩ := v
            simp only [hlook] at horig ⊢
            have hnot_use_c := usesCell_of_lookupChild_false huse_ch hlook
            rw [StoneSet.insert_comm w q d]
            have hemp_wd : isEmptyCell b (w.insert d) q = true := by
              simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨hemp.1, by rw [StoneSet.insert_ne w (Ne.symm hdq)]; exact hemp.2⟩
            have hsafe' : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 →
                l.countOn (w.insert d) + 1 + c.lineWhiteSteps l < 3 := by
              intro l hl hmq hb0
              have hs := hsafe l hl hmq hb0
              have hle := Line5.countOn_insert_exact_le hl (s := w) d
              have hstep : (if l.mem d then 1 else 0) + c.lineWhiteSteps l ≤ lineWhiteStepsList ch l :=
                lineWhiteSteps_le_list hlook
              simp only [WinCert.lineWhiteSteps] at hs
              omega
            exact checkWinCert_immune_white c b (w.insert d) true rem' q
              (disjoint_insert_white hdisj hbd) hemp_wd hnot_use_c hsafe' horig
        · simp only [hcond, ↓reduceIte]
    · simp [hw5] at hchk
  | .wAll ch, b, w, t, rem, q, hdisj, hemp, huse, hsafe, hchk => by
    simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hemp
    simp only [WinCert.usesCell] at huse
    unfold checkWinCert at hchk ⊢
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      have hw5' := hasFive_insert_false_of_safe_white hw5 hsafe hemp.1 hdisj
      rw [hw5']; simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      cases rem with
      | zero => simp at hchk
      | succ rem' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk ⊢
        obtain ⟨ht, hall_d⟩ := hchk
        refine ⟨ht, ?_⟩
        rw [List.all_eq_true] at hall_d ⊢
        intro d hd_mem
        by_cases hempd : isEmptyCell b (w.insert q) d = true
        · simp [hempd]
          simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hempd
          obtain ⟨hbd, hwd'⟩ := hempd
          have hdq : d ≠ q := by
            intro heq; subst heq; simp [StoneSet.insert_self] at hwd'
          have hwd : w d = false := by rwa [StoneSet.insert_ne w hdq] at hwd'
          have horig := hall_d d hd_mem
          have hempd0 : isEmptyCell b w d = true := by simp [isEmptyCell, hbd, hwd]
          simp only [hempd0, ↓reduceIte] at horig
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at horig
          | some v =>
            obtain ⟨c, hlt⟩ := v
            simp only [hlook] at horig ⊢
            have hnot_use_c := usesCell_of_lookupChild_false huse hlook
            rw [StoneSet.insert_comm w q d]
            have hemp_wd : isEmptyCell b (w.insert d) q = true := by
              simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨hemp.1, by rw [StoneSet.insert_ne w (Ne.symm hdq)]; exact hemp.2⟩
            have hsafe' : ∀ l ∈ allLines5List, l.mem q = true → l.countOn b = 0 →
                l.countOn (w.insert d) + 1 + c.lineWhiteSteps l < 3 := by
              intro l hl hmq hb0
              have hs := hsafe l hl hmq hb0
              have hle := Line5.countOn_insert_exact_le hl (s := w) d
              have hstep : (if l.mem d then 1 else 0) + c.lineWhiteSteps l ≤ (WinCert.wAll ch).lineWhiteSteps l := by
                simp only [WinCert.lineWhiteSteps]
                exact lineWhiteSteps_le_list hlook
              omega
            exact checkWinCert_immune_white c b (w.insert d) true rem' q
              (disjoint_insert_white hdisj hbd) hemp_wd hnot_use_c hsafe' horig
        · simp [hempd]
    · simp [hw5] at hchk
termination_by cert => sizeOf cert

/-- 辅助引理：双冲四 `AD4` 终结节点直接蕴含黑方 2 ply 内必胜！ -/
theorem blackWinsWithin_of_ad4 {b w : StoneSet} {rem : Nat}
    (hdisj : DisjointStones b w)
    (hno5 : hasFive w = false) (hno4 : hasPureFour w b = false)
    {l1 l2 : Fin 572} {e1 e2 : Coord}
    (hne : e1 ≠ e2)
    (hr1 : isReadyFourAt b w (getLine5 l1) e1 = true)
    (hr2 : isReadyFourAt b w (getLine5 l2) e2 = true) :
    BlackWinsWithin b w false (rem + 2) := by
  refine BlackWinsWithin.whiteAll hno5 ?_
  intro d hbd hwd
  have hno5' : hasFive (w.insert d) = false :=
    hasFive_insert_false_of_no_pure_four hdisj hno5 hno4 hbd
  by_cases hde1 : d = e1
  · have hde2 : d ≠ e2 := fun h => hne (hde1.symm.trans h)
    simp only [isReadyFourAt, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hr2
    refine BlackWinsWithin.blackMove hno5' e2 hr2.1.1.2.1
      (by rw [StoneSet.insert_ne w (Ne.symm hde2)]; exact hr2.1.1.2.2) ?_
    exact BlackWinsWithin.blackAlreadyFive (hasFive_of_line_index l2 hr2.1.2) hno5'
  · simp only [isReadyFourAt, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hr1
    refine BlackWinsWithin.blackMove hno5' e1 hr1.1.1.2.1
      (by rw [StoneSet.insert_ne w (Ne.symm hde1)]; exact hr1.1.1.2.2) ?_
    exact BlackWinsWithin.blackAlreadyFive (hasFive_of_line_index l1 hr1.1.2) hno5'

/--
**核心主定理：黑方必胜证明树校验器健全性定理（零 `sorry`！）**
对任意合法不重叠棋盘 `(b, w)`，只要显式证书 `cert` 通过 `checkWinCert b w t rem cert = true`，
则在严格 15×15 无禁手五子棋博弈语义下，黑方必在至多 `rem` ply 内无条件必胜！
-/
theorem checkWinCert_sound : (cert : WinCert) →
    (b w : StoneSet) → (t : Bool) → (rem : Nat) →
    DisjointStones b w →
    checkWinCert b w t rem cert = true →
    BlackWinsWithin b w t rem
  | .a5 lid, b, w, t, rem, _, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      exact BlackWinsWithin.blackAlreadyFive (hasFive_of_line_index lid hchk) hw5
    · simp [hw5] at hchk
  | .a1 m lid, b, w, t, rem, _, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨rfl, hrem⟩, hr⟩ := hchk
      cases rem with
      | zero => omega
      | succ rem' =>
        simp only [isReadyFourAt, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hr
        refine BlackWinsWithin.blackMove hw5 m hr.1.1.2.1 hr.1.1.2.2 ?_
        exact BlackWinsWithin.blackAlreadyFive (hasFive_of_line_index lid hr.1.2) hw5
    · simp [hw5] at hchk
  | .ad4 l1 l2 e1 e2, b, w, t, rem, hdisj, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, bne_iff_ne] at hchk
      obtain ⟨⟨⟨⟨⟨ht, hrem⟩, hno4⟩, hne⟩, hr1⟩, hr2⟩ := hchk
      subst ht
      match rem with
      | 0 => omega
      | 1 => omega
      | rem' + 2 =>
        exact blackWinsWithin_of_ad4 hdisj hw5 hno4 hne hr1 hr2
    · simp [hw5] at hchk
  | .at10 m forks, b, w, t, rem, hdisj, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      match rem with
      | 0 => simp at hchk
      | 1 => simp at hchk
      | 2 => simp at hchk
      | 3 => simp at hchk
      | 4 => simp at hchk
      | rem' + 5 =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨rfl, _⟩, hm_emp⟩, hno4'⟩, hno3'⟩, _⟩, hval_f⟩, hall_d⟩ := hchk
        simp only [isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hm_emp
        have hdisj_bm : DisjointStones (b.insert m) w := disjoint_insert_black hdisj hm_emp.2
        refine BlackWinsWithin.blackMove hw5 m hm_emp.1 hm_emp.2 ?_
        refine BlackWinsWithin.whiteAll hw5 ?_
        intro d hbd' hwd
        have hd_chk := List.all_eq_true.mp hall_d d (List.mem_finRange d)
        have hemp_d : isEmptyCell (b.insert m) w d = true := by simp [isEmptyCell, hbd', hwd]
        simp only [hemp_d, ↓reduceIte, List.any_eq_true, Bool.not_eq_true'] at hd_chk
        obtain ⟨fw, hfw_mem, hfw_nh⟩ := hd_chk
        have hfw_val := List.all_eq_true.mp hval_f fw hfw_mem
        simp only [ForkWitness.hits, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfw_nh
        simp only [ForkWitness.valid, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true',
          bne_iff_ne] at hfw_val
        obtain ⟨⟨⟨⟨⟨⟨hbu, hwu⟩, hv12⟩, _⟩, _⟩, hr1⟩, hr2⟩ := hfw_val
        have hno5' : hasFive (w.insert d) = false :=
          hasFive_insert_false_of_no_pure_four hdisj_bm hw5 hno4' hbd'
        have hw_du : (w.insert d) fw.u = false := by
          rw [StoneSet.insert_ne w (Ne.symm hfw_nh.1.1.1.1)]; exact hwu
        refine BlackWinsWithin.blackMove hno5' fw.u hbu hw_du ?_
        -- 证明白方落子 `d` 后在 `((b.insert m).insert fw.u, w.insert d)` 中无纯四线（因原无纯四亦无纯三！）
        have hno4_after : hasPureFour (w.insert d) ((b.insert m).insert fw.u) = false := by
          cases h4 : hasPureFour (w.insert d) ((b.insert m).insert fw.u)
          · rfl
          · exfalso
            simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq] at h4
            obtain ⟨l, hl, ⟨hc4, hb0⟩⟩ := h4
            have hb0_old := countOn_insert_zero_imp hb0
            by_cases hmd : l.mem d = true
            · have hle := Line5.countOn_insert_le_all hl (s := w) d
              have hne4 : l.countOn w ≠ 4 := by
                intro heq4
                have hp4 : hasPureFour w (b.insert m) = true := by
                  simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq]
                  exact ⟨l, hl, ⟨heq4, hb0_old⟩⟩
                simp [hno4'] at hp4
              have hne5 : l.countOn w ≠ 5 := by
                intro heq5
                have h5w : hasFive w = true :=
                  (hasFive_iff_exists w).mpr ⟨l, hl, (Line5.countOn_eq_five_iff w l).mp heq5⟩
                simp [hw5] at h5w
              have hle5 : l.countOn w ≤ 5 := by
                simp only [Line5.countOn]
                cases w l.c0 <;> cases w l.c1 <;> cases w l.c2 <;> cases w l.c3 <;> cases w l.c4 <;> simp
              have heq3 : l.countOn w = 3 := by omega
              have hp3 : hasPureThree w (b.insert m) = true := by
                simp only [hasPureThree, List.any_eq_true, isPureThree, Bool.and_eq_true, beq_iff_eq]
                exact ⟨l, hl, ⟨heq3, hb0_old⟩⟩
              simp [hno3'] at hp3
            · have hmdf : l.mem d = false := by cases hm : l.mem d <;> simp_all
              rw [Line5.countOn_insert_not_mem w l d hmdf] at hc4
              have hp4 : hasPureFour w (b.insert m) = true := by
                simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq]
                exact ⟨l, hl, ⟨hc4, hb0_old⟩⟩
              simp [hno4'] at hp4
        exact blackWinsWithin_of_ad4
          (disjoint_insert_black (disjoint_insert_white hdisj_bm hbd') hw_du)
          hno5' hno4_after hv12
          (isReadyFourAt_preserved_not_mem hr1 hfw_nh.1.2)
          (isReadyFourAt_preserved_not_mem hr2 hfw_nh.2)
    · simp [hw5] at hchk
  | .atk m c, b, w, t, rem, hdisj, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases rem with
      | zero => simp at hchk
      | succ rem' =>
        simp only [Bool.and_eq_true, isEmptyCell, Bool.not_eq_true'] at hchk
        obtain ⟨⟨rfl, ⟨hbm, hwm⟩⟩, hsub⟩ := hchk
        exact BlackWinsWithin.blackMove hw5 m hbm hwm
          (checkWinCert_sound c (b.insert m) w false rem' (disjoint_insert_black hdisj hwm) hsub)
    · simp [hw5] at hchk
  | .f1 lid d c, b, w, t, rem, hdisj, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      match rem with
      | 0 => simp at hchk
      | 1 => simp at hchk
      | rem' + 2 =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨ht, hno4⟩, hr⟩, hsub⟩ := hchk
        subst ht
        refine BlackWinsWithin.whiteAll hw5 ?_
        intro d' hbd' hwd'
        by_cases hdd' : d' = d
        · subst hdd'
          exact checkWinCert_sound c b (w.insert d') true (rem' + 1)
            (disjoint_insert_white hdisj hbd') hsub
        · have hno5' : hasFive (w.insert d') = false :=
            hasFive_insert_false_of_no_pure_four hdisj hw5 hno4 hbd'
          simp only [isReadyFourAt, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true'] at hr
          refine BlackWinsWithin.blackMove hno5' d hr.1.1.2.1
            (by rw [StoneSet.insert_ne w (Ne.symm hdd')]; exact hr.1.1.2.2) ?_
          exact BlackWinsWithin.blackAlreadyFive (hasFive_of_line_index lid hr.1.2) hno5'
    · simp [hw5] at hchk
  | .f2 forks ch, b, w, t, rem, hdisj, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      match rem with
      | 0 => simp at hchk
      | 1 => simp at hchk
      | 2 => simp at hchk
      | 3 => simp at hchk
      | rem' + 4 =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨ht, hno4⟩, hne_f⟩, hvalid_f⟩, hall_d⟩ := hchk
        subst ht
        refine BlackWinsWithin.whiteAll hw5 ?_
        intro d hbd hwd
        by_cases hreq : isF2RequiredDefense b w forks d = true
        · have hd_chk := List.all_eq_true.mp hall_d d (List.mem_finRange d)
          have hcond : isEmptyCell b w d = true ∧ isF2RequiredDefense b w forks d = true :=
            ⟨by simp [isEmptyCell, hbd, hwd], hreq⟩
          simp only [hcond, and_self, ↓reduceIte] at hd_chk
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at hd_chk
          | some v =>
            obtain ⟨c, hlt⟩ := v
            simp only [hlook] at hd_chk
            exact checkWinCert_sound c b (w.insert d) true (rem' + 3)
              (disjoint_insert_white hdisj hbd) hd_chk
        · have hreq_f : isF2RequiredDefense b w forks d = false := by
            cases hr : isF2RequiredDefense b w forks d <;> simp_all
          simp only [isF2RequiredDefense, Bool.or_eq_false_iff, List.all_eq_false] at hreq_f
          obtain ⟨⟨fw, hfw_mem, hfw_nh⟩, hno_c4⟩ := hreq_f
          have hfw_nh' : fw.hits d = false := by cases hh : fw.hits d <;> simp_all
          have hfw_val := List.all_eq_true.mp hvalid_f fw hfw_mem
          simp only [ForkWitness.hits, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfw_nh'
          simp only [ForkWitness.valid, isEmptyCell, Bool.and_eq_true, Bool.not_eq_true',
            bne_iff_ne] at hfw_val
          obtain ⟨⟨⟨⟨⟨⟨hbu, hwu⟩, hv12⟩, huv1⟩, huv2⟩, hr1⟩, hr2⟩ := hfw_val
          have hno5' : hasFive (w.insert d) = false :=
            hasFive_insert_false_of_no_pure_four hdisj hw5 hno4 hbd
          have hw_du : (w.insert d) fw.u = false := by
            rw [StoneSet.insert_ne w (Ne.symm hfw_nh'.1.1.1.1)]; exact hwu
          refine BlackWinsWithin.blackMove hno5' fw.u hbu hw_du ?_
          have hno4_after : hasPureFour (w.insert d) (b.insert fw.u) = false := by
            cases h4 : hasPureFour (w.insert d) (b.insert fw.u)
            · rfl
            · exfalso
              simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq] at h4
              obtain ⟨l, hl, ⟨hc4, hb0⟩⟩ := h4
              have hb0_old := countOn_insert_zero_imp hb0
              by_cases hmd : l.mem d = true
              · have hle := Line5.countOn_insert_le_all hl (s := w) d
                have hge3 : l.countOn w ≥ 3 := by omega
                have hne4 : l.countOn w ≠ 4 := by
                  intro heq4
                  have hp4 : hasPureFour w b = true := by
                    simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq]
                    exact ⟨l, hl, ⟨heq4, hb0_old⟩⟩
                  simp [hno4] at hp4
                have hne5 : l.countOn w ≠ 5 := by
                  intro heq5
                  have h5w : hasFive w = true :=
                    (hasFive_iff_exists w).mpr ⟨l, hl, (Line5.countOn_eq_five_iff w l).mp heq5⟩
                  simp [hw5] at h5w
                have hle5 : l.countOn w ≤ 5 := by
                  simp only [Line5.countOn]
                  cases w l.c0 <;> cases w l.c1 <;> cases w l.c2 <;> cases w l.c3 <;> cases w l.c4 <;> simp
                have heq3 : l.countOn w = 3 := by omega
                have hc4_true : isWhiteCounterFourMove b w d = true := by
                  simp only [isWhiteCounterFourMove, List.any_eq_true, isPureThree,
                    Bool.and_eq_true, beq_iff_eq]
                  exact ⟨l, hl, ⟨hmd, ⟨heq3, hb0_old⟩⟩⟩
                simp [hno_c4] at hc4_true
              · have hmdf : l.mem d = false := by cases hm : l.mem d <;> simp_all
                rw [Line5.countOn_insert_not_mem w l d hmdf] at hc4
                have hp4 : hasPureFour w b = true := by
                  simp only [hasPureFour, List.any_eq_true, isPureFour, Bool.and_eq_true, beq_iff_eq]
                  exact ⟨l, hl, ⟨hc4, hb0_old⟩⟩
                simp [hno4] at hp4
          exact blackWinsWithin_of_ad4
            (disjoint_insert_black (disjoint_insert_white hdisj hbd) hw_du)
            hno5' hno4_after hv12
            (isReadyFourAt_preserved_not_mem hr1 hfw_nh'.1.2)
            (isReadyFourAt_preserved_not_mem hr2 hfw_nh'.2)
    · simp [hw5] at hchk
  | .f3 pass ch, b, w, t, rem, hdisj, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases rem with
      | zero => simp at hchk
      | succ rem' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨ht, _⟩, hpass⟩, hall_d⟩ := hchk
        subst ht
        refine BlackWinsWithin.whiteAll hw5 ?_
        intro d hbd hwd
        by_cases hsens : isM18Sensitive b w pass d = true
        · have hd_chk := List.all_eq_true.mp hall_d d (List.mem_finRange d)
          have hcond : isEmptyCell b w d = true ∧ isM18Sensitive b w pass d = true :=
            ⟨by simp [isEmptyCell, hbd, hwd], hsens⟩
          simp only [hcond, and_self, ↓reduceIte] at hd_chk
          cases hlook : lookupChild ch d with
          | none => simp [hlook] at hd_chk
          | some v =>
            obtain ⟨c, hlt⟩ := v
            simp only [hlook] at hd_chk
            exact checkWinCert_sound c b (w.insert d) true rem'
              (disjoint_insert_white hdisj hbd) hd_chk
        · -- **非敏感免疫白着：直接援引定理 M18 核心引理 `checkWinCert_immune_white` 复用 `pass` 子树必胜！**
          have hsens_f : isM18Sensitive b w pass d = false := by
            cases hs : isM18Sensitive b w pass d <;> simp_all
          simp only [isM18Sensitive, Bool.or_eq_false_iff, List.any_eq_false] at hsens_f
          obtain ⟨huse_f, hlines_safe⟩ := hsens_f
          have hsafe : ∀ l ∈ allLines5List, l.mem d = true → l.countOn b = 0 →
              l.countOn w + 1 + pass.lineWhiteSteps l < 3 := by
            intro l hl hmd hb0
            have hnl := hlines_safe l hl
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
              decide_eq_false_iff_not, not_and] at hnl
            have hnn := hnl ⟨hmd, hb0⟩
            omega
          have hpass_ins := checkWinCert_immune_white pass b w true rem' d
            hdisj (by simp [isEmptyCell, hbd, hwd]) huse_f hsafe hpass
          exact checkWinCert_sound pass b (w.insert d) true rem'
            (disjoint_insert_white hdisj hbd) hpass_ins
    · simp [hw5] at hchk
  | .wAll ch, b, w, t, rem, hdisj, hchk => by
    unfold checkWinCert at hchk
    cases hw5 : hasFive w
    · rw [hw5] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      cases rem with
      | zero => simp at hchk
      | succ rem' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨ht, hall_d⟩ := hchk
        subst ht
        refine BlackWinsWithin.whiteAll hw5 ?_
        intro d hbd hwd
        have hd_chk := List.all_eq_true.mp hall_d d (List.mem_finRange d)
        have hemp : isEmptyCell b w d = true := by simp [isEmptyCell, hbd, hwd]
        simp only [hemp, ↓reduceIte] at hd_chk
        cases hlook : lookupChild ch d with
        | none => simp [hlook] at hd_chk
        | some v =>
          obtain ⟨c, hlt⟩ := v
          simp only [hlook] at hd_chk
          exact checkWinCert_sound c b (w.insert d) true rem'
            (disjoint_insert_white hdisj hbd) hd_chk
    · simp [hw5] at hchk
termination_by cert => sizeOf cert

/-! ## 第二部分：白方必不败反证证书 `DefCert`（含定理 M9 超集剪枝）与健全性定理 -/

/-- 将多个额外黑子批量插入黑子集（用于定理 M9 超集剪枝）。 -/
def insertMany (s : StoneSet) (qs : List Coord) : StoneSet :=
  qs.foldl StoneSet.insert s

theorem subset_insertMany (s : StoneSet) (qs : List Coord) :
    s.Subset (insertMany s qs) := by
  induction qs generalizing s with
  | nil => exact StoneSet.subset_refl s
  | cons q rest ih =>
    intro p hp
    exact ih (s.insert q) p (StoneSet.subset_insert s q p hp)

theorem disjoint_insertMany {b w : StoneSet} (hd : DisjointStones b w)
    {qs : List Coord} (hall : qs.all (fun q => !w q) = true) :
    DisjointStones (insertMany b qs) w := by
  induction qs generalizing b with
  | nil => exact hd
  | cons q rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    exact ih (disjoint_insert_black hd hall.1) hall.2

/-- 显式白方必不败反证证书类型（对应 `V290`/`V297` 下界证明体系）。 -/
inductive DefCert where
  /-- 剩余期限为 0 ply 且黑方未连五。 -/
  | zero
  /-- 白方已达成五连。 -/
  | whiteAlreadyFive (lid : Fin 572)
  /-- 白方回合一步落子 `d` 立即连五（任意期限下白方均必不败）。 -/
  | whiteWin (d : Coord) (lid : Fin 572)
  /-- 白方回合选择合法防守落子 `d` 进入黑方回合反证子树 `c`。 -/
  | wMove (d : Coord) (c : DefCert)
  /-- 黑方回合覆盖全盘所有合法空位落子的反证分支。 -/
  | bAll (ch : List (Coord × DefCert))
  /-- 定理 M9 黑子超集反证节点：添加合法不冲突黑子 `extraBlack` 构造超集并在超集上完成反证。 -/
  | m9Superset (extraBlack : List Coord) (c : DefCert)
  deriving Repr

/-- 纯函数式白方必不败反证证书校验器 `checkDefCert`。 -/
def checkDefCert (b w : StoneSet) (blackTurn : Bool) (rem : Nat) (cert : DefCert) : Bool :=
  match cert with
  | .zero =>
      (rem == 0) && (!hasFive b)
  | .whiteAlreadyFive lid =>
      (getLine5 lid).hasFiveOn w
  | .whiteWin d lid =>
      (!blackTurn) && (rem ≥ 1) && (!hasFive b) &&
      isEmptyCell b w d && (getLine5 lid).hasFiveOn (w.insert d)
  | .wMove d c =>
      match rem with
      | 0 => false
      | rem' + 1 =>
          (!blackTurn) && (!hasFive b) && isEmptyCell b w d &&
          checkDefCert b (w.insert d) true rem' c
  | .bAll ch =>
      match rem with
      | 0 => false
      | rem' + 1 =>
          blackTurn && (!hasFive b) &&
          (List.finRange 225).all fun m =>
            if isEmptyCell b w m then
              match lookupChild ch m with
              | some ⟨c, _⟩ => checkDefCert (b.insert m) w false rem' c
              | none => false
            else true
  | .m9Superset extraBlack c =>
      let b2 := insertMany b extraBlack
      extraBlack.all (fun q => !w q) &&
      (stoneCount b2 + stoneCount w + rem ≤ 225) &&
      checkDefCert b2 w blackTurn rem c
termination_by sizeOf cert

/--
**核心主定理：白方必不败反证树校验器健全性定理（含定理 M9，零 `sorry`！）**
只要显式反证树 `cert` 通过 `checkDefCert b w t rem cert = true`，
则在严格 15×15 无禁手五子棋博弈语义下，黑方绝不可能在 `rem` ply 内强制取胜（白方必不败）！
-/
theorem checkDefCert_sound : (cert : DefCert) →
    (b w : StoneSet) → (t : Bool) → (rem : Nat) →
    DisjointStones b w →
    checkDefCert b w t rem cert = true →
    WhiteSurvivesWithin b w t rem
  | .zero, b, w, t, rem, _, hchk => by
    simp only [checkDefCert, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨rfl, hnoB5⟩ := hchk
    exact whiteSurvives_zero hnoB5
  | .whiteAlreadyFive lid, b, w, t, rem, _, hchk => by
    unfold checkDefCert at hchk
    exact not_blackWinsWithin_of_whiteFive (hasFive_of_line_index lid hchk)
  | .whiteWin d lid, b, w, t, rem, _, hchk => by
    simp only [checkDefCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      isEmptyCell] at hchk
    obtain ⟨⟨⟨⟨ht, hrem⟩, hnoB5⟩, ⟨hbd, hwd⟩⟩, hw5⟩ := hchk
    subst ht
    cases rem with
    | zero => omega
    | succ rem' =>
      exact whiteSurvives_of_white_immediate_five hnoB5 d hbd hwd (hasFive_of_line_index lid hw5)
  | .wMove d c, b, w, t, rem, hdisj, hchk => by
    unfold checkDefCert at hchk
    cases rem with
    | zero => simp at hchk
    | succ rem' =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', isEmptyCell] at hchk
      obtain ⟨⟨⟨ht, hnoB5⟩, ⟨hbd, hwd⟩⟩, hsub⟩ := hchk
      subst ht
      exact whiteSurvives_of_exists_move hnoB5 d hbd hwd
        (checkDefCert_sound c b (w.insert d) true rem' (disjoint_insert_white hdisj hbd) hsub)
  | .bAll ch, b, w, t, rem, hdisj, hchk => by
    unfold checkDefCert at hchk
    cases rem with
    | zero => simp at hchk
    | succ rem' =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨rfl, hnoB5⟩, hall⟩ := hchk
      refine whiteSurvives_of_all_black_moves hnoB5 ?_
      intro m hbm hwm
      have hm_chk := List.all_eq_true.mp hall m (List.mem_finRange m)
      have hemp : isEmptyCell b w m = true := by simp [isEmptyCell, hbm, hwm]
      simp only [hemp, ↓reduceIte] at hm_chk
      cases hlook : lookupChild ch m with
      | none => simp [hlook] at hm_chk
      | some v =>
        obtain ⟨c, hlt⟩ := v
        simp only [hlook] at hm_chk
        exact checkDefCert_sound c (b.insert m) w false rem'
          (disjoint_insert_black hdisj hwm) hm_chk
  | .m9Superset extraBlack c, b, w, t, rem, hdisj, hchk => by
    simp only [checkDefCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hnoW, hcap⟩, hsub⟩ := hchk
    let b2 := insertMany b extraBlack
    have hdisj2 : DisjointStones b2 w := disjoint_insertMany hdisj hnoW
    have href2 := checkDefCert_sound c b2 w t rem hdisj2 hsub
    exact theorem_M9_superset_refute (subset_insertMany b extraBlack) hdisj2 hcap href2
termination_by cert => sizeOf cert

end Gomoku
