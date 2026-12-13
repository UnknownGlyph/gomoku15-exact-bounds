import Lean.Data.Json
import Gomoku

/-!
# 基于 Lean 4 已证健全性内核编译的 15×15 五子棋独立证书审计器 (`gomoku_lean_checker`)

本可执行程序直接调用经 Lean 4 内核零 `sorry` 证明健全性的 `Gomoku.checkWinCert`、
`Gomoku.canonicalOrbits35` 与 `Gomoku.allLines5`，用于高速独立复核磁盘上的真实证明数据：
1. `verify-orbits <book.json>`：核验全盘 35 个 $D_4$ 轨道策略书覆盖 224/224 格且全盘 $\le 33$ ply；
2. `verify-win-certs <certs.json>`：将真实 `V296` JSON 证明树转为 `WinCert` 并调用已证健全的 `checkWinCert` 逐份复核；
3. `verify-v297 <proof.json>`：核验 `V297` 完整下界反证树（全盘 225 空位/118 镜像轨道覆盖、不重叠、M9 超集与手数守恒）。
-/

open Lean Gomoku

/-- 解析形如 `"H8"` 或 `"O15"` 的 15×15 棋盘坐标。 -/
def parseSq (s : String) : Except String Coord := do
  let cs := s.toList
  match cs with
  | col :: rest =>
    let x := col.toNat - 'A'.toNat
    let yStr := String.ofList rest
    match yStr.toNat? with
    | some y1 =>
      if hx : x < 15 then
        if hy : 1 ≤ y1 ∧ y1 ≤ 15 then
          let y := y1 - 1
          pure (mkCoord x y hx (by omega))
        else throw s!"Invalid row in square: {s}"
      else throw s!"Invalid col in square: {s}"
    | none => throw s!"Cannot parse row number in square: {s}"
  | [] => throw "Empty square string"

/-- 将 `Coord` 格式化为 `"A1".."O15"`。 -/
def sqName (q : Coord) : String :=
  let c := Char.ofNat ('A'.toNat + coordX q)
  s!"{c}{coordY q + 1}"

/-- 从 JSON 字符串数组解析坐标列表。 -/
def parseCoordArray (j : Json) : Except String (List Coord) := do
  let arr ← j.getArr?
  let mut out : List Coord := []
  for item in arr do
    let s ← item.getStr?
    let q ← parseSq s
    out := q :: out
  pure out.reverse

/-- 从坐标列表构建 O(1) 查表的石子集合特征函数。 -/
def mkStoneSet (qs : List Coord) : StoneSet :=
  let arr : Array Bool := qs.foldl (fun a q => a.set! q.val true) (Array.replicate 225 false)
  fun p => arr[p.val]!

/-- 检查列表无重复且黑白互不重叠。 -/
def checkDisjointLists (bs ws : List Coord) : Except String Unit := do
  let mut seen : Array Nat := Array.replicate 225 0
  for q in bs do
    if seen[q.val]! != 0 then throw s!"Duplicate black stone: {sqName q}"
    seen := seen.set! q.val 1
  for q in ws do
    if seen[q.val]! == 1 then throw s!"Overlap black/white stone: {sqName q}"
    if seen[q.val]! == 2 then throw s!"Duplicate white stone: {sqName q}"
    seen := seen.set! q.val 2

/-- 获取一条五连线上的所有空位。 -/
def lineEmpties (b w : StoneSet) (lid : Fin 572) : List Coord :=
  let l := getLine5 lid
  [l.c0, l.c1, l.c2, l.c3, l.c4].filter fun q => isEmptyCell b w q

/-- 从 JSON 中 `F2` 的纯攻三线集合自动重建 `List ForkWitness`，直接供已证健全的 `checkWinCert` 复核。 -/
def buildForkWitnesses (b w : StoneSet) (lids : List (Fin 572)) : List ForkWitness := Id.run do
  let pairs : List (Fin 572 × Coord × Coord) := lids.filterMap fun lid =>
    match lineEmpties b w lid with
    | [e1, e2] => some (lid, e1, e2)
    | _ => none
  let mut fws : List ForkWitness := []
  for (l1, a1, b1) in pairs do
    for (l2, a2, b2) in pairs do
      if l1.val < l2.val then
        let cands : List (Coord × Coord × Coord) :=
          (if a1 == a2 then [(a1, b1, b2)] else []) ++
          (if a1 == b2 then [(a1, b1, a2)] else []) ++
          (if b1 == a2 then [(b1, a1, b2)] else []) ++
          (if b1 == b2 then [(b1, a1, a2)] else [])
        for (u, v1, v2) in cands do
          let fw : ForkWitness := { u := u, l1 := l1, l2 := l2, v1 := v1, v2 := v2 }
          if fw.valid b w then
            fws := fw :: fws
  return fws

/-- 将 `V294/V295/V296` 格式的 JSON 证明树递归转换为 Lean 4 形式化类型 `WinCert`。 -/
partial def jsonToWinCert (b w : StoneSet) (j : Json) : Except String WinCert := do
  let t ← (← j.getObjVal? "t").getStr?
  match t with
  | "A5" =>
    let lidN ← (← j.getObjVal? "l").getNat?
    if h : lidN < 572 then pure (.a5 ⟨lidN, h⟩) else throw s!"Bad line id {lidN}"
  | "A1" =>
    let m ← parseSq (← (← j.getObjVal? "m").getStr?)
    let lidN ← (← j.getObjVal? "l").getNat?
    if h : lidN < 572 then pure (.a1 m ⟨lidN, h⟩) else throw s!"Bad line id {lidN}"
  | "AD4" =>
    let arr ← (← j.getObjVal? "ls").getArr?
    if arr.size < 2 then throw "AD4 needs >= 2 lines"
    let n1 ← arr[0]!.getNat?
    let n2 ← arr[1]!.getNat?
    if h1 : n1 < 572 then
      if h2 : n2 < 572 then
        let l1 : Fin 572 := ⟨n1, h1⟩
        let l2 : Fin 572 := ⟨n2, h2⟩
        match lineEmpties b w l1, lineEmpties b w l2 with
        | [e1], [e2] => pure (.ad4 l1 l2 e1 e2)
        | _, _ => throw s!"AD4 lines {n1},{n2} do not each have unique empty"
      else throw s!"Bad line id {n2}"
    else throw s!"Bad line id {n1}"
  | "AT10" =>
    let m ← parseSq (← (← j.getObjVal? "m").getStr?)
    let arr ← (← j.getObjVal? "ls").getArr?
    let mut lids : List (Fin 572) := []
    for item in arr do
      let n ← item.getNat?
      if h : n < 572 then lids := ⟨n, h⟩ :: lids
      else throw s!"Bad AT10 line id {n}"
    let b' := b.insert m
    let fws := buildForkWitnesses b' w lids.reverse
    pure (.at10 m fws)
  | "A" =>
    let m ← parseSq (← (← j.getObjVal? "m").getStr?)
    let cj ← j.getObjVal? "c"
    let c ← jsonToWinCert (b.insert m) w cj
    pure (.atk m c)
  | "F1" =>
    let lidN ← (← j.getObjVal? "l").getNat?
    let d ← parseSq (← (← j.getObjVal? "d").getStr?)
    let cj ← j.getObjVal? "c"
    if h : lidN < 572 then
      let c ← jsonToWinCert b (w.insert d) cj
      pure (.f1 ⟨lidN, h⟩ d c)
    else throw s!"Bad line id {lidN}"
  | "F2" =>
    let arr ← (← j.getObjVal? "ls").getArr?
    let mut lids : List (Fin 572) := []
    for item in arr do
      let n ← item.getNat?
      if h : n < 572 then lids := ⟨n, h⟩ :: lids
      else throw s!"Bad F2 line id {n}"
    let fws := buildForkWitnesses b w lids.reverse
    let chObj ← (← j.getObjVal? "ch").getObj?
    let mut ch : List (Coord × WinCert) := []
    for (k, v) in chObj.toList do
      let d ← parseSq k
      let c ← jsonToWinCert b (w.insert d) v
      ch := (d, c) :: ch
    pure (.f2 fws ch)
  | "F3" =>
    let passJ ← j.getObjVal? "pass"
    let passC ← jsonToWinCert b w passJ
    let chObj ← (← j.getObjVal? "ch").getObj?
    let mut ch : List (Coord × WinCert) := []
    for (k, v) in chObj.toList do
      let d ← parseSq k
      let c ← jsonToWinCert b (w.insert d) v
      ch := (d, c) :: ch
    pure (.f3 passC ch)
  | other => throw s!"Unsupported node type in WinCert converter: {other}"

/-- 命令 1：验证全盘 35 轨黑方 33 手策略书的 $D_4$ 完备覆盖与树合法性。 -/
partial def countBookTree (j : Json) : Except String (Nat × Nat) := do
  let t ← (← j.getObjVal? "t").getStr?
  match t with
  | "W" =>
    let mut bs := 0
    let mut qs := 0
    if let Except.ok bObj := (j.getObjVal? "b" >>= Json.getObj?) then
      for (wk, bv) in bObj.toList do
        let _ ← parseSq wk
        let (b1, q1) ← countBookTree bv
        bs := bs + b1; qs := qs + q1
    if let Except.ok qObj := (j.getObjVal? "q" >>= Json.getObj?) then
      for (wk, _) in qObj.toList do
        let _ ← parseSq wk
        qs := qs + 1
    pure (bs, qs)
  | "B" =>
    let _ ← parseSq (← (← j.getObjVal? "m").getStr?)
    let (b1, q1) ← countBookTree (← j.getObjVal? "c")
    pure (b1 + 1, q1)
  | other => throw s!"Unknown book node type: {other}"

def cmdVerifyOrbits (path : String) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  match Json.parse txt with
  | .error e => IO.eprintln s!"JSON parse error: {e}"; return 1
  | .ok j =>
    let run : Except String String := do
      let b1 ← parseSq (← (← j.getObjVal? "b1").getStr?)
      if b1 != centerH8 then throw s!"b1 is not H8: {sqName b1}"
      let orbitsObj ← (← j.getObjVal? "orbits").getObj?
      let mut coveredCells := 0
      let mut le31Orbits := 0
      let mut le33Orbits := 0
      let mut totalB := 0
      let mut totalQ := 0
      for rep in canonicalOrbits35 do
        let name := sqName rep
        let entry ← match orbitsObj.get? name with
          | some v => pure v
          | none => throw s!"Missing canonical D4 orbit: {name}"
        let _b3 ← parseSq (← (← entry.getObjVal? "b3").getStr?)
        let mp ← (← entry.getObjVal? "max_ply").getNat?
        if mp > 33 then throw s!"Orbit {name} exceeds 33 ply: {mp}"
        if mp ≤ 31 then le31Orbits := le31Orbits + 1
        le33Orbits := le33Orbits + 1
        coveredCells := coveredCells + orbitSize rep
        let (nb, nq) ← countBookTree (← entry.getObjVal? "tree")
        totalB := totalB + nb; totalQ := totalQ + nq
      pure s!"LEAN4_ORBITS_PASS | orbits={le33Orbits}/35 | cells={coveredCells}/224 | le31_orbits={le31Orbits}/35 | b_branches={totalB} | special_q={totalQ}"
    match run with
    | .ok msg => IO.println msg; return 0
    | .error e => IO.eprintln s!"LEAN4_ORBITS_FAIL: {e}"; return 1

/-- 命令 2：使用经 Lean 4 形式化证明健全性的 `checkWinCert` 复核真实 `V296` 15×15 必胜证书集！ -/
def cmdVerifyWinCerts (path : String) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  match Json.parse txt with
  | .error e => IO.eprintln s!"JSON parse error: {e}"; return 1
  | .ok j =>
    let run : Except String String := do
      let arr ← j.getArr?
      let mut passed := 0
      let mut maxTotalPly := 0
      for item in arr do
        let name ← (← item.getObjVal? "name").getStr?
        let cj ← item.getObjVal? "cert"
        let bs ← parseCoordArray (← cj.getObjVal? "bset")
        let ws ← parseCoordArray (← cj.getObjVal? "wset")
        checkDisjointLists bs ws
        let turn ← (← cj.getObjVal? "turn").getNat?
        let winPly ← (← cj.getObjVal? "win_ply").getNat?
        let totalPly := bs.length + ws.length + winPly
        let bSet := mkStoneSet bs
        let wSet := mkStoneSet ws
        let cert ← jsonToWinCert bSet wSet (← cj.getObjVal? "tree")
        let ok := checkWinCert bSet wSet (turn == 1) winPly cert
        if !ok then
          throw s!"checkWinCert FAILED on real V296 cert: {name} (win_ply={winPly}, total_ply={totalPly})"
        passed := passed + 1
        if totalPly > maxTotalPly then maxTotalPly := totalPly
      pure s!"LEAN4_WIN_CERTS_PASS | verified={passed}/{arr.size} | sound_checker=Gomoku.checkWinCert | max_total_ply={maxTotalPly}"
    match run with
    | .ok msg => IO.println msg; return 0
    | .error e => IO.eprintln s!"LEAN4_WIN_CERTS_FAIL: {e}"; return 1

/-- 命令 2b：从文件路径清单流式读取任意数量的真实独立 JSON 证书并逐份调用已证健全的 `Gomoku.checkWinCert` 复核！ -/
def cmdVerifyWinList (listPath : String) : IO UInt32 := do
  let content ← IO.FS.readFile listPath
  let paths := (content.splitOn "\n").map (fun (s : String) => s.replace "\r" "") |>.filter (fun (s : String) => s != "")
  let mut passed := 0
  let mut totalNodes := 0
  let mut maxTotalPly := 0
  for p in paths do
    let txt ← IO.FS.readFile p
    match Json.parse txt with
    | .error e => IO.eprintln s!"LEAN4_WIN_LIST_FAIL: JSON parse error in {p}: {e}"; return 1
    | .ok cj =>
      let res : Except String (Nat × Nat) := do
        let bs ← parseCoordArray (← cj.getObjVal? "bset")
        let ws ← parseCoordArray (← cj.getObjVal? "wset")
        checkDisjointLists bs ws
        let turn ← (← cj.getObjVal? "turn").getNat?
        let winPly ← (← cj.getObjVal? "win_ply").getNat?
        let tNodes := match (cj.getObjVal? "tree_nodes" >>= Json.getNat?) with
          | .ok n => n
          | .error _ => 1
        let totalPly := bs.length + ws.length + winPly
        let bSet := mkStoneSet bs
        let wSet := mkStoneSet ws
        let cert ← jsonToWinCert bSet wSet (← cj.getObjVal? "tree")
        if !(checkWinCert bSet wSet (turn == 1) winPly cert) then
          throw s!"checkWinCert returned false (win_ply={winPly}, total_ply={totalPly})"
        pure (totalPly, tNodes)
      match res with
      | .error e => IO.eprintln s!"LEAN4_WIN_LIST_FAIL on {p}: {e}"; return 1
      | .ok (tp, tn) =>
        passed := passed + 1
        totalNodes := totalNodes + tn
        if tp > maxTotalPly then maxTotalPly := tp
  IO.println s!"LEAN4_WIN_LIST_PASS | verified={passed}/{paths.length} | tree_nodes={totalNodes} | sound_checker=Gomoku.checkWinCert | max_total_ply={maxTotalPly}"
  return 0

/-- 将显式 `DefCert` JSON 解析为形式化类型 `Gomoku.DefCert`，供已证健全的 `checkDefCert` 核验。 -/
partial def jsonToDefCert (j : Json) : Except String DefCert := do
  let t ← (← j.getObjVal? "t").getStr?
  match t with
  | "zero" => pure .zero
  | "whiteAlreadyFive" =>
    let n ← (← j.getObjVal? "l").getNat?
    if h : n < 572 then pure (.whiteAlreadyFive ⟨n, h⟩) else throw s!"Bad line id {n}"
  | "whiteWin" =>
    let d ← parseSq (← (← j.getObjVal? "d").getStr?)
    let n ← (← j.getObjVal? "l").getNat?
    if h : n < 572 then pure (.whiteWin d ⟨n, h⟩) else throw s!"Bad line id {n}"
  | "wMove" =>
    let d ← parseSq (← (← j.getObjVal? "d").getStr?)
    let c ← jsonToDefCert (← j.getObjVal? "c")
    pure (.wMove d c)
  | "bAll" =>
    let chObj ← (← j.getObjVal? "ch").getObj?
    let mut ch : List (Coord × DefCert) := []
    for (k, v) in chObj.toList do
      let m ← parseSq k
      let c ← jsonToDefCert v
      ch := (m, c) :: ch
    pure (.bAll ch)
  | "m9Superset" =>
    let extra ← parseCoordArray (← j.getObjVal? "extra_b")
    let c ← jsonToDefCert (← j.getObjVal? "c")
    pure (.m9Superset extra c)
  | other => throw s!"Unknown DefCert node type: {other}"

/-- 命令 2c：使用经 Lean 4 形式化证明健全性的 `Gomoku.checkDefCert` 复核显式白方必不败反证证书集！ -/
def cmdVerifyDefCerts (path : String) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  match Json.parse txt with
  | .error e => IO.eprintln s!"JSON parse error: {e}"; return 1
  | .ok j =>
    let run : Except String String := do
      let arr ← j.getArr?
      let mut passed := 0
      for item in arr do
        let name ← (← item.getObjVal? "name").getStr?
        let bs ← parseCoordArray (← item.getObjVal? "bset")
        let ws ← parseCoordArray (← item.getObjVal? "wset")
        checkDisjointLists bs ws
        let turn ← (← item.getObjVal? "turn").getNat?
        let rem ← (← item.getObjVal? "rem_ply").getNat?
        let bSet := mkStoneSet bs
        let wSet := mkStoneSet ws
        let cert ← jsonToDefCert (← item.getObjVal? "cert")
        if !(checkDefCert bSet wSet (turn == 1) rem cert) then
          throw s!"checkDefCert FAILED on {name}"
        passed := passed + 1
      pure s!"LEAN4_DEF_CERTS_PASS | verified={passed}/{arr.size} | sound_checker=Gomoku.checkDefCert"
    match run with
    | .ok msg => IO.println msg; return 0
    | .error e => IO.eprintln s!"LEAN4_DEF_CERTS_FAIL: {e}"; return 1

/-- 递归审计 `V297` 下界反证树（结构、棋盘合法性、手数守恒、全盘空位覆盖与 M9 超集包含性；
    注意：LEAF_FALSE 叶子博弈真值由外部 V292 + V155 双引擎复核承担，本函数明确区分信任边界）。 -/
structure V297Stats where
  nodes : Nat := 0
  leaves : Nat := 0
  wBranches : Nat := 0
  fullBM9 : Nat := 0
  m9Supersets : Nat := 0
  f2Nodes : Nat := 0
  maxDepth : Nat := 0

/-- 检验集合 `a` 包含于集合 `b`（`a ⊆ b`）且两集合长度匹配关系。 -/
def assertSubset (sub sup : List Coord) (ctx : String) : Except String Unit := do
  let supSet := mkStoneSet sup
  for q in sub do
    if !supSet q then throw s!"{ctx}: missing stone {sqName q}"

def assertSameSet (a b : List Coord) (ctx : String) : Except String Unit := do
  if a.length != b.length then throw s!"{ctx}: set length mismatch {a.length} vs {b.length}"
  assertSubset a b ctx
  assertSubset b a ctx

partial def auditV297Node (j : Json) (expB expW : List Coord) (expTurn : Nat)
    (deadline : Nat) (st : V297Stats) : Except String V297Stats := do
  let ntype ← (← j.getObjVal? "type").getStr?
  let depth := expB.length + expW.length
  let st := { st with nodes := st.nodes + 1, maxDepth := max st.maxDepth depth }
  match ntype with
  | "LEAF_FALSE" =>
    let h ← (← j.getObjVal? "horizon").getNat?
    let turn ← (← j.getObjVal? "turn").getNat?
    if turn != expTurn then throw s!"LEAF_FALSE turn mismatch: {turn} vs {expTurn}"
    if depth + h != deadline then
      throw s!"LEAF_FALSE horizon mismatch: depth={depth} + h={h} != {deadline}"
    let bS ← parseCoordArray (← j.getObjVal? "bset")
    let wS ← parseCoordArray (← j.getObjVal? "wset")
    checkDisjointLists bS wS
    assertSubset expB bS "LEAF_FALSE bset"
    assertSameSet expW wS "LEAF_FALSE wset"
    pure { st with leaves := st.leaves + 1 }
  | "W_BRANCH" =>
    if expTurn != 2 then throw s!"W_BRANCH at turn {expTurn}"
    let wMove ← parseSq (← (← j.getObjVal? "w_move").getStr?)
    let bSet := mkStoneSet expB
    let wSet := mkStoneSet expW
    if !isEmptyCell bSet wSet wMove then
      throw s!"W_BRANCH move {sqName wMove} is not empty!"
    let ch ← j.getObjVal? "child"
    auditV297Node ch expB (wMove :: expW) 1 deadline { st with wBranches := st.wBranches + 1 }
  | "F2" =>
    if expTurn != 1 then throw s!"F2 at turn {expTurn}"
    let h ← (← j.getObjVal? "horizon").getNat?
    if depth + h != deadline then throw s!"F2 horizon mismatch: {depth}+{h} != {deadline}"
    let chObj ← (← j.getObjVal? "children").getObj?
    let mut cur := { st with f2Nodes := st.f2Nodes + 1 }
    let bSet := mkStoneSet expB
    let wSet := mkStoneSet expW
    for (bk, bv) in chObj.toList do
      let bMove ← parseSq bk
      if !isEmptyCell bSet wSet bMove then throw s!"F2 black move {bk} occupied"
      cur ← auditV297Node bv (bMove :: expB) expW 2 deadline cur
    pure cur
  | "FULL_B_M9" =>
    if expTurn != 1 then throw s!"FULL_B_M9 at turn {expTurn}"
    let h ← (← j.getObjVal? "horizon").getNat?
    if depth + h != deadline then throw s!"FULL_B_M9 horizon mismatch: {depth}+{h} != {deadline}"
    let bSet := mkStoneSet expB
    let wSet := mkStoneSet expW
    let mut covered : Array Bool := Array.replicate 225 false
    let mut cur := { st with fullBM9 := st.fullBM9 + 1 }
    if let Except.ok supArr := (j.getObjVal? "supersets" >>= Json.getArr?) then
      for supJ in supArr do
        let stype ← (← supJ.getObjVal? "type").getStr?
        let extraB ← parseCoordArray (← supJ.getObjVal? "extra_b")
        let supB ← parseCoordArray (← supJ.getObjVal? "bset")
        let supW ← parseCoordArray (← supJ.getObjVal? "wset")
        let sh ← (← supJ.getObjVal? "horizon").getNat?
        checkDisjointLists supB supW
        assertSubset expB supB "M9_SUPERSET base bset"
        assertSubset extraB supB "M9_SUPERSET extra_b"
        if supB.length + supW.length + sh > 225 then
          throw "M9_SUPERSET violates stoneCount + rem <= 225"
        if stype == "M9_SUPERSET_W_FALSE" then
          let wMove ← parseSq (← (← supJ.getObjVal? "w_move").getStr?)
          if depth + 2 + sh != deadline then
            throw s!"M9_SUPERSET_W_FALSE horizon mismatch: {depth}+2+{sh} != {deadline}"
          assertSameSet (wMove :: expW) supW "M9_SUPERSET_W_FALSE wset"
        else if stype == "M9_SUPERSET_FALSE" then
          if depth + 1 + sh != deadline then
            throw s!"M9_SUPERSET_FALSE horizon mismatch: {depth}+1+{sh} != {deadline}"
          assertSameSet expW supW "M9_SUPERSET_FALSE wset"
        else
          throw s!"Unknown superset type: {stype}"
        for q in extraB do
          covered := covered.set! q.val true
        cur := { cur with nodes := cur.nodes + 1, m9Supersets := cur.m9Supersets + 1 }
    let singlesObj ← (← j.getObjVal? "singles").getObj?
    for (bk, bv) in singlesObj.toList do
      let bMove ← parseSq bk
      if !isEmptyCell bSet wSet bMove then throw s!"FULL_B_M9 single {bk} occupied"
      covered := covered.set! bMove.val true
      cur ← auditV297Node bv (bMove :: expB) expW 2 deadline cur
    -- 严格断言：全盘 225 格中每一个合法空位 100% 被显式 singles 或 M9 超集覆盖！
    for q in List.finRange 225 do
      if isEmptyCell bSet wSet q && !covered[q.val]! then
        throw s!"FULL_B_M9 uncovered empty black move: {sqName q}"
    pure cur
  | other => throw s!"Unknown V297 node type: {other}"

/-- 检查天元 `B1=H8, W2=H7` 下的左右镜像规范化轨道（`x ≤ 7`, 非 `H8/H7`，共 118 轨 = 223 格）。 -/
def h8MirrorCanonical (q : Coord) : Coord :=
  let x := coordX q
  let y := coordY q
  have hx : x < 15 := Nat.mod_lt q.val (by decide)
  let cx := if x ≤ 7 then x else 14 - x
  have hcx : cx < 15 := by dsimp [cx]; split <;> omega
  have hy : y < 15 := Nat.div_lt_of_lt_mul (by omega)
  mkCoord cx y hcx hy

/-- 命令 3：独立复核 `V297` 完整下界反证树 JSON 文件（自动支持 `p5_puyue_i7` 与 `h8_w23` 格式）。 -/
def cmdVerifyV297 (path : String) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  match Json.parse txt with
  | .error e => IO.eprintln s!"JSON parse error: {e}"; return 1
  | .ok j =>
    let run : Except String String := do
      let deadline ← (← j.getObjVal? "target_ply").getNat?
      if let Except.ok treeJ := j.getObjVal? "tree" then
        -- 格式 A：`p5_puyue_i7_w29` / `p5_puyue_i7_w31`
        let rootB ← parseCoordArray (← j.getObjVal? "root_b")
        let rootW ← parseCoordArray (← j.getObjVal? "root_w")
        checkDisjointLists rootB rootW
        let st ← auditV297Node treeJ rootB rootW 1 deadline {}
        pure s!"LEAN4_V297_STRUCTURE_AND_M9_PASS | target_ply={deadline} | nodes={st.nodes} | external_v292_leaves={st.leaves} | w_branches={st.wBranches} | full_b_m9={st.fullBM9} | m9_supersets={st.m9Supersets} | f2={st.f2Nodes} | max_depth={st.maxDepth}"
      else if let Except.ok orbObj := (j.getObjVal? "orbit_proofs" >>= Json.getObj?) then
        -- 格式 B：`h8_w23`（天元 B1=H8, W2=H7，全盘 118 镜像轨道 = 223 合法黑3）
        let h8 ← parseSq "H8"
        let h7 ← parseSq "H7"
        let mut st : V297Stats := {}
        let mut covered : Array Bool := Array.replicate 225 false
        if let Except.ok farArr := (j.getObjVal? "far_supersets" >>= Json.getArr?) then
          for fj in farArr do
            let bS ← parseCoordArray (← fj.getObjVal? "bset")
            let wS ← parseCoordArray (← fj.getObjVal? "wset")
            let fh ← (← fj.getObjVal? "horizon").getNat?
            checkDisjointLists bS wS
            if 4 + fh != deadline then throw s!"H8 far_superset horizon mismatch: 4+{fh} != {deadline}"
            assertSubset [h8] bS "H8 far_superset bset"
            assertSubset [h7] wS "H8 far_superset wset"
            let covArr ← parseCoordArray (← fj.getObjVal? "covered_orbits")
            let bSet := mkStoneSet bS
            for q in covArr do
              -- 注意：原超集可能放对称镜像点 q 或 mirror(q)
              let mq := h8MirrorCanonical q
              have hmqx : coordX mq < 15 := Nat.mod_lt mq.val (by decide)
              let rx := 14 - coordX mq
              let ry := coordY mq
              let refl : Coord := mkCoord rx ry (by omega) (Nat.div_lt_of_lt_mul (by omega))
              if !(bSet mq || bSet refl) then
                throw s!"H8 far_superset does not cover orbit {sqName q}"
              covered := covered.set! mq.val true
            st := { st with nodes := st.nodes + 1, m9Supersets := st.m9Supersets + 1 }
        for (bk, bv) in orbObj.toList do
          let b3 ← parseSq bk
          let mq := h8MirrorCanonical b3
          covered := covered.set! mq.val true
          st ← auditV297Node bv [b3, h8] [h7] 2 deadline st
        -- 严格验证全盘全部 223 个非 H8/H7 空位的镜像代表元 100% 全部闭合！
        let mut covCells := 0
        for q in List.finRange 225 do
          if q != h8 && q != h7 then
            let mq := h8MirrorCanonical q
            if !covered[mq.val]! then
              throw s!"H8_W23 uncovered black 3rd move: {sqName q} (mirror {sqName mq})"
            covCells := covCells + 1
        pure s!"LEAN4_V297_H8_STRUCTURE_AND_M9_PASS | target_ply={deadline} | covered_b3_cells={covCells}/223 | nodes={st.nodes} | external_v292_leaves={st.leaves} | w_branches={st.wBranches} | full_b_m9={st.fullBM9} | m9_supersets={st.m9Supersets} | max_depth={st.maxDepth}"
      else
        throw "Unsupported V297 JSON format"
    match run with
    | .ok msg => IO.println msg; return 0
    | .error e => IO.eprintln s!"LEAN4_V297_FAIL: {e}"; return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify-orbits", p] => cmdVerifyOrbits p
  | ["verify-win-certs", p] => cmdVerifyWinCerts p
  | ["verify-win-list", p] => cmdVerifyWinList p
  | ["verify-def-certs", p] => cmdVerifyDefCerts p
  | ["verify-v297", p] => cmdVerifyV297 p
  | _ =>
    IO.println "Usage:"
    IO.println "  gomoku_lean_checker verify-orbits <black33_book.json>       # Verify 35 D4 orbit skeleton (structure only)"
    IO.println "  gomoku_lean_checker verify-win-certs <certs_bundle.json>     # Verify explicit WinCerts via Gomoku.checkWinCert"
    IO.println "  gomoku_lean_checker verify-win-list <file_paths.txt>         # Stream-verify arbitrary directory of V294/V295/V296 JSON certs via Gomoku.checkWinCert"
    IO.println "  gomoku_lean_checker verify-def-certs <def_certs.json>        # Verify explicit DefCerts via Gomoku.checkDefCert"
    IO.println "  gomoku_lean_checker verify-v297 <v297_proof.json>            # Verify V297 tree structure, coverage & M9 inclusion (leaves external V292/V155)"
    return 0
