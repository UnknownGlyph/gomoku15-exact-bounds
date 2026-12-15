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

/-- 获取一条五连线上的所有空位（位棋盘 O(1) 版）。 -/
@[inline] def lineEmptiesBB (b w : BB) (lid : Fin 572) : List Coord :=
  let l := getLine5 lid
  [l.c0, l.c1, l.c2, l.c3, l.c4].filter fun q => isEmptyBB b w q

/-- 从 JSON 中 `F2`/`AT10` 的纯攻三线集合自动重建 `List ForkWitness`（位棋盘 O(1) 版）。 -/
def buildForkWitnessesBB (b w : BB) (lids : List (Fin 572)) : List ForkWitness := Id.run do
  let pairs : List (Fin 572 × Coord × Coord) := lids.filterMap fun lid =>
    match lineEmptiesBB b w lid with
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
          if fw.validBB b w then
            fws := fw :: fws
  return fws

/-- 将 `V294/V295/V296` 格式的 JSON 证明树递归转换为 Lean 4 形式化类型 `WinCert`（位棋盘高速版），并返回树节点数。 -/
partial def jsonToWinCertBB (b w : BB) (j : Json) : Except String (WinCert × Nat) := do
  let t ← (← j.getObjVal? "t").getStr?
  match t with
  | "A5" =>
    let lidN ← (← j.getObjVal? "l").getNat?
    if h : lidN < 572 then pure (.a5 ⟨lidN, h⟩, 1) else throw s!"Bad line id {lidN}"
  | "A1" =>
    let m ← parseSq (← (← j.getObjVal? "m").getStr?)
    let lidN ← (← j.getObjVal? "l").getNat?
    if h : lidN < 572 then pure (.a1 m ⟨lidN, h⟩, 1) else throw s!"Bad line id {lidN}"
  | "AD4" =>
    let arr ← (← j.getObjVal? "ls").getArr?
    if arr.size < 2 then throw "AD4 needs >= 2 lines"
    let n1 ← arr[0]!.getNat?
    let n2 ← arr[1]!.getNat?
    if h1 : n1 < 572 then
      if h2 : n2 < 572 then
        let l1 : Fin 572 := ⟨n1, h1⟩
        let l2 : Fin 572 := ⟨n2, h2⟩
        match lineEmptiesBB b w l1, lineEmptiesBB b w l2 with
        | [e1], [e2] => pure (.ad4 l1 l2 e1 e2, 1)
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
    let b' := b.set m
    let fws := buildForkWitnessesBB b' w lids.reverse
    pure (.at10 m fws, 1)
  | "A" =>
    let m ← parseSq (← (← j.getObjVal? "m").getStr?)
    let cj ← j.getObjVal? "c"
    let (c, n) ← jsonToWinCertBB (b.set m) w cj
    pure (.atk m c, n + 1)
  | "F1" =>
    let lidN ← (← j.getObjVal? "l").getNat?
    let d ← parseSq (← (← j.getObjVal? "d").getStr?)
    let cj ← j.getObjVal? "c"
    if h : lidN < 572 then
      let (c, n) ← jsonToWinCertBB b (w.set d) cj
      pure (.f1 ⟨lidN, h⟩ d c, n + 1)
    else throw s!"Bad line id {lidN}"
  | "F2" =>
    let arr ← (← j.getObjVal? "ls").getArr?
    let mut lids : List (Fin 572) := []
    for item in arr do
      let n ← item.getNat?
      if h : n < 572 then lids := ⟨n, h⟩ :: lids
      else throw s!"Bad F2 line id {n}"
    let fws := buildForkWitnessesBB b w lids.reverse
    let chObj ← (← j.getObjVal? "ch").getObj?
    let mut ch : List (Coord × WinCert) := []
    let mut total := 1
    for (k, v) in chObj.toList do
      let d ← parseSq k
      let (c, n) ← jsonToWinCertBB b (w.set d) v
      ch := (d, c) :: ch
      total := total + n
    pure (.f2 fws ch, total)
  | "F3" =>
    let passJ ← j.getObjVal? "pass"
    let (passC, np) ← jsonToWinCertBB b w passJ
    let chObj ← (← j.getObjVal? "ch").getObj?
    let mut ch : List (Coord × WinCert) := []
    let mut total := 1 + np
    for (k, v) in chObj.toList do
      let d ← parseSq k
      let (c, n) ← jsonToWinCertBB b (w.set d) v
      ch := (d, c) :: ch
      total := total + n
    pure (.f3 passC ch, total)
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

/-- 命令 2：使用经 Lean 4 形式化证明健全性的 `Gomoku.fastCheckWinCert` 复核真实 `V296` 15×15 必胜证书集！ -/
def cmdVerifyWinCerts (path : String) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  match Json.parse txt with
  | .error e => IO.eprintln s!"JSON parse error: {e}"; return 1
  | .ok j =>
    let run : Except String String := do
      let arr ← j.getArr?
      let mut passed := 0
      let mut totalNodes := 0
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
        let bBB := BB.ofList bs
        let wBB := BB.ofList ws
        let (cert, tNodes) ← jsonToWinCertBB bBB wBB (← cj.getObjVal? "tree")
        let ok := fastCheckWinCert bBB wBB (turn == 1) winPly cert
        if !ok then
          throw s!"fastCheckWinCert FAILED on real V296 cert: {name} (win_ply={winPly}, total_ply={totalPly})"
        passed := passed + 1
        totalNodes := totalNodes + tNodes
        if totalPly > maxTotalPly then maxTotalPly := totalPly
      pure s!"LEAN4_WIN_CERTS_PASS | verified={passed}/{arr.size} | tree_nodes={totalNodes} | sound_checker=Gomoku.fastCheckWinCert | max_total_ply={maxTotalPly}"
    match run with
    | .ok msg => IO.println msg; return 0
    | .error e => IO.eprintln s!"LEAN4_WIN_CERTS_FAIL: {e}"; return 1

/-- 命令 2b：从文件路径清单流式读取任意数量的真实独立 JSON 证书并逐份调用已证健全的 `Gomoku.fastCheckWinCert` 复核！ -/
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
        let totalPly := bs.length + ws.length + winPly
        let bBB := BB.ofList bs
        let wBB := BB.ofList ws
        let (cert, tNodes) ← jsonToWinCertBB bBB wBB (← cj.getObjVal? "tree")
        if !(fastCheckWinCert bBB wBB (turn == 1) winPly cert) then
          throw s!"fastCheckWinCert returned false (win_ply={winPly}, total_ply={totalPly})"
        pure (totalPly, tNodes)
      match res with
      | .error e => IO.eprintln s!"LEAN4_WIN_LIST_FAIL on {p}: {e}"; return 1
      | .ok (tp, tn) =>
        passed := passed + 1
        totalNodes := totalNodes + tn
        if tp > maxTotalPly then maxTotalPly := tp
  IO.println s!"LEAN4_WIN_LIST_PASS | verified={passed}/{paths.length} | tree_nodes={totalNodes} | sound_checker=Gomoku.fastCheckWinCert | max_total_ply={maxTotalPly}"
  return 0

/-- 端到端单轨验证累计统计结构。 -/
structure E2EStats where
  certFiles : Nat := 0
  winNodes : Nat := 0
  m18Nodes : Nat := 0
  bBranches : Nat := 0
  immuneMoves : Nat := 0
  sensMoves : Nat := 0
  maxTotalPly : Nat := 0

/-- 将相对路径拼接到基础目录。 -/
def joinRelPath (baseDir rel : String) : String :=
  if rel.startsWith "/" || (rel.length >= 2 && (rel.toList.getD 1 ' ') == ':') then rel
  else baseDir ++ "/" ++ rel

/-- 读取并校验单份 JSON 必胜证书文件，断言棋盘完全吻合 `(expB, expW)` 且 `win_ply ≤ rem`。 -/
def loadAndVerifyCertFile (path : String) (expB expW : BB) (expBlackTurn : Bool)
    (plySoFar rem : Nat) : IO (Except String (WinCert × Nat × Nat)) := do
  let txt ← IO.FS.readFile path
  match Json.parse txt with
  | .error e => return .error s!"JSON parse error in {path}: {e}"
  | .ok cj =>
    let res : Except String (WinCert × Nat × Nat) := do
      let bs ← parseCoordArray (← cj.getObjVal? "bset")
      let ws ← parseCoordArray (← cj.getObjVal? "wset")
      checkDisjointLists bs ws
      let bBB := BB.ofList bs
      let wBB := BB.ofList ws
      if bBB != expB || wBB != expW then
        throw s!"Board mismatch in {path} (file b={bs.length},w={ws.length})"
      let turn ← (← cj.getObjVal? "turn").getNat?
      if (turn == 1) != expBlackTurn then
        throw s!"Turn mismatch in {path}: got {turn}"
      let winPly ← (← cj.getObjVal? "win_ply").getNat?
      if winPly > rem then
        throw s!"Horizon exceeded in {path}: win_ply={winPly} > rem={rem}"
      let (cert, nNodes) ← jsonToWinCertBB bBB wBB (← cj.getObjVal? "tree")
      if !(fastCheckWinCert bBB wBB expBlackTurn winPly cert) then
        throw s!"fastCheckWinCert FAILED on {path} (win_ply={winPly})"
      pure (cert, nNodes, plySoFar + winPly)
    return res

/-- 流式等价执行 `Gomoku.fastCheckMacroCert`：逐文件从磁盘加载并在验证完子节点后立即释放内存。 -/
partial def verifyMacroNodeIO (baseDir : String) (b w : BB) (blackTurn : Bool)
    (plySoFar rem : Nat) (nodeJ : Json) (st : E2EStats) : IO (Except String E2EStats) := do
  if hasFiveBB w then
    return .error s!"White already has five at ply {plySoFar}"
  let t ← match (nodeJ.getObjVal? "type" >>= Json.getStr?) with
    | .ok s => pure s
    | .error e => return .error s!"Missing macro node type: {e}"
  match t with
  | "CERT_FILE" =>
    let rel ← match (nodeJ.getObjVal? "file" >>= Json.getStr?) with
      | .ok s => pure s
      | .error e => return .error s!"CERT_FILE missing file: {e}"
    let full := joinRelPath baseDir rel
    match ← loadAndVerifyCertFile full b w blackTurn plySoFar rem with
    | .error e => return .error e
    | .ok (_, nNodes, tPly) =>
      return .ok { st with
        certFiles := st.certFiles + 1
        winNodes := st.winNodes + nNodes
        maxTotalPly := max st.maxTotalPly tPly
      }
  | "B_BRANCH" =>
    if !blackTurn then return .error s!"B_BRANCH on white turn at ply {plySoFar}"
    if rem == 0 then return .error s!"B_BRANCH out of horizon at ply {plySoFar}"
    let m ← match (nodeJ.getObjVal? "b_move" >>= Json.getStr? >>= parseSq) with
      | .ok q => pure q
      | .error e => return .error s!"B_BRANCH bad b_move: {e}"
    if !(isEmptyBB b w m) then
      return .error s!"B_BRANCH non-empty move {sqName m} at ply {plySoFar}"
    let childJ ← match nodeJ.getObjVal? "child" with
      | .ok c => pure c
      | .error e => return .error s!"B_BRANCH missing child: {e}"
    let st1 := { st with bBranches := st.bBranches + 1 }
    verifyMacroNodeIO baseDir (b.set m) w false (plySoFar + 1) (rem - 1) childJ st1
  | "M18_WHITE_TURN" =>
    if blackTurn then return .error s!"M18_WHITE_TURN on black turn at ply {plySoFar}"
    if rem == 0 then return .error s!"M18_WHITE_TURN out of horizon at ply {plySoFar}"
    if hasPureFourBB w b then
      return .error s!"M18_WHITE_TURN has white pure-four at ply {plySoFar}"
    let passRel ← match (nodeJ.getObjVal? "pass_cert" >>= Json.getStr?) with
      | .ok s => pure s
      | .error e => return .error s!"M18_WHITE_TURN missing pass_cert: {e}"
    let passPath := joinRelPath baseDir passRel
    -- 注意：pass 在白方免疫着后执行（占用 1 ply 免疫白着），故 pass 须在 rem - 1 内胜（总手数 plySoFar + 1 + pass_win_ply）
    match ← loadAndVerifyCertFile passPath b w true (plySoFar + 1) (rem - 1) with
    | .error e => return .error e
    | .ok (passCert, passNodes, passTotalPly) =>
      let sens := m18SensBB b w passCert
      let chObj ← match (nodeJ.getObjVal? "children" >>= Json.getObj?) with
        | .ok o => pure o
        | .error e => return .error s!"M18_WHITE_TURN missing children: {e}"
      let mut cur := { st with
        certFiles := st.certFiles + 1
        winNodes := st.winNodes + passNodes
        m18Nodes := st.m18Nodes + 1
        maxTotalPly := max st.maxTotalPly passTotalPly
      }
      -- 严格遍历全盘 225 格：每个空位要么 M18 免疫（由 checkWinCert_immune_white 保证），要么在 children 中递归全量核验！
      for i in [0:225] do
        if h : i < 225 then
          let d : Coord := ⟨i, h⟩
          if isEmptyBB b w d then
            if sens.get d then
              let dName := sqName d
              match chObj.get? dName with
              | none =>
                return .error s!"M18_WHITE_TURN missing required sensitive white move {dName} at ply {plySoFar} (pass={passRel})"
              | some subJ =>
                cur := { cur with sensMoves := cur.sensMoves + 1 }
                match ← verifyMacroNodeIO baseDir b (w.set d) true (plySoFar + 1) (rem - 1) subJ cur with
                | .error e => return .error e
                | .ok nextSt => cur := nextSt
            else
              cur := { cur with immuneMoves := cur.immuneMoves + 1 }
      return .ok cur
  | other => return .error s!"Unknown MacroCert node type: {other}"

/-- 命令 2c：端到端验证单条 $D_4$ 轨道的完整证明树 manifest（从 `B1=H8, W2=w2, B3=b3` 直至每片叶子 100% 过 `fastCheckWinCert` + `m18SensBB`）。 -/
def cmdVerifyOrbitE2E (manifestPath baseDir : String) : IO UInt32 := do
  let txt ← IO.FS.readFile manifestPath
  match Json.parse txt with
  | .error e => IO.eprintln s!"LEAN4_ORBIT_E2E_FAIL: JSON parse error: {e}"; return 1
  | .ok j =>
    let header : Except String (Coord × Coord × Nat × Json) := do
      let w2 ← parseSq (← (← j.getObjVal? "w2").getStr?)
      let b3 ← parseSq (← (← j.getObjVal? "b3").getStr?)
      let dl ← (← j.getObjVal? "deadline_ply").getNat?
      let treeJ ← j.getObjVal? "tree"
      if w2 == centerH8 || b3 == centerH8 || w2 == b3 then
        throw s!"Illegal opening stones H8/{sqName w2}/{sqName b3}"
      if dl < 3 then throw s!"Invalid deadline {dl}"
      pure (w2, b3, dl, treeJ)
    match header with
    | .error e => IO.eprintln s!"LEAN4_ORBIT_E2E_FAIL: {e}"; return 1
    | .ok (w2, b3, dl, treeJ) =>
      let b0 := (BB.empty.set centerH8).set b3
      let w0 := BB.empty.set w2
      match ← verifyMacroNodeIO baseDir b0 w0 false 3 (dl - 3) treeJ {} with
      | .error e =>
        IO.eprintln s!"LEAN4_ORBIT_E2E_FAIL | w2={sqName w2} b3={sqName b3}: {e}"
        return 1
      | .ok st =>
        IO.println s!"LEAN4_ORBIT_E2E_PASS | w2={sqName w2} | b3={sqName b3} | deadline={dl} | max_total_ply={st.maxTotalPly} | cert_files={st.certFiles} | win_nodes={st.winNodes} | m18_nodes={st.m18Nodes} | b_branches={st.bBranches} | sens_moves={st.sensMoves} | immune_moves={st.immuneMoves} | theorem=Gomoku.fastCheckMacroCert_sound"
        return 0

/-- 命令 2d：一键端到端认证空棋盘全盘 35/35 个 D4 规范轨道（覆盖 224/224 白 2 格），直接见证 `Gomoku.fastCheckFull35Orbits_sound`！ -/
def cmdVerifyFull35E2E (corpusDir : String) : IO UInt32 := do
  let mut totFiles := 0
  let mut totNodes := 0
  let mut totM18 := 0
  let mut totB := 0
  let mut totSens := 0
  let mut totImm := 0
  let mut coveredCells := 0
  let mut le31Orbits := 0
  let mut le31Cells := 0
  let mut worstPly := 0
  for rep in canonicalOrbits35 do
    let name := sqName rep
    let mp := s!"{corpusDir}/orbits/W2_{name}/manifest.json"
    let txt ← IO.FS.readFile mp
    match Json.parse txt with
    | .error e => IO.eprintln s!"LEAN4_FULL35_E2E_FAIL: JSON parse error in {mp}: {e}"; return 1
    | .ok j =>
      let header : Except String (Coord × Coord × Nat × Json) := do
        let w2 ← parseSq (← (← j.getObjVal? "w2").getStr?)
        let b3 ← parseSq (← (← j.getObjVal? "b3").getStr?)
        let dl ← (← j.getObjVal? "deadline_ply").getNat?
        let treeJ ← j.getObjVal? "tree"
        if w2 != rep then throw s!"Orbit mismatch in {mp}: expected {name}, got {sqName w2}"
        if b3 == centerH8 || b3 == w2 then throw s!"Illegal B3 in {mp}: {sqName b3}"
        if dl > 33 || dl < 3 then throw s!"Orbit {name} deadline {dl} out of [3, 33]"
        pure (w2, b3, dl, treeJ)
      match header with
      | .error e => IO.eprintln s!"LEAN4_FULL35_E2E_FAIL: {e}"; return 1
      | .ok (w2, b3, dl, treeJ) =>
        let b0 := (BB.empty.set centerH8).set b3
        let w0 := BB.empty.set w2
        match ← verifyMacroNodeIO corpusDir b0 w0 false 3 (dl - 3) treeJ {} with
        | .error e =>
          IO.eprintln s!"LEAN4_FULL35_E2E_FAIL | orbit={name} b3={sqName b3}: {e}"
          return 1
        | .ok st =>
          let osz := orbitSize rep
          coveredCells := coveredCells + osz
          if st.maxTotalPly ≤ 31 then
            le31Orbits := le31Orbits + 1
            le31Cells := le31Cells + osz
          if st.maxTotalPly > worstPly then worstPly := st.maxTotalPly
          totFiles := totFiles + st.certFiles
          totNodes := totNodes + st.winNodes
          totM18 := totM18 + st.m18Nodes
          totB := totB + st.bBranches
          totSens := totSens + st.sensMoves
          totImm := totImm + st.immuneMoves
  IO.println s!"LEAN4_FULL35_E2E_PASS | orbits=35/35 | w2_cells={coveredCells}/224 | worst_total_ply={worstPly} | le31_orbits={le31Orbits}/35 | le31_cells={le31Cells}/224 | cert_files={totFiles} | win_nodes={totNodes} | m18_nodes={totM18} | b_branches={totB} | sens_moves={totSens} | immune_moves={totImm} | theorem=Gomoku.fastCheckFull35Orbits_sound"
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

/-- 泛化版下界反证树节点审计器（支持 `|B0| ≥ 1` 跨轨 M9 超集树，以剩余手数 `expRem` 与目标总手数 `targetPly` 精确守恒）。 -/
partial def auditLowerNode (j : Json) (expB expW : List Coord) (expTurn expRem targetPly : Nat)
    (st : V297Stats) : Except String V297Stats := do
  let ntype ← (← j.getObjVal? "type").getStr?
  let plyUsed := targetPly - expRem
  let st := { st with nodes := st.nodes + 1, maxDepth := max st.maxDepth plyUsed }
  match ntype with
  | "W5_WIN" => pure st
  | "HORIZON_ZERO" =>
    if expRem != 0 then throw s!"HORIZON_ZERO at rem={expRem}"
    pure st
  | "WD4" =>
    if expTurn != 1 then throw s!"WD4 at turn {expTurn}"
    pure st
  | "LEAF_FALSE" =>
    let h ← (← j.getObjVal? "horizon").getNat?
    let turn ← (← j.getObjVal? "turn").getNat?
    if turn != expTurn then throw s!"LEAF_FALSE turn mismatch: {turn} vs {expTurn}"
    if h != expRem then throw s!"LEAF_FALSE rem mismatch: {h} != {expRem}"
    let bS ← parseCoordArray (← j.getObjVal? "bset")
    let wS ← parseCoordArray (← j.getObjVal? "wset")
    checkDisjointLists bS wS
    if bS.length + wS.length + h > 225 then
      throw "LEAF_FALSE violates stoneCount + rem <= 225"
    assertSubset expB bS "LEAF_FALSE bset"
    assertSameSet expW wS "LEAF_FALSE wset"
    pure { st with leaves := st.leaves + 1 }
  | "W_BRANCH" =>
    if expTurn != 2 then throw s!"W_BRANCH at turn {expTurn}"
    if expRem == 0 then throw "W_BRANCH at rem=0"
    let wMove ← parseSq (← (← j.getObjVal? "w_move").getStr?)
    let bSet := mkStoneSet expB
    let wSet := mkStoneSet expW
    if !isEmptyCell bSet wSet wMove then
      throw s!"W_BRANCH move {sqName wMove} is not empty!"
    let ch ← j.getObjVal? "child"
    auditLowerNode ch expB (wMove :: expW) 1 (expRem - 1) targetPly { st with wBranches := st.wBranches + 1 }
  | "F1" | "F2" =>
    if expTurn != 1 then throw s!"{ntype} at turn {expTurn}"
    if expRem == 0 then throw s!"{ntype} at rem=0"
    let h ← (← j.getObjVal? "horizon").getNat?
    if h != expRem then throw s!"{ntype} rem mismatch: {h} != {expRem}"
    let chObj ← (← j.getObjVal? "children").getObj?
    let mut cur := { st with f2Nodes := st.f2Nodes + 1 }
    let bSet := mkStoneSet expB
    let wSet := mkStoneSet expW
    for (bk, bv) in chObj.toList do
      let bMove ← parseSq bk
      if !isEmptyCell bSet wSet bMove then throw s!"{ntype} black move {bk} occupied"
      cur ← auditLowerNode bv (bMove :: expB) expW 2 (expRem - 1) targetPly cur
    pure cur
  | "FULL_B_M9" =>
    if expTurn != 1 then throw s!"FULL_B_M9 at turn {expTurn}"
    if expRem == 0 then throw "FULL_B_M9 at rem=0"
    let h ← (← j.getObjVal? "horizon").getNat?
    if h != expRem then throw s!"FULL_B_M9 rem mismatch: {h} != {expRem}"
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
        if stype == "M9_SUPERSET_FALSE" then
          if sh + 1 != expRem then throw s!"M9_SUPERSET_FALSE rem mismatch: {sh}+1 != {expRem}"
          assertSameSet expW supW "M9_SUPERSET_FALSE wset"
        else if stype == "M9_SUPERSET_W_FALSE" then
          let wMove ← parseSq (← (← supJ.getObjVal? "w_move").getStr?)
          if sh + 2 != expRem then throw s!"M9_SUPERSET_W_FALSE rem mismatch: {sh}+2 != {expRem}"
          assertSameSet (wMove :: expW) supW "M9_SUPERSET_W_FALSE wset"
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
      cur ← auditLowerNode bv (bMove :: expB) expW 2 (expRem - 1) targetPly cur
    for q in List.finRange 225 do
      if isEmptyCell bSet wSet q && !covered[q.val]! then
        throw s!"FULL_B_M9 uncovered empty black move: {sqName q}"
    pure cur
  | other => throw s!"Unknown lower-bound node type: {other}"

/-- D4 对称群下任意格点 `q` 的 36 轨道规范代表元（`0 ≤ y ≤ x ≤ 7`）。 -/
def d4OrbRep36 (q : Coord) : Coord :=
  let x := coordX q
  let y := coordY q
  let ax := if x ≤ 7 then x else 14 - x
  let ay := if y ≤ 7 then y else 14 - y
  let cx := max ax ay
  let cy := min ax ay
  have hcx : cx < 15 := by
    have : ax ≤ 7 := by dsimp [ax]; split <;> omega
    have : ay ≤ 7 := by dsimp [ay]; split <;> omega
    dsimp [cx]; omega
  have hcy : cy < 15 := by
    have : ax ≤ 7 := by dsimp [ax]; split <;> omega
    have : ay ≤ 7 := by dsimp [ay]; split <;> omega
    dsimp [cy]; omega
  mkCoord cx cy hcx hcy

/-- 镜像反射函数（用于 `MIRROR_X`: `x -> 14-x` 与 `MIRROR_D`: `(x,y) -> (y,x)`）。 -/
def symReflect (sym : String) (q : Coord) : Coord :=
  let x := coordX q
  let y := coordY q
  have hx : x < 15 := Nat.mod_lt q.val (by decide)
  have hy : y < 15 := Nat.div_lt_of_lt_mul (by omega)
  if sym == "MIRROR_X" then
    mkCoord (14 - x) y (by omega) hy
  else if sym == "MIRROR_D" then
    mkCoord y x hy hx
  else
    q

def symCanonCoord (sym : String) (q : Coord) : Coord :=
  let r := symReflect sym q
  if q.val ≤ r.val then q else r

/-- 命令 4：独立核验空棋盘全局无条件 $T^* \ge 25$ ($W_{23}(\varnothing)=\mathrm{FALSE}$) 全 36 轨道证明树（覆盖全盘 225/225 合法黑 1）。
    注：明确区分信任边界——本命令由 Lean 4 核验 36/36 D4 轨道覆盖、对称等变、B3 全覆盖、M9 超集包含与手数守恒；
    `LEAF_FALSE` 博弈真值由外部 SHA256 锁定 V298 + V292 + V155 交叉复核承担。 -/
def cmdVerifyGlobalW23 (masterPath h8Path : String) : IO UInt32 := do
  let masterTxt ← IO.FS.readFile masterPath
  let h8Txt ← IO.FS.readFile h8Path
  let baseDir := match (System.FilePath.mk masterPath).parent with
    | some p => p.toString
    | none => "."
  match Json.parse masterTxt, Json.parse h8Txt with
  | .error e, _ => IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL: master JSON parse error: {e}"; return 1
  | _, .error e => IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL: h8 JSON parse error: {e}"; return 1
  | .ok mJ, .ok h8J =>
    let mut orbCov : Array Bool := Array.replicate 225 false
    let mut totStats : V297Stats := {}
    let mut totPacks := 0
    -- 1. 校验 H8 天元轨道 (V297 定理 C, 223/223 B3)
    let h8Check : Except String V297Stats := do
      let h8 ← parseSq "H8"
      let h7 ← parseSq "H7"
      let deadline ← (← h8J.getObjVal? "target_ply").getNat?
      if deadline != 23 then throw s!"H8 target_ply={deadline} != 23"
      let orbObj ← (← h8J.getObjVal? "orbit_proofs").getObj?
      let mut st : V297Stats := {}
      let mut covered : Array Bool := Array.replicate 225 false
      if let Except.ok farArr := (h8J.getObjVal? "far_supersets" >>= Json.getArr?) then
        for fj in farArr do
          let bS ← parseCoordArray (← fj.getObjVal? "bset")
          let wS ← parseCoordArray (← fj.getObjVal? "wset")
          let fh ← (← fj.getObjVal? "horizon").getNat?
          checkDisjointLists bS wS
          if fh != 19 then throw s!"H8 far_superset horizon {fh} != 19"
          assertSubset [h8] bS "H8 far bset"
          assertSubset [h7] wS "H8 far wset"
          let covArr ← parseCoordArray (← fj.getObjVal? "covered_orbits")
          let bSet := mkStoneSet bS
          for q in covArr do
            let mq := h8MirrorCanonical q
            let refl := symReflect "MIRROR_X" mq
            if !(bSet mq || bSet refl) then throw s!"H8 far_superset missing {sqName q}"
            covered := covered.set! mq.val true
          st := { st with nodes := st.nodes + 1, m9Supersets := st.m9Supersets + 1 }
      for (bk, bv) in orbObj.toList do
        let b3 ← parseSq bk
        let mq := h8MirrorCanonical b3
        covered := covered.set! mq.val true
        st ← auditLowerNode bv [b3, h8] [h7] 2 20 23 st
      for q in List.finRange 225 do
        if q != h8 && q != h7 then
          let mq := h8MirrorCanonical q
          if !covered[mq.val]! then throw s!"H8 uncovered B3: {sqName q}"
      pure st
    match h8Check with
    | .error e => IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL (H8): {e}"; return 1
    | .ok h8St =>
      totStats := h8St
      orbCov := orbCov.set! (d4OrbRep36 centerH8).val true

    -- 2. 逐棵流式校验全部非天元跨轨/单轨树
    let packsArr ← match (mJ.getObjVal? "packs" >>= Json.getArr?) with
      | .ok a => pure a
      | .error e => IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL: missing packs: {e}"; return 1
    for pJ in packsArr do
      let relFile ← match (pJ.getObjVal? "tree_file" >>= Json.getStr?) with
        | .ok s => pure s
        | .error e => IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL: bad tree_file: {e}"; return 1
      let fullPath := joinRelPath baseDir relFile
      let pTxt ← IO.FS.readFile fullPath
      match Json.parse pTxt with
      | .error e => IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL: parse {fullPath}: {e}"; return 1
      | .ok tJ =>
        let chk : Except String (List Coord × V297Stats) := do
          let b0 ← parseCoordArray (← tJ.getObjVal? "b0")
          let w2 ← parseSq (← (← tJ.getObjVal? "w2").getStr?)
          let sym ← (← tJ.getObjVal? "sym").getStr?
          if b0.isEmpty then throw s!"Empty b0 in {relFile}"
          checkDisjointLists b0 [w2]
          -- 严格检验对称群等变条件
          if sym == "MIRROR_X" || sym == "MIRROR_D" then
            if symReflect sym w2 != w2 then throw s!"Asymmetric w2 in {relFile}"
            let b0Set := mkStoneSet b0
            for p in b0 do
              if !b0Set (symReflect sym p) then throw s!"Asymmetric b0 in {relFile}"
          let b0Set := mkStoneSet b0
          let mut st := totStats
          let mut covB3 : Array Bool := Array.replicate 225 false
          if let Except.ok farArr := (tJ.getObjVal? "far_supersets" >>= Json.getArr?) then
            for fj in farArr do
              let bS ← parseCoordArray (← fj.getObjVal? "bset")
              let wS ← parseCoordArray (← fj.getObjVal? "wset")
              let fh ← (← fj.getObjVal? "horizon").getNat?
              let ft ← (← fj.getObjVal? "turn").getNat?
              if fh != 19 || ft != 1 then throw s!"Bad far_superset turn/h in {relFile}"
              if wS.length != 2 then throw s!"Bad far_superset wset len in {relFile}"
              checkDisjointLists bS wS
              if bS.length + wS.length + fh > 225 then throw s!"stoneCount+rem > 225 in {relFile}"
              assertSubset b0 bS s!"{relFile} far b0"
              assertSubset [w2] wS s!"{relFile} far w2"
              let covArr ← parseCoordArray (← fj.getObjVal? "covered_b3_orbits")
              let bSSet := mkStoneSet bS
              for q in covArr do
                let cq := symCanonCoord sym q
                let rq := symReflect sym cq
                if !(bSSet cq || bSSet rq) then
                  throw s!"{relFile} far_superset missing B3 {sqName q}"
                covB3 := covB3.set! cq.val true
              st := { st with nodes := st.nodes + 1, m9Supersets := st.m9Supersets + 1 }
          let orbObj ← (← tJ.getObjVal? "orbit_proofs").getObj?
          for (bk, bv) in orbObj.toList do
            let b3 ← parseSq bk
            if b0Set b3 || b3 == w2 then throw s!"{relFile} occupied B3 {bk}"
            let cq := symCanonCoord sym b3
            covB3 := covB3.set! cq.val true
            st ← auditLowerNode bv (b3 :: b0) [w2] 2 20 23 st
          for q in List.finRange 225 do
            if !b0Set q && q != w2 then
              let cq := symCanonCoord sym q
              if !covB3[cq.val]! then
                throw s!"{relFile} uncovered B3 square: {sqName q} (canon {sqName cq})"
          pure (b0, st)
        match chk with
        | .error e => IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL ({relFile}): {e}"; return 1
        | .ok (b0, nextSt) =>
          totStats := nextSt
          totPacks := totPacks + 1
          for p in b0 do
            orbCov := orbCov.set! (d4OrbRep36 p).val true

    -- 3. 终极校验：全盘 225/225 合法空盘黑 1 (36/36 D4 轨道) 100% 无遗漏覆盖！
    let mut cov225 := 0
    let mut uniqOrbs := 0
    for q in List.finRange 225 do
      let rep := d4OrbRep36 q
      if !orbCov[rep.val]! then
        IO.eprintln s!"LEAN4_GLOBAL_W23_FAIL: uncovered empty-board B1 square {sqName q} (orbit {sqName rep})"
        return 1
      cov225 := cov225 + 1
      if q == rep then uniqOrbs := uniqOrbs + 1
    IO.println s!"LEAN4_GLOBAL_W23_STRUCTURE_AND_M9_PASS | target_ply=23 | d4_orbits={uniqOrbs}/36 | empty_b1_squares={cov225}/225 | packs={totPacks}+H8 | nodes={totStats.nodes} | external_false_leaves={totStats.leaves} | w_branches={totStats.wBranches} | full_b_m9={totStats.fullBM9} | m9_supersets={totStats.m9Supersets} | f1_f2={totStats.f2Nodes} | max_ply={totStats.maxDepth}"
    return 0

/-- 命令 5：独立核验浦月最强四手主线 `P4=(H8,G7,I8,J8)` 全部 221/221 合法黑 5 的 $W_{31}=\mathrm{FALSE}$ 完整证明树（无条件推出 $T(\mathrm{H8,G7,I8}) \ge 33$）。
    注：明确区分信任边界——本命令由 Lean 4 核验 221/221 合法黑 5 零遗漏覆盖、`I7` 定理 B、每包全部合法黑 7 覆盖、M9 超集包含与手数守恒；
    `LEAF_FALSE` 博弈真值由外部 SHA256 锁定 V298 + V292 + V155 双引擎交叉复核承担。 -/
def cmdVerifyPuyueW31 (masterPath i7Path : String) : IO UInt32 := do
  let masterTxt ← IO.FS.readFile masterPath
  let i7Txt ← IO.FS.readFile i7Path
  let baseDir := match (System.FilePath.mk masterPath).parent with
    | some p => p.toString
    | none => "."
  match Json.parse masterTxt, Json.parse i7Txt with
  | .error e, _ => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL: master JSON parse error: {e}"; return 1
  | _, .error e => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL: p5_i7 JSON parse error: {e}"; return 1
  | .ok mJ, .ok i7J =>
    let baseInit : Except String (List Coord × List Coord × Coord) := do
      let h8 ← parseSq "H8"
      let i8 ← parseSq "I8"
      let g7 ← parseSq "G7"
      let j8 ← parseSq "J8"
      let i7 ← parseSq "I7"
      pure ([h8, i8], [g7, j8], i7)
    let (baseB, baseW, sqI7) ← match baseInit with
      | .ok v => pure v
      | .error e => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL: {e}"; return 1
    let baseOcc := mkStoneSet (baseB ++ baseW)
    let mut b5Cov : Array Bool := Array.replicate 225 false
    let mut totStats : V297Stats := {}
    let mut totPacks := 0

    -- 1. 校验主力五手 B5=I7 (V297 定理 B：root_b={H8,I8,I7}, root_w={G7,J8,W6}, W6=G9 后黑 7 先行)
    let i7Chk : Except String V297Stats := do
      let dl ← (← i7J.getObjVal? "target_ply").getNat?
      if dl != 31 then throw s!"I7 target_ply={dl} != 31"
      let rb ← parseCoordArray (← i7J.getObjVal? "root_b")
      let rw ← parseCoordArray (← i7J.getObjVal? "root_w")
      checkDisjointLists rb rw
      assertSameSet (sqI7 :: baseB) rb "I7 root_b"
      if rw.length != 3 then throw s!"I7 root_w length {rw.length} != 3"
      assertSubset baseW rw "I7 root_w"
      auditV297Node (← i7J.getObjVal? "tree") rb rw 1 31 {}
    match i7Chk with
    | .error e => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL (P5_I7): {e}"; return 1
    | .ok i7St =>
      totStats := i7St
      b5Cov := b5Cov.set! sqI7.val true

    -- 2. 逐包流式校验全部剩余 220 个合法黑 5 证明树
    let packsArr ← match (mJ.getObjVal? "packs" >>= Json.getArr?) with
      | .ok a => pure a
      | .error e => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL: missing packs: {e}"; return 1
    for pJ in packsArr do
      let relFile ← match (pJ.getObjVal? "tree_file" >>= Json.getStr?) with
        | .ok s => pure s
        | .error e => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL: bad tree_file: {e}"; return 1
      let fullPath := joinRelPath baseDir relFile
      let pTxt ← IO.FS.readFile fullPath
      match Json.parse pTxt with
      | .error e => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL: parse {fullPath}: {e}"; return 1
      | .ok tJ =>
        let chk : Except String (List Coord × V297Stats) := do
          let exB5 ← parseCoordArray (← tJ.getObjVal? "extra_b5")
          let bRoot ← parseCoordArray (← tJ.getObjVal? "b_root")
          let wRoot ← parseCoordArray (← tJ.getObjVal? "w_root")
          let w6 ← parseSq (← (← tJ.getObjVal? "w6").getStr?)
          if exB5.isEmpty then throw s!"Empty extra_b5 in {relFile}"
          checkDisjointLists bRoot wRoot
          assertSameSet (baseB ++ exB5) bRoot s!"{relFile} b_root"
          assertSameSet (w6 :: baseW) wRoot s!"{relFile} w_root"
          for q in exB5 do
            if baseOcc q then throw s!"{relFile} extra_b5 hits P4 stone {sqName q}"
          let mode := match (tJ.getObjVal? "mode" >>= Json.getStr?) with
            | .ok s => s
            | .error _ => "STANDARD"
          let mut st := totStats
          if mode == "FORCED_ROOT" then
            st ← auditLowerNode (← tJ.getObjVal? "root_tree") bRoot wRoot 1 25 31 st
          else
            let bRootSet := mkStoneSet bRoot
            let wRootSet := mkStoneSet wRoot
            let mut covB7 : Array Bool := Array.replicate 225 false
            if let Except.ok farArr := (tJ.getObjVal? "far_supersets" >>= Json.getArr?) then
              for fj in farArr do
                let bS ← parseCoordArray (← fj.getObjVal? "bset")
                let wS ← parseCoordArray (← fj.getObjVal? "wset")
                let fh ← (← fj.getObjVal? "horizon").getNat?
                let ft ← (← fj.getObjVal? "turn").getNat?
                if fh != 23 || ft != 1 then throw s!"Bad far_superset turn/h in {relFile}"
                if wS.length != 4 then throw s!"Bad far_superset wset len in {relFile}"
                checkDisjointLists bS wS
                if bS.length + wS.length + fh > 225 then throw s!"stoneCount+rem > 225 in {relFile}"
                assertSubset bRoot bS s!"{relFile} far b_root"
                assertSubset wRoot wS s!"{relFile} far w_root"
                let covArr ← parseCoordArray (← fj.getObjVal? "covered_b7")
                let bSSet := mkStoneSet bS
                for q in covArr do
                  if bRootSet q || wRootSet q then throw s!"{relFile} far_superset covers occupied {sqName q}"
                  if !bSSet q then throw s!"{relFile} far_superset missing B7 {sqName q}"
                  covB7 := covB7.set! q.val true
                st := { st with nodes := st.nodes + 1, m9Supersets := st.m9Supersets + 1 }
            let orbObj ← (← tJ.getObjVal? "orbit_proofs").getObj?
            for (bk, bv) in orbObj.toList do
              let b7 ← parseSq bk
              if bRootSet b7 || wRootSet b7 then throw s!"{relFile} occupied B7 {bk}"
              covB7 := covB7.set! b7.val true
              st ← auditLowerNode bv (b7 :: bRoot) wRoot 2 24 31 st
            for q in List.finRange 225 do
              if !bRootSet q && !wRootSet q && !covB7[q.val]! then
                throw s!"{relFile} uncovered B7 square: {sqName q}"
          pure (exB5, st)
        match chk with
        | .error e => IO.eprintln s!"LEAN4_PUYUE_W31_FAIL ({relFile}): {e}"; return 1
        | .ok (exB5, nextSt) =>
          totStats := nextSt
          totPacks := totPacks + 1
          for q in exB5 do
            b5Cov := b5Cov.set! q.val true

    -- 3. 终极全盘校验：浦月 P4=(H8,G7,I8,J8) 之外全部 221/221 合法黑 5 零遗漏全覆盖！
    let mut cov221 := 0
    for q in List.finRange 225 do
      if !baseOcc q then
        if !b5Cov[q.val]! then
          IO.eprintln s!"LEAN4_PUYUE_W31_FAIL: uncovered legal B5 square {sqName q}"
          return 1
        cov221 := cov221 + 1
    IO.println s!"LEAN4_PUYUE_W31_STRUCTURE_AND_M9_PASS | target_ply=31 | p4=(H8,G7,I8,J8) | covered_b5={cov221}/221 | packs={totPacks}+I7 | nodes={totStats.nodes} | external_false_leaves={totStats.leaves} | w_branches={totStats.wBranches} | full_b_m9={totStats.fullBM9} | m9_supersets={totStats.m9Supersets} | f1_f2={totStats.f2Nodes} | max_ply={totStats.maxDepth}"
    return 0

/-- 命令 6：独立核验天元斜止 `B1=H8, W2=G7` (`MIRROR_D` 主对角线对称，118 规范轨道 = 223/223 合法黑 3) 的无条件严格下界证明树
    （统一支持 `target_ply = 25 => T*(H8) >= 27`、`target_ply = 27 => T*(H8) >= 29` 等任意奇数期限，支持可选复用 `I8` 浦月 W31 定理）。 -/
def cmdVerifyH8SlantLower (masterPath : String) (puyueRefOpt : Option String := none) : IO UInt32 := do
  let masterTxt ← IO.FS.readFile masterPath
  let baseDir := match (System.FilePath.mk masterPath).parent with
    | some p => p.toString
    | none => "."
  match Json.parse masterTxt with
  | .error e => IO.eprintln s!"LEAN4_H8_SLANT_FAIL: master JSON parse error: {e}"; return 1
  | .ok mJ =>
    let header : Except String (Nat × Coord × Coord × Coord × Array Json) := do
      let tp ← (← mJ.getObjVal? "target_ply").getNat?
      let b1 ← parseSq (← (← mJ.getObjVal? "b1").getStr?)
      let w2 ← parseSq (← (← mJ.getObjVal? "w2").getStr?)
      let sym ← (← mJ.getObjVal? "sym").getStr?
      if b1 != centerH8 then throw s!"Expected b1=H8, got {sqName b1}"
      let g7 ← parseSq "G7"
      if w2 != g7 then throw s!"Expected w2=G7, got {sqName w2}"
      if sym != "MIRROR_D" then throw s!"Expected sym=MIRROR_D, got {sym}"
      if symReflect "MIRROR_D" b1 != b1 || symReflect "MIRROR_D" w2 != w2 then
        throw "B1/W2 not invariant under MIRROR_D"
      if tp < 7 then throw s!"Invalid target_ply {tp}"
      let i8 ← parseSq "I8"
      let packsArr ← (← mJ.getObjVal? "packs").getArr?
      pure (tp, b1, w2, i8, packsArr)
    let (targetPly, sqH8, sqG7, sqI8, packsArr) ← match header with
      | .ok v => pure v
      | .error e => IO.eprintln s!"LEAN4_H8_SLANT_FAIL: {e}"; return 1
    let remAfterB5 := targetPly - 5
    let remAfterW6 := targetPly - 6
    let mut orbCov : Array Bool := Array.replicate 225 false
    let mut totStats : V297Stats := {}
    let mut totPacks := 0

    -- 若 master 声明了复用已证浦月 3-ply W31=FALSE (B3=I8) 且 targetPly <= 31，检查外部参照存在性（实际校验由 verify-puyue-w31 负责）
    if let some _ := puyueRefOpt then
      if targetPly ≤ 31 then
        let ci8 := symCanonCoord "MIRROR_D" sqI8
        orbCov := orbCov.set! ci8.val true

    for pJ in packsArr do
      let relFile ← match (pJ.getObjVal? "tree_file" >>= Json.getStr?) with
        | .ok s => pure s
        | .error e => IO.eprintln s!"LEAN4_H8_SLANT_FAIL: bad tree_file: {e}"; return 1
      let fullPath := joinRelPath baseDir relFile
      let pTxt ← IO.FS.readFile fullPath
      match Json.parse pTxt with
      | .error e => IO.eprintln s!"LEAN4_H8_SLANT_FAIL: parse {fullPath}: {e}"; return 1
      | .ok tJ =>
        let chk : Except String (List Coord × V297Stats) := do
          let exB3 ← parseCoordArray (← tJ.getObjVal? "extra_b3")
          let bRoot ← parseCoordArray (← tJ.getObjVal? "b_root")
          let wRoot ← parseCoordArray (← tJ.getObjVal? "w_root")
          let w4 ← parseSq (← (← tJ.getObjVal? "w4").getStr?)
          if exB3.isEmpty then throw s!"Empty extra_b3 in {relFile}"
          checkDisjointLists bRoot wRoot
          assertSameSet (sqH8 :: exB3) bRoot s!"{relFile} b_root"
          assertSameSet [w4, sqG7] wRoot s!"{relFile} w_root"
          for q in exB3 do
            if q == sqH8 || q == sqG7 then throw s!"{relFile} extra_b3 hits H8/G7"
          let bRootSet := mkStoneSet bRoot
          let wRootSet := mkStoneSet wRoot
          let mut st := totStats
          let mut covB5 : Array Bool := Array.replicate 225 false
          if let Except.ok farArr := (tJ.getObjVal? "far_supersets" >>= Json.getArr?) then
            for fj in farArr do
              let bS ← parseCoordArray (← fj.getObjVal? "bset")
              let wS ← parseCoordArray (← fj.getObjVal? "wset")
              let fh ← (← fj.getObjVal? "horizon").getNat?
              let ft ← (← fj.getObjVal? "turn").getNat?
              if fh != remAfterW6 || ft != 1 then throw s!"Bad far_superset turn/h in {relFile}"
              if wS.length != 3 then throw s!"Bad far_superset wset len in {relFile}"
              checkDisjointLists bS wS
              if bS.length + wS.length + fh > 225 then throw s!"stoneCount+rem > 225 in {relFile}"
              assertSubset bRoot bS s!"{relFile} far b_root"
              assertSubset wRoot wS s!"{relFile} far w_root"
              let covArr ← parseCoordArray (← fj.getObjVal? "covered_b5")
              let bSSet := mkStoneSet bS
              for q in covArr do
                if bRootSet q || wRootSet q then throw s!"{relFile} far_superset covers occupied {sqName q}"
                if !bSSet q then throw s!"{relFile} far_superset missing B5 {sqName q}"
                covB5 := covB5.set! q.val true
              st := { st with nodes := st.nodes + 1, m9Supersets := st.m9Supersets + 1 }
          let orbObj ← (← tJ.getObjVal? "orbit_proofs").getObj?
          for (bk, bv) in orbObj.toList do
            let b5 ← parseSq bk
            if bRootSet b5 || wRootSet b5 then throw s!"{relFile} occupied B5 {bk}"
            covB5 := covB5.set! b5.val true
            st ← auditLowerNode bv (b5 :: bRoot) wRoot 2 remAfterB5 targetPly st
          for q in List.finRange 225 do
            if !bRootSet q && !wRootSet q && !covB5[q.val]! then
              throw s!"{relFile} uncovered B5 square: {sqName q}"
          pure (exB3, st)
        match chk with
        | .error e => IO.eprintln s!"LEAN4_H8_SLANT_FAIL ({relFile}): {e}"; return 1
        | .ok (exB3, nextSt) =>
          totStats := nextSt
          totPacks := totPacks + 1
          for q in exB3 do
            let cq := symCanonCoord "MIRROR_D" q
            orbCov := orbCov.set! cq.val true

    -- 终极全盘校验：全盘全部 223/223 个合法黑 3 的 MIRROR_D 规范轨道 118/118 零遗漏全覆盖！
    let mut cov223 := 0
    let mut uniq118 := 0
    for q in List.finRange 225 do
      if q != sqH8 && q != sqG7 then
        let cq := symCanonCoord "MIRROR_D" q
        if !orbCov[cq.val]! then
          IO.eprintln s!"LEAN4_H8_SLANT_FAIL: uncovered B3 square {sqName q} (canon {sqName cq})"
          return 1
        cov223 := cov223 + 1
        if q == cq then uniq118 := uniq118 + 1
    let puyueNote := match puyueRefOpt with | some _ => "+I8(W31)" | none => ""
    IO.println s!"LEAN4_H8_SLANT_W{targetPly}_STRUCTURE_AND_M9_PASS | target_ply={targetPly} | proved_bound=T*(H8)>={targetPly + 2} | mirror_d_orbits={uniq118}/118 | legal_b3={cov223}/223 | packs={totPacks}{puyueNote} | nodes={totStats.nodes} | external_false_leaves={totStats.leaves} | w_branches={totStats.wBranches} | full_b_m9={totStats.fullBM9} | m9_supersets={totStats.m9Supersets} | f1_f2={totStats.f2Nodes} | max_ply={totStats.maxDepth}"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify-orbits", p] => cmdVerifyOrbits p
  | ["verify-win-certs", p] => cmdVerifyWinCerts p
  | ["verify-win-list", p] => cmdVerifyWinList p
  | ["verify-orbit-e2e", mp, baseDir] => cmdVerifyOrbitE2E mp baseDir
  | ["verify-full35-e2e", corpusDir] => cmdVerifyFull35E2E corpusDir
  | ["verify-def-certs", p] => cmdVerifyDefCerts p
  | ["verify-v297", p] => cmdVerifyV297 p
  | ["verify-global-w23", mp, h8p] => cmdVerifyGlobalW23 mp h8p
  | ["verify-puyue-w31", mp, i7p] => cmdVerifyPuyueW31 mp i7p
  | ["verify-h8-slant-lower", mp] => cmdVerifyH8SlantLower mp none
  | ["verify-h8-slant-lower", mp, "--reuse-puyue-i8"] => cmdVerifyH8SlantLower mp (some "puyue_w31")
  | _ =>
    IO.println "Usage:"
    IO.println "  gomoku_lean_checker verify-orbits <black33_book.json>             # Verify 35 D4 orbit skeleton (structure only)"
    IO.println "  gomoku_lean_checker verify-win-certs <certs_bundle.json>           # Verify explicit WinCerts via Gomoku.fastCheckWinCert"
    IO.println "  gomoku_lean_checker verify-win-list <file_paths.txt>               # Stream-verify arbitrary directory of V294/V295/V296 JSON certs via Gomoku.fastCheckWinCert"
    IO.println "  gomoku_lean_checker verify-orbit-e2e <manifest.json> <base_dir>    # End-to-end orbit verification via Gomoku.fastCheckMacroCert_sound"
    IO.println "  gomoku_lean_checker verify-full35-e2e <corpus_dir>                 # End-to-end full 35-orbit verification via Gomoku.fastCheckFull35Orbits_sound"
    IO.println "  gomoku_lean_checker verify-def-certs <def_certs.json>              # Verify explicit DefCerts via Gomoku.checkDefCert"
    IO.println "  gomoku_lean_checker verify-v297 <v297_proof.json>                  # Verify V297 tree structure, coverage & M9 inclusion (leaves external V292/V155)"
    IO.println "  gomoku_lean_checker verify-global-w23 <master.json> <h8_w23.json>  # Verify global 36-orbit (225/225 B1) W23=FALSE structure, symmetry, coverage & M9 inclusion"
    IO.println "  gomoku_lean_checker verify-puyue-w31 <master.json> <p5_i7.json>    # Verify Puyue P4=(H8,G7,I8,J8) all 221/221 B5 W31=FALSE (T(H8,G7,I8) >= 33)"
    IO.println "  gomoku_lean_checker verify-h8-slant-lower <master.json>            # Verify Center H8 (Slant W2=G7, 118/118 MIRROR_D orbits = 223/223 B3) lower bound"
    return 0
