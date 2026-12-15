#!/usr/bin/env python3
"""
Gomoku V298 — 天元开局无条件严格下界独立零信任审计器（参数化支持 W25 => T*(H8)>=27 与 W27 => T*(H8)>=29）：
  1. 严格检验 B1=H8, W2=G7 保 MIRROR_D 主对角线对称不变，全部 pack 精确覆盖 118/118 规范轨道 (= 223/223 合法黑 3)；
  2. 严拒 facts 日志中的全部 TIMEOUT 与 TRUE，仅接受 SHA256 精确匹配的 V298 FALSE 原子事实；
  3. 逐节点审计 M9_FAR_SUPERSET_FALSE、W_BRANCH、F1/F2、WD4、FULL_B_M9、LEAF_FALSE 与全空位覆盖和手数守恒；
  4. 调用独立旧引擎 V292 (抽样全部 pack 约 70 局) 与不可变黄金基线 V155 (抽样约 40 局) 执行双引擎零分歧交叉复核！
"""

import hashlib
import json
import os
import re
import subprocess
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

TARGET_PLY = int(os.environ.get("GOMOKU_TARGET_PLY", "25"))
OUT_DIR = os.environ.get("GOMOKU_OUT_DIR", rf"D:\download\math\gomoku_v298_h8_w{TARGET_PLY}")
FACTS_PATH = os.path.join(OUT_DIR, f"facts_h8_w{TARGET_PLY}.jsonl")
MASTER_PATH = os.path.join(OUT_DIR, f"proof_h8_w{TARGET_PLY}_master.json")
AUDIT_JSON = os.path.join(OUT_DIR, f"h8_w{TARGET_PLY}_audit.json")

V298_SRC = r"D:\download\math\gomoku15-exact-bounds\engine\gomoku_v298_hyper_solver.cpp"
V292_EXE = r"D:\download\math\gomoku15-exact-bounds\engine\bin\gomoku_v292_vct_solver.exe"
V292_SRC = r"D:\download\math\gomoku15-exact-bounds\engine\gomoku_v292_vct_solver.cpp"
V155_EXE = r"D:\download\math\gomoku_archive\gomoku_proof_raw\work\v155_baseline.exe"
V155_ENV = {**os.environ, "PATH": r"C:\msys64\ucrt64\bin;" + os.environ.get("PATH", "")}

BASE_B = ["H8"]
BASE_W = ["G7"]
REM_AFTER_W4 = TARGET_PLY - 4
REM_AFTER_B5 = TARGET_PLY - 5
REM_AFTER_W6 = TARGET_PLY - 6

LINES = []
for _y in range(15):
    for _x in range(15):
        for _dx, _dy in [(1, 0), (0, 1), (1, 1), (1, -1)]:
            if 0 <= _x + 4 * _dx < 15 and 0 <= _y + 4 * _dy < 15:
                LINES.append(tuple((_y + k * _dy) * 15 + (_x + k * _dx) for k in range(5)))
assert len(LINES) == 572


def parse_sq(s: str) -> int:
    x = ord(s[0]) - ord("A")
    y = int(s[1:]) - 1
    assert 0 <= x < 15 and 0 <= y < 15, f"Bad square {s}"
    return y * 15 + x


def sq_name(q: int) -> str:
    return chr(ord("A") + (q % 15)) + str((q // 15) + 1)


def mirror_d_sq(s: str) -> str:
    q = parse_sq(s)
    return sq_name((q % 15) * 15 + (q // 15))


def canon_mirror_d(s: str) -> str:
    r = mirror_d_sq(s)
    return s if parse_sq(s) <= parse_sq(r) else r


def has_five(sq_set) -> bool:
    for cells in LINES:
        if all(q in sq_set for q in cells):
            return True
    return False


def verify_board(bset, wset):
    bs, ws = set(bset), set(wset)
    assert len(bs) == len(bset) and len(ws) == len(wset) and not (bs & ws)
    for s in bs | ws:
        parse_sq(s)


def verify_forced_zero_trust(bset, wset, expected_kind):
    bs = {parse_sq(s) for s in bset}
    ws = {parse_sq(s) for s in wset}
    assert not has_five(bs)
    for cells in LINES:
        assert not (sum(1 for q in cells if q in bs) == 4 and not any(q in ws for q in cells))
    w4 = set()
    for cells in LINES:
        if sum(1 for q in cells if q in ws) == 4 and not any(q in bs for q in cells):
            for q in cells:
                if q not in ws:
                    w4.add(q)
    if expected_kind == "WD4":
        assert len(w4) >= 2
        return set()
    if expected_kind == "F1":
        assert len(w4) == 1
        return {sq_name(next(iter(w4)))}
    if expected_kind == "F2":
        ep = defaultdict(list)
        for cells in LINES:
            if sum(1 for q in cells if q in ws) == 3 and not any(q in bs for q in cells):
                ems = [q for q in cells if q not in ws]
                ep[ems[0]].append(ems[1])
                ep[ems[1]].append(ems[0])
        hit = None
        for u, ends in ep.items():
            uniq = list(dict.fromkeys(ends))
            if len(uniq) < 2:
                continue
            for i in range(len(uniq)):
                for j in range(i + 1, len(uniq)):
                    d = {u, uniq[i], uniq[j]}
                    hit = d if hit is None else (hit & d)
        assert hit is not None
        req = set(hit)
        for cells in LINES:
            if sum(1 for q in cells if q in bs) == 3 and not any(q in ws for q in cells):
                for q in cells:
                    if q not in bs:
                        req.add(q)
        return {sq_name(q) for q in req}
    raise AssertionError(expected_kind)


def main():
    t0 = time.time()
    v298_sha = hashlib.sha256(open(V298_SRC, "rb").read()).hexdigest()
    v292_sha = hashlib.sha256(open(V292_SRC, "rb").read()).hexdigest()
    v155_bin_sha = hashlib.sha256(open(V155_EXE, "rb").read()).hexdigest()

    false_db = {}
    rej_to = rej_true = rej_sha = total_lines = 0
    with open(FACTS_PATH, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            total_lines += 1
            r = json.loads(line)
            if r.get("solver_cpp_sha256") != v298_sha:
                rej_sha += 1
                continue
            ans = r.get("answer")
            if ans == "TIMEOUT":
                rej_to += 1
                continue
            if ans == "TRUE":
                rej_true += 1
                continue
            assert ans == "FALSE"
            verify_board(r["bset"], r["wset"])
            k = (tuple(sorted(r["bset"])), tuple(sorted(r["wset"])), int(r["turn"]), int(r["horizon"]))
            false_db[k] = r

    master = json.load(open(MASTER_PATH, "r", encoding="utf-8"))
    assert master["b1"] == "H8" and master["w2"] == "G7" and master["sym"] == "MIRROR_D"
    assert int(master["target_ply"]) == TARGET_PLY
    assert mirror_d_sq("H8") == "H8" and mirror_d_sq("G7") == "G7"

    stats = {
        "used_facts": set(),
        "tree_nodes": 0,
        "kinds": defaultdict(int),
        "max_ply_expanded": 0,
        "v292_pool": [],
        "v155_pool": [],
    }
    covered_canon = set()

    def audit_node(pname, node, bset, wset, turn, rem):
        verify_board(bset, wset)
        stats["tree_nodes"] += 1
        stats["max_ply_expanded"] = max(stats["max_ply_expanded"], TARGET_PLY - rem)
        tp = node["type"]
        stats["kinds"][tp] += 1
        if tp == "W5_WIN":
            assert has_five({parse_sq(s) for s in wset})
            return
        if tp == "HORIZON_ZERO":
            assert rem <= 0 and not has_five({parse_sq(s) for s in bset})
            return
        if tp == "WD4":
            assert turn == 1
            verify_forced_zero_trust(bset, wset, "WD4")
            return
        if tp == "LEAF_FALSE":
            assert sorted(node["bset"]) == sorted(bset)
            assert sorted(node["wset"]) == sorted(wset)
            assert int(node["turn"]) == turn and int(node["horizon"]) == rem
            assert len(bset) + len(wset) + rem <= 225
            k = (tuple(sorted(bset)), tuple(sorted(wset)), turn, rem)
            assert k in false_db, f"Missing LEAF_FALSE in {pname}: {k}"
            stats["used_facts"].add(k)
            st = int(false_db[k]["states"])
            stats["v292_pool"].append((pname, "LEAF", list(sorted(bset)), list(sorted(wset)), turn, rem, st))
            need_b = len(wset) if turn == 1 else len(wset) + 1
            if len(bset) >= need_b:
                stats["v155_pool"].append((pname, "SUB_LEAF", sorted(bset)[:need_b], list(sorted(wset)), turn, rem, st))
            return
        if tp == "W_BRANCH":
            assert turn == 2 and rem > 0
            wm = node["w_move"]
            assert wm not in bset and wm not in wset
            audit_node(pname, node["child"], bset, wset + [wm], 1, rem - 1)
            return
        if tp in ("F1", "F2"):
            assert turn == 1 and rem > 0
            req = verify_forced_zero_trust(bset, wset, tp)
            assert set(node["children"].keys()) == req
            for sq, ch in node["children"].items():
                audit_node(pname, ch, bset + [sq], wset, 2, rem - 1)
            return
        if tp == "FULL_B_M9":
            assert turn == 1 and rem > 0
            occ = set(bset) | set(wset)
            all_e = {sq_name(q) for q in range(225) if sq_name(q) not in occ}
            cov = set()
            for sc in node.get("supersets", []):
                ex_b = sc["extra_b"]
                assert ex_b and all(s in all_e for s in ex_b)
                b_sup = sorted(list(bset) + list(ex_b))
                w_sup = sorted(list(wset))
                assert len(b_sup) + len(w_sup) + (rem - 1) <= 225
                k = (tuple(b_sup), tuple(w_sup), 2, rem - 1)
                assert k in false_db, f"Missing FULL_B_M9 superset in {pname}: {k}"
                stats["used_facts"].add(k)
                st = int(false_db[k]["states"])
                stats["v292_pool"].append((pname, "M9_SUP", b_sup, w_sup, 2, rem - 1, st))
                need_b = len(w_sup) + 1
                if len(b_sup) >= need_b:
                    stats["v155_pool"].append((pname, "M9_SUB", b_sup[:need_b], w_sup, 2, rem - 1, st))
                cov.update(ex_b)
            for sq, ch in node.get("singles", {}).items():
                assert sq in all_e
                audit_node(pname, ch, bset + [sq], wset, 2, rem - 1)
                cov.add(sq)
            assert all_e == cov, f"{pname} uncovered FULL_B_M9: {len(all_e - cov)}"
            return
        raise AssertionError(tp)

    for pmeta in master["packs"]:
        pname = pmeta["pack_name"]
        doc = json.load(open(os.path.join(OUT_DIR, pmeta["tree_file"]), "r", encoding="utf-8"))
        ex_b3 = doc["extra_b3"]
        b_root = doc["b_root"]
        w_root = doc["w_root"]
        w4 = doc["w4"]
        assert sorted(b_root) == sorted(BASE_B + ex_b3)
        assert sorted(w_root) == sorted(BASE_W + [w4])
        verify_board(b_root, w_root)
        assert ex_b3 and not (set(ex_b3) & {"H8", "G7"})

        occ0 = set(b_root) | set(w_root)
        all_b5 = {sq_name(q) for q in range(225) if sq_name(q) not in occ0}
        cov_b5 = set()
        for fs in doc["far_supersets"]:
            assert fs["type"] == "M9_FAR_SUPERSET_FALSE"
            bs, ws = sorted(fs["bset"]), sorted(fs["wset"])
            assert set(b_root) <= set(bs) and set(w_root) <= set(ws) and len(ws) == 3
            assert fs["turn"] == 1 and fs["horizon"] == REM_AFTER_W6
            assert len(bs) + len(ws) + REM_AFTER_W6 <= 225
            k = (tuple(bs), tuple(ws), 1, REM_AFTER_W6)
            assert k in false_db, f"Missing far_superset in {pname}: {k}"
            stats["used_facts"].add(k)
            st = int(false_db[k]["states"])
            stats["v292_pool"].append((pname, "FAR_SUP", bs, ws, 1, REM_AFTER_W6, st))
            for s in fs["covered_b5"]:
                assert s in bs and s in all_b5
                cov_b5.add(s)
        for b5, node in doc["orbit_proofs"].items():
            assert b5 in all_b5
            audit_node(pname, node, b_root + [b5], w_root, 2, REM_AFTER_B5)
            cov_b5.add(b5)
        assert cov_b5 == all_b5, f"{pname} missing B5: {len(all_b5 - cov_b5)}"
        for s in ex_b3:
            covered_canon.add(canon_mirror_d(s))

    # 全盘 223/223 合法黑 3 的 MIRROR_D 规范轨道 100% 覆盖断言！
    all_223 = [sq_name(q) for q in range(225) if sq_name(q) not in ("H8", "G7")]
    for s in all_223:
        assert canon_mirror_d(s) in covered_canon, f"Uncovered B3 {s} (canon {canon_mirror_d(s)})"
    assert len(covered_canon) == 118

    tot_states = sum(int(false_db[k]["states"]) for k in stats["used_facts"])
    tot_es = sum(int(false_db[k]["es"]) for k in stats["used_facts"])
    tot_t11 = sum(int(false_db[k].get("t11", 0)) for k in stats["used_facts"])

    # V292 跨全部 pack 分层抽样复核
    by_p292 = defaultdict(list)
    seen292 = set()
    for item in sorted(stats["v292_pool"], key=lambda x: x[6]):
        k = (tuple(item[2]), tuple(item[3]), item[4], item[5])
        if k not in seen292 and 200 <= item[6] <= 500000:
            seen292.add(k)
            by_p292[item[0]].append(item)
    sel_292 = [by_p292[pn][-1] for pn in sorted(by_p292.keys())][:100]

    def _run_v292(item):
        pn, kind, bs, ws, trn, h, st298 = item
        cmd = [
            V292_EXE, "--bset", ",".join(bs), "--wset", ",".join(ws),
            "--turn", str(trn), "--horizon", str(h), "--maxnodes", "8000000", "--no-fork4",
        ]
        out = subprocess.check_output(cmd, text=True, creationflags=0x08000000).strip().splitlines()[-1]
        kv = {m.group(1): m.group(2) for m in re.finditer(r"(\w+)=([^\s]+)", out)}
        return {"pack": pn, "kind": kind, "horizon": h, "v292_answer": kv.get("answer"), "match": kv.get("answer") == "FALSE"}

    with ThreadPoolExecutor(max_workers=16) as ex:
        v292_res = list(ex.map(_run_v292, sel_292))
    assert all(r["match"] for r in v292_res), f"V292 mismatch: {[r for r in v292_res if not r['match']]}"

    # 不可变 V155 分层抽样复核
    by_p155 = defaultdict(list)
    seen155 = set()
    for item in sorted(stats["v155_pool"], key=lambda x: (x[5], x[6])):
        k = (tuple(item[2]), tuple(item[3]), item[4], item[5])
        if k not in seen155 and item[6] <= 100000 and item[5] <= 18:
            seen155.add(k)
            by_p155[item[0]].append(item)
    sel_155 = [by_p155[pn][0] for pn in sorted(by_p155.keys())][:50]

    def _run_v155(item):
        pn, kind, bs, ws, trn, h, st298 = item
        moves = []
        for i in range(len(ws)):
            moves.append(bs[i]); moves.append(ws[i])
        if len(bs) > len(ws):
            moves.append(bs[-1])
        cmd = [V155_EXE, "0", str(h), "12000000"] + moves
        out = subprocess.check_output(cmd, text=True, env=V155_ENV, creationflags=0x08000000).strip().splitlines()[-1]
        kv = {m.group(1): m.group(2) for m in re.finditer(r"(\w+)=([^\s]+)", out)}
        return {"pack": pn, "kind": kind, "horizon": h, "v155_answer": kv.get("answer"), "match": kv.get("answer") == "FALSE"}

    with ThreadPoolExecutor(max_workers=16) as ex:
        v155_res = list(ex.map(_run_v155, sel_155))
    assert all(r["match"] for r in v155_res), f"V155 mismatch: {[r for r in v155_res if not r['match']]}"

    summary = {
        "theorem": master["theorem"],
        "PASS": True,
        "target_ply": TARGET_PLY,
        "proved_lower_bound": TARGET_PLY + 2,
        "b1": "H8", "w2": "G7", "sym": "MIRROR_D",
        "covered_canonical_b3_orbits": len(covered_canon),
        "covered_legal_b3_squares": 223,
        "v298_cpp_sha256": v298_sha,
        "v292_cpp_sha256": v292_sha,
        "v155_exe_sha256": v155_bin_sha,
        "pack_count": len(master["packs"]),
        "facts_total_lines": total_lines,
        "rejected_timeout": rej_to,
        "rejected_true": rej_true,
        "used_unique_false_facts_v298": len(stats["used_facts"]),
        "audited_tree_nodes": stats["tree_nodes"],
        "max_ply_expanded": stats["max_ply_expanded"],
        "kind_counts": dict(stats["kinds"]),
        "total_states_v298": tot_states,
        "total_es_v298": tot_es,
        "total_t11_v298": tot_t11,
        "v292_cross_check_passed": sum(1 for r in v292_res if r["match"]),
        "v292_cross_check_total": len(v292_res),
        "v155_cross_check_passed": sum(1 for r in v155_res if r["match"]),
        "v155_cross_check_total": len(v155_res),
        "audit_wall_sec": round(time.time() - t0, 2),
    }
    with open(AUDIT_JSON, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2, ensure_ascii=False)
    print(f"\n========================================================================")
    print(f"[H8 SLANT W{TARGET_PLY}=FALSE => T*(H8) >= {TARGET_PLY+2} ZERO-TRUST AUDIT PASS!!]")
    print(f"  MIRROR_D Orbits: 118/118 (223/223 legal B3) | Packs: {len(master['packs'])}")
    print(f"  Used V298 FALSE facts: {summary['used_unique_false_facts_v298']:,} | states={tot_states:,} | t11={tot_t11:,}")
    print(f"  Independent V292 cross-check: {summary['v292_cross_check_passed']}/{summary['v292_cross_check_total']} MATCH")
    print(f"  Immutable   V155 cross-check: {summary['v155_cross_check_passed']}/{summary['v155_cross_check_total']} MATCH")
    print(f"  Audit JSON => {AUDIT_JSON} ({summary['audit_wall_sec']}s)")
    print(f"========================================================================")


if __name__ == "__main__":
    main()
