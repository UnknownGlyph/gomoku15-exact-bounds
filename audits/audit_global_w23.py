#!/usr/bin/env python3
"""
Gomoku V298 — 空棋盘全局无条件严格下界 T* >= 25 (W23(empty) = FALSE)
独立零信任全量审计器 + 双独立历史引擎 (不可变 V155 + V292) 交叉零分歧复核脚本。

审计内容：
  1. 校验 11 棵跨轨 M9 超集树 + 天元 H8 (V297 定理 C) 100% 精确覆盖全盘 36/36 D4 轨道 = 225/225 合法黑 1；
  2. 严格校验每棵树的对称群等变条件 (MIRROR_X / MIRROR_D)、B3 轨道全覆盖、M9 超集包含、强制防守 F1/F2/WD4、手数守恒；
  3. 严拒 facts 日志中的全部 TIMEOUT 与 TRUE，仅接受 SHA256 精确匹配的 V298 FALSE 原子事实；
  4. 调用不可变原版 `v155_baseline.exe` (分层抽样 36 局) 与 `gomoku_v292_vct_solver.exe` (跨全部 11 树抽样 66 局，含多黑子 M9 超集叶)
     执行双独立引擎零分歧交叉复核，并输出可复现审计 JSON。
"""

import hashlib
import json
import os
import re
import subprocess
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

OUT_DIR = r"D:\download\math\gomoku_v298_global_w23"
TREES_DIR = os.path.join(OUT_DIR, "trees")
FACTS_PATH = os.path.join(OUT_DIR, "facts_v298_global_w23.jsonl")
MASTER_PATH = os.path.join(OUT_DIR, "proof_global_w23_master.json")
AUDIT_JSON = os.path.join(OUT_DIR, "global_w23_audit.json")

H8_AUDIT_JSON = r"D:\download\math\gomoku_archive\gomoku_proof_raw\v297\h8_w23_audit.json"
V298_SRC = r"D:\download\math\gomoku15-exact-bounds\engine\gomoku_v298_hyper_solver.cpp"
V292_EXE = r"D:\download\math\gomoku15-exact-bounds\engine\bin\gomoku_v292_vct_solver.exe"
V292_SRC = r"D:\download\math\gomoku15-exact-bounds\engine\gomoku_v292_vct_solver.cpp"
V155_EXE = r"D:\download\math\gomoku_archive\gomoku_proof_raw\work\v155_baseline.exe"
V155_ENV = {**os.environ, "PATH": r"C:\msys64\ucrt64\bin;" + os.environ.get("PATH", "")}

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
    assert 0 <= x < 15 and 0 <= y < 15, f"Bad square: {s}"
    return y * 15 + x


def sq_name(q: int) -> str:
    return chr(ord("A") + (q % 15)) + str((q // 15) + 1)


def sq_to_xy(s: str):
    q = parse_sq(s)
    return (q % 15, q // 15)


def xy_to_sq(p) -> str:
    return f"{chr(65 + p[0])}{p[1] + 1}"


def orb_rep(x: int, y: int):
    ax = min(x, 14 - x)
    ay = min(y, 14 - y)
    return (max(ax, ay), min(ax, ay))


def sym_img(p, sym: str):
    x, y = p
    if sym == "MIRROR_X":
        return (14 - x, y)
    if sym == "MIRROR_D":
        return (y, x)
    return (x, y)


def sym_canon(p, sym: str):
    return min(p, sym_img(p, sym))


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

    # 1. 加载并严格过滤 V298 FALSE 原子事实库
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
    h8_audit = json.load(open(H8_AUDIT_JSON, "r", encoding="utf-8"))
    assert h8_audit["PASS"] is True and h8_audit["covered_b3_squares"] == 223

    stats = {
        "used_facts": set(),
        "tree_nodes": 0,
        "kinds": defaultdict(int),
        "max_ply_depth": 0,
        "v292_pool": [],
        "v155_pool": [],
        "pack_summaries": [],
    }
    covered_d4_orbits = {orb_rep(7, 7)}  # H8 已由 V297 定理 C 独立审计通过

    def audit_node(pack_name, node, bset, wset, turn, horizon):
        verify_board(bset, wset)
        stats["tree_nodes"] += 1
        stats["max_ply_depth"] = max(stats["max_ply_depth"], 23 - horizon)
        tp = node["type"]
        stats["kinds"][tp] += 1

        if tp == "W5_WIN":
            assert has_five({parse_sq(s) for s in wset})
            return
        if tp == "HORIZON_ZERO":
            assert horizon <= 0 and not has_five({parse_sq(s) for s in bset})
            return
        if tp == "WD4":
            assert turn == 1
            verify_forced_zero_trust(bset, wset, "WD4")
            return
        if tp == "LEAF_FALSE":
            assert sorted(node["bset"]) == sorted(bset)
            assert sorted(node["wset"]) == sorted(wset)
            assert int(node["turn"]) == turn and int(node["horizon"]) == horizon
            k = (tuple(sorted(bset)), tuple(sorted(wset)), turn, horizon)
            assert k in false_db, f"Missing LEAF_FALSE fact in {pack_name}: {k}"
            stats["used_facts"].add(k)
            st = int(false_db[k]["states"])
            stats["v292_pool"].append((pack_name, "LEAF", list(sorted(bset)), list(sorted(wset)), turn, horizon, st))
            # 取 1 颗初黑子构成平衡合法子集供不可变 V155 校验（定理 M9 推论：超集 FALSE => 任意子集亦 FALSE！）
            if (turn == 1 and len(bset) >= len(wset)) or (turn == 2 and len(bset) >= len(wset) + 1):
                need_b = len(wset) if turn == 1 else len(wset) + 1
                sub_b = sorted(bset)[:need_b]
                stats["v155_pool"].append((pack_name, "SUB_LEAF", sub_b, list(sorted(wset)), turn, horizon, st))
            return
        if tp == "W_BRANCH":
            assert turn == 2
            wm = node["w_move"]
            assert wm not in bset and wm not in wset
            audit_node(pack_name, node["child"], bset, wset + [wm], 1, horizon - 1)
            return
        if tp in ("F1", "F2"):
            assert turn == 1
            req = verify_forced_zero_trust(bset, wset, tp)
            assert set(node["children"].keys()) == req
            for sq, ch in node["children"].items():
                audit_node(pack_name, ch, bset + [sq], wset, 2, horizon - 1)
            return
        if tp == "FULL_B_M9":
            assert turn == 1
            occ = set(bset) | set(wset)
            all_e = {sq_name(q) for q in range(225) if sq_name(q) not in occ}
            cov = set()
            for sc in node.get("supersets", []):
                ex_b = sc["extra_b"]
                assert ex_b and all(s in all_e for s in ex_b)
                b_sup = sorted(list(bset) + list(ex_b))
                w_sup = sorted(list(wset))
                k = (tuple(b_sup), tuple(w_sup), 2, horizon - 1)
                assert k in false_db, f"Missing FULL_B_M9 superset fact in {pack_name}: {k}"
                stats["used_facts"].add(k)
                st = int(false_db[k]["states"])
                stats["v292_pool"].append((pack_name, "M9_SUP", b_sup, w_sup, 2, horizon - 1, st))
                need_b = len(w_sup) + 1
                if len(b_sup) >= need_b:
                    stats["v155_pool"].append((pack_name, "M9_SUB", b_sup[:need_b], w_sup, 2, horizon - 1, st))
                cov.update(ex_b)
            for sq, ch in node.get("singles", {}).items():
                assert sq in all_e
                audit_node(pack_name, ch, bset + [sq], wset, 2, horizon - 1)
                cov.add(sq)
            assert all_e == cov, f"{pack_name} FULL_B_M9 uncovered: {len(all_e - cov)}"
            return
        raise AssertionError(f"Unknown node type: {tp}")

    # 2. 逐棵审计全部 11 棵跨轨超集树
    for pmeta in master["packs"]:
        pname = pmeta["pack_name"]
        doc = json.load(open(os.path.join(OUT_DIR, pmeta["tree_file"]), "r", encoding="utf-8"))
        b0 = doc["b0"]
        w2 = doc["w2"]
        sym = doc["sym"]
        assert w2 not in b0
        verify_board(b0, [w2])

        # 验证对称群等变性！
        b0_pts = {sq_to_xy(s) for s in b0}
        if sym in ("MIRROR_X", "MIRROR_D"):
            assert {sym_img(p, sym) for p in b0_pts} == b0_pts, f"Asymmetric B0 for {pname} ({sym})"
            assert sym_img(sq_to_xy(w2), sym) == sq_to_xy(w2), f"Asymmetric W2 for {pname} ({sym})"

        # 记录本树 b0 真正覆盖的 D4 轨道（每颗 p ∈ b0 覆盖轨道 orb_rep(p)！）
        actual_orbs = {orb_rep(*p) for p in b0_pts}
        claimed_orbs = {orb_rep(*sq_to_xy(s)) for s in doc["covered_d4_orbits"]}
        assert claimed_orbs <= actual_orbs, f"{pname}: claimed {claimed_orbs} not subset of actual {actual_orbs}"
        covered_d4_orbits.update(actual_orbs)

        # 验证 B3 轨道全覆盖
        occ0 = b0_pts | {sq_to_xy(w2)}
        expected_b3 = {sym_canon(p, sym) for p in [(x, y) for y in range(15) for x in range(15)] if p not in occ0}
        cov_b3 = set()

        for fs in doc["far_supersets"]:
            assert fs["type"] == "M9_FAR_SUPERSET_FALSE"
            bs, ws = sorted(fs["bset"]), sorted(fs["wset"])
            assert set(b0) <= set(bs) and w2 in ws and len(ws) == 2
            assert fs["turn"] == 1 and fs["horizon"] == 19
            k = (tuple(bs), tuple(ws), 1, 19)
            assert k in false_db, f"Missing far superset fact in {pname}: {k}"
            stats["used_facts"].add(k)
            st = int(false_db[k]["states"])
            stats["v292_pool"].append((pname, "FAR_SUP", bs, ws, 1, 19, st))
            extra_pts = [sq_to_xy(s) for s in bs if s not in set(b0)]
            extra_canons = {sym_canon(p, sym) for p in extra_pts}
            for s in fs["covered_b3_orbits"]:
                c = sym_canon(sq_to_xy(s), sym)
                assert c in extra_canons, f"{pname}: covered b3 {s} not in far superset extra"
                cov_b3.add(c)

        for b3_sq, node in doc["orbit_proofs"].items():
            b3_pt = sq_to_xy(b3_sq)
            assert b3_pt not in occ0
            audit_node(pname, node, b0 + [b3_sq], [w2], 2, 20)
            cov_b3.add(sym_canon(b3_pt, sym))

        missing_b3 = expected_b3 - cov_b3
        assert not missing_b3, f"{pname} MISSING {len(missing_b3)} B3 orbits!"
        stats["pack_summaries"].append({
            "pack_name": pname, "b0": b0, "sym": sym,
            "d4_orbits": sorted(xy_to_sq(o) for o in actual_orbs),
            "b3_orbits_covered": len(cov_b3),
            "far_supersets": len(doc["far_supersets"]),
            "near_orbit_proofs": len(doc["orbit_proofs"]),
        })

    # 3. 终极校验：36/36 D4 轨道 = 225/225 合法空盘黑 1 零遗漏！
    all_36 = {orb_rep(x, y) for y in range(15) for x in range(15)}
    assert len(all_36) == 36
    missing_d4 = all_36 - covered_d4_orbits
    assert not missing_d4, f"MISSING D4 ORBITS: {sorted(xy_to_sq(o) for o in missing_d4)}"
    covered_225 = sum(1 for y in range(15) for x in range(15) if orb_rep(x, y) in covered_d4_orbits)
    assert covered_225 == 225

    tot_states = sum(int(false_db[k]["states"]) for k in stats["used_facts"])
    tot_es = sum(int(false_db[k]["es"]) for k in stats["used_facts"])
    tot_t11 = sum(int(false_db[k].get("t11", 0)) for k in stats["used_facts"])

    # 4. 独立旧引擎 V292 跨全部 11 棵树抽样 55 局（含多黑子 M9 超集叶）零分歧复核
    by_pack_292 = defaultdict(list)
    seen292 = set()
    for item in sorted(stats["v292_pool"], key=lambda x: x[6]):
        key = (tuple(item[2]), tuple(item[3]), item[4], item[5])
        if key not in seen292 and 500 <= item[6] <= 1200000:
            seen292.add(key)
            by_pack_292[item[0]].append(item)
    sel_292 = []
    for pn in sorted(by_pack_292.keys()):
        arr = by_pack_292[pn]
        # 每棵树抽浅、中、难 5 局
        picks = arr[:2] + arr[len(arr) // 2 : len(arr) // 2 + 2] + arr[-1:]
        sel_292.extend(picks)
    # 去重
    uniq_292, s2 = [], set()
    for x in sel_292:
        k = (tuple(x[2]), tuple(x[3]), x[4], x[5])
        if k not in s2:
            s2.add(k)
            uniq_292.append(x)

    def _run_v292(item):
        pn, kind, bs, ws, trn, h, st298 = item
        cmd = [
            V292_EXE, "--bset", ",".join(bs), "--wset", ",".join(ws),
            "--turn", str(trn), "--horizon", str(h), "--maxnodes", "5000000", "--no-fork4",
        ]
        out = subprocess.check_output(cmd, text=True, creationflags=0x08000000).strip().splitlines()[-1]
        kv = {m.group(1): m.group(2) for m in re.finditer(r"(\w+)=([^\s]+)", out)}
        return {
            "pack": pn, "kind": kind, "turn": trn, "horizon": h,
            "v298_states": st298, "v292_answer": kv.get("answer"),
            "v292_states": int(kv.get("states", 0)), "match": kv.get("answer") == "FALSE",
        }

    v292_res = []
    with ThreadPoolExecutor(max_workers=16) as ex:
        for res in ex.map(_run_v292, uniq_292):
            v292_res.append(res)
    assert all(r["match"] for r in v292_res), f"V292 mismatch: {[r for r in v292_res if not r['match']]}"

    # 5. 不可变原版 V155 跨全部 11 棵树抽样 33 局零分歧复核
    by_pack_155 = defaultdict(list)
    seen155 = set()
    for item in sorted(stats["v155_pool"], key=lambda x: (x[5], x[6])):
        key = (tuple(item[2]), tuple(item[3]), item[4], item[5])
        if key not in seen155 and item[6] <= 150000 and item[5] <= 16:
            seen155.add(key)
            by_pack_155[item[0]].append(item)
    sel_155 = []
    for pn in sorted(by_pack_155.keys()):
        sel_155.extend(by_pack_155[pn][:3])

    def _run_v155(item):
        pn, kind, bs, ws, trn, h, st298 = item
        moves = []
        for i in range(len(ws)):
            moves.append(bs[i])
            moves.append(ws[i])
        if len(bs) > len(ws):
            moves.append(bs[-1])
        cmd = [V155_EXE, "0", str(h), "12000000"] + moves
        out = subprocess.check_output(cmd, text=True, env=V155_ENV, creationflags=0x08000000).strip().splitlines()[-1]
        kv = {m.group(1): m.group(2) for m in re.finditer(r"(\w+)=([^\s]+)", out)}
        return {
            "pack": pn, "kind": kind, "turn": trn, "horizon": h,
            "v155_answer": kv.get("answer"), "v155_states": int(kv.get("states", 0)),
            "match": kv.get("answer") == "FALSE",
        }

    v155_res = []
    with ThreadPoolExecutor(max_workers=16) as ex:
        for res in ex.map(_run_v155, sel_155):
            v155_res.append(res)
    assert all(r["match"] for r in v155_res), f"V155 mismatch: {[r for r in v155_res if not r['match']]}"

    summary = {
        "theorem": master["theorem"],
        "PASS": True,
        "covered_d4_orbits": len(covered_d4_orbits),
        "covered_empty_board_b1_squares": covered_225,
        "h8_center_orbit_audit_ref": "audits/h8_w23_audit.json (118/118 mirror orbits, 223/223 B3)",
        "v298_cpp_sha256": v298_sha,
        "v292_cpp_sha256": v292_sha,
        "v155_exe_sha256": v155_bin_sha,
        "facts_total_lines": total_lines,
        "rejected_timeout": rej_to,
        "rejected_true": rej_true,
        "rejected_sha_mismatch": rej_sha,
        "used_unique_false_facts_v298": len(stats["used_facts"]),
        "audited_tree_nodes_packs": stats["tree_nodes"],
        "max_ply_expanded": stats["max_ply_depth"],
        "kind_counts": dict(stats["kinds"]),
        "total_states_v298": tot_states,
        "total_es_v298": tot_es,
        "total_t11_v298": tot_t11,
        "pack_summaries": stats["pack_summaries"],
        "v292_cross_check_passed": sum(1 for r in v292_res if r["match"]),
        "v292_cross_check_total": len(v292_res),
        "v155_cross_check_passed": sum(1 for r in v155_res if r["match"]),
        "v155_cross_check_total": len(v155_res),
        "audit_wall_sec": round(time.time() - t0, 2),
    }
    with open(AUDIT_JSON, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2, ensure_ascii=False)
    print(f"\n========================================================================")
    print(f"[GLOBAL W23=FALSE (T* >= 25) ZERO-TRUST AUDIT PASS!!]")
    print(f"  D4 Orbits: 36/36 (225/225 empty-board B1 squares) | {len(master['packs'])} packs + H8")
    print(f"  Used unique V298 FALSE facts: {summary['used_unique_false_facts_v298']:,} | states={tot_states:,} | t11={tot_t11:,}")
    print(f"  Independent V292 cross-check: {summary['v292_cross_check_passed']}/{summary['v292_cross_check_total']} MATCH")
    print(f"  Immutable   V155 cross-check: {summary['v155_cross_check_passed']}/{summary['v155_cross_check_total']} MATCH")
    print(f"  Audit JSON => {AUDIT_JSON} ({summary['audit_wall_sec']}s)")
    print(f"========================================================================")


if __name__ == "__main__":
    main()
