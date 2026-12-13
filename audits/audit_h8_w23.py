#!/usr/bin/env python3
"""
Gomoku V297 — 天元首着 B1=H8 (W2=H7) 全盘 223/223 合法黑3 W23=FALSE (T*(H8)>=25)
独立零信任全量审计器 + 不可变原版 V155 分层抽样双引擎零分歧复核脚本。
"""

import hashlib
import json
import os
import re
import subprocess
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

ROOT = r"<WORKSPACE>"
OUT_DIR = os.path.join(ROOT, r"v297\h8_w23")
FACTS_PATH = os.path.join(OUT_DIR, "facts_h8_w23.jsonl")
TREE_PATH = os.path.join(OUT_DIR, "proof_h8_w23.json")
AUDIT_JSON = os.path.join(ROOT, r"v297\h8_w23_audit.json")

V292_SRC = os.path.join(ROOT, r"v292\gomoku_v292_vct_solver.cpp")
V155_EXE = os.path.join(ROOT, r"work\v155_baseline.exe")
V155_SRC = os.path.join(ROOT, r"v287\gomoku_v287\gomoku_native_whitefork_ladder_v155.cpp")
V155_ENV = {**os.environ, "PATH": r"C:\msys64\ucrt64\bin;" + os.environ.get("PATH", "")}

LINES = []
for _y in range(15):
    for _x in range(15):
        for _dx, _dy in [(1, 0), (0, 1), (1, 1), (1, -1)]:
            if 0 <= _x + 4 * _dx < 15 and 0 <= _y + 4 * _dy < 15:
                LINES.append(tuple((_y + k * _dy) * 15 + (_x + k * _dx) for k in range(5)))


def parse_sq(s: str) -> int:
    x = ord(s[0]) - ord("A")
    y = int(s[1:]) - 1
    assert 0 <= x < 15 and 0 <= y < 15
    return y * 15 + x


def sq_name(q: int) -> str:
    return chr(ord("A") + (q % 15)) + str((q // 15) + 1)


def canon_sq(s: str) -> str:
    q = parse_sq(s)
    x, y = q % 15, q // 15
    mx = min(x, 14 - x)
    return sq_name(y * 15 + mx)


def has_five(sq_set):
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
    v292_sha = hashlib.sha256(open(V292_SRC, "rb").read()).hexdigest()
    v155_sha = hashlib.sha256(open(V155_SRC, "rb").read()).hexdigest() if os.path.exists(V155_SRC) else "MISSING"

    false_db = {}
    rej_to = rej_true = total_lines = 0
    with open(FACTS_PATH, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            total_lines += 1
            r = json.loads(line)
            if r.get("solver_cpp_sha256") != v292_sha:
                continue
            if r.get("answer") == "FALSE":
                false_db[(tuple(sorted(r["bset"])), tuple(sorted(r["wset"])), int(r["turn"]), int(r["horizon"]))] = r
            elif r.get("answer") == "TIMEOUT":
                rej_to += 1
            elif r.get("answer") == "TRUE":
                rej_true += 1

    doc = json.load(open(TREE_PATH, "r", encoding="utf-8"))
    target_ply = int(doc["target_ply"])
    assert target_ply == 23

    stats = {
        "tree_nodes": 0, "used_facts": set(), "total_states": 0, "total_es": 0,
        "max_ply": 0, "kinds": defaultdict(int), "v155_pool": [],
    }
    covered_orbits = set()

    # 1. 审计全部远端 M9 超集（校验 H8 ∈ B+, H7 ∈ W, |W|==2, turn==1, horizon==19）
    for sup in doc["far_supersets"]:
        bs, ws = sup["bset"], sup["wset"]
        verify_board(bs, ws)
        assert "H8" in bs and "H7" in ws and len(ws) == 2 and sup["turn"] == 1 and sup["horizon"] == 19
        k = (tuple(sorted(bs)), tuple(sorted(ws)), 1, 19)
        assert k in false_db, f"Missing far superset FALSE fact {k}"
        stats["used_facts"].add(k)
        stats["kinds"]["M9_FAR_SUPERSET_FALSE"] += 1
        for s in bs:
            if s != "H8":
                covered_orbits.add(canon_sq(s))
        # 抽一个真实单子实例加入 V155 候选池
        ex_s = [s for s in bs if s != "H8"][0]
        stats["v155_pool"].append(("FAR_M9", sorted(["H8", ex_s]), sorted(ws), 1, 19, false_db[k]["states"]))

    def audit(node, bset, wset, turn, horizon):
        verify_board(bset, wset)
        assert len(bset) + len(wset) + horizon == target_ply
        stats["tree_nodes"] += 1
        stats["max_ply"] = max(stats["max_ply"], len(bset) + len(wset))
        tp = node["type"]
        stats["kinds"][tp] += 1
        if tp == "W5_WIN":
            assert has_five({parse_sq(s) for s in wset}) and not has_five({parse_sq(s) for s in bset})
            return
        if tp == "HORIZON_ZERO":
            assert horizon == 0 and not has_five({parse_sq(s) for s in bset})
            return
        if tp == "LEAF_FALSE":
            k = (tuple(sorted(bset)), tuple(sorted(wset)), turn, horizon)
            assert k in false_db, f"Missing leaf FALSE {k}"
            stats["used_facts"].add(k)
            stats["v155_pool"].append(("LEAF", sorted(bset), sorted(wset), turn, horizon, false_db[k]["states"]))
            return
        if tp == "W_BRANCH":
            assert turn == 2
            wm = node["w_move"]
            assert wm not in bset and wm not in wset
            audit(node["child"], bset, wset + [wm], 1, horizon - 1)
            return
        if tp in ("WD4", "F1", "F2"):
            assert turn == 1
            req = verify_forced_zero_trust(bset, wset, tp)
            if tp == "WD4":
                return
            ch = node["children"]
            assert req.issubset(set(ch.keys()))
            for sq in sorted(req):
                audit(ch[sq], bset + [sq], wset, 2, horizon - 1)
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
                assert k in false_db
                stats["used_facts"].add(k)
                stats["v155_pool"].append(("M9_SUB", sorted(list(bset) + [ex_b[0]]), w_sup, 2, horizon - 1, false_db[k]["states"]))
                cov.update(ex_b)
            for sq, child in node.get("singles", {}).items():
                assert sq in all_e
                audit(child, bset + [sq], wset, 2, horizon - 1)
                cov.add(sq)
            assert all_e == cov, f"Uncovered: {len(all_e - cov)}"
            return
        raise AssertionError(tp)

    for b3, node in doc["orbit_proofs"].items():
        audit(node, ["H8", b3], ["H7"], 2, 20)
        covered_orbits.add(canon_sq(b3))

    all_expected_orbs = {canon_sq(sq_name(q)) for q in range(225) if sq_name(q) not in ("H8", "H7")}
    assert len(all_expected_orbs) == 118
    missing_orbs = all_expected_orbs - covered_orbits
    assert not missing_orbs, f"MISSING H8 ORBITS ({len(missing_orbs)}): {sorted(missing_orbs)}"

    # 计算实际覆盖的 223 个全盘 B3 格数
    covered_b3 = {sq_name(q) for q in range(225) if sq_name(q) not in ("H8", "H7") and canon_sq(sq_name(q)) in covered_orbits}
    assert len(covered_b3) == 223

    for k in stats["used_facts"]:
        stats["total_states"] += int(false_db[k]["states"])
        stats["total_es"] += int(false_db[k]["es"])

    # V155 不可变双引擎分层复核 (16 局)
    seen = set()
    uniq = []
    for item in sorted(stats["v155_pool"], key=lambda x: (x[4], x[5])):
        key = (tuple(item[1]), tuple(item[2]), item[3], item[4])
        parity_ok = (item[3] == 1 and len(item[1]) == len(item[2])) or (item[3] == 2 and len(item[1]) == len(item[2]) + 1)
        if key not in seen and item[5] <= 450000 and parity_ok:
            seen.add(key)
            uniq.append(item)
    by_b = defaultdict(list)
    for x in uniq:
        by_b[(x[0], x[4])].append(x)
    selected = []
    for bk in sorted(by_b.keys()):
        selected.extend(by_b[bk][:2])
    selected = selected[:16]

    def _run_v155(item):
        kind, bs, ws, trn, h, st292 = item
        moves = []
        for i in range(len(ws)):
            moves.append(bs[i])
            moves.append(ws[i])
        if len(bs) > len(ws):
            moves.append(bs[-1])
        cmd = [V155_EXE, "0", str(h), "6000000"] + moves
        out = subprocess.check_output(cmd, text=True, env=V155_ENV, creationflags=0x08000000).strip().splitlines()[-1]
        kv = {m.group(1): m.group(2) for m in re.finditer(r"(\w+)=([^\s]+)", out)}
        return {
            "kind": kind, "bset": bs, "wset": ws, "moves": moves, "turn": trn, "horizon": h,
            "v292_states": st292, "v155_answer": kv.get("answer"),
            "v155_states": int(kv.get("states", 0)), "v155_seconds": float(kv.get("seconds", 0.0)),
            "match": kv.get("answer") == "FALSE",
        }

    v155_res = []
    with ThreadPoolExecutor(max_workers=min(16, max(1, len(selected)))) as ex:
        for res in ex.map(_run_v155, selected):
            v155_res.append(res)
            print(f"  [V155 H8-W23] {res['kind']:7s} h={res['horizon']:2d} v292={res['v292_states']:>7,d} -> v155={res['v155_answer']} ({res['v155_states']:,} st, {res['v155_seconds']:.2f}s)", flush=True)
    assert all(r["match"] for r in v155_res)

    summary = {
        "theorem": doc["theorem"],
        "PASS": True,
        "covered_mirror_orbits": len(covered_orbits),
        "covered_b3_squares": len(covered_b3),
        "v292_cpp_sha256": v292_sha,
        "v155_cpp_sha256": v155_sha,
        "facts_total_lines": total_lines,
        "rejected_timeout": rej_to,
        "rejected_true": rej_true,
        "used_unique_false_facts": len(stats["used_facts"]),
        "audited_tree_nodes": stats["tree_nodes"],
        "max_ply_expanded": stats["max_ply"],
        "kind_counts": dict(stats["kinds"]),
        "total_states_v292": stats["total_states"],
        "total_es_v292": stats["total_es"],
        "v155_passed": sum(1 for r in v155_res if r["match"]),
        "v155_total": len(v155_res),
        "v155_details": v155_res,
        "audit_wall_sec": round(time.time() - t0, 2),
    }
    with open(AUDIT_JSON, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2, ensure_ascii=False)
    print(f"\n[H8 W23 ZERO-TRUST AUDIT PASS!!] 118/118 orbits (223/223 B3), facts={summary['used_unique_false_facts']}, V155={summary['v155_passed']}/{summary['v155_total']} ({summary['audit_wall_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
