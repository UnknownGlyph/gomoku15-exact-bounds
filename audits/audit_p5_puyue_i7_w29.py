#!/usr/bin/env python3
"""
Gomoku V297 — 浦月核心五手 P5_I7 = (H8, G7, I8, J8, I7) + W6=G9 的 W29 = FALSE (>= 31 ply)
独立零信任全量审计器 + 不可变原版 V155 分层抽样双引擎零分歧核验脚本。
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
OUT_DIR = os.path.join(ROOT, r"v297\p5_puyue_i7_w29")
FACTS_PATH = os.path.join(OUT_DIR, "facts_v292.jsonl")
TREE_PATH = os.path.join(OUT_DIR, "proof_tree_w29.json")
AUDIT_JSON = os.path.join(ROOT, r"v297\p5_puyue_i7_w29_audit.json")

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
assert len(LINES) == 572


def parse_sq(s: str) -> int:
    x = ord(s[0]) - ord("A")
    y = int(s[1:]) - 1
    assert 0 <= x < 15 and 0 <= y < 15, f"Invalid sq: {s}"
    return y * 15 + x


def sq_name(q: int) -> str:
    return chr(ord("A") + (q % 15)) + str((q // 15) + 1)


def has_five(sq_set):
    for cells in LINES:
        if all(q in sq_set for q in cells):
            return True
    return False


def verify_board(bset, wset):
    bs = set(bset)
    ws = set(wset)
    assert len(bs) == len(bset) and len(ws) == len(wset), "Duplicate stone"
    assert not (bs & ws), f"Overlap: {bs & ws}"
    for s in bs | ws:
        parse_sq(s)


def verify_forced_zero_trust(bset, wset, expected_kind):
    bs = {parse_sq(s) for s in bset}
    ws = {parse_sq(s) for s in wset}
    assert not has_five(bs), f"Black already has 5 on {bset}/{wset}"
    for cells in LINES:
        assert not (sum(1 for q in cells if q in bs) == 4 and not any(q in ws for q in cells)), \
            f"Black has immediate 5 on {bset}/{wset}"
    w4 = set()
    for cells in LINES:
        if sum(1 for q in cells if q in ws) == 4 and not any(q in bs for q in cells):
            for q in cells:
                if q not in ws:
                    w4.add(q)
    if expected_kind == "WD4":
        assert len(w4) >= 2, f"Invalid WD4: {w4}"
        return set()
    if expected_kind == "F1":
        assert len(w4) == 1, f"Invalid F1: {w4}"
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
        assert hit is not None, f"Invalid F2 on {bset}/{wset}"
        req = set(hit)
        for cells in LINES:
            if sum(1 for q in cells if q in bs) == 3 and not any(q in ws for q in cells):
                for q in cells:
                    if q not in bs:
                        req.add(q)
        return {sq_name(q) for q in req}
    raise AssertionError(f"Unknown forced kind {expected_kind}")


def main():
    t0 = time.time()
    v292_sha = hashlib.sha256(open(V292_SRC, "rb").read()).hexdigest()
    v155_sha = hashlib.sha256(open(V155_SRC, "rb").read()).hexdigest() if os.path.exists(V155_SRC) else "MISSING"

    # 1. 零信任载入事实库：仅采纳 SHA 匹配且 answer == "FALSE" 的记录，严拒 TIMEOUT / TRUE
    false_db = {}
    rejected_to = 0
    rejected_true = 0
    total_lines = 0
    with open(FACTS_PATH, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            total_lines += 1
            r = json.loads(line)
            if r.get("solver_cpp_sha256") != v292_sha:
                continue
            ans = r.get("answer")
            if ans == "FALSE":
                k = (tuple(sorted(r["bset"])), tuple(sorted(r["wset"])), int(r["turn"]), int(r["horizon"]))
                false_db[k] = r
            elif ans == "TIMEOUT":
                rejected_to += 1
            elif ans == "TRUE":
                rejected_true += 1

    with open(TREE_PATH, "r", encoding="utf-8") as f:
        doc = json.load(f)
    target_ply = int(doc["target_ply"])
    assert target_ply == 29
    root_b = doc["root_b"]
    root_w = doc["root_w"]
    assert sorted(root_b) == sorted(["H8", "I8", "I7"])
    assert sorted(root_w) == sorted(["G7", "J8", "G9"])

    stats = {
        "tree_nodes": 0,
        "used_facts": set(),
        "total_states_used": 0,
        "total_es_used": 0,
        "max_ply_depth": 0,
        "kind_counts": defaultdict(int),
        "v155_pool": [],
    }

    def audit(node, bset, wset, turn, horizon):
        verify_board(bset, wset)
        assert len(bset) + len(wset) + horizon == target_ply, f"Ply mismatch: {len(bset)}+{len(wset)}+{horizon}!={target_ply}"
        stats["tree_nodes"] += 1
        cur_ply = len(bset) + len(wset)
        if cur_ply > stats["max_ply_depth"]:
            stats["max_ply_depth"] = cur_ply
        tp = node["type"]
        stats["kind_counts"][tp] += 1

        if tp == "W5_WIN":
            assert has_five({parse_sq(s) for s in wset}) and not has_five({parse_sq(s) for s in bset})
            return
        if tp == "HORIZON_ZERO":
            assert horizon == 0 and not has_five({parse_sq(s) for s in bset})
            return
        if tp == "LEAF_FALSE":
            assert int(node["turn"]) == turn and int(node["horizon"]) == horizon
            k = (tuple(sorted(bset)), tuple(sorted(wset)), turn, horizon)
            assert k in false_db, f"Missing FALSE fact for leaf {k}"
            stats["used_facts"].add(k)
            stats["v155_pool"].append(("LEAF", list(sorted(bset)), list(sorted(wset)), turn, horizon, false_db[k]["states"]))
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
            assert req.issubset(set(ch.keys())), f"Missing forced defenses {req - set(ch.keys())}"
            for sq in sorted(req):
                audit(ch[sq], bset + [sq], wset, 2, horizon - 1)
            return
        if tp == "FULL_B_M9":
            assert turn == 1
            occ = set(bset) | set(wset)
            all_empty = {sq_name(q) for q in range(225) if sq_name(q) not in occ}
            covered = set()
            for sc in node.get("supersets", []):
                stp = sc["type"]
                ex_b = sc["extra_b"]
                assert ex_b and len(set(ex_b)) == len(ex_b)
                for s in ex_b:
                    assert s in all_empty, f"Illegal superset sq {s}"
                b_sup = sorted(list(bset) + list(ex_b))
                if stp == "M9_SUPERSET_W_FALSE":
                    wm = sc["w_move"]
                    assert wm in all_empty and wm not in ex_b, f"Illegal w_move {wm} vs {ex_b}"
                    w_sup = sorted(list(wset) + [wm])
                    k = (tuple(b_sup), tuple(w_sup), 1, horizon - 2)
                    assert k in false_db, f"Missing M9_SUPERSET_W_FALSE fact {k}"
                    stats["used_facts"].add(k)
                    stats["v155_pool"].append(("M9_SINGLE", sorted(list(bset) + [ex_b[0]]), w_sup, 1, horizon - 2, false_db[k]["states"]))
                elif stp == "M9_SUPERSET_FALSE":
                    w_sup = sorted(list(wset))
                    k = (tuple(b_sup), tuple(w_sup), 2, horizon - 1)
                    assert k in false_db, f"Missing M9_SUPERSET_FALSE fact {k}"
                    stats["used_facts"].add(k)
                    stats["v155_pool"].append(("M9_SINGLE", sorted(list(bset) + [ex_b[0]]), w_sup, 2, horizon - 1, false_db[k]["states"]))
                else:
                    raise AssertionError(f"Unknown superset type {stp}")
                covered.update(ex_b)
            singles = node.get("singles", {})
            for sq, child in singles.items():
                assert sq in all_empty, f"Illegal single sq {sq}"
                audit(child, bset + [sq], wset, 2, horizon - 1)
                covered.add(sq)
            missing = all_empty - covered
            assert not missing, f"UNCOVERED EMPTY SQUARES ({len(missing)}): {sorted(missing)[:20]}"
            return
        raise AssertionError(f"Unknown node type: {tp}")

    audit(doc["tree"], root_b, root_w, 1, target_ply - len(root_b) - len(root_w))

    for k in stats["used_facts"]:
        stats["total_states_used"] += int(false_db[k]["states"])
        stats["total_es_used"] += int(false_db[k]["es"])

    # 2. 不可变 V155 双引擎分层抽样零分歧核验（按 states 由小到大并分层覆盖不同深度/类型）
    pool = stats["v155_pool"]
    # 去重后按 (kind, horizon) 分层挑出最多 16 个单子局面进行不可变 V155 独立复核
    seen = set()
    uniq_pool = []
    for item in sorted(pool, key=lambda x: (x[4], x[5])):
        key = (tuple(item[1]), tuple(item[2]), item[3], item[4])
        if key not in seen:
            seen.add(key)
            uniq_pool.append(item)
    # 均衡挑选 M9 单子与各 horizon 递归叶节点（V155 需交替序列：turn==1 时 nb==nw, turn==2 时 nb==nw+1）
    fast_cands = [
        x for x in uniq_pool
        if x[5] <= 380000 and ((x[3] == 1 and len(x[1]) == len(x[2])) or (x[3] == 2 and len(x[1]) == len(x[2]) + 1))
    ]
    by_h = defaultdict(list)
    for x in fast_cands:
        by_h[(x[0], x[4])].append(x)
    selected = []
    for bucket in sorted(by_h.keys()):
        selected.extend(by_h[bucket][:2])
    selected = selected[:16]

    def _run_v155(item):
        kind, bs, ws, trn, h, st_v292 = item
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
            "v292_states": st_v292,
            "v155_answer": kv.get("answer"), "v155_states": int(kv.get("states", 0)),
            "v155_seconds": float(kv.get("seconds", 0.0)), "match": kv.get("answer") == "FALSE",
        }

    v155_results = []
    with ThreadPoolExecutor(max_workers=min(16, max(1, len(selected)))) as ex:
        for res in ex.map(_run_v155, selected):
            v155_results.append(res)
            print(f"  [V155 CHECK] {res['kind']:9s} h={res['horizon']:2d} v292={res['v292_states']:>7,d} -> v155={res['v155_answer']} ({res['v155_states']:,} st, {res['v155_seconds']:.2f}s)", flush=True)

    assert all(r["match"] for r in v155_results), "V155 MISMATCH DETECTED!"
    summary = {
        "theorem": doc["theorem"],
        "PASS": True,
        "root_b": root_b,
        "root_w": root_w,
        "target_ply": target_ply,
        "v292_cpp_sha256": v292_sha,
        "v155_cpp_sha256": v155_sha,
        "facts_file_total_lines": total_lines,
        "rejected_timeout_records": rejected_to,
        "rejected_true_records": rejected_true,
        "used_unique_false_facts": len(stats["used_facts"]),
        "audited_tree_nodes": stats["tree_nodes"],
        "max_ply_depth_expanded": stats["max_ply_depth"],
        "node_kind_counts": dict(stats["kind_counts"]),
        "total_states_used_v292": stats["total_states_used"],
        "total_es_prunes_used_v292": stats["total_es_used"],
        "v155_crosscheck_passed": sum(1 for r in v155_results if r["match"]),
        "v155_crosscheck_total": len(v155_results),
        "v155_crosscheck_details": v155_results,
        "audit_wall_sec": round(time.time() - t0, 2),
    }
    with open(AUDIT_JSON, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2, ensure_ascii=False)
    print(f"\n[ZERO-TRUST AUDIT PASS!!] used_facts={summary['used_unique_false_facts']}, tree_nodes={summary['audited_tree_nodes']}, max_ply={summary['max_ply_depth_expanded']}, V155={summary['v155_crosscheck_passed']}/{summary['v155_crosscheck_total']} ZERO DIVERGENCE! ({summary['audit_wall_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
