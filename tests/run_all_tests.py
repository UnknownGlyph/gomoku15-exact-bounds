#!/usr/bin/env python3
"""
端到端自动化确定性压测套件：
  1. 全盘 35/35 D4 轨道 + 对称变换验证：Black33DeterministicEngine 100% <= 33 手（34/35 轨 <= 31 手）必胜，且 100% 逐手确定性；
  2. V297 定理 C（天元 B1=H8 23 手必不败）多分支强黑进攻实测零败局；
  3. V297 定理 B（浦月主力五手 P5_I7 31 手必不败）多路核心强黑 7（含 H9-H10-F8）实测零败局；
  4. Black33 vs WhiteFrontier31 实战对抗演示验证。
"""

import os
import random
import sys
import time

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "app"))

from deterministic_engine import Black33DeterministicEngine, WhiteDefenseEngine
from gomoku_core import CENTER_H8, LINES5, GomokuBoard, d4_canonical_w2, parse_sq, sq_name


def strong_greedy_move(board: GomokuBoard, color: int, rng: random.Random = None) -> int:
    """强力封堵 + 进攻启发式对手（用于压测必胜/必不败引擎）。"""
    opp = 3 - color
    w_now = board.immediate_win_moves(color)
    if w_now:
        return w_now[0]
    o_now = board.immediate_win_moves(opp)
    if o_now:
        return o_now[0]
    scores = [0] * 225
    mine_arr = board.cb if color == 1 else board.cw
    opp_arr = board.cw if color == 1 else board.cb
    for lid in range(572):
        cm, co = mine_arr[lid], opp_arr[lid]
        if cm > 0 and co > 0:
            continue
        if co == 3:
            v = 5000
        elif cm == 3:
            v = 4000
        elif co == 2:
            v = 450
        elif cm == 2:
            v = 400
        elif co == 1:
            v = 30
        elif cm == 1:
            v = 35
        else:
            continue
        for q in LINES5[lid]:
            if board.cells[q] == 0:
                scores[q] += v
    cands = []
    for q in range(225):
        if board.cells[q] != 0:
            continue
        dist = abs(q % 15 - 7) + abs(q // 15 - 7)
        cands.append((-(scores[q] * 32 - dist), q))
    cands.sort()
    if rng is not None and len(cands) >= 3:
        return cands[rng.randrange(0, 3)][1]
    return cands[0][1]


def test_all_35_orbits_black33():
    print("=== [TEST 1] 全盘 35/35 D4 轨道 + 旋转镜像黑方 33 手确定性必胜压测 ===")
    t0 = time.time()
    b_eng = Black33DeterministicEngine()
    # 枚举 35 个标准轨道代表元
    reps = sorted({d4_canonical_w2(q)[0] for q in range(225) if q != CENTER_H8})
    assert len(reps) == 35
    # 额外加入 6 个非标准象限的旋转/翻转白 2（验证 D4 正逆对称变换 100% 正确！）
    extra_sym_w2 = [parse_sq(s) for s in ("I9", "H9", "I8", "O15", "A15", "K12")]
    test_w2_list = reps + extra_sym_w2

    worst_ply = 0
    le31_count = 0
    replay_check_moves = None

    try:
        for idx, w2 in enumerate(test_w2_list):
            bd = GomokuBoard()
            b_eng.reset()
            r1 = b_eng.choose_move(bd)
            assert r1.move_sq == CENTER_H8
            bd.play(r1.move_sq)
            bd.play(w2)

            while bd.winner() == 0 and bd.ply < 35:
                if bd.turn == 1:
                    res = b_eng.choose_move(bd)
                    bd.play(res.move_sq)
                else:
                    bd.play(strong_greedy_move(bd, 2))

            assert bd.winner() == 1, f"黑方在 W2={sq_name(w2)} 未胜！ply={bd.ply}"
            limit = 33 if sq_name(d4_canonical_w2(w2)[0]) == "G7" else 31
            assert bd.ply <= limit, f"W2={sq_name(w2)} 超出手数界: ply={bd.ply} > {limit}"
            if idx < 35:
                worst_ply = max(worst_ply, bd.ply)
                if bd.ply <= 31:
                    le31_count += 1
            if w2 == parse_sq("G7"):
                replay_check_moves = [q for q, _ in bd.history]

        # 确定性双跑验证：对最难斜止 G7 轨再跑一遍，逐手 100% 一致！
        bd2 = GomokuBoard()
        b_eng.reset()
        bd2.play(b_eng.choose_move(bd2).move_sq)
        bd2.play(parse_sq("G7"))
        while bd2.winner() == 0 and bd2.ply < 35:
            if bd2.turn == 1:
                bd2.play(b_eng.choose_move(bd2).move_sq)
            else:
                bd2.play(strong_greedy_move(bd2, 2))
        assert [q for q, _ in bd2.history] == replay_check_moves, "确定性双跑出现着法分歧！"

        print(
            f"  PASS | tested={len(test_w2_list)} games (35 canonical orbits + 6 D4 rotated/reflected) "
            f"| all_black_win=100% | worst_ply={worst_ply} (<=33) | orbits_le31={le31_count}/35 "
            f"| deterministic_replay=EXACT_MATCH | elapsed={time.time()-t0:.2f}s"
        )
    finally:
        b_eng.close()


def test_white_proven_h8_w23():
    print("=== [TEST 2] V297 定理 C：天元 B1=H8 白方 23 手严格已证必不败压测 ===")
    t0 = time.time()
    w_eng = WhiteDefenseEngine("proven_h8_w23")
    # 测试涵盖近邻核心、镜像右半区与远端 M9 超集的 8 路强黑 3
    test_b3 = ["G7", "G8", "G9", "I9", "I7", "H9", "F8", "A3"]
    try:
        for b3_s in test_b3:
            bd = GomokuBoard()
            w_eng.reset("proven_h8_w23")
            bd.play(parse_sq("H8"))
            r2 = w_eng.choose_move(bd)
            assert r2.move_name == "H7" and r2.status == "PROVEN_WHITE_H8_W23"
            bd.play(r2.move_sq)
            bd.play(parse_sq(b3_s))

            while bd.winner() == 0 and bd.ply < 23:
                if bd.turn == 2:
                    rw = w_eng.choose_move(bd)
                    bd.play(rw.move_sq)
                else:
                    bd.play(strong_greedy_move(bd, 1))

            assert bd.winner() != 1, f"白方在 H8-H7-{b3_s} 第 {bd.ply} 手落败（违反 W23=FALSE）！"
            print(f"  OK | H8-H7-{b3_s:3s} -> ply={bd.ply}, winner={bd.winner()} (黑未胜)")
        print(f"  PASS | 8/8 天元分支严格守住 23 手不败 | elapsed={time.time()-t0:.2f}s")
    finally:
        w_eng.close()


def test_white_proven_p5_i7_w31():
    print("=== [TEST 3] V297 定理 B：浦月主力五手 P5_I7 白方 31 手严格已证必不败压测 ===")
    t0 = time.time()
    w_eng = WhiteDefenseEngine("proven_p5_i7_w31")
    # 测试包括头号强攻 H9 (H9->H10->F8)、F7、G8、J9、F8、A1 (M9超集)
    test_b7 = ["H9", "F7", "G8", "J9", "F8", "A1"]
    try:
        for b7_s in test_b7:
            bd = GomokuBoard()
            w_eng.reset("proven_p5_i7_w31")
            for mv in ("H8", "G7", "I8", "J8", "I7"):
                bd.play(parse_sq(mv))
            r6 = w_eng.choose_move(bd)
            assert r6.move_name == "G9" and r6.status == "PROVEN_WHITE_P5_I7_W31"
            bd.play(r6.move_sq)
            bd.play(parse_sq(b7_s))

            while bd.winner() == 0 and bd.ply < 31:
                if bd.turn == 2:
                    rw = w_eng.choose_move(bd)
                    bd.play(rw.move_sq)
                else:
                    # 针对 H9 专门注入历史最强攻线 B9=F8
                    if b7_s == "H9" and bd.ply == 8 and bd.cells[parse_sq("F8")] == 0:
                        bd.play(parse_sq("F8"))
                    else:
                        bd.play(strong_greedy_move(bd, 1))

            assert bd.winner() != 1, f"白方在 P5_I7 B7={b7_s} 第 {bd.ply} 手落败（违反 W31=FALSE）！"
            print(f"  OK | P5_I7 + W6=G9 + B7={b7_s:3s} -> ply={bd.ply}, winner={bd.winner()} (黑未胜)")
        print(f"  PASS | 6/6 浦月主力五手强攻线严格守住 31 手不败 | elapsed={time.time()-t0:.2f}s")
    finally:
        w_eng.close()


def test_black33_vs_white_frontier():
    print("=== [TEST 4] Black33DeterministicEngine vs WhiteDefenseEngine(frontier_w31) 实盘对抗 ===")
    b_eng = Black33DeterministicEngine()
    w_eng = WhiteDefenseEngine("frontier_w31")
    bd = GomokuBoard()
    try:
        while bd.winner() == 0 and bd.ply < 35:
            if bd.turn == 1:
                r = b_eng.choose_move(bd)
                bd.play(r.move_sq)
            else:
                r = w_eng.choose_move(bd)
                bd.play(r.move_sq)
        assert bd.winner() == 1 and bd.ply <= 33, f"对抗异常: winner={bd.winner()}, ply={bd.ply}"
        seq = " ".join(sq_name(q) for q, _ in bd.history)
        print(f"  PASS | 黑方在第 {bd.ply} 手连五胜 (<=33)! 棋谱: {seq}")
    finally:
        b_eng.close()
        w_eng.close()


if __name__ == "__main__":
    test_all_35_orbits_black33()
    test_white_proven_h8_w23()
    test_white_proven_p5_i7_w31()
    test_black33_vs_white_frontier()
    print("\nALL DETERMINISTIC ENGINE TESTS PASSED 100%!")
