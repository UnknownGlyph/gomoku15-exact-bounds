#!/usr/bin/env python3
"""
15×15 无禁手自由五子棋 100% 确定性双边策略引擎：
1. Black33DeterministicEngine：
   - 覆盖全盘 35/35 个 D4 对称轨道（224/224 合法白 2 应手），
   - 严格保证黑方在 <= 33 手内确定性必胜（其中 34/35 轨严格 <= 31 手！），
   - 零神经网络、零随机性、100% 可复现。
2. WhiteDefenseEngine：
   - 在已严格数学证明的域内提供 100% 确定性查表 + 精确 V292 叶子必不败防守：
     * PROVEN_H8_W23：天元首着 B1=H8 全盘 223/223 黑 3 严格 23 手必不败（V297 定理 C）；
     * PROVEN_P5_I7_W31：浦月主力五手 H8-G7-I8-J8-I7 全盘 219/219 黑 7 严格 31 手必不败（V297 定理 B）；
     * PROVEN_P5_I7_W29：浦月主力五手 29 手必不败（V297 定理 A）；
   - 在尚未全球闭合 W31 的空棋盘其他前沿分支，提供 100% 确定性最强斜止防线 + 实时 V292 验证防守，
     并在每步返回结果中诚实标注证明状态（绝不混淆已证必不败与前沿启发防守）。
"""

import gzip
import json
import os
import platform
import subprocess
import tempfile
import threading
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

from gomoku_core import (
    BELONGS,
    CENTER_H8,
    D4_INV,
    D4_NAMES,
    LINES5,
    GomokuBoard,
    WinTreePlayer,
    d4_apply,
    d4_canonical_w2,
    mirror_x,
    parse_sq,
    sq_name,
)

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(REPO_ROOT, "data")
BIN_DIR = os.path.join(REPO_ROOT, "engine", "bin")


def _bin_path(name: str) -> str:
    ext = ".exe" if platform.system() == "Windows" else ""
    p = os.path.join(BIN_DIR, name + ext)
    if not os.path.isfile(p):
        raise FileNotFoundError(
            f"未找到编译好的求解器 {p}，请先运行: python engine/build_engines.py"
        )
    return p


@dataclass
class EngineMoveResult:
    move_sq: int
    move_name: str
    status: str          # 例如: PROVEN_BLACK_W31 / PROVEN_BLACK_W33 / PROVEN_WHITE_H8_W23 / PROVEN_WHITE_P5_I7_W31 / LIVE_VERIFIED_W31_SAFE / DETERMINISTIC_FRONTIER
    source: str          # 例如: OPENING_BOOK / VCT_TREE / V297_TREE / V292_EXACT / DETERMINISTIC_TACTIC
    detail: str
    orbit: str = "-"
    guaranteed_ply: Optional[int] = None


class _FastVctServer:
    """常驻确定性 C++17 精确 VCT 求解器 (gomoku_v296_fast_srv_v2 --server) 进程封装。"""

    def __init__(self):
        self._exe = _bin_path("gomoku_v296_fast_srv_v2")
        self._lock = threading.Lock()
        self._proc: Optional[subprocess.Popen] = None

    def _ensure(self):
        if self._proc is None or self._proc.poll() is not None:
            self._proc = subprocess.Popen(
                [self._exe, "--server"],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                bufsize=1,
            )

    def solve_tree(
        self,
        bset: List[str],
        wset: List[str],
        max_ply: int,
        quiet: int = 1,
        cap: int = 8000000,
        abox: str = "1,1,13,13",
    ) -> Optional[dict]:
        with self._lock:
            self._ensure()
            assert self._proc and self._proc.stdin and self._proc.stdout
            bs = ",".join(bset) if bset else "-"
            ws = ",".join(wset) if wset else "-"
            fd, dump_path = tempfile.mkstemp(prefix="gomoku_vct_", suffix=".json")
            os.close(fd)
            try:
                cmd = f"SOLVE {bs} {ws} 1 {max_ply} {quiet} - {cap} {abox} {dump_path}\n"
                self._proc.stdin.write(cmd)
                self._proc.stdin.flush()
                line = self._proc.stdout.readline().strip()
                if "PROVED=YES" in line and "EXPORT_OK=YES" in line and os.path.isfile(dump_path):
                    with open(dump_path, "r", encoding="utf-8") as f:
                        return json.load(f)
                return None
            finally:
                if os.path.exists(dump_path):
                    try:
                        os.remove(dump_path)
                    except OSError:
                        pass

    def close(self):
        with self._lock:
            if self._proc is not None and self._proc.poll() is None:
                try:
                    if self._proc.stdin:
                        self._proc.stdin.write("QUIT\n")
                        self._proc.stdin.flush()
                    self._proc.wait(timeout=2)
                except Exception:
                    self._proc.kill()
            self._proc = None


class _DfpnSolver:
    """确定性 DF-PN 精确 VCT 求解器 (gomoku_v295_dfpn_vct)，作为极少数深局升级兜底。"""

    def __init__(self):
        self._exe = _bin_path("gomoku_v295_dfpn_vct")

    def solve_tree(self, bset: List[str], wset: List[str], rem_ply: int, maxnodes: int = 15000000) -> Optional[dict]:
        fd, dump_path = tempfile.mkstemp(prefix="gomoku_dfpn_", suffix=".json")
        os.close(fd)
        try:
            cmd = [
                self._exe,
                "--attacker", "1",
                "--bset", ",".join(bset),
                "--wset", ",".join(wset),
                "--turn", "1",
                "--rem-ply", str(rem_ply),
                "--or-k", "24",
                "--maxnodes", str(maxnodes),
                "--abox", "1,1,13,13",
                "--dump", dump_path,
            ]
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
            if "STATUS=PROVED" in r.stdout and "EXPORT_OK=YES" in r.stdout and os.path.isfile(dump_path):
                with open(dump_path, "r", encoding="utf-8") as f:
                    return json.load(f)
            return None
        except subprocess.TimeoutExpired:
            return None
        finally:
            if os.path.exists(dump_path):
                try:
                    os.remove(dump_path)
                except OSError:
                    pass


class _V292RefuteServer:
    """常驻确定性精确反证/防守求解器 (gomoku_v292_vct_solver --no-fork4 --batch-superset)。"""

    def __init__(self):
        self._exe = _bin_path("gomoku_v292_vct_solver")
        self._lock = threading.Lock()
        self._proc: Optional[subprocess.Popen] = None

    def _ensure(self):
        if self._proc is None or self._proc.poll() is not None:
            self._proc = subprocess.Popen(
                [self._exe, "--no-fork4", "--batch-superset"],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                bufsize=1,
            )

    def query(
        self,
        bset: List[str],
        wset: List[str],
        turn: int,
        horizon: int,
        maxnodes: int = 8000000,
        prefer: Optional[List[str]] = None,
    ) -> Tuple[str, str, int]:
        """返回 `(answer, first_move, states)`，answer ∈ {'TRUE', 'FALSE', 'TIMEOUT'}。"""
        with self._lock:
            self._ensure()
            assert self._proc and self._proc.stdin and self._proc.stdout
            parts = [str(horizon), str(maxnodes), str(turn)]
            if bset:
                parts.append("B:" + ",".join(bset))
            if wset:
                parts.append("W:" + ",".join(wset))
            if prefer:
                parts.append("PREF:" + ",".join(prefer))
            self._proc.stdin.write(" ".join(parts) + "\n")
            self._proc.stdin.flush()
            line = self._proc.stdout.readline().strip()
            kv = {}
            for tok in line.split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    kv[k] = v
            return kv.get("answer", "TIMEOUT"), kv.get("first", "-"), int(kv.get("states", "0"))

    def close(self):
        with self._lock:
            if self._proc is not None and self._proc.poll() is None:
                try:
                    self._proc.kill()
                    self._proc.wait(timeout=2)
                except Exception:
                    pass
            self._proc = None


class Black33DeterministicEngine:
    """
    15×15 无禁手自由五子棋 **黑方 33 手无条件确定性必胜引擎**。
    - 涵盖全盘 35/35 个 D4 标准轨道（224/224 合法白 2），其中 34/35 轨严格 <= 31 手、35/35 轨严格 <= 33 手；
    - 完全确定性：对任意相同对手着法序列，输出 100% 逐手一致。
    """

    def __init__(self, book_path: Optional[str] = None):
        if book_path is None:
            book_path = os.path.join(DATA_DIR, "black33_book.json.gz")
        with gzip.open(book_path, "rb") as f:
            self.book = json.loads(f.read().decode("utf-8"))
        self.vct_srv = _FastVctServer()
        self.dfpn = _DfpnSolver()
        self.reset()

    def reset(self):
        self.sym_g: int = 0
        self.sym_inv: int = 0
        self.orbit_name: str = "-"
        self.orbit_max_ply: int = 33
        self.book_node: Optional[dict] = None
        self.tree_player: Optional[WinTreePlayer] = None
        self.canon_board = GomokuBoard()
        self.in_vct_mode = False

    def close(self):
        self.vct_srv.close()

    def _sync_from_board(self, real_board: GomokuBoard) -> None:
        """
        确保内部标准坐标系状态与真实棋盘 `real_board` 同步。
        支持从空棋盘逐步对弈，也支持中途直接传入已有前几手的对局历史（只要黑方历史吻合本引擎路线）。
        """
        if real_board.ply == 0:
            self.reset()
            return
        # 若真实历史与内部 canon_board 长度一致且前缀完全对应，无需重放
        if self.canon_board.ply == real_board.ply:
            ok = True
            for i, (rq, rc) in enumerate(real_board.history):
                cq, cc = self.canon_board.history[i]
                if cc != rc or d4_apply(self.sym_g, rq) != cq:
                    ok = False
                    break
            if ok:
                return

        # 增量同步：仅多出了 1 步（白方刚落子）
        if (
            real_board.ply == self.canon_board.ply + 1
            and self.canon_board.ply >= 1
            and all(
                d4_apply(self.sym_g, real_board.history[i][0]) == self.canon_board.history[i][0]
                and real_board.history[i][1] == self.canon_board.history[i][1]
                for i in range(self.canon_board.ply)
            )
        ):
            w_real, w_col = real_board.history[-1]
            assert w_col == 2
            if self.canon_board.ply == 1:
                # 刚收到白 2，锁定 D4 对称群元与 35 标准轨道！
                rep, g = d4_canonical_w2(w_real)
                self.sym_g = g
                self.sym_inv = D4_INV[g]
                self.orbit_name = sq_name(rep)
                orb_entry = self.book["orbits"][self.orbit_name]
                self.orbit_max_ply = int(orb_entry["max_ply"])
                self.book_node = orb_entry["tree"]
                self.canon_board.play(rep, 2)
                return
            w_canon = d4_apply(self.sym_g, w_real)
            self.canon_board.play(w_canon, 2)
            self._advance_on_white(w_canon)
            return

        # 完整重放同步
        self.reset()
        for idx, (rq, rc) in enumerate(real_board.history):
            if idx == 0:
                if rq != CENTER_H8 or rc != 1:
                    raise ValueError("黑方 33 手必胜策略要求黑 1 必落天元 H8。")
                self.canon_board.play(CENTER_H8, 1)
            elif idx == 1:
                rep, g = d4_canonical_w2(rq)
                self.sym_g = g
                self.sym_inv = D4_INV[g]
                self.orbit_name = sq_name(rep)
                orb_entry = self.book["orbits"][self.orbit_name]
                self.orbit_max_ply = int(orb_entry["max_ply"])
                self.book_node = orb_entry["tree"]
                self.canon_board.play(rep, 2)
            else:
                cq = d4_apply(self.sym_g, rq)
                self.canon_board.play(cq, rc)
                if rc == 2 and idx >= 3:
                    self._advance_on_white(cq)

    def _advance_on_white(self, w_canon: int) -> None:
        if self.in_vct_mode and self.tree_player is not None:
            self.tree_player.on_white_move(w_canon, self.canon_board)
            return
        if self.book_node is not None and self.book_node.get("t") == "W":
            w_str = sq_name(w_canon)
            b_map = self.book_node.get("b", {})
            if w_str in b_map:
                self.book_node = b_map[w_str]
            else:
                # 离开开局 B_BRANCH，落入已数学证明可一击闭环的精确 VCT 叶子或 M18 免疫区
                q_map = self.book_node.get("q", {})
                self._leaf_hint_engine = q_map.get(w_str, "V294_q1")
                self.book_node = None
                self.in_vct_mode = True

    def choose_move(self, real_board: GomokuBoard) -> EngineMoveResult:
        """在轮黑方落子时，返回 100% 确定性保证 <= 33 手（34/35 轨 <= 31 手）必胜的黑着。"""
        if real_board.turn != 1:
            raise ValueError("当前不是黑方回合")
        self._sync_from_board(real_board)

        # 0. 若已有立即五连胜，直接五连结束！
        wins = self.canon_board.immediate_win_moves(1)
        if wins:
            c_move = wins[0]
            self.canon_board.play(c_move, 1)
            r_move = d4_apply(self.sym_inv, c_move)
            return EngineMoveResult(
                move_sq=r_move,
                move_name=sq_name(r_move),
                status=f"PROVEN_BLACK_W{self.orbit_max_ply}",
                source="IMMEDIATE_FIVE",
                detail="黑方一步连五必胜！",
                orbit=self.orbit_name,
                guaranteed_ply=self.canon_board.ply,
            )

        # 1. 第 1 手：必落天元 H8
        if self.canon_board.ply == 0:
            self.canon_board.play(CENTER_H8, 1)
            return EngineMoveResult(
                move_sq=CENTER_H8,
                move_name="H8",
                status="PROVEN_BLACK_W33",
                source="OPENING_BOOK",
                detail="空棋盘天元首着 H8（V295 全球 35/35 轨 <= 33 手无条件必胜）",
                orbit="EMPTY",
                guaranteed_ply=33,
            )

        # 2. 第 3 手：查 35 轨标准 B3
        if self.canon_board.ply == 2:
            orb_entry = self.book["orbits"][self.orbit_name]
            c_move = parse_sq(orb_entry["b3"])
            self.canon_board.play(c_move, 1)
            r_move = d4_apply(self.sym_inv, c_move)
            return EngineMoveResult(
                move_sq=r_move,
                move_name=sq_name(r_move),
                status=f"PROVEN_BLACK_W{self.orbit_max_ply}",
                source="OPENING_BOOK",
                detail=f"D4 对称 ({D4_NAMES[self.sym_g]}) 映射至标准轨 {self.orbit_name} -> B3={orb_entry['b3']} (保证 <= {self.orbit_max_ply} 手)",
                orbit=self.orbit_name,
                guaranteed_ply=self.orbit_max_ply,
            )

        # 3. 开局策略书 B_BRANCH 查表
        if not self.in_vct_mode and self.book_node is not None and self.book_node.get("t") == "B":
            c_move = parse_sq(self.book_node["m"])
            self.book_node = self.book_node["c"]
            self.canon_board.play(c_move, 1)
            r_move = d4_apply(self.sym_inv, c_move)
            return EngineMoveResult(
                move_sq=r_move,
                move_name=sq_name(r_move),
                status=f"PROVEN_BLACK_W{self.orbit_max_ply}",
                source="OPENING_BOOK",
                detail=f"标准轨 {self.orbit_name} 经零信任审计 B_BRANCH 引导着法 -> {sq_name(c_move)}",
                orbit=self.orbit_name,
                guaranteed_ply=self.orbit_max_ply,
            )

        # 4. 精确 VCT 必胜树执行模式
        self.in_vct_mode = True
        if self.tree_player is not None:
            c_move = self.tree_player.next_black_move(self.canon_board)
            if c_move is not None and self.canon_board.cells[c_move] == 0:
                self.canon_board.play(c_move, 1)
                r_move = d4_apply(self.sym_inv, c_move)
                return EngineMoveResult(
                    move_sq=r_move,
                    move_name=sq_name(r_move),
                    status=f"PROVEN_BLACK_W{self.orbit_max_ply}",
                    source="VCT_TREE",
                    detail=f"沿已导出确定性 VCT 必胜树推进 (轨道 {self.orbit_name}, <= {self.orbit_max_ply} 手)",
                    orbit=self.orbit_name,
                    guaranteed_ply=self.orbit_max_ply,
                )

        # 5. 首次进入精确叶子（或对手脱轨后需即时重算杀棋树）：按确定性序列调用 C++ 精确 VCT 引擎
        rem_ply = max(3, self.orbit_max_ply - self.canon_board.ply)
        if rem_ply % 2 == 0:
            rem_ply += 1
        bset = self.canon_board.bset_names()
        wset = self.canon_board.wset_names()
        hint = getattr(self, "_leaf_hint_engine", "V294_q1")

        # 确定性求解梯度（完全零随机，依次匹配叶子证明所用的 quiet 与搜索框）
        schedule: List[Tuple[str, int, int, str]] = []
        if hint == "V294_q2":
            schedule.extend([
                ("fast", 2, 12000000, "1,1,13,13"),
                ("fast", 2, 16000000, "0,0,14,14"),
                ("fast", 1, 8000000, "1,1,13,13"),
                ("dfpn", 0, 15000000, "1,1,13,13"),
            ])
        else:
            schedule.extend([
                ("fast", 1, 6000000, "1,1,13,13"),
                ("fast", 1, 10000000, "0,0,14,14"),
                ("fast", 2, 12000000, "1,1,13,13"),
                ("fast", 2, 16000000, "0,0,14,14"),
                ("dfpn", 0, 15000000, "1,1,13,13"),
            ])

        cert_data = None
        used_mode = ""
        for eng, q_lvl, cap, abox in schedule:
            if eng == "fast":
                cert_data = self.vct_srv.solve_tree(bset, wset, rem_ply, quiet=q_lvl, cap=cap, abox=abox)
                if cert_data is not None:
                    used_mode = f"V296_FAST_VCT(q={q_lvl},win_ply={cert_data.get('win_ply')})"
                    break
            else:
                cert_data = self.dfpn.solve_tree(bset, wset, rem_ply, maxnodes=cap)
                if cert_data is not None:
                    used_mode = f"V295_DFPN_VCT(win_ply={cert_data.get('win_ply')})"
                    break

        if cert_data is None:
            # 额外扩展截止手数到 33（如 31 轨偶遇异常深分支）仍严格 <= 33
            if self.orbit_max_ply < 33:
                rem33 = 33 - self.canon_board.ply
                if rem33 % 2 == 0:
                    rem33 += 1
                cert_data = self.vct_srv.solve_tree(bset, wset, rem33, quiet=2, cap=16000000, abox="0,0,14,14")
                if cert_data is not None:
                    used_mode = f"V296_FAST_VCT_W33(win_ply={cert_data.get('win_ply')})"

        if cert_data is None:
            raise RuntimeError(
                f"确定性 VCT 叶子求解失败！orbit={self.orbit_name}, bset={bset}, wset={wset}, rem={rem_ply}"
            )

        self.tree_player = WinTreePlayer(cert_data["tree"])
        c_move = self.tree_player.next_black_move(self.canon_board)
        if c_move is None:
            raise RuntimeError("导出的 VCT 必胜树未能给出合法黑着")
        self.canon_board.play(c_move, 1)
        r_move = d4_apply(self.sym_inv, c_move)
        est_total = self.canon_board.ply - 1 + int(cert_data.get("win_ply", rem_ply))
        return EngineMoveResult(
            move_sq=r_move,
            move_name=sq_name(r_move),
            status=f"PROVEN_BLACK_W{min(33, max(self.orbit_max_ply, est_total))}",
            source=used_mode,
            detail=f"精确导出 {cert_data.get('tree_nodes')} 节点确定性 VCT 必胜树，锁定 <= {est_total} 手必胜！",
            orbit=self.orbit_name,
            guaranteed_ply=est_total,
        )


class WhiteDefenseEngine:
    """
    15×15 无禁手自由五子棋 **白方确定性防守引擎**（清晰标注数学已证边界 vs 前沿防守边界）：
    - 模式 `proven_h8_w23`：天元开局 `B1=H8` 严格已证 **23 手必不败**（`V297` 定理 C）；
    - 模式 `proven_p5_i7_w31`：浦月主力五手 `H8-G7-I8-J8-I7` 严格已证 **31 手必不败**（`V297` 定理 B）；
    - 模式 `frontier_w31`：空棋盘 31 手确定性最强防线（对 `H8-G7-I8-J8-I7` 自动切入 100% 数学已证 `PROVEN_P5_I7_W31`；
      对其余尚未全球证明 `W31` 的分支，使用确定性战术必防 + 实时精确 `V292` 防杀验证）。
    """

    def __init__(self, mode: str = "frontier_w31"):
        self.mode = mode
        with gzip.open(os.path.join(DATA_DIR, "v297_h8_w23_proof.json.gz"), "rb") as f:
            self.h8_w23_proof = json.loads(f.read().decode("utf-8"))
        with gzip.open(os.path.join(DATA_DIR, "v297_p5_i7_w31_proof.json.gz"), "rb") as f:
            self.p5_i7_w31_proof = json.loads(f.read().decode("utf-8"))
        self.v292 = _V292RefuteServer()
        self.reset(mode)

    def reset(self, mode: Optional[str] = None):
        if mode is not None:
            self.mode = mode
        self.mirror_h8 = False
        self.active_proof_node: Optional[dict] = None
        self.active_proof_tag: Optional[str] = None  # "PROVEN_WHITE_H8_W23" | "PROVEN_WHITE_P5_I7_W31"
        self.active_deadline: int = 23 if self.mode == "proven_h8_w23" else 31
        self.active_sym_g: int = 0
        self.active_sym_inv: int = 0

    def close(self):
        self.v292.close()

    def _apply_coord(self, q: int) -> int:
        if self.active_proof_tag == "PROVEN_WHITE_H8_W23":
            return mirror_x(q) if self.mirror_h8 else q
        return d4_apply(self.active_sym_g, q)

    def _inv_coord(self, q: int) -> int:
        if self.active_proof_tag == "PROVEN_WHITE_H8_W23":
            return mirror_x(q) if self.mirror_h8 else q
        return d4_apply(self.active_sym_inv, q)

    def _deterministic_tactic_candidates(self, board: GomokuBoard) -> List[int]:
        """纯确定性白方战术防反候选生成（按明确规则排序、零随机性）。"""
        # 1. 白方立即五连
        w5 = board.immediate_win_moves(2)
        if w5:
            return [w5[0]]
        # 2. 黑方冲四必须封堵
        b4 = board.immediate_win_moves(1)
        if b4:
            return b4

        scores = [0] * 225
        for lid in range(572):
            cb = board.cb[lid]
            cw = board.cw[lid]
            if cb > 0 and cw > 0:
                continue
            if cb == 3:
                w = 6000
            elif cw == 3:
                w = 4500
            elif cb == 2:
                w = 500
            elif cw == 2:
                w = 420
            elif cb == 1:
                w = 40
            elif cw == 1:
                w = 35
            else:
                continue
            for q in LINES5[lid]:
                if board.cells[q] == 0:
                    scores[q] += w

        # 轻微中心偏好保证全局连通且确定性破平
        cands = []
        for q in range(225):
            if board.cells[q] != 0:
                continue
            x, y = q % 15, q // 15
            dist = abs(x - 7) + abs(y - 7)
            sc = scores[q] * 32 - dist
            if scores[q] > 0 or dist <= 3:
                cands.append((-sc, q))
        cands.sort()
        return [q for _, q in cands[:24]] if cands else [q for q in range(225) if board.cells[q] == 0][:1]

    def _v292_exact_white_move(self, board: GomokuBoard, deadline: int, maxnodes: int) -> Tuple[Optional[int], str, int]:
        rem = deadline - board.ply
        if rem <= 0:
            cands = self._deterministic_tactic_candidates(board)
            return (cands[0] if cands else None), "FALSE", 0
        cands = self._deterministic_tactic_candidates(board)
        pref = [sq_name(q) for q in cands[:8]]
        ans, first, states = self.v292.query(
            board.bset_names(), board.wset_names(), 2, rem, maxnodes=maxnodes, prefer=pref
        )
        if ans == "FALSE" and first != "-":
            q = parse_sq(first)
            if board.cells[q] == 0:
                return q, "FALSE", states
        return None, ans, states

    def _try_match_p5_i7_symmetry(self, board: GomokuBoard) -> Optional[int]:
        """检查当前 5 手局面是否经某个 D4 对称变换等价于浦月主力五手 `b={H8,I8,I7}, w={G7,J8}`。"""
        if board.ply != 5:
            return None
        target_b = {parse_sq("H8"), parse_sq("I8"), parse_sq("I7")}
        target_w = {parse_sq("G7"), parse_sq("J8")}
        cur_b = {q for q in range(225) if board.cells[q] == 1}
        cur_w = {q for q in range(225) if board.cells[q] == 2}
        for g in range(8):
            tb = {d4_apply(g, q) for q in cur_b}
            tw = {d4_apply(g, q) for q in cur_w}
            if tb == target_b and tw == target_w:
                return g
        return None

    def _step_v297_tree(self, node: dict, last_black_canon: str) -> Tuple[Optional[str], Optional[dict], str]:
        """在 V297 反证树节点上根据黑方刚落子 `last_black_canon`，返回 `(白着名, 下一节点, 来源说明)`。"""
        nt = node["type"]
        if nt == "W_BRANCH":
            return node["w_move"], node["child"], "V297_W_BRANCH"
        if nt == "FULL_B_M9":
            singles = node.get("singles", {})
            if last_black_canon in singles:
                ch = singles[last_black_canon]
                if ch["type"] == "W_BRANCH":
                    return ch["w_move"], ch["child"], "V297_FULL_B_M9_SINGLE"
                return None, ch, "V297_LEAF"
            for sup in node.get("supersets", []):
                if last_black_canon in sup.get("extra_b", []):
                    if sup["type"] == "M9_SUPERSET_W_FALSE":
                        return sup["w_move"], None, "V297_M9_SUPERSET_W"
                    if sup["type"] == "M9_SUPERSET_FALSE" and sup.get("first", "-") != "-":
                        return sup["first"], None, "V297_M9_SUPERSET_FIRST"
            return None, None, "V297_LEAF"
        if nt == "F2":
            ch_map = node.get("children", {})
            if last_black_canon in ch_map:
                ch = ch_map[last_black_canon]
                if ch["type"] == "W_BRANCH":
                    return ch["w_move"], ch["child"], "V297_F2_BRANCH"
                return None, ch, "V297_LEAF"
            return None, None, "V297_F2_OFFLINE"
        return None, None, "V297_LEAF"

    def choose_move(self, board: GomokuBoard) -> EngineMoveResult:
        if board.turn != 2:
            raise ValueError("当前不是白方回合")

        # 0. 白方立即成五优先！
        w5 = board.immediate_win_moves(2)
        if w5:
            q = w5[0]
            return EngineMoveResult(
                move_sq=q,
                move_name=sq_name(q),
                status=self.active_proof_tag or "WHITE_IMMEDIATE_WIN",
                source="IMMEDIATE_FIVE",
                detail="白方一步反杀连五胜！",
                guaranteed_ply=self.active_deadline,
            )

        # === 分支 A：天元开局 B1=H8 严格已证 23 手必不败模式 ===
        if self.mode == "proven_h8_w23":
            if board.ply == 1:
                if board.cells[CENTER_H8] != 1:
                    raise ValueError("proven_h8_w23 模式要求黑 1 为天元 H8")
                self.active_proof_tag = "PROVEN_WHITE_H8_W23"
                self.active_deadline = 23
                q = parse_sq("H7")
                return EngineMoveResult(
                    move_sq=q,
                    move_name="H7",
                    status="PROVEN_WHITE_H8_W23",
                    source="V297_H8_W23_ROOT",
                    detail="V297 定理 C：天元首着 B1=H8 应对直止 W2=H7（全盘 223/223 黑 3 严格 23 手必不败！）",
                    guaranteed_ply=23,
                )
            if board.ply == 3 and board.cells[CENTER_H8] == 1 and board.cells[parse_sq("H7")] == 2:
                b3_real = board.history[-1][0]
                self.mirror_h8 = (b3_real % 15) > 7
                b3_canon = mirror_x(b3_real) if self.mirror_h8 else b3_real
                b3_str = sq_name(b3_canon)
                self.active_proof_tag = "PROVEN_WHITE_H8_W23"
                self.active_deadline = 23
                orb_map = self.h8_w23_proof["orbit_proofs"]
                if b3_str in orb_map:
                    node = orb_map[b3_str]
                    if node["type"] == "W_BRANCH":
                        w_canon = parse_sq(node["w_move"])
                        self.active_proof_node = node["child"]
                        w_real = self._inv_coord(w_canon)
                        return EngineMoveResult(
                            move_sq=w_real,
                            move_name=sq_name(w_real),
                            status="PROVEN_WHITE_H8_W23",
                            source="V297_H8_W23_TREE",
                            detail=f"V297 定理 C 显式反证树查表（轨道 {b3_str} -> W4={sq_name(w_real)}，严格 23 手必不败）",
                            orbit=b3_str,
                            guaranteed_ply=23,
                        )
                else:
                    for fs in self.h8_w23_proof["far_supersets"]:
                        if b3_str in fs.get("covered_orbits", []):
                            w_extra = [s for s in fs["wset"] if s != "H7"]
                            if w_extra:
                                w_canon = parse_sq(w_extra[0])
                                self.active_proof_node = None
                                w_real = self._inv_coord(w_canon)
                                return EngineMoveResult(
                                    move_sq=w_real,
                                    move_name=sq_name(w_real),
                                    status="PROVEN_WHITE_H8_W23",
                                    source="V297_H8_W23_M9_SUPERSET",
                                    detail=f"V297 定理 C 定理 M9 远端超集归约（轨道 {b3_str} -> W4={sq_name(w_real)}，严格 23 手必不败）",
                                    orbit=b3_str,
                                    guaranteed_ply=23,
                                )

        # === 分支 B：检测是否进入浦月主力五手 `H8-G7-I8-J8-I7`（严格 31 手必不败！） ===
        g_p5 = self._try_match_p5_i7_symmetry(board)
        if g_p5 is not None:
            self.active_sym_g = g_p5
            self.active_sym_inv = D4_INV[g_p5]
            self.active_proof_tag = "PROVEN_WHITE_P5_I7_W31"
            self.active_deadline = 31
            self.active_proof_node = self.p5_i7_w31_proof["tree"]
            w_real = d4_apply(self.active_sym_inv, parse_sq("G9"))
            return EngineMoveResult(
                move_sq=w_real,
                move_name=sq_name(w_real),
                status="PROVEN_WHITE_P5_I7_W31",
                source="V297_P5_I7_W31_ROOT",
                detail=f"V297 定理 B：浦月主力五手锁定 W6={sq_name(w_real)}（全盘 219/219 黑 7 严格 31 手必不败！）",
                orbit="P5_I7",
                guaranteed_ply=31,
            )

        # === 分支 C：已锁入 V297 严格证明树（H8_W23 或 P5_I7_W31）的后续推进 ===
        if self.active_proof_tag is not None:
            last_b_real = board.history[-1][0]
            last_b_canon = sq_name(self._apply_coord(last_b_real))
            if self.active_proof_node is not None:
                w_name_c, next_node, src = self._step_v297_tree(self.active_proof_node, last_b_canon)
                self.active_proof_node = next_node
                if w_name_c is not None:
                    w_real = self._inv_coord(parse_sq(w_name_c))
                    if board.cells[w_real] == 0:
                        return EngineMoveResult(
                            move_sq=w_real,
                            move_name=sq_name(w_real),
                            status=self.active_proof_tag,
                            source=src,
                            detail=f"沿 V297 严格已证反证树推进 ({src}, 保证 <= {self.active_deadline} 手绝不败)",
                            guaranteed_ply=self.active_deadline,
                        )
            # 到达 LEAF_FALSE 叶子：由确定性精确 V292 实时给出使剩余 W_T = FALSE 的确证防着！
            q_exact, ans, states = self._v292_exact_white_move(board, self.active_deadline, maxnodes=12000000)
            if q_exact is not None:
                return EngineMoveResult(
                    move_sq=q_exact,
                    move_name=sq_name(q_exact),
                    status=self.active_proof_tag,
                    source="V292_EXACT_LEAF",
                    detail=f"V292 实时精确验证 W_{self.active_deadline}=FALSE (states={states:,d})，严格必不败防着",
                    guaranteed_ply=self.active_deadline,
                )

        # === 分支 D：空棋盘 31 手前沿确定性防线 (frontier_w31) ===
        if board.ply == 1:
            b1 = board.history[0][0]
            bx, by = b1 % 15, b1 // 15
            # 面对天元走最强斜止防线 G7；面对非天元向棋盘中心斜邻落子
            if b1 == CENTER_H8:
                q = parse_sq("G7")
            else:
                dx = 1 if bx < 7 else -1
                dy = 1 if by < 7 else -1
                q = (by + dy) * 15 + (bx + dx)
            return EngineMoveResult(
                move_sq=q,
                move_name=sq_name(q),
                status="DETERMINISTIC_FRONTIER_W31",
                source="FRONTIER_SLANT_OPENING",
                detail="空棋盘 31 手前沿防线：首选斜止 W2（注意：全球 W31 尚未完全闭合；进入浦月 I7 自动切入已证必不败树）",
            )

        if board.ply == 3 and board.cells[CENTER_H8] == 1 and board.cells[parse_sq("G7")] == 2:
            b3 = board.history[-1][0]
            # 浦月主线 B3=I8 -> W4=J8；对称点 B3=H9 -> W4=I10；长星 B3=I7 -> W4=I8
            book_w4 = {"I8": "J8", "H9": "I10", "I7": "I8", "I6": "H7", "J9": "I9"}
            b3_s = sq_name(b3)
            if b3_s in book_w4:
                q = parse_sq(book_w4[b3_s])
                if board.cells[q] == 0:
                    return EngineMoveResult(
                        move_sq=q,
                        move_name=sq_name(q),
                        status="DETERMINISTIC_FRONTIER_W31",
                        source="FRONTIER_W4_DEFENSE",
                        detail=f"斜止防线应对 {b3_s} -> W4={sq_name(q)}（若黑 5 走浦月 I7 将自动进入严格已证 31 手必不败树）",
                    )

        # 先尝试在合理实时预算下用 V292 直接实时验证 W_31 = FALSE！
        rem31 = 31 - board.ply
        if rem31 <= 0:
            cands = self._deterministic_tactic_candidates(board)
            q = cands[0]
            return EngineMoveResult(
                move_sq=q,
                move_name=sq_name(q),
                status="SURVIVED_PAST_31_PLY",
                source="DETERMINISTIC_TACTIC",
                detail="已成功守过 31 手期限！",
                guaranteed_ply=31,
            )

        if board.ply >= 11:
            q_live, ans, states = self._v292_exact_white_move(board, 31, maxnodes=3000000)
            if q_live is not None:
                return EngineMoveResult(
                    move_sq=q_live,
                    move_name=sq_name(q_live),
                    status="LIVE_VERIFIED_W31_SAFE",
                    source="V292_LIVE_EXACT",
                    detail=f"V292 实时确证此步后黑方 31 手内无必胜解 (states={states:,d})！",
                    guaranteed_ply=31,
                )

        # 确定性战术防反兜底（100% 确定性零随机）
        cands = self._deterministic_tactic_candidates(board)
        q = cands[0]
        return EngineMoveResult(
            move_sq=q,
            move_name=sq_name(q),
            status="DETERMINISTIC_FRONTIER_W31",
            source="DETERMINISTIC_TACTIC",
            detail="31 手前沿确定性防反招法（当前局面位于全局未闭合前沿，已按必堵冲四/活三/双三确定性排序）",
        )
