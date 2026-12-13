#!/usr/bin/env python3
"""
15×15 无禁手自由五子棋（Freestyle Gomoku）核心规则、D4 对称群与显式证明树执行器。
与 Lean 4 形式化模型 (lean4/Gomoku/Board.lean, Symmetry.lean, Verifier.lean) 100% 坐标与五连线 ID 对齐。
"""

from typing import Dict, List, Optional, Set, Tuple

# 全盘 572 条五连线（严格对齐 Lean 4 allLines5List 与 C++ 求解器顺序）
LINES5: List[Tuple[int, int, int, int, int]] = []
BELONGS: List[List[int]] = [[] for _ in range(225)]
_DIRS = ((1, 0), (0, 1), (1, 1), (1, -1))
for _y in range(15):
    for _x in range(15):
        for _dx, _dy in _DIRS:
            _ex, _ey = _x + 4 * _dx, _y + 4 * _dy
            if 0 <= _ex < 15 and 0 <= _ey < 15:
                _lid = len(LINES5)
                _cells = tuple((_y + _k * _dy) * 15 + (_x + _k * _dx) for _k in range(5))
                LINES5.append(_cells)
                for _q in _cells:
                    BELONGS[_q].append(_lid)
assert len(LINES5) == 572

CENTER_H8 = 7 * 15 + 7  # 112


def parse_sq(s: str) -> int:
    s = s.strip().upper()
    if len(s) < 2 or not ("A" <= s[0] <= "O"):
        raise ValueError(f"非法棋盘坐标: {s}")
    x = ord(s[0]) - ord("A")
    y = int(s[1:]) - 1
    if not (0 <= x < 15 and 0 <= y < 15):
        raise ValueError(f"越界棋盘坐标: {s}")
    return y * 15 + x


def sq_name(q: int) -> str:
    return chr(ord("A") + (q % 15)) + str((q // 15) + 1)


# === 二面体群 D4（与 lean4/Gomoku/Symmetry.lean 逐元对齐） ===
D4_NAMES = ("id", "rot90", "rot180", "rot270", "flipX", "flipY", "flipD1", "flipD2")
D4_INV = {
    0: 0,  # id
    1: 3,  # rot90 <-> rot270
    2: 2,  # rot180
    3: 1,  # rot270 <-> rot90
    4: 4,  # flipX
    5: 5,  # flipY
    6: 6,  # flipD1
    7: 7,  # flipD2
}


def d4_apply(g: int, q: int) -> int:
    x, y = q % 15, q // 15
    if g == 0:
        nx, ny = x, y
    elif g == 1:
        nx, ny = 14 - y, x
    elif g == 2:
        nx, ny = 14 - x, 14 - y
    elif g == 3:
        nx, ny = y, 14 - x
    elif g == 4:
        nx, ny = 14 - x, y
    elif g == 5:
        nx, ny = x, 14 - y
    elif g == 6:
        nx, ny = y, x
    elif g == 7:
        nx, ny = 14 - y, 14 - x
    else:
        raise ValueError(f"Unknown D4 element: {g}")
    return ny * 15 + nx


def d4_canonical_w2(q: int) -> Tuple[int, int]:
    """
    将天元 H8 后的任意合法白 2 位置 `q` 精确映射至 35 个标准轨道代表元 `rep`（左下方基本域 y <= x <= 7），
    并返回 `(rep, g)` 使得 `d4_apply(g, q) == rep` 且 `d4_apply(g, H8) == H8`。
    """
    x, y = q % 15, q // 15
    dx, dy = abs(x - 7), abs(y - 7)
    a, b = min(dx, dy), max(dx, dy)
    rep = (7 - b) * 15 + (7 - a)
    for g in range(8):
        if d4_apply(g, q) == rep:
            return rep, g
    raise RuntimeError(f"无法将 {sq_name(q)} 映射至标准轨道 {sq_name(rep)}")


def mirror_x(q: int) -> int:
    """关于竖直中轴 x=7（天元列 H）左右镜像翻转（用于 H8+H7 的 118 轨道对称规约）。"""
    return (q // 15) * 15 + (14 - (q % 15))


class GomokuBoard:
    """15×15 无禁手自由五子棋棋盘状态（1=黑, 2=白, 0=空）。"""

    def __init__(self):
        self.cells = [0] * 225
        self.cb = [0] * 572
        self.cw = [0] * 572
        self.history: List[Tuple[int, int]] = []  # [(q, color)]

    def clone(self) -> "GomokuBoard":
        nb = GomokuBoard()
        nb.cells = self.cells[:]
        nb.cb = self.cb[:]
        nb.cw = self.cw[:]
        nb.history = self.history[:]
        return nb

    @property
    def ply(self) -> int:
        return len(self.history)

    @property
    def turn(self) -> int:
        return 1 if (len(self.history) % 2 == 0) else 2

    def bset_names(self) -> List[str]:
        return [sq_name(q) for q in range(225) if self.cells[q] == 1]

    def wset_names(self) -> List[str]:
        return [sq_name(q) for q in range(225) if self.cells[q] == 2]

    def play(self, q: int, color: Optional[int] = None) -> None:
        if color is None:
            color = self.turn
        if not (0 <= q < 225) or self.cells[q] != 0:
            raise ValueError(f"非法落子: {sq_name(q) if 0 <= q < 225 else q}")
        self.cells[q] = color
        arr = self.cb if color == 1 else self.cw
        for lid in BELONGS[q]:
            arr[lid] += 1
        self.history.append((q, color))

    def undo(self) -> Tuple[int, int]:
        q, color = self.history.pop()
        self.cells[q] = 0
        arr = self.cb if color == 1 else self.cw
        for lid in BELONGS[q]:
            arr[lid] -= 1
        return q, color

    def winner(self) -> int:
        for lid in range(572):
            if self.cb[lid] == 5:
                return 1
            if self.cw[lid] == 5:
                return 2
        return 0

    def is_full(self) -> bool:
        return len(self.history) >= 225

    def immediate_win_moves(self, color: int) -> List[int]:
        """返回 `color` 方所有一步即可达成五连的空位。"""
        mine = self.cb if color == 1 else self.cw
        opp = self.cw if color == 1 else self.cb
        res: List[int] = []
        seen: Set[int] = set()
        for lid in range(572):
            if mine[lid] == 4 and opp[lid] == 0:
                for q in LINES5[lid]:
                    if self.cells[q] == 0 and q not in seen:
                        seen.add(q)
                        res.append(q)
        return res

    def pure_three_empties(self, color: int) -> List[int]:
        """返回 `color` 方所有纯三线上的空位。"""
        mine = self.cb if color == 1 else self.cw
        opp = self.cw if color == 1 else self.cb
        res: List[int] = []
        seen: Set[int] = set()
        for lid in range(572):
            if mine[lid] == 3 and opp[lid] == 0:
                for q in LINES5[lid]:
                    if self.cells[q] == 0 and q not in seen:
                        seen.add(q)
                        res.append(q)
        return res

    def find_double_four_fork_move(self, color: int) -> Optional[int]:
        """若 `color` 方存在一步落子形成双冲四/活四（两条纯三线交点），返回该确定性落点。"""
        mine = self.cb if color == 1 else self.cw
        opp = self.cw if color == 1 else self.cb
        ep: Dict[int, Set[int]] = {}
        for lid in range(572):
            if mine[lid] == 3 and opp[lid] == 0:
                emps = [q for q in LINES5[lid] if self.cells[q] == 0]
                if len(emps) == 2:
                    a, b = emps
                    ep.setdefault(a, set()).add(b)
                    ep.setdefault(b, set()).add(a)
        for u in sorted(ep.keys()):
            if len(ep[u]) >= 2:
                return u
        return None


class WinTreePlayer:
    """
    显式 `V294/V295/V296` 必胜证明树 (`A5/A1/AD4/AT10/A/F1/F2/F3`) 的 100% 确定性黑方执行器。
    该执行器运行在标准轨道坐标系中，能够响应对手的一切合法落子（包括对手故意漏防或走免疫区）。
    """

    def __init__(self, tree: dict):
        self.node: Optional[dict] = tree
        self.ad4_lines: Optional[List[int]] = None
        self.f2_lines: Optional[List[int]] = None
        self.at10_lines: Optional[List[int]] = None

    def next_black_move(self, board: GomokuBoard) -> Optional[int]:
        """在轮黑方落子时，返回确定性必胜着法（标准坐标系）。"""
        # 1. 优先检查是否有立即五连胜（例如对手未防 AD4 / F1）
        wins = board.immediate_win_moves(1)
        if wins:
            return wins[0]

        # 2. 若上一手白方未防 F2/AT10 活三，黑方直接落入双四叉点制造 AD4
        if self.f2_lines is not None or self.at10_lines is not None:
            fork_u = board.find_double_four_fork_move(1)
            if fork_u is not None and not board.immediate_win_moves(2):
                self.f2_lines = None
                self.at10_lines = None
                return fork_u

        if self.node is None:
            return None

        t = self.node["t"]
        if t == "A5":
            return None
        if t == "A1":
            m = parse_sq(self.node["m"])
            self.node = None
            return m
        if t == "A":
            m = parse_sq(self.node["m"])
            self.node = self.node["c"]
            return m
        if t == "AT10":
            m = parse_sq(self.node["m"])
            self.at10_lines = list(self.node["ls"])
            self.node = None
            return m
        return None

    def on_white_move(self, w_sq: int, board: GomokuBoard) -> None:
        """在白方走完 `w_sq`（已更新到 `board` 上）后，推进必胜树状态机。"""
        if self.node is None:
            return
        t = self.node["t"]
        w_str = sq_name(w_sq)
        if t == "AD4":
            self.ad4_lines = list(self.node["ls"])
            self.node = None
        elif t == "F1":
            if w_str == self.node["d"]:
                self.node = self.node["c"]
            else:
                # 白方未堵冲四，下一手 `immediate_win_moves(1)` 立即五连杀
                self.node = None
        elif t == "F2":
            ch = self.node["ch"]
            if w_str in ch:
                self.node = ch[w_str]
            else:
                # 白方未堵活三且未反冲四，下一手落入双四叉点成 AD4 速杀
                self.f2_lines = list(self.node["ls"])
                self.node = None
        elif t == "F3":
            ch = self.node["ch"]
            if w_str in ch:
                self.node = ch[w_str]
            else:
                # 定理 M18-Exact：白方落在免疫区，直接沿 pass 子树推进必胜！
                self.node = self.node["pass"]
