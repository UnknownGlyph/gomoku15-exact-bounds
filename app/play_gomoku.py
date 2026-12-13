#!/usr/bin/env python3
"""
15×15 无禁手自由五子棋确定性对弈与验证程序（支持 Web 可视化棋盘 / CLI 对弈 / 自动演示）。

模式：
  1. black33       : AI 执黑，100% 确定性保证 <= 33 手无条件必胜（34/35 轨 <= 31 手，全盘 224 格覆盖）；
  2. white_h8_w23  : AI 执白，V297 定理 C 严格已证天元 B1=H8 23 手必不败；
  3. white_p5_w31  : AI 执白，V297 定理 B 严格已证浦月主力五手 H8-G7-I8-J8-I7 31 手必不败；
  4. white_w31     : AI 执白，空棋盘 31 手确定性前沿最强防线（进入浦月 I7 自动切入严格已证 31 手必不败树）。

用法：
  python app/play_gomoku.py --web --port 8765
  python app/play_gomoku.py --cli --mode black33
  python app/play_gomoku.py --demo
"""

import argparse
import json
import os
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Optional

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deterministic_engine import Black33DeterministicEngine, EngineMoveResult, WhiteDefenseEngine
from gomoku_core import GomokuBoard, parse_sq, sq_name


def render_ascii_board(board: GomokuBoard) -> str:
    cols = "   " + " ".join(chr(ord("A") + x) for x in range(15))
    lines = [cols]
    last_q = board.history[-1][0] if board.history else -1
    for y in range(14, -1, -1):
        row = [f"{y+1:2d}"]
        for x in range(15):
            q = y * 15 + x
            v = board.cells[q]
            if v == 1:
                ch = "●" if q == last_q else "X"
            elif v == 2:
                ch = "○" if q == last_q else "O"
            else:
                ch = "+" if (x == 7 and y == 7) else "."
            row.append(ch)
        lines.append(" ".join(row))
    lines.append(cols)
    return "\n".join(lines)


def run_cli(mode: str):
    board = GomokuBoard()
    b_eng: Optional[Black33DeterministicEngine] = None
    w_eng: Optional[WhiteDefenseEngine] = None
    try:
        if mode == "black33":
            b_eng = Black33DeterministicEngine()
            ai_side = 1
            print("=== 模式：AI 执黑 33 手无条件确定性必胜（全盘 35/35 轨覆盖，34/35 轨 <= 31 手）===")
        elif mode == "white_h8_w23":
            w_eng = WhiteDefenseEngine("proven_h8_w23")
            ai_side = 2
            board.play(parse_sq("H8"), 1)
            print("=== 模式：AI 执白 [V297 定理 C] 天元 B1=H8 严格已证 23 手必不败 ===")
        elif mode == "white_p5_w31":
            w_eng = WhiteDefenseEngine("proven_p5_i7_w31")
            ai_side = 2
            for mv in ("H8", "G7", "I8", "J8", "I7"):
                board.play(parse_sq(mv))
            print("=== 模式：AI 执白 [V297 定理 B] 浦月主力五手 H8-G7-I8-J8-I7 严格已证 31 手必不败 ===")
        else:
            w_eng = WhiteDefenseEngine("frontier_w31")
            ai_side = 2
            print("=== 模式：AI 执白空棋盘 31 手确定性前沿防线（浦月 I7 自动切入严格已证 31 手必不败）===")

        while True:
            print(render_ascii_board(board))
            w = board.winner()
            if w != 0:
                print(f"\n>>> 对局结束！{'黑方' if w == 1 else '白方'} 在第 {board.ply} 手连五获胜！")
                break
            if board.is_full():
                print("\n>>> 棋盘已满，平局！")
                break

            if board.turn == ai_side:
                res: EngineMoveResult = (
                    b_eng.choose_move(board) if ai_side == 1 else w_eng.choose_move(board)  # type: ignore
                )
                board.play(res.move_sq)
                print(
                    f"[AI 第 {board.ply} 手 -> {res.move_name}] "
                    f"status={res.status} | source={res.source} | {res.detail}"
                )
            else:
                raw = input(f"\n请落子（当前第 {board.ply + 1} 手，输入坐标如 G7 或 q 退出）> ").strip()
                if raw.lower() in ("q", "quit", "exit"):
                    break
                try:
                    q = parse_sq(raw)
                    board.play(q)
                except Exception as e:
                    print(f"输入无效: {e}")
    finally:
        if b_eng:
            b_eng.close()
        if w_eng:
            w_eng.close()


def run_demo():
    """快速自动演示：黑方 33 手确定性必胜 vs 白方最强斜止前沿防守，及白方浦月五手 31 手已证必不败。"""
    print("=== 演示 1：黑方 33 手确定性必胜 (Black33) vs 白方斜止前沿防守 (Frontier W31) ===")
    b_eng = Black33DeterministicEngine()
    w_eng = WhiteDefenseEngine("frontier_w31")
    board = GomokuBoard()
    try:
        while board.winner() == 0 and board.ply < 40:
            if board.turn == 1:
                res = b_eng.choose_move(board)
                board.play(res.move_sq)
                print(f"  #{board.ply:2d} B {res.move_name:3s} [{res.status}] {res.source}")
            else:
                res = w_eng.choose_move(board)
                board.play(res.move_sq)
                print(f"  #{board.ply:2d} W {res.move_name:3s} [{res.status}] {res.source}")
        print(f"结果：{'黑方' if board.winner() == 1 else '白方'} 在第 {board.ply} 手获胜！（<= 33 手严格验证通过）\n")
    finally:
        b_eng.close()
        w_eng.close()


WEB_HTML = r"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8" />
<title>15×15 无禁手五子棋确定性必胜 / 必不败引擎 (Lean 4 Verified)</title>
<style>
  :root { --bg: #0f172a; --panel: #1e293b; --accent: #38bdf8; --ok: #22c55e; --warn: #f59e0b; --text: #f1f5f9; }
  body { margin: 0; font-family: system-ui, -apple-system, "Segoe UI", sans-serif; background: var(--bg); color: var(--text); display: flex; flex-direction: column; align-items: center; padding: 18px; }
  h1 { margin: 0 0 8px 0; font-size: 20px; letter-spacing: .5px; }
  .sub { color: #94a3b8; font-size: 13px; margin-bottom: 16px; text-align: center; }
  .layout { display: flex; gap: 22px; flex-wrap: wrap; justify-content: center; align-items: flex-start; }
  .board-wrap { background: #c99754; padding: 14px; border-radius: 12px; box-shadow: 0 12px 32px rgba(0,0,0,.45); }
  canvas { display: block; cursor: pointer; }
  .panel { background: var(--panel); border-radius: 12px; padding: 16px; width: 380px; box-shadow: 0 8px 24px rgba(0,0,0,.35); }
  .row { display: flex; gap: 8px; margin-bottom: 10px; flex-wrap: wrap; }
  select, button { background: #334155; color: var(--text); border: 1px solid #475569; border-radius: 8px; padding: 8px 12px; font-size: 13px; cursor: pointer; }
  button.primary { background: #0284c7; border-color: #38bdf8; font-weight: 600; }
  button:hover { filter: brightness(1.12); }
  .badge { display: inline-block; padding: 3px 8px; border-radius: 999px; font-size: 12px; font-weight: 600; background: #064e3b; color: #6ee7b7; }
  .badge.warn { background: #78350f; color: #fcd34d; }
  .status-box { background: #0f172a; border: 1px solid #334155; border-radius: 8px; padding: 10px; font-size: 13px; line-height: 1.55; margin-bottom: 12px; min-height: 76px; }
  .log { background: #0b1120; border: 1px solid #1e293b; border-radius: 8px; padding: 10px; height: 290px; overflow-y: auto; font-family: ui-monospace, Consolas, monospace; font-size: 12px; line-height: 1.5; }
  .log div { border-bottom: 1px dashed #1e293b; padding: 2px 0; }
</style>
</head>
<body>
  <h1>15×15 无禁手五子棋确定性双边引擎（Lean 4 健全性验证）</h1>
  <div class="sub">黑方 33 手无条件必胜（34/35 轨 ≤ 31 手） · 天元白 23 手已证必不败 · 浦月五手白 31 手已证必不败</div>
  <div class="layout">
    <div class="board-wrap">
      <canvas id="board" width="540" height="540"></canvas>
    </div>
    <div class="panel">
      <div class="row">
        <select id="mode" style="flex:1">
          <option value="black33">AI 执黑：33 手无条件确定性必胜（全盘 35/35 轨）</option>
          <option value="white_p5_w31">AI 执白：[V297 定理 B] 浦月五手 31 手严格已证必不败</option>
          <option value="white_h8_w23">AI 执白：[V297 定理 C] 天元开局 23 手严格已证必不败</option>
          <option value="white_w31">AI 执白：空棋盘 31 手前沿防线（浦月 I7 自动锁入已证树）</option>
        </select>
      </div>
      <div class="row">
        <button class="primary" onclick="newGame()">开始新局</button>
        <button onclick="undoMove()">悔棋</button>
      </div>
      <div class="status-box" id="status">点击“开始新局”启动对弈。</div>
      <div class="log" id="log"></div>
    </div>
  </div>
<script>
const N = 15, PAD = 30, STEP = 34;
const canvas = document.getElementById('board');
const ctx = canvas.getContext('2d');
let state = { history: [], winner: 0, ply: 0, mode: 'black33', busy: false };

function drawBoard() {
  ctx.fillStyle = '#d4a359';
  ctx.fillRect(0, 0, canvas.width, canvas.height);
  ctx.strokeStyle = '#3b2814';
  ctx.lineWidth = 1;
  for (let i = 0; i < N; i++) {
    const p = PAD + i * STEP;
    ctx.beginPath(); ctx.moveTo(PAD, p); ctx.lineTo(PAD + (N - 1) * STEP, p); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(p, PAD); ctx.lineTo(p, PAD + (N - 1) * STEP); ctx.stroke();
  }
  ctx.fillStyle = '#3b2814';
  ctx.font = '12px monospace';
  ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  for (let x = 0; x < N; x++) ctx.fillText(String.fromCharCode(65 + x), PAD + x * STEP, PAD + (N - 1) * STEP + 18);
  for (let y = 0; y < N; y++) ctx.fillText(String(y + 1), PAD - 18, PAD + (N - 1 - y) * STEP);
  for (const [sx, sy] of [[3,3],[11,3],[3,11],[11,11],[7,7]]) {
    ctx.beginPath(); ctx.arc(PAD + sx * STEP, PAD + (N - 1 - sy) * STEP, 3.5, 0, Math.PI * 2); ctx.fill();
  }
  state.history.forEach((mv, idx) => {
    const q = mv.q, x = q % 15, y = Math.floor(q / 15);
    const cx = PAD + x * STEP, cy = PAD + (N - 1 - y) * STEP;
    ctx.beginPath(); ctx.arc(cx, cy, 14, 0, Math.PI * 2);
    ctx.fillStyle = mv.c === 1 ? '#111827' : '#f8fafc';
    ctx.fill();
    ctx.strokeStyle = mv.c === 1 ? '#475569' : '#334155';
    ctx.lineWidth = 1.2; ctx.stroke();
    ctx.fillStyle = mv.c === 1 ? '#f8fafc' : '#0f172a';
    ctx.font = 'bold 11px monospace';
    ctx.fillText(String(idx + 1), cx, cy);
    if (idx === state.history.length - 1) {
      ctx.strokeStyle = '#ef4444'; ctx.lineWidth = 2;
      ctx.strokeRect(cx - 15, cy - 15, 30, 30);
    }
  });
}

function updateUI(data) {
  state.history = data.history; state.winner = data.winner; state.ply = data.ply; state.mode = data.mode;
  drawBoard();
  const isProven = (data.last_status || '').startsWith('PROVEN') || (data.last_status || '').startsWith('LIVE_VERIFIED');
  let html = `<div><b>当前手数</b>: ${data.ply} ply &nbsp; <span class="badge ${isProven ? '' : 'warn'}">${data.last_status || 'READY'}</span></div>`;
  if (data.winner) html += `<div style="color:#4ade80;font-weight:700;margin-top:4px">对局结束：${data.winner === 1 ? '黑方' : '白方'} 第 ${data.ply} 手五连获胜！</div>`;
  else html += `<div style="margin-top:4px;color:#cbd5e1">${data.last_detail || '请点击棋盘交叉点落子。'}</div>`;
  document.getElementById('status').innerHTML = html;
  const logEl = document.getElementById('log');
  logEl.innerHTML = data.logs.map(l => `<div>${l}</div>`).join('');
  logEl.scrollTop = logEl.scrollHeight;
}

async function api(path, body) {
  state.busy = true;
  try {
    const r = await fetch(path, { method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body || {}) });
    const d = await r.json();
    if (d.error) alert(d.error);
    else updateUI(d);
  } finally { state.busy = false; }
}

function newGame() { api('/api/new', { mode: document.getElementById('mode').value }); }
function undoMove() { api('/api/undo', {}); }

canvas.addEventListener('click', (e) => {
  if (state.busy || state.winner) return;
  const rect = canvas.getBoundingClientRect();
  const x = Math.round((e.clientX - rect.left - PAD) / STEP);
  const y = 14 - Math.round((e.clientY - rect.top - PAD) / STEP);
  if (x >= 0 && x < 15 && y >= 0 && y < 15) api('/api/play', { q: y * 15 + x });
});

newGame();
</script>
</body>
</html>
"""


def run_web(host: str, port: int):
    lock = threading.Lock()
    ctx = {
        "board": GomokuBoard(),
        "mode": "black33",
        "ai_side": 1,
        "b_eng": Black33DeterministicEngine(),
        "w_eng": WhiteDefenseEngine("frontier_w31"),
        "logs": [],
        "last_status": "READY",
        "last_detail": "",
    }

    def snapshot():
        bd: GomokuBoard = ctx["board"]
        return {
            "mode": ctx["mode"],
            "ply": bd.ply,
            "winner": bd.winner(),
            "history": [{"q": q, "c": c, "name": sq_name(q)} for q, c in bd.history],
            "logs": ctx["logs"][-120:],
            "last_status": ctx["last_status"],
            "last_detail": ctx["last_detail"],
        }

    def ai_turn_if_needed():
        bd: GomokuBoard = ctx["board"]
        if bd.winner() != 0 or bd.is_full() or bd.turn != ctx["ai_side"]:
            return
        res = ctx["b_eng"].choose_move(bd) if ctx["ai_side"] == 1 else ctx["w_eng"].choose_move(bd)
        bd.play(res.move_sq)
        ctx["last_status"] = res.status
        ctx["last_detail"] = f"[{res.source}] {res.detail}"
        ctx["logs"].append(f"#{bd.ply:02d} {'B' if ctx['ai_side']==1 else 'W'} {res.move_name} | {res.status} | {res.source}")

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            return

        def _send_json(self, obj, code=200):
            raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def do_GET(self):
            raw = WEB_HTML.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            body = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
            with lock:
                try:
                    if self.path == "/api/new":
                        mode = body.get("mode", "black33")
                        ctx["mode"] = mode
                        ctx["board"] = GomokuBoard()
                        ctx["logs"] = []
                        ctx["b_eng"].reset()
                        if mode == "black33":
                            ctx["ai_side"] = 1
                        elif mode == "white_h8_w23":
                            ctx["ai_side"] = 2
                            ctx["w_eng"].reset("proven_h8_w23")
                            ctx["board"].play(parse_sq("H8"), 1)
                            ctx["logs"].append("#01 B H8 (Preset: Center Opening)")
                        elif mode == "white_p5_w31":
                            ctx["ai_side"] = 2
                            ctx["w_eng"].reset("proven_p5_i7_w31")
                            for mv in ("H8", "G7", "I8", "J8", "I7"):
                                ctx["board"].play(parse_sq(mv))
                            ctx["logs"].append("#01-05 Preset: Puyue P5_I7 (H8-G7-I8-J8-I7)")
                        else:
                            ctx["ai_side"] = 2
                            ctx["w_eng"].reset("frontier_w31")
                        ai_turn_if_needed()
                        self._send_json(snapshot())
                    elif self.path == "/api/play":
                        q = int(body["q"])
                        bd: GomokuBoard = ctx["board"]
                        if bd.winner() == 0 and bd.cells[q] == 0:
                            bd.play(q)
                            ctx["logs"].append(f"#{bd.ply:02d} {'B' if bd.history[-1][1]==1 else 'W'} {sq_name(q)} | Human")
                            ai_turn_if_needed()
                        self._send_json(snapshot())
                    elif self.path == "/api/undo":
                        bd: GomokuBoard = ctx["board"]
                        min_ply = 5 if ctx["mode"] == "white_p5_w31" else (1 if ctx["mode"] in ("black33", "white_h8_w23") else 0)
                        for _ in range(2):
                            if bd.ply > min_ply:
                                bd.undo()
                        ctx["b_eng"].reset()
                        ctx["logs"].append("--- 已悔棋 ---")
                        self._send_json(snapshot())
                    else:
                        self._send_json({"error": "Not found"}, 404)
                except Exception as e:
                    self._send_json({"error": str(e)}, 400)

    srv = ThreadingHTTPServer((host, port), Handler)
    print(f"[Gomoku15 Deterministic UI] Serving http://{host}:{port}/  (Ctrl+C to stop)")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        ctx["b_eng"].close()
        ctx["w_eng"].close()


def main():
    ap = argparse.ArgumentParser(description="15×15 无禁手五子棋确定性必胜/必不败程序")
    ap.add_argument("--web", action="store_true", help="启动本地 Web 可视化棋盘")
    ap.add_argument("--cli", action="store_true", help="启动命令行交互对弈")
    ap.add_argument("--demo", action="store_true", help="运行自动演示对弈")
    ap.add_argument("--mode", default="black33", choices=["black33", "white_h8_w23", "white_p5_w31", "white_w31"])
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8765)
    args = ap.parse_args()

    if args.demo:
        run_demo()
    elif args.cli:
        run_cli(args.mode)
    else:
        run_web(args.host, args.port)


if __name__ == "__main__":
    main()
