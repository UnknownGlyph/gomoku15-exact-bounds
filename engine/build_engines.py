#!/usr/bin/env python3
"""
一键跨平台编译脚本：编译全部四个纯净 C++ 确定性精确五子棋求解器（V292/V295/V296/V298）到 engine/bin/ 目录。
用法：python engine/build_engines.py
"""

import os
import platform
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
BIN_DIR = os.path.join(ROOT, "bin")

TARGETS = [
    ("gomoku_v296_fast_srv_v2.cpp", "gomoku_v296_fast_srv_v2", "-std=c++17"),
    ("gomoku_v295_dfpn_vct.cpp", "gomoku_v295_dfpn_vct", "-std=c++17"),
    ("gomoku_v292_vct_solver.cpp", "gomoku_v292_vct_solver", "-std=c++17"),
    ("gomoku_v298_hyper_solver.cpp", "gomoku_v298_hyper_solver", "-std=c++20"),
]


def find_cxx() -> str:
    # Windows 优先检测 MSYS2 UCRT64 g++ 以避免 DLL 版本冲突
    if platform.system() == "Windows":
        for cand in [
            r"C:\msys64\ucrt64\bin\g++.exe",
            r"C:\msys64\mingw64\bin\g++.exe",
        ]:
            if os.path.isfile(cand):
                return cand
    for name in ("g++", "clang++"):
        p = shutil.which(name)
        if p:
            return p
    raise RuntimeError("未找到 C++17 编译器 (g++ 或 clang++)，请先安装。")


def main():
    os.makedirs(BIN_DIR, exist_ok=True)
    cxx = find_cxx()
    is_win = platform.system() == "Windows"
    ext = ".exe" if is_win else ""
    extra_flags = ["-static"] if is_win and "g++" in os.path.basename(cxx).lower() else []

    print(f"[build_engines] Compiler: {cxx}")
    env = os.environ.copy()
    cxx_dir = os.path.dirname(cxx)
    if cxx_dir:
        env["PATH"] = cxx_dir + os.pathsep + env.get("PATH", "")

    for src_name, out_base, std_flag in TARGETS:
        src = os.path.join(ROOT, src_name)
        dst = os.path.join(BIN_DIR, out_base + ext)
        cmd = [cxx, "-O3", std_flag, "-DNDEBUG", *extra_flags, "-o", dst, src]
        print(f"  Building {out_base}{ext} ({std_flag}) ...")
        r = subprocess.run(cmd, capture_output=True, text=True, env=env)
        if r.returncode != 0:
            print(r.stderr, file=sys.stderr)
            sys.exit(r.returncode)
        print(f"  OK -> {dst} ({os.path.getsize(dst):,d} B)")

    # 清理 engine/ 根目录可能遗留的旧 .exe 文件，统一收口在 engine/bin/
    for fn in os.listdir(ROOT):
        if fn.endswith(".exe"):
            os.remove(os.path.join(ROOT, fn))
    print("[build_engines] All 4 deterministic C++ solvers (V292/V295/V296/V298) built successfully.")


if __name__ == "__main__":
    main()
