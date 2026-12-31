#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""build.py OUT: OUT/web, the window manager as a web page; OUT is a directory made by desk/build.sh. Needs clang and wasm-ld. Look at it with `python3 -m http.server -d OUT/web`. UNPROVEN GLUE."""
import base64, os, shutil, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); W = O + "/web"; os.makedirs(W, exist_ok=True)
subprocess.run(["clang", "--target=wasm32", "-O3", "-nostdlib", "-ffreestanding", "-Wl,--no-entry", "-Wl,--export-memory", "-Wl,--initial-memory=1048576", "-Wl,--max-memory=4294967296", "-o", W + "/emu.wasm", H + "/emu.c"], check=True)
b = lambda f: base64.b64encode(open(f, "rb").read()).decode()
open(W + "/data.js", "w").write("// made by build.py: the interpreter, nano's machine code (RISC-V), the fonts and files\n" + "".join(f'const {n} = "{b(f)}";\n' for n, f in [("WASM", W + "/emu.wasm"), ("STEP", O + "/w/step.rv"), ("PAINT", O + "/w/paint.rv"), ("DESK", O + "/w/desk.rv"), ("FILES", O + "/files")]))
for f in "index.html", "worker.js", "machine.js": shutil.copy(f"{H}/{f}", W)
