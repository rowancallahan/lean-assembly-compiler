#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT DIR [PICTURE.png]: after sandbox/build.sh OUT ../nano and mp/build.sh DIR MUSLDIR. MicroPython in the sandbox in QEMU:
scripts of its own tests must print what the same MicroPython prints on Linux; then a script as input, files in memory, a script that never ends, one that wants too much memory, and the time for print(1)."""
import glob, os, random, shutil, subprocess, sys, tempfile, time
O, D = map(os.path.abspath, sys.argv[1:3]); H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + "/../../gnu", H + "/../../sandbox"]
import disk, run
from machine import Machine
BIN = open(D + "/micropython", "rb").read(); LINUX = D + "/linux/micropython"
def linux(script, stdin=False):
    with tempfile.TemporaryDirectory() as t:
        open(t + "/s.py", "wb").write(script)
        r = subprocess.run([LINUX] + ([] if stdin else ["s.py"]), cwd=t, input=script if stdin else b"", capture_output=True, timeout=10)
    return run.status(run.screen(r.stdout + r.stderr), r.returncode)
# 30 of its tests: those of basics/, float/ and io/ that need no other file, say nothing that depends on the machine and print little; drawn with a fixed seed
pool = []
for p in sorted(glob.glob(D + "/src/tests/basics/*.py") + glob.glob(D + "/src/tests/float/*.py") + glob.glob(D + "/src/tests/io/*.py")):
    s = open(p, "rb").read()
    if 0 in s or len(s) > 3000 or any(w in s for w in (b"import io", b"open(", b"time", b"random", b"id(", b"hash(", b"SKIP", b"sys.argv")): continue
    pool.append((os.path.basename(p), s))
random.Random(1).shuffle(pool); chosen = []
for name, s in pool:
    try: want = linux(s)
    except subprocess.TimeoutExpired: continue
    if 0 < len(want) < 1500 and "0x7" not in want: chosen.append((name, s, want))
    if len(chosen) == 30: break
assert len(chosen) == 30
files_script = b"""import os
with open('a.txt', 'w') as f: f.write('first line\\nsecond\\n')
os.mkdir('d')
os.rename('a.txt', 'd/b.txt')
with open('d/b.txt', 'a') as f: f.write('third\\n')
with open('d/b.txt') as f: print(f.readline(), end=''); f.seek(2); print(f.read())
print(os.listdir('d'), os.stat('d/b.txt')[6])
os.remove('d/b.txt'); print(os.listdir('d')); os.rmdir('d')
try: open('d/b.txt')
except OSError as e: print('gone', e.errno)
"""
stdin_script = b"print('from the input', 6 * 7)\nfor i in range(3): print(i, end=' ')\nprint()\n"
def case(label, words, files, stdin=b""): return {"tool": "mpy", "label": label, "prog": "MPY", "exe": None, "words": words, "files": files, "stdin": stdin}
C = [case(n, [n], {n: s}) for n, s, _ in chosen] + [case("input", [], {}, stdin_script), case("files in memory", ["files.py"], {"files.py": files_script})]
want = [w for _, _, w in chosen] + [linux(stdin_script, True), linux(files_script)]
got = [g for g, _ in run.box(O, {"MPY": BIN}, C)]
bad = 0
for c, g, w in zip(C, got, want):
    if g != w: bad += 1; print("BAD ", c["label"], "| box:", repr(g[-300:]), "| linux:", repr(w[-300:]))
print("ok  " if not bad else "BAD ", len(C) - bad, "of", len(C), "scripts print in the box what they print on Linux")
def check(ok, what, shown):
    global bad
    if not ok: bad += 1
    print("ok  " if ok else "BAD ", what, "|", repr(shown[-200:]))
with tempfile.TemporaryDirectory() as t:
    img = t + "/d.img"; disk.make(img, O + "/sandbox.efi", {"MPY": BIN})
    disk.volume(img, 2, H + "/../../files/workspace.py", {"one.py": b"print(1)\n", "forever.py": b"print('begun')\nwhile True: pass\n", "big.py": b"try: x = bytearray(200 * 1000 * 1000)\nexcept MemoryError: print('MemoryError, as on Linux')\nl = []\ntry:\n    while True: l.append(bytearray(100000))\nexcept MemoryError: l = None; print('full, and on')\n"})
    m = Machine(img); m.until("\n$ ", 120)
    t0 = time.time(); one = m.do("r:2 mpy one.py", 60); seconds = time.time() - t0
    check(one.strip().endswith("1") or "\n1\n" in one, f"print(1): {seconds:.2f} s from Enter to the next prompt (QEMU)", one)
    t0 = time.time(); g = m.do("r:2 mpy forever.py", 40); check("begun" in g and "stopped" in g, f"a script that never ends is stopped, after {time.time() - t0:.0f} s", g)
    g = m.do("r:2 mpy big.py", 30); check("MemoryError, as on Linux" in g and "full, and on" in g and "stopped" not in g, "too much memory is Python's MemoryError", g)
    g = m.do("r:2 mpy one.py", 30); check("stopped" not in g and "1" in g, "and the system goes on", g)
    if len(sys.argv) > 3:
        m.do("r:2 mpy -c print(2**100)", 30); m.monitor(f"screendump {t}/s.ppm"); time.sleep(1)
        from PIL import Image
        Image.open(t + "/s.ppm").save(sys.argv[3])
    m.stop()
print("ok  " if not bad else "BAD ", "all of mp/test.py"); sys.exit(bool(bad))
