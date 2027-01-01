#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT DIR [PICTURE.png]: after sandbox/build.sh OUT ../nano and mp/build.sh DIR MUSLDIR. MicroPython in the sandbox in QEMU:
scripts of its own tests must print what the same MicroPython prints on Linux; then a script as input, files in memory, a script that never ends, one that wants too much memory, and the time for print(1)."""
import fcntl, glob, os, pty, random, select, shutil, signal, struct, subprocess, sys, tempfile, termios, time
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
result_script = b"""with open('r.txt', 'w') as f: f.write('made in memory\\n' * 3)
with open("/w0", "w") as f: f.write(open('r.txt').read())
"""
C.append(case("a result leaves by w:", ["r.py"], {"r.py": result_script})); want.append("")
both = run.box(O, {"MPY": BIN}, C); got = [g for g, _ in both]
assert both[-1][1] == "made in memory\n" * 3, ("/w0 after the run", both[-1])
bad = 0
for c, g, w in zip(C, got, want):
    if g != w: bad += 1; print("BAD ", c["label"], "| box:", repr(g[-300:]), "| linux:", repr(w[-300:]))
print("ok  " if not bad else "BAD ", len(C) - bad, "of", len(C), "scripts print in the box what they print on Linux")
def check(ok, what, shown):
    global bad
    if not ok: bad += 1
    print("ok  " if ok else "BAD ", what, "|", repr(shown[-200 if ok else -4000:]))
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
# the prompt: keys from a script, the picture at its end (term/host.c); the system has no request for keys yet
keys = b"print(6*7)\rfor i in range(3):\rprint(i)\r\x7f\r\r" + b"x = 'abc'\rx.up\x09()\r" + b"1/0\r" + b"ab\x82\x82\x81\x7f"
(shown, _), = run.box(O, {"MPY": open(D + "/repl-script/micropython", "rb").read()}, [case("repl", [], {}, keys)])
picture = [l.rstrip() for l in shown.split("\n")[0:46:2]]
def linux_prompt(keys):      # the same keys into the same MicroPython under a terminal of 23 by 80
    with tempfile.TemporaryDirectory() as t:
        sh = subprocess.run(["gcc", "-O2", "-o", t + "/dump", H + "/../term/term.c", H + "/../term/dump.c"], check=True)
        pid, fd = pty.fork()
        if pid == 0: time.sleep(.1); os.chdir(t); os.execve(LINUX, ["micropython"], {})
        fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("4H", 23, 80, 0, 0)); got = bytearray()
        def drain(quiet):
            while select.select([fd], [], [], quiet)[0]: got.extend(os.read(fd, 65536))
        drain(.6)
        for k in keys: os.write(fd, b"\x1b[" + b"ABCD"[k - 0x81:k - 0x80] if 0x81 <= k <= 0x84 else bytes([k])); drain(.03)
        drain(.5); os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0); os.close(fd)
        out = subprocess.run([t + "/dump", "23", "80"], input=bytes(got), capture_output=True, check=True).stdout.decode().split("\n")
    return [l.rstrip() for l in out[0:46:2]]
reference = linux_prompt(keys)
banner = lambda l: [x for x in l if not x.startswith("MicroPython ")]
check(banner(picture)[-20:] == banner(reference)[-20:] and any("ZeroDivisionError" in l for l in picture) and "42" in picture, "the prompt: a line, a block, Tab, an error, the arrows: the screen of Linux (the banner apart)", "\n".join(picture) + "\n---\n" + "\n".join(reference))
print("ok  " if not bad else "BAD ", "all of mp/test.py"); sys.exit(bool(bad))
