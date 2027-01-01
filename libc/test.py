#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT PROGRAMS SBASE: ordinary C programs with musl in the sandbox in QEMU. The right answer comes from the same sources on Linux (PROGRAMS/linux/NAME). After each command the whole disk is compared. The screen of the sandbox shows a byte that is not ASCII as \\xNN, on purpose."""
import os, subprocess, sys, tempfile
G = os.environ["GUEST"]; O, B = map(os.path.abspath, sys.argv[1:3]); sys.path.insert(0, G + "/../sandbox"); import disk
from machine import Machine
TEXT = "".join(f"line {i}: the quick brown fox\n" for i in range(60)).encode() + "the last line, ü, has no end".encode(); R = disk.P[1]
with tempfile.TemporaryDirectory() as t:
    img = t + "/d"; disk.make(img, O + "/sandbox.efi", {n: open(f"{B}/{n}", "rb").read() for n in ("HELLO", "ECHO", "CAT", "WC")})
    with open(img, "r+b") as f: f.seek(R[0] * 512); f.write(TEXT + b"\0")
    want = open(img, "rb").read(); open(t + "/r0", "wb").write(TEXT); m = Machine(img); m.until("\n$ ", 120)
    def linux(*a, inp=b""): p = subprocess.run([f"{B}/linux/{a[0]}", *a[1:]], input=inp, capture_output=True, cwd=t); return "".join(chr(b) if b < 128 else f"\\x{b:02x}" for b in p.stdout + p.stderr) + (f"status {p.returncode}\n" if p.returncode else "")
    def do(line, right):
        got = m.do(line, 240); same = got.rstrip("\n") == right.rstrip("\n"); print("ok  " if same else "BAD ", line, "|", repr(got[-130:]), "" if same else "\n     wanted " + repr(right[-130:]), flush=True)
        assert open(img, "rb").read() == want, "the disk has changed"; return same
    try:
        r = [do("hello a bc", linux("hello", "a", "bc")), do("echo hello from linux source", linux("echo", "hello", "from", "linux", "source")), do("echo -n x", linux("echo", "-n", "x")), do("r:2 cat /r0", linux("cat", "r0")), do("r:2 cat", linux("cat", inp=TEXT)),
             do("r:2 wc /r0", linux("wc", "r0").replace(" r0", " /r0")), do("r:2 wc -l", linux("wc", "-l", inp=TEXT)), do("r:2 wc -w -m", linux("wc", "-w", "-m", inp=TEXT)),
             do(f"r:2 cat /block/{disk.P[2][0]}", f"cat: open /block/{disk.P[2][0]}: Permission denied\nstatus 1\n"), do("cat /block/0", "cat: open /block/0: Permission denied\nstatus 1\n"), do("r:2 cat /etc/passwd", "cat: open /etc/passwd: No such file or directory\nstatus 1\n")]
    finally: m.stop()
print(sum(r), "of", len(r)); sys.exit(not all(r))
