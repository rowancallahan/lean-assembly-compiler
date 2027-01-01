#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""run.py OUT RATTLE [--amd]: the cases of ../run.py on a second machine: the x86 model of github.com/anthropics/rattle (Apache-2.0), at commit 3237c1496; its authors have tested it on real processors. OUT: where ../run.py was; there lie its cases, and what QEMU said in `results`. RATTLE: a clone. Seven minutes, three of them for the runs.
Nothing of that model is copied: it is a program that we start (Main.lean, built in OUT/rattle), and Guard.lean proves two sentences about it. min.S goes in as a "Linux kernel", an ELF file with the bytes at their places, and says its results on the serial port. TEST."""
import collections, os, struct, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); O, M = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); R = O + "/rattle"; os.makedirs(R, exist_ok=True); sh = lambda *c: subprocess.run(c, check=True, cwd=R)
read = lambda f: open(O + "/" + f, "rb").read(); write = lambda f, b: open(R + "/" + f, "wb").write(b); file, qemu = read("cases.bin"), read("results"); N, = struct.unpack_from("<Q", file); assert len(file) == 64 + 48 * N and len(qemu) == 80 * N
write("lakefile.toml", f'name = "rattle"\n[[require]]\nname = "x86-run"\npath = "{M}/x86-model/x86-run"\n[[lean_exe]]\nname = "rattle"\nroot = "Main"\n'.encode()); sh("cp", H + "/Main.lean", "."); sh("lake", "--quiet", "--keep-toolchain", "build", "rattle")
ax = subprocess.run(["lake", "--keep-toolchain", "env", "lean", H + "/Guard.lean"], cwd=R, check=True, capture_output=True, text=True).stdout; assert ax == "".join(f"'X86.{t}' depends on axioms: [propext, Quot.sound]\n" for t in ("smep", "smap")), ax
print("ok   Guard.lean: with SMEP ring 0 runs nothing from a page of ring 3; with SMAP it reads and writes nothing there")
case = lambda n: file[64 + 48 * n:112 + 48 * n]; show = lambda x: " ".join(f"{a:x}" for a in x)
def boot(ns, guard):
    """these cases, one after the other, from reset; `guard`: bits of cr4 besides 0x24. For each case the ten numbers that min.S has noted"""
    sh("as", "--defsym", "MARK=0x60", "--defsym", "SERIAL=1", "--defsym", f"GUARD={guard}", H + "/../min.S", "-o", "min.o"); sh("ld", "-Ttext", "0x10000000", "-e", "0", "--oformat", "binary", "min.o", "-o", "min.bin")
    parts = [(0x10000000, read("rattle/min.bin")), (0x10200000, read("user.bin")), (0x10400000, struct.pack("<8Q", len(ns), *[0] * 7) + b"".join(map(case, ns)))]; heads = body = b""
    for a, b in parts: heads += struct.pack("<IIQQQQQQ", 1, 7, 64 + 56 * len(parts) + len(body), a, a, len(b), len(b), 4096); body += b
    write("image", b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", 2, 62, 1, 0x10000000, 64, 0, 0, 64, 56, len(parts), 0, 0, 0) + heads + body)
    r = subprocess.run([R + "/.lake/build/bin/rattle", "image", "--memory", "320", *sys.argv[3:]], cwd=R, stdin=subprocess.DEVNULL, capture_output=True); assert r.returncode == 0 and len(r.stdout) == 0x9000 + 80 * len(ns), (r.returncode, len(r.stdout), r.stderr[-800:])
    diff = {i: a ^ b for i, (a, b) in enumerate(zip(read("rattle/min.bin"), r.stdout[:0x9000])) if a != b and i >= 0x800}; assert diff == {0x82D: 2}, diff      # `ltr` has marked its line as busy, and nothing else of our tables has changed
    return [list(struct.unpack_from("<10Q", r.stdout, 0x9000 + 80 * i)) for i in range(len(ns))]
# 1. All cases, against QEMU and against Level.lean. RF (bit 16) in the flags that a fault puts on the stack is 1 on the model, as in the manual (3B, 20.3.1.1); QEMU leaves it as it was. Counted, then taken away: Level.lean takes the flags as they go to the stack
got = boot(range(N), 0); was = [list(struct.unpack_from("<10Q", qemu, 80 * n)) for n in range(N)]
rf = [n for n in range(N) if got[n][4] ^ was[n][4] == 0x10000 and got[n][4] >> 16 & 1]
for n in rf: got[n][4] ^= 0x10000
ext = [n for n in range(N) if got[n] != was[n] and [a ^ b for a, b in zip(got[n], was[n])] == [0, 1] + [0] * 8]; bad = [n for n in range(N) if got[n] != was[n] and n not in ext]
write("differ", "".join(f"case {n} {show(struct.unpack('<6Q', case(n)))}: model {show(got[n])}; QEMU {show(was[n])}\n" for n in ext + bad).encode())
print(f"{N} cases. The model differs from QEMU: in RF {len(rf)}; only in EXT, bit 0 of the code, {len(ext)}; otherwise {len(bad)} (rattle/differ)")
write("results", b"".join(struct.pack("<10Q", *g) for g in got)); write("memory", read("memory")); write("user.bin", read("user.bin")); out = subprocess.run([O + "/compare", "memory", O + "/cases.bin", "results"], cwd=R, capture_output=True, text=True).stdout      # it ends with 1: it expects the 27 places where QEMU never sets EXT
print("Level.lean and the model:", out.splitlines()[-1].split(". Traps")[0]); assert ": 10559 the same, 0 not, 0 but for the bit EXT; 290 of which" in out, out
# 2. With SMEP and SMAP. Only the cases for ring 3: code and stack of all cases lie on pages of ring 3, and for these two switches rings 0, 1 and 2 are all "not 3": there they must fault (the sandbox never goes there)
some = [n for n in range(N) if struct.unpack("<6Q", case(n))[1] & 3 == 3]; a, b = boot(some, 0), boot(some, 0x300000); assert a == b, [(n, show(x), show(y)) for n, x, y in zip(some, a, b) if x != y][:20]
print(f"ok   {len(some)} cases for ring 3: the same with SMEP and SMAP on")
