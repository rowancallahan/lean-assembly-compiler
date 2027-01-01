#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""way.py OUT RATTLE [--amd]: the bytes of way.S on the x86 model of github.com/anthropics/rattle, from reset on: `once`, `load`, `iretq`, four traps, `save`, with SMEP and SMAP on, as ../trip.py does it in QEMU. After run.py OUT RATTLE, which has built the model. Ten seconds. TEST."""
import os, struct, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); R = O + "/rattle"; T = O + "/trip"; subprocess.run([sys.executable, H + "/../trip.py", O, "image"], check=True); read = lambda f: open(T + "/" + f, "rb").read(); m = read("min.bin")
def boot(m):
    parts = [(0x10000000, m), (0x10200000, read("user.bin"))]; heads = body = b""
    for a, b in parts: heads += struct.pack("<IIQQQQQQ", 1, 7, 64 + 56 * len(parts) + len(body), a, a, len(b), len(b), 4096); body += b
    open(R + "/way", "wb").write(b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", 2, 62, 1, 0x10000000, 64, 0, 0, 64, 56, len(parts), 0, 0, 0) + heads + body)
    return subprocess.run([R + "/.lake/build/bin/rattle", "way", "--memory", "320", *sys.argv[3:]], cwd=R, stdin=subprocess.DEVNULL, capture_output=True)
r = boot(m); assert r.returncode == 0 and len(r.stdout) == 0x12000 + 704, (r.returncode, len(r.stdout), r.stderr[-800:])
a = r.stdout; word = lambda b, x: struct.unpack_from("<Q", b, x)[0]; BASE = 0x10000000
# the four programs as they were stopped
regs = [0x0123456789ABCDEF * (i + 3) % 2 ** 64 for i in range(15)]; U = 0x10200000
for i, (n, code, rip, rf) in enumerate([(0x80, 0, U + 2, 0), (13, 0, U + 0x40, 1), (14, 4, U + 0x80, 1), (0x80, 0, U + 0xC2, 0)]):
    got = struct.unpack_from("<22Q", a, 0x12000 + 176 * i); assert got == (*regs[::-1], n, code, rip, 0x23, 0x240CD7 | rf << 16, 0x103FF123, 0x1B), (i, [hex(x) for x in got])      # RF is 1 at a fault (3B, 20.3.1.1)
# the marks, and nothing else of our tables
for x in range(0x6000, 0xA000, 8): e = word(m, x); assert word(a, x) == (e | 0x60 if e else 0), hex(x)
assert [(x, a[x] ^ m[x]) for x in range(0x800, 0x6000) if a[x] != m[x]] == [(0x80D, 1), (0x815, 1), (0x81D, 1), (0x825, 1), (0x82D, 2)]
# the registers
at = m.index(bytes(80) + struct.pack("<QQQ", 0x10600000, 0, 3)); cr0, cr3, cr4, dr7, efer, tr, ldt, ds, fs, g1, g2, i1, i2 = struct.unpack_from("<5Q4HHQ6xHQ", a, at)
assert (cr0, cr3, cr4, dr7, efer, tr, ldt, ds, fs, g1, g2, i1, i2) == (0x80010033, BASE + 0x6000, 0x340624, 0x400, 0xD00, 0x28, 0, 0x1B, 0x1B, 55, BASE + 0x800, 4095, BASE + 0x1000), [hex(x) for x in (cr0, cr3, cr4, dr7, efer, tr, ldt, ds, fs, g1, g2, i1, i2)]
print("ok   way.S on rattle's model, from reset on, SMEP and SMAP on: a program came back from 4 traps (int 0x80, 13, 14, int 0x80) with all its registers and flags; the registers of `Rights`, the marks and the tables are as `Good` says")
# and if our own page were open to ring 3: the switches stop the machine at once. Without them nobody would notice
bad = bytearray(m); assert word(m, 0x8400) == 0x10000083; bad[0x8400] |= 4; r = boot(bad); assert b"triple fault" in r.stderr and r.stdout == b"", (r.returncode, r.stderr[-500:])
ip = int(r.stderr.split(b"rip 0x")[1].split(b",")[0], 16); assert ip == BASE + 0x518E, hex(ip)
at = 0x10002 + m[0x10000:].index(b"\x49\xBE"); assert word(bad, at) == 0x340624; bad[at + 2] = 0x04; assert word(bad, at) == 0x40624; r = boot(bad); assert r.returncode == 0 and len(r.stdout) == 0x12000 + 704
print("ok   with our own page open to ring 3 the next instruction behind `mov cr4` stops the machine; without SMEP and SMAP all would go on")
