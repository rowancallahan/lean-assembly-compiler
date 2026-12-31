#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""gen_all.py OUT.json: every candidate of the opcode maps, as {key: {"probe_hex", "disasm"}}; key = the hex of the first bytes.
No encoding table: a candidate is prefix + map + opcode + ModRM; what else it needs (SIB, displacement, immediate) it takes from the 0x90s
that `program` puts behind it, and what it does not need are nops. All 8 /reg values, a memory operand [rbx+0x10] and a register operand (rm = rbx)."""
import json, re, subprocess, sys, tempfile, collections
R = range
NO_1B = {o for o in R(256) if (o < 0x40 and o & 7 > 3) or 0x40 <= o < 0x62 or 0x64 <= o < 0x69 or o == 0x6a or 0x6c <= o < 0x80 or 0x90 <= o < 0xc0
         or o in (0xc2, 0xc3, 0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf) or 0xd4 <= o < 0xd8 or 0xe0 <= o < 0xf6 or 0xf8 <= o < 0xfe}
NO_0F = {*R(4, 0xd), 0xe, *R(0x30, 0x40), 0x77, *R(0x80, 0x90), 0xa0, 0xa1, 0xa2, 0xa8, 0xa9, 0xaa, *R(0xc8, 0xd0)}
PFX = {"": b"", "66": b"\x66", "f2": b"\xf2", "f3": b"\xf3", "48": b"\x48", "f348": b"\xf3\x48", "6648": b"\x66\x48"}
MEM = [0x43 | r << 3 for r in R(8)]; REG = [0xc3 | r << 3 for r in R(8)]   # [rbx+disp8] | rbx
c = {}
def add(kind, b): c.setdefault(b.hex(), kind)
for p, pb in PFX.items():
    for o in R(256):
        if o in (0x0f, 0xc4, 0xc5, 0x62): continue            # map escapes, VEX, EVEX: below
        if 0xa0 <= o < 0xa4: add("1b", pb + bytes([o]) + (0x82001010).to_bytes(8, "little")); continue
        for m in ([None] if o in NO_1B else MEM + (list(R(0xc0, 0x100)) if o in (0xc6, 0xc7, *R(0xd8, 0xe0)) else REG)): add("1b", pb + bytes([o]) + (b"" if m is None else bytes([m, 0x10] if m < 0xc0 else [m])))
    for o in R(256):
        if o in (0x38, 0x3a): continue
        ms = [None] if o in NO_0F else MEM + (list(R(0xc0, 0x100)) if o in (0x01, 0xae, 0xc7, 0x1e) else REG)
        for m in ms: add("0f", pb + bytes([0x0f, o]) + (b"" if m is None else bytes([m, 0x10] if m < 0xc0 else [m])))
    for e in (0x38, 0x3a):
        for o in R(256):
            for m in MEM + REG: add("0f%x" % e, pb + bytes([0x0f, e, o] + ([m, 0x10] if m < 0xc0 else [m])))
GROUPS = {(1, 0x71), (1, 0x72), (1, 0x73), (1, 0xae), (2, 0xf3)}
for mm in (1, 2, 3):
    for o in R(256):
        for pp in R(4):
            for L in (0, 4):
                for W in (0, 0x80):
                    for r in (R(8) if (mm, o) in GROUPS else (1,)):
                        for m in (MEM[r], REG[r]):
                            add("vex%d" % mm, bytes([0xc4, 0xe0 | mm, W | 0x78 | L | pp, o] + ([m, 0x10] if m < 0xc0 else [m])))
for o in R(0, 256, 4):
    for mm in (1, 2, 3): add("evex", bytes([0x62, 0xf0 | mm, 0x7d, 0x48, o, 0xc3]))
keys = list(c)
# names: objdump, 32 bytes for each candidate
buf = b"".join((bytes.fromhex(k) + b"\x90" * 32)[:32] for k in keys)
with tempfile.NamedTemporaryFile() as f:
    f.write(buf); f.flush()
    names = {}
    out = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn", "-w", f.name], capture_output=True, text=True, check=True).stdout
for l in out.splitlines():
    m = re.match(r"\s*([0-9a-f]+):\t(.*)", l)
    if m and int(m[1], 16) % 32 == 0: names[int(m[1], 16) // 32] = m[2].strip()
assert len(names) == len(keys), (len(names), len(keys))          # no candidate may swallow the start of the next one
json.dump({k: {"kind": c[k], "disasm": names[i], "probe_hex": k} for i, k in enumerate(keys)}, open(sys.argv[1], "w"))
print(len(keys), dict(collections.Counter(c.values())), len({n.split()[0] for n in names.values()}), "names")
