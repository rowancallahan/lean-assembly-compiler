#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""way.py OUT: are the bytes of Way.lean those that the assembler makes of way.S? OUT is where Way.olean lies; LEAN_PATH must lead to what it needs. TEST GLUE."""
import os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1])
subprocess.run(["as", H + "/way.S", "-o", O + "/way.o"], check=True); subprocess.run(["objcopy", "-O", "binary", O + "/way.o", O + "/way.bin"], check=True)
open(O + "/way_bytes.lean", "w").write("import Way\ndef main : IO Unit := do\n  for o in [0:0x2000] do\n    if let some l := Level.wayLines o then IO.println s!\"{o} {l.map (·.toNat)}\"\n")
out = subprocess.run(["lean", "--run", "way_bytes.lean"], cwd=O, check=True, capture_output=True, text=True).stdout.splitlines()
b = open(O + "/way.bin", "rb").read(); rest = bytearray(b)
for l in out:
    o, x = l.split(" ", 1); o = int(o); x = bytes(eval(x)); assert b[o:o + len(x)] == x, f"at {o:#x}: way.S {b[o:o + len(x)].hex()}, Way.lean {x.hex()}"; rest[o:o + len(x)] = bytes(len(x))
assert not any(c not in (0, 0x90) for c in rest), "way.S has more than Way.lean"
assert len(out) == 244 * 3 + 9 * 2 + 3 * 2 + 15 + 23 + 1 + 24 + 25, len(out)
print(f"ok way.S and Way.lean: {len(out)} instructions, the same bytes")
