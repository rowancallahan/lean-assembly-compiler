#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""fonts.py NANO: prints Fonts.lean: the three fonts of nano's Testing/programs/drivers/fonts (JetBrains Mono, OFL) as Lean data."""
import sys
print("import Session\n/-- `l`: letters 32 to 126, a byte for each pixel, the first one lowest -/\ndef fontOf (w : Nat) (l : List Nat) (b : UInt8) (x y : Nat) : Nat := (l.getD (b.toNat - 32) 0) >>> (8 * (y * w + x)) % 256")
for n in "small", "medium", "large":
    magic, wh, top, b = open(f"{sys.argv[1]}/Testing/programs/drivers/fonts/{n}.pgm", "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); assert (magic, top, w % 95, len(b)) == (b"P5", b"255", 0, w * h); c = w // 95
    print(f"def {n}Letters : List Nat := [" + ",\n  ".join(hex(int.from_bytes(b"".join(b[y * w + i * c:y * w + i * c + c] for y in range(h)), "little")) for i in range(95)) + "]")
    print(f"/-- cells of {c} x {h} pixels -/\ndef {n} (cols rows : Nat) : Screen := ⟨cols, rows, {c}, {h}, fontOf {c} {n}Letters⟩")
