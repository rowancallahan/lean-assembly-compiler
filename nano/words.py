#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""words.py NAME < TEXT: a nano function NAME x o that puts the text behind o: eight letters in a number. nano has no text constants. The proof compares the function with the text of the specification."""
import sys
t = sys.stdin.buffer.read(); s = [t[i:i + 8] for i in range(0, len(t), 8)]
name = lambda k: sys.argv[1] + (str(k // 8) if len(s) > 8 else "")
for k in range(0, len(s), 8):      # one function for 64 letters
    e = "o"
    for c in s[k:k + 8]: e = f"lit 8 x 0x{int.from_bytes(c, 'little'):x} " + ("o" if e == "o" else f"({e})")
    print(f"def {name(k)} (x : List UInt8) (o : List UInt8) : List UInt8 := {e}")
if len(s) > 8:
    e = "o"
    for k in range(0, len(s), 8): e = f"{name(k)} x " + ("o" if e == "o" else f"({e})")
    print(f"def {name(0)[:-1]} (x : List UInt8) (o : List UInt8) : List UInt8 := {e}")
