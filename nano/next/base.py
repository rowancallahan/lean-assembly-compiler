#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""base.py: the text of the next base, from start/base.lean: more programs, other places, and a disk is asked for again before each read. For build.sh and proofs.py"""
import os
H = os.path.dirname(os.path.abspath(__file__)) + "/../.."; b = open(H + "/start/base.lean").read()
def ed(t, l):
    for x, y in l: assert t.count(x) == 1, (t.count(x), x); t = t.replace(x, y)
    return t
i = b.index('"uuencode"') + 10
b = b[:i] + "".join(f', "{n}"' for n in "comm diff join paste patch printf sed tr tsort parse glob shell call".split()) + b[i:]
b = ed(b, [("def SIZE : Nat := 0x2000000", "def SIZE : Nat := 0x5000000"), ("def REC : Nat := 0x83000000", "def REC : Nat := 0x86000000"), ("def BUF : Nat := 0x83200000", "def BUF : Nat := 0x89000000"), ("def V : Nat := 0x83300000", "def V : Nat := 0x89100000"), ("def WORK : Nat := 0x88000000", "def WORK : Nat := 0x8A000000"),
           (".num 8 (W + 0x200000)", ".num 8 (W + 0x2000000)"),
           # before each read the firmware is asked again what the device can do. If the disk was taken out, or it is another one, that read fails: the pointers of the start may lie in memory that the firmware has given back
           (".st 11 176 2, .mov 9 2, .mov 0 8, .shl 0 5, .num 3 DEV, .add 3 0, .mov 8 1, .ld 1 3 0, .ld 2 3 8], real 10 BUF,",
            ".st 11 176 2, .st 11 224 8, .st 11 232 1, .shl 8 3, .num 3 HANDLES, .add 3 8, .ld 1 3 0], real 2 BLOCKS, real 8 (V + 240), [.ld 0 11 (0x1000 + 152)], gate 216, [.cmpi 0 0, .jcc equal 218, .lab 217, .num 3 (W + 0x1200010), .ld 0 3 0, .num 1 4294967297, .add 0 1, .st 3 0 0, .jmp loop, .lab 218],\n"
            "  [.ld 0 11 224, .shl 0 5, .num 3 DEV, .add 3 0, .ld 0 11 240, .ld 1 3 0, .cmp 0 1, .jcc unequal 217, .ld 9 11 176, .ld 8 11 232, .ld 2 3 8], real 10 BUF,"),
           ("[.cmpi 0 0, .jcc equal 208, .num 3 (W + 0x1200010)", "[.cmpi 0 0, .jcc equal 208, .num 3 (W + 0x1200010)")])
if __name__ == "__main__": print(b, end="")
