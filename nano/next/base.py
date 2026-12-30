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
# STOP says why: V + 248 is the number of the reason, which is set before each thing that can go wrong; at 6 the loop has begun, and `drive` looks at the screen before anything else
WHY = ["the firmware gives no list of the disks", "there are more than 4000 disks", "a disk does not say how it is read", "the firmware has no screen to draw on", "the screen is larger than 16384 x 65536", "a screen of this kind is not known here, or a mistake"]
at = lambda k: f".num 0 {k}, .st 11 248 0"
b = ed(b, [("real 2 BLOCKS, real 9 (V + 136),", f"[{at(0)}], real 2 BLOCKS, real 9 (V + 136),"), ("[.ld 8 11 136, .cmpi 8 4001,", f"[{at(1)}, .ld 8 11 136, .cmpi 8 4001,"), ("[.num 0 0, .st 11 152 0, .lab 107,", f"[{at(2)}, .num 0 0, .st 11 152 0, .lab 107,"),
    ("real 1 GRAPHICS, real 8 (V + 168),", f"[{at(3)}], real 1 GRAPHICS, real 8 (V + 168),"), ("[.num 3 (W + 0x1300000), .ld 0 11 0x2404,", f"[{at(4)}, .num 3 (W + 0x1300000), .ld 0 11 0x2404,"), ("  [.num 12 FONTS, .num 13 (W + 0x1340000),", f"  [{at(5)}, .num 12 FONTS, .num 13 (W + 0x1340000),"),
    ("[.lab stop], vars, real 2 WORD, [.ld 1 11 88, .ld 0 11 80]", "[.lab stop], vars, real 2 WORD, [.ld 0 11 248, .shl 0 7, .add 2 0, .ld 1 11 88, .ld 0 11 80]"),
    ("-- something is not as it must be: a word on the screen, and no more", "-- something is not as it must be: a sentence on the screen, and no more"),
    ('and `STOP` for the screen', 'and what is said at a STOP'), (', 83, 0, 84, 0, 79, 0, 80, 0, 0, 0]', "] ++\n  [" + ", ".join(f'"STOP: {w}"' for w in WHY) + "].flatMap fun s => pad 128 (s.toList.flatMap fun c => [c.toNat.toUInt8, 0])")])
assert all(2 * len("STOP: " + w) + 2 <= 128 for w in WHY)
if __name__ == "__main__": print(b, end="")
