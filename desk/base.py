#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""base.py: the text of this base, from start/base.lean: three programs, more room for what lies where the font was, and one thing new: the wait is for a key or for the clock (a timer of the firmware each half second, then GetTime)"""
import os
b = open(os.path.dirname(os.path.abspath(__file__)) + "/../start/base.lean").read()
def ed(x, y, n=1):
    global b; assert b.count(x) == n, (b.count(x), x); b = b.replace(x, y)
i = b.index("def names : List String := ["); j = b.index("\n", i); b = b[:i] + 'def names : List String := ["step", "paint", "desk"]' + b[j:]
ed(".num 0 (15 + 384 * 4294967296)", ".num 0 (2 + 384 * 4294967296)"); ed(".cmpi 0 15,", ".cmpi 0 2,"); ed(".cmpi 8 15,", ".cmpi 8 2,")      # the program whose output are records
ed("0x11000", "0x101000", 2)      # the room for fonts and files
ed("font.length ≤ 65536 && font.length == 2 + 95 * (font.getD 0 0).toNat * (font.getD 1 0).toNat && ", "font.length ≤ 0x100000 && ")
# CreateEvent(EVT_TIMER) and SetTimer(each half second); GetTime from the runtime services. V + 256 the two events, 272 which one, 280 GetTime, 288 the time
ed("  -- the font, and the first record: `drive`, on 384 bytes\n", """  -- the clock
  [.ld 2 11 0x2058], peek 119 (V + 0x2500) 32, [.ld 0 11 0x2518, .st 11 280 0, .ld 0 11 64, .st 11 256 0], real 10 (V + 264), [.num 1 0x80000000, .num 2 0, .num 8 0, .num 9 0, .ld 0 11 (0x1000 + 80)], gate 120, good,
  [.ld 1 11 264, .num 2 1, .num 8 5000000, .ld 0 11 (0x1000 + 88)], gate 121, good,
  -- the font, and the first record: `desk`, on 384 bytes
""")
ed("  -- wait for a key; 0 if there is none in the end\n", "  -- wait for a key or the clock; the key is 0 if there is none in the end\n")
ed("real 2 (V + 64), real 8 (V + 96), [.num 1 1, .ld 0 11 (0x1000 + 96)], gate 209, real 2 (V + 104),", "real 2 (V + 256), real 8 (V + 272), [.num 1 2, .ld 0 11 (0x1000 + 96)], gate 209, good, [.ld 0 11 272, .cmpi 0 0, .jcc unequal 216], real 2 (V + 104),")
ed(".num 3 (W + 0x1200018), .st 3 0 1, .jmp loop],", """.num 3 (W + 0x1200018), .st 3 0 1, .num 0 0, .st 3 8 0, .jmp loop],
  [.lab 216], real 1 (V + 288), [.num 2 0, .ld 0 11 280], gate 217, good, [.num 3 (W + 0x1200018), .ld 0 11 288, .st 3 16 0, .ld 0 11 296, .st 3 24 0, .num 0 1, .st 3 8 0, .jmp loop],""")
if __name__ == "__main__": print(b, end="")
