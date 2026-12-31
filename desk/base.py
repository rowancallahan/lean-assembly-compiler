#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""base.py: the text of this base, from start/base.lean: three programs, more room for what lies where the font was, and one thing new: the wait is for a key or for the clock (a timer of the firmware each half second, then GetTime)"""
import os, sys
b = open(os.path.dirname(os.path.abspath(__file__)) + "/../start/base.lean").read()
def ed(x, y, n=1):
    global b; assert b.count(x) == n, (b.count(x), x); b = b.replace(x, y)
i = b.index("def names : List String := ["); j = b.index("\n", i); b = b[:i] + 'def names : List String := ["step", "paint", "desk"]' + b[j:]
ed(".num 0 (15 + 384 * 4294967296)", ".num 0 (2 + 384 * 4294967296)"); ed(".cmpi 0 15,", ".cmpi 0 2,"); ed(".cmpi 8 15,", ".cmpi 8 2,")      # the program whose output are records
ed("0x11000", "0x101000", 2)      # the room for fonts and files
ed("font.length ≤ 65536 && font.length == 2 + 95 * (font.getD 0 0).toNat * (font.getD 1 0).toNat && ", "font.length ≤ 0x100000 && ")
# CreateEvent(EVT_TIMER) and SetTimer(each half second); GetTime from the runtime services. V + 256 the two events, 272 which one, 280 GetTime, 288 the time, 512 for the start; if GetTime fails, the time is all 0, and the clock shows dashes
ed(".st 11 216 3, .jmp loop]]", """.st 11 216 3, .jmp 119],
  -- the clock. Behind the first record: so the proof about all before it is the one of the trusted base
  [.lab 119], vars, [.ld 2 11 40], peek 120 (V + 0x200) 104, [.ld 2 11 0x258], peek 121 (V + 0x200) 32, [.ld 0 11 0x218, .st 11 280 0, .ld 0 11 64, .st 11 256 0], real 10 (V + 264), [.num 1 0x80000000, .num 2 0, .num 8 0, .num 9 0, .ld 0 11 (0x1000 + 80)], gate 122, good,
  [.ld 1 11 264, .num 2 1, .num 8 5000000, .ld 0 11 (0x1000 + 88)], gate 123, good, [.jmp loop]]""")
ed("  -- wait for a key; 0 if there is none in the end\n", "  -- wait for a key or the clock; the key is 0 if there is none in the end\n")
ed("real 2 (V + 64), real 8 (V + 96), [.num 1 1, .ld 0 11 (0x1000 + 96)], gate 209, real 2 (V + 104),", "real 2 (V + 256), real 8 (V + 272), [.num 1 2, .ld 0 11 (0x1000 + 96)], gate 209, good, [.ld 0 11 272, .cmpi 0 0, .jcc unequal 216], real 2 (V + 104),")
ed(".num 3 (W + 0x1200018), .st 3 0 1, .jmp loop],", """.num 3 (W + 0x1200018), .st 3 0 1, .num 0 0, .st 3 8 0, .jmp loop],
  [.lab 216], real 1 (V + 288), [.num 2 0, .ld 0 11 280], gate 217, [.ld 1 11 288, .ld 2 11 296, .cmpi 0 0, .jcc equal 218, .num 1 0, .num 2 0, .lab 218, .num 3 (W + 0x1200018), .st 3 16 1, .st 3 24 2, .num 0 1, .st 3 8 0, .jmp loop],""")
# two bases with a mistake, for bad.sh: `first` waits before it has drawn anything; `late` throws away what the clock says
BAD = os.environ.get("BAD", ""); assert BAD in ("", "first", "late")
FIRST = (".num 0 (2 + 384 * 4294967296), .st 3 0 0, .num 0 (3 * 4294967296)", ".num 0 0, .st 3 0 0, .num 0 (5 * 4294967296)")
LATE = (".num 3 (W + 0x1200018), .st 3 16 1, .st 3 24 2, .num 0 1, .st 3 8 0", ".num 3 (W + 0x1200018), .num 1 0, .st 3 0 1, .num 0 0, .st 3 8 0")
if BAD: ed(*{"first": FIRST, "late": LATE}[BAD])
if __name__ == "__main__": assert not BAD; print(b, end="")
