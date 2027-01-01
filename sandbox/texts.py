#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""texts.py: the texts of the system as functions of nano, for show.lean: 8 letters in each number. Puts them between the two marks in show.lean."""
import os
T = {1: "$ ", 2: "sandbox: type `r:1 w:2 NAME WORDS`. r: and w: a partition or blocks (100-199) that NAME may read, may write. Ctrl-C stops it\n",
 3: "a right is r: or w: and a partition 1 to 4 or two blocks like 100-199 on this disk, at most 8 of each\n", 4: "no such file: a name in the first directory of partition 1\n", 5: "this file is too long for a program\n",
 23: "this file is empty\n", 24: "the keyboard does not stop: the program may get keys that were typed before\n",
 6: "a name has up to 8 letters, and up to 3 behind a dot\n",
 7: "refused: more than the limits of this disk allow\n", 19: "block 1 has no good table of limits\n",
 8: "stopped: time is over\n", 9: "stopped by Ctrl-C\n", 10: "stopped: it read what it may not read\n", 11: "stopped: it wrote what it may not write\n", 12: "stopped: it jumped where there is no code\n",
 13: "stopped: a forbidden instruction or address\n", 14: "stopped: no such instruction\n", 15: "stopped: a division\n", 16: "stopped: another trap\n", 17: "status ", 22: "the disk did not say that all is written: a power cut may still damage it\n", 21: "refused: w: must be whole sectors of this disk; blocks in a sector: ", 20: "old IDE: read only, and a read error may show as zeros\n"}
def lits(s):
    b = s.encode(); e = "o"
    for i in range(0, len(b), 8): e = f"lit 8 x 0x{int.from_bytes(b[i:i + 8], 'little'):x} " + (e if e == "o" else f"({e})")
    return e
new = "".join(f"-- {s!r}\ndef t{k} (x : List UInt8) (o : List UInt8) : List UInt8 := {lits(s)}\n" for k, s in T.items())
new += "def text (x : List UInt8) (k : UInt64) (o : List UInt8) : List UInt8 :=\n  " + " else\n  ".join(f"if k == {k} then t{k} x o" for k in T) + " else o\n"
if __name__ == "__main__":
    f = os.path.dirname(os.path.abspath(__file__)) + "/show.lean"; a, _, r = open(f).read().partition("-- texts: made by texts.py\n"); _, m, c = r.partition("-- end of texts\n"); assert m
    open(f, "w").write(a + "-- texts: made by texts.py\n" + new + m + c)
