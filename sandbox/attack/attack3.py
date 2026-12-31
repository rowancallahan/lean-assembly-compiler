#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""Attack 3: does memory carry over between programs? For each way of ending a
program, FILLMEM poisons all process-visible RAM with 0xAB and ends that way; then
MEMSCAN runs and reports any non-zero byte it can see at entry. Any 0xAB (or any
non-zero) is a leak of a previous program's memory."""
import sys, os, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib, disk
from machine import Machine

MODES = ["exit","status","fault","badwrite","loud","readbad","loop"]

def main():
    t = tempfile.mkdtemp()
    fill = lib.build_c(t+"/FILL", os.path.dirname(os.path.abspath(__file__))+"/fillmem.c")
    scan = lib.build_c(t+"/SCAN", os.path.dirname(os.path.abspath(__file__))+"/memscan.c")
    img = t+"/d.img"
    lib.make_disk(img, {"FILL":fill,"SCAN":scan}, read=[(0,disk.BLOCKS)], write=[(83968,disk.BLOCKS-83968)])
    m = Machine(img, may_stop=True); m.until("\n$ ",120)
    rows = []
    for mode in MODES:
        try: f = m.do("FILL "+mode, 20).strip().replace("\n"," | ")
        except AssertionError as e: f = "STOP" if "STOP" in str(e) else "err:"+str(e)[:50]
        try: s = m.do("SCAN", 20).strip().replace("\n"," | ")
        except AssertionError as e: s = "STOP" if "STOP" in str(e) else "err:"+str(e)[:50]
        leak = "LEAK" if ("val=171" in s or ("nonzero=" in s and "nonzero=0 " not in s+" " and "nonzero=0\n" not in s and " nonzero=0" not in (" "+s))) else ""
        # simpler leak test: any nonzero reported
        leak = "LEAK" if "val=" in s else "clean"
        rows.append((mode, f, s, leak)); print("mode=%-8s end=[%s] scan=[%s] -> %s" % (mode,f[:40],s,leak), flush=True)
    m.stop()
    print("\n=== summary ===")
    for mode,f,s,leak in rows: print("  %-8s %s" % (mode, leak))

if __name__ == "__main__": main()
