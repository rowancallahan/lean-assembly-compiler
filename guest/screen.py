#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""screen.py OUT NANO: after test.py: a picture of the screen, guest/screen.png: some of these programs in QEMU. UNPROVEN test glue."""
import os, sys, tempfile, time
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); sys.path[:0] = [H + "/../sandbox", sys.argv[2] + "/Testing/programs/drivers"]; import disk
from machine import Machine
from vm import png
with tempfile.TemporaryDirectory() as t:
    i = t + "/disk"; disk.make(i, O + "/sandbox.efi", {n: open(f"{O}/guest/{p}", "rb").read() for n, p in (("HELLO", "GHELLO"), ("TINY", "GTINY"), ("COUNT", "COUNT"), ("BLOCK", "CBLOCK"), ("HOSTILE", "GEVIL"))}); m = Machine(i, ("-device", "VGA"))
    try:
        m.until("\n$ ", 120)
        for c in ("hello from gcc", "count this one is written in Rust", "tiny fn f(n) { if n < 2 { return n } return f(n-1) + f(n-2) } print f(20)", "r:3 w:3 block one", "r:3 w:3 block two", "r:2 w:3 hostile asks", "r:2 w:3 hostile out", "r:2 w:3 hostile int 14", "r:2 w:3 hostile jump 1048576", "r:2 w:3 hostile repmovs", "hello again"): m.do(c)
        m.read(1); m.monitor(f"screendump {t}/s.ppm"); time.sleep(.5); _, wh, _, b = open(t + "/s.ppm", "rb").read().split(b"\n", 3); png(H + "/screen.png", *map(int, wh.split()), b)
    finally: m.stop()
print("guest/screen.png")
