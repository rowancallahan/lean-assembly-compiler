#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""dirty.py OUTDIR NANO: does it matter what was in the memory before? QEMU's memory is zero from the beginning, so the machine is started twice: once to see where the window comes to lie, and once with other bytes there before the firmware starts.
At the first instruction of the base there must be the image; when the base asks the firmware for the first time, the 32 MiB behind it must be zero, which it has done itself. The second time the other bytes must still have been there at the first instruction, or nothing is tested. Needs what gate.py needs. UNPROVEN test glue."""
import os, sys
O = os.path.abspath(sys.argv[1]); sys.path.insert(0, os.path.abspath(sys.argv[2]) + "/Testing/programs/drivers")
from vm import VM
from gdb import Debugger
WINDOW, W, SIZE, USED = 0x80000000, 16 << 20, 32 << 20, 64 << 20; gdb = O + "/dirty.sock"; junk = O + "/junk"; image = open(O + "/gen/small/image", "rb").read(); open(junk, "wb").write(b"\xa5" * USED)
def start(at=None):
    os.path.exists(gdb) and os.remove(gdb)
    m = VM(O, ["-drive", "format=raw,file=" + O + "/small.img", "-chardev", "socket,path=" + gdb + ",server=on,wait=off,id=g", "-gdb", "chardev:g"] + (["-device", f"loader,file={junk},addr={at},force-raw=on"] if at else []))
    try:
        d = Debugger(gdb); d.ask(b"?"); d.ok(b"Z1,%x,1" % WINDOW); d.go(); r = d.regs(); assert r[16] == WINDOW; at2 = WINDOW + r[12] & (1 << 64) - 1; gate = r[14]
        def memory(): f = m.d + "/mem"; m.do("pmemsave", val=at2, size=USED, filename=f); return open(f, "rb").read()
        first = memory(); d.ok(b"z1,%x,1" % WINDOW); d.ok(b"Z1,%x,1" % gate); d.go(); assert d.regs()[16] == gate; return at2, first, memory()
    finally: m.stop()
at, *a = start(); again, *b = start(at); os.remove(junk); assert at == again, "the window lies elsewhere the second time: nothing is tested"
assert b[0][W:W + SIZE] == b"\xa5" * SIZE, "somebody has written there before the base: nothing is tested"
for first, then in (a, b): assert first[:len(image)] == then[:len(image)] == image, "the image"; assert not any(then[W:W + SIZE]), "the base has not made its memory zero"
print(f"ok   the window, {hex(at)}: the base makes its 32 MiB zero, also when they were not before")
