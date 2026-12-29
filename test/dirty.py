#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""dirty.py OUTDIR NANO: does entry.S make its memory zero? QEMU's memory is zero from the beginning, so the machine is started twice: once to see where the window comes to lie, and once with other bytes there before the firmware starts.
At the first instruction of the base there must be the image, five numbers, and zeros. Needs what gate.py needs. UNPROVEN test glue."""
import os, sys
O = os.path.abspath(sys.argv[1]); sys.path.insert(0, os.path.abspath(sys.argv[2]) + "/Testing/programs/drivers")
from vm import VM
from gdb import Debugger
WINDOW, V, USED = 0x80000000, 0x83300000, 64 << 20; gdb = O + "/dirty.sock"; junk = O + "/junk"; image = open(O + "/gen/small/image", "rb").read(); open(junk, "wb").write(b"\xa5" * USED)
def start(at=None):
    os.path.exists(gdb) and os.remove(gdb)
    m = VM(O, ["-drive", "format=raw,file=" + O + "/small.img", "-chardev", "socket,path=" + gdb + ",server=on,wait=off,id=g", "-gdb", "chardev:g"] + (["-device", f"loader,file={junk},addr={at},force-raw=on"] if at else []))
    try:
        d = Debugger(gdb); d.ask(b"?"); d.ok(b"Z1,%x,1" % WINDOW); d.go(); assert d.regs()[16] == WINDOW
        f = m.d + "/mem"; at2 = WINDOW + int.from_bytes(d.read(V + 16, 8), "little") & (1 << 64) - 1; m.do("pmemsave", val=at2, size=USED, filename=f); return at2, open(f, "rb").read()
    finally: m.stop()
at, a = start(); again, b = start(at); os.remove(junk); assert at == again, "the window lies elsewhere the second time: nothing is tested"
for x in (a, b): assert x[:len(image)] == image and not any(x[len(image):V - WINDOW + 16]) and not any(x[V - WINDOW + 56:]), "the image, then zeros, but for five numbers"
print(f"ok   the window, {hex(at)}, is zero at the start, also when it was not before")
