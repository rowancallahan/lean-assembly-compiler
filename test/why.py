#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""why.py OUTDIR LEANDIR 1 1 NANO: after nano/next/build.sh (EFI=1). Six things at the start that the base refuses (WHY of firm.c): each time it says its own sentence, and no more; and once in QEMU, a machine without a screen says it on the serial line, where its firmware writes. UNPROVEN test glue."""
import os, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../nano/next")
import qemu as Q
from base import WHY
from vm import VM
O = Q.O; img = f"{O}/why.img"; Q.disk(img, 70, {"a": b"a\n"}, f"{O}/small.efi")
for k, w in enumerate(WHY):
    r = subprocess.run([f"{O}/host", f"{O}/w", img, "80", "25"], input=b"", capture_output=True, env={**os.environ, "WHY": str(k)}, timeout=60); s = r.stderr.decode()
    assert r.returncode == 3 and s == f"the base says STOP: {w}\n" and not r.stdout, (k, r.returncode, s); print("ok  ", w)
m = VM(O, ["-vga", "none", "-drive", "format=raw,snapshot=on,file=" + img]); t = time.time()
try:
    while "STOP: " + WHY[3] not in m.said(): assert time.time() - t < 60, m.said()[-500:]; time.sleep(.2)
finally: m.stop()
print("ok   QEMU without a screen:", WHY[3])
