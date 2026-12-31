#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""see.py OUTDIR NANO KEYS OUT.png ..: starts OUTDIR/desk.efi in QEMU, presses KEYS (^V is Ctrl-V, others as they are, \\t and \\n too), waits for the picture to rest, and saves it; then the next pair. UNPROVEN test glue."""
import os, subprocess, sys, time
O, N, *a = sys.argv[1:]; O = os.path.abspath(O); sys.path.insert(0, N + "/Testing/programs/drivers")
from vm import VM, keys, png
def disk(img, efi):
    sh = lambda *c: subprocess.run(c, check=True); open(img, "wb").truncate(40 << 20); sh("mformat", "-F", "-c", "1", "-T", str(40 * 2048), "-h", "16", "-s", "63", "-i", img, "::"); sh("mmd", "-i", img, "::/EFI", "::/EFI/BOOT"); sh("mcopy", "-i", img, efi, "::/EFI/BOOT/BOOTX64.EFI")
def press(m, s):
    s = s.encode().decode("unicode_escape"); i = 0
    while i < len(s):
        if i % 3 == 2: time.sleep(1.2)      # QEMU's keyboard holds 16 bytes and drops the others without a word; each key draws the whole screen, 0.6 s here
        if s[i] == "^" and i + 1 < len(s): m.key(["ctrl", s[i + 1].lower()]); i += 2
        else: m.key(keys(s[i])); i += 1
if __name__ == "__main__":
    disk(O + "/disk.img", O + "/desk.efi"); m = VM(O, ["-drive", f"format=raw,file={O}/disk.img"])
    try:
        t = time.time()
        while m.pixels()[2][:3] not in (b"\x40\xa0\xff", b"\x30\x38\x40"): assert time.time() - t < 60, m.said()[-300:]; time.sleep(.2)
        print(f"first picture after {time.time() - t:.1f} s")
        while a:
            press(m, a.pop(0)); time.sleep(2.5); w, h, b = m.pixels(); png(a.pop(0), w, h, b)
    finally: m.stop()
