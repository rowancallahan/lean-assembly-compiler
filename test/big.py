#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""big.py OUTDIR LEANDIR NANO: the real thing on large screens, 3840 x 2160 and 1920 x 1200, with each font: as qemu.py, with fewer keys. With the small font the largest has more rows than have room in 60000 bytes (`Screen.rowsOf`):
117 are used, and that all is black below them is checked too. 50 Hz: only then does QEMU tell OVMF of 3840 x 2160. UNPROVEN test glue."""
import os, random, sys
from concurrent.futures import ProcessPoolExecutor
SIZES = (3840, 2160), (1920, 1200)
sys.argv = [sys.argv[0], sys.argv[1], sys.argv[2], "1", "1", sys.argv[3]]
import qemu
def machine(a):
    font, (w, h) = a; qemu.W, qemu.H = w, h; name = f"{font}-{w}"; img = f"{qemu.O}/{name}.img"; files = {"many.txt": b"".join(b"line %d\n" % i for i in range(700)), "wide.txt": b"0123456789" * 120 + b"\nok\n", "odd.bin": bytes(range(256)) * 2}
    fs = {n or "/": b for n, b in qemu.disk(img, 70, files, f"{qemu.O}/{font}.efi").items()}
    ks = b"cat many.txt\r\6\6\2cat wide.txt\rcat odd.bin | hex\recho " + b"x" * 190 + b"\rls\rcat nix\rhel"
    return qemu.play(name, font, [img], ["-drive", "format=raw,file=" + img, "-vga", "none", "-device", f"VGA,xres={w},yres={h},vgamem_mb=64,refresh_rate=50000"], fs, ks, random.Random(name))
if __name__ == "__main__":
    qemu.build(); bad = 0
    with ProcessPoolExecutor(3) as p:
        for r in p.map(machine, [(f, s) for s in SIZES for f in qemu.FONTS]): print(r, flush=True); bad += r[0] == "B"
    sys.exit(bad)
