#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""disk.py: makes a disk image for the sandbox: `SANDBOX DISK` in the first block, four partitions: 1 FAT32 with sandbox.efi and the programs, 2 to 4 workspaces, every block of them filled with bytes that name it. Needs mtools."""
import hashlib, os, subprocess
P = [(2048, 81920), (83968, 2048), (86016, 2048), (90112, 1)]; BLOCKS = 92160      # first block and count; 88064 to 90111 belong to nobody
fill = lambda b: hashlib.sha512(b"%d" % b).digest() * 8
def make(img, efi, files):
    with open(img, "wb") as f: f.truncate(BLOCKS * 512)
    at = f"{img}@@{P[0][0] * 512}"; sh = lambda *c, **k: subprocess.run(c, check=True, **k)
    sh("mformat", "-F", "-c", "1", "-T", str(P[0][1]), "-H", str(P[0][0]), "-h", "16", "-s", "63", "-i", at, "::"); sh("mmd", "-i", at, "::/EFI", "::/EFI/BOOT"); sh("mcopy", "-i", at, efi, "::/EFI/BOOT/BOOTX64.EFI")
    for n, b in files.items(): sh("mcopy", "-i", at, "-", "::/" + n, input=b)
    with open(img, "r+b") as f:
        b = bytearray(512); b[:12] = b"SANDBOX DISK"; b[510:] = b"\x55\xAA"
        for i, (a, n) in enumerate(P): b[446 + 16 * i:462 + 16 * i] = bytes([0, 0xFE, 0xFF, 0xFF, 0xEF if i == 0 else 0xDA, 0xFE, 0xFF, 0xFF]) + a.to_bytes(4, "little") + n.to_bytes(4, "little")
        f.write(b); f.seek(P[1][0] * 512); f.write(b"".join(fill(b) for b in range(P[1][0], BLOCKS)))
