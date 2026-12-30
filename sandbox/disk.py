#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""disk.py: makes a disk image for the sandbox: `SANDBOX DISK` in the first block, four partitions: 1 FAT32 with sandbox.efi and the programs, 2 to 4 workspaces, every block of them filled with bytes that name it. Needs mtools."""
import hashlib, os, subprocess, tempfile
P = [(2048, 81920), (83968, 2048), (86016, 2048), (90112, 8)]; BLOCKS = 92160      # first block and count; 88064 to 90111 belong to nobody
ALL = ([(0, BLOCKS)], [(83968, BLOCKS - 83968)])
fill = lambda b: hashlib.sha512(b"%d" % b).digest() * 8
def table(read, write):      # block 1: what may be read and written at most, by anything that ever runs from this disk
    assert len(read) <= 8 and len(write) <= 8; n = lambda *l: b"".join(x.to_bytes(8, "little") for x in l); s = lambda l: n(*(x for y in l + [(0, 0)] * (8 - len(l)) for x in y))
    return (b"SANDBOX LIMITS\0\0" + n(len(read), len(write)) + s(read) + s(write)).ljust(512, b"\0")
def make(img, efi, files, limits=ALL):
    with open(img, "wb") as f: f.truncate(BLOCKS * 512)
    at = f"{img}@@{P[0][0] * 512}"; sh = lambda *c, **k: subprocess.run(c, check=True, **k)
    sh("mformat", "-F", "-c", "1", "-T", str(P[0][1]), "-H", str(P[0][0]), "-h", "16", "-s", "63", "-i", at, "::"); sh("mmd", "-i", at, "::/EFI", "::/EFI/BOOT"); sh("mcopy", "-i", at, efi, "::/EFI/BOOT/BOOTX64.EFI")
    for n, b in files.items(): sh("mcopy", "-i", at, "-", "::/" + n, input=b)
    with open(img, "r+b") as f:
        b = bytearray(512); b[:12] = b"SANDBOX DISK"; b[510:] = b"\x55\xAA"
        for i, (a, n) in enumerate(P): b[446 + 16 * i:462 + 16 * i] = bytes([0, 0xFE, 0xFF, 0xFF, 0xEF if i == 0 else 0xDA, 0xFE, 0xFF, 0xFF]) + a.to_bytes(4, "little") + n.to_bytes(4, "little")
        f.write(b + table(*limits)); f.seek(P[1][0] * 512); f.write(b"".join(fill(b) for b in range(P[1][0], BLOCKS)))
def volume(img, k, workspace, files={}):      # partition k becomes a FAT32 workspace with these files; `workspace`: the path of files/workspace.py, which looks at it and sets the count of free clusters to "unknown". -R 36: the clusters begin at a multiple of 8 blocks
    a, n = P[k - 1]; sh = lambda *c, **o: subprocess.run(c, check=True, stdout=subprocess.DEVNULL, **o)
    with tempfile.TemporaryDirectory() as t:
        v = t + "/v"; sh("mkfs.fat", "-F", "32", "-s", "8", "-R", "36", "-h", str(a), "-C", v, str(n // 2))
        for name, b in files.items(): sh("mcopy", "-i", v, "-", "::/" + name, input=b)
        b = open(v, "rb").read(); assert len(b) == n * 512
        with open(img, "r+b") as f: f.seek(a * 512); f.write(b)
    sh("python3", workspace, img, str(a))
if __name__ == "__main__":      # disk.py IMAGE r:FIRST-LAST .. w:FIRST-LAST ..: writes the table into an image of a sandbox disk
    import re, sys
    l = {"r": [], "w": []}
    for a in sys.argv[2:]: k, f, e = re.fullmatch(r"([rw]):(\d+)-(\d+)", a).groups(); assert int(f) <= int(e); l[k].append((int(f), int(e) - int(f) + 1))
    assert os.path.isfile(sys.argv[1]), "an image, not a disk"
    with open(sys.argv[1], "r+b") as f: assert f.read(12) == b"SANDBOX DISK"; f.seek(512); f.write(table(l["r"], l["w"]))
