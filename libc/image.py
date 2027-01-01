#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""image.py IMAGE OUT PROGRAM.. [-- FILE..]: a new disk image: OUT/sandbox.efi and the programs on partition 1 (names of at most 8 letters, typed in capitals or not), the files in a FAT32 volume on partition 2 (names 8.3). Never a real disk."""
import os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + "/../sandbox"); import disk
img, out, *rest = sys.argv[1:]; k = rest.index("--") if "--" in rest else len(rest); progs, files = rest[:k], rest[k + 1:]
assert progs and not os.path.exists(img), "IMAGE must be a new file"
read = lambda p: open(p, "rb").read()
assert all(len(os.path.basename(p)) <= 8 for p in progs)
disk.make(img, out + "/sandbox.efi", {os.path.basename(p).upper(): read(p) for p in progs})
disk.volume(img, 2, H + "/../files/workspace.py", {os.path.basename(f): read(f) for f in files})
