#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""workspace.py IMAGE [FIRST]: prepares a FAT32 volume for files/Change.lean, once, when it is made: the count of free clusters becomes "unknown", which FAT32 allows (then no operation writes that sector again, whose neighbour is the first sector of the volume).
IMAGE is a file, never a disk; FIRST: the block of the disk with which the volume begins. It stops with an error unless a cluster has at least 4096 bytes and the clusters begin at a multiple of 4096 bytes of the disk: so new content shares no physical sector of 4096 bytes with anything else."""
import os, stat, struct, sys
f = open(sys.argv[1], "r+b"); assert stat.S_ISREG(os.fstat(f.fileno()).st_mode), "only a file with an image, not a disk"
first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
def block(s): f.seek(512 * (first + s)); b = f.read(512); assert len(b) == 512; return b
b = block(0); size, per, table, copies = struct.unpack_from("<HBHB", b, 11); long, = struct.unpack_from("<I", b, 36); info, = struct.unpack_from("<H", b, 48)
assert b[510:] == b"\x55\xaa" and size == 512 and struct.unpack_from("<H", b, 22)[0] == 0 and long, "not FAT32 with sectors of 512 bytes"
assert per >= 8, f"a cluster has only {512 * per} bytes: make it with mkfs.fat -F 32 -s 8"
assert (first + table + copies * long) % 8 == 0, "the clusters do not begin at a multiple of 4096 bytes of the disk"
assert 0 < info < table; i = block(info); assert i[:4] == b"RRaA" and i[484:488] == b"rrAa" and i[508:] == b"\0\0\x55\xaa", "no count of free clusters where it should be"
f.seek(512 * (first + info) + 488); f.write(b"\xff" * 8)
old, = struct.unpack_from("<H", b, 19)
if old:      # mkfs.fat writes a small number of blocks to the old field, which FAT32 does not have: it goes to the new one, also in the copy of the first sector
    copy, = struct.unpack_from("<H", b, 50); assert 0 < copy < table and block(copy) == b and struct.unpack_from("<I", b, 32)[0] == 0
    for s in 0, copy: f.seek(512 * (first + s)); f.write(b[:19] + b"\0\0" + b[21:32] + struct.pack("<I", old) + b[36:])
f.close()
