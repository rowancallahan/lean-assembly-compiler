#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""evil.py OUTDIR LEANDIR [NANO]: a machine in QEMU, started by its firmware, with disks that want to stop it: one claims more sectors than it has, one cannot read its first sector, one has 4096 bytes in a sector, one cannot read a sector in the middle of a file and one of a directory, and one has 12 volumes. The good disk must stay readable,
the list must say what is wrong with the others, and the pictures must be the ones of the specification, run by Lean. No disk may be changed. Needs what qemu.py needs, and its files OUTDIR/medium.efi. UNPROVEN test glue."""
import os, random, struct, sys, zlib
sys.argv = sys.argv[:3] + ["0", "1"] + sys.argv[3:]
from qemu import O, disk, play, build
from listing import everything, listing
def parts(img, first):      # a GPT with 12 partitions of 1 MiB, each with this first sector
    n = 14 * 2048; b = bytearray(n * 512); b[446:462] = bytes([0, 0, 2, 0, 0xEE, 255, 255, 255]) + struct.pack("<II", 1, n - 1); b[510:512] = b"\x55\xaa"; first = bytearray(first); first[32:36] = struct.pack("<I", 2048)
    es = b"".join(bytes.fromhex("a2a0d0ebe5b9334487c068b6b72699c7") + bytes([k + 1] * 16) + struct.pack("<QQQ", 2048 * (k + 1), 2048 * (k + 2) - 1, 0) + bytes(72) for k in range(12)).ljust(128 * 128, b"\0")
    for me, other, at in ((1, n - 1, 2), (n - 1, 1, n - 33)):
        h = lambda c: struct.pack("<8sIIIIQQQQ16sQIII", b"EFI PART", 0x10000, 92, c, 0, me, other, 34, n - 34, b"evil disk of 12.", at, 128, 128, zlib.crc32(es)); b[me * 512:me * 512 + 92] = h(zlib.crc32(h(0))); b[at * 512:at * 512 + len(es)] = es
    for k in range(12): b[2048 * (k + 1) * 512:2048 * (k + 1) * 512 + 512] = first
    open(img, "wb").write(b)
if __name__ == "__main__":
    build(); i = [f"{O}/evil{k}.img" for k in range(6)]; good = disk(i[0], 70, {"ok.txt": b"all is well\n"}, f"{O}/medium.efi"); two = disk(i[1], 40, {"cut.txt": b"half of this cannot be read\n" * 100, "ok.txt": b"still here\n"}, None); b = open(i[1], "rb").read()
    cut, efi = b.index(b"half of this") // 512 + 2, b.index(b".          \x10") // 512      # the third sector of cut.txt; the directory EFI
    disk(i[2], 40, {}, None); os.truncate(i[2], 20 << 20); open(i[3], "wb").truncate(20 << 20); open(i[4], "wb").write(b[:512].ljust(20 << 20, b"\0")); parts(i[5], b[:512])
    def drive(k, *bad): return ["-drive", f"if=none,id=d{k},format=raw,file.driver=blkdebug,file.image.driver=file,file.image.filename={i[k]}" + "".join(f",file.inject-error.{n}.event=read_aio,file.inject-error.{n}.sector={s},file.inject-error.{n}.errno=5" for n, s in enumerate(bad)), "-device", f"ide-hd,drive=d{k},bus=ide.{k}"]
    drives = drive(0) + drive(1, cut, efi) + drive(2) + drive(3, 0) + ["-drive", f"if=none,id=v,format=raw,file={i[4]}", "-device", "virtio-blk-pci,drive=v,logical_block_size=4096,physical_block_size=4096"] + drive(5)
    volumes = b"1:/ not opened: its sectors are not 512 bytes long\n2:/ 70 MiB\n3:/ 40 MiB\n4:/ not opened: it claims more sectors than it has\n5:/ not opened: its first sector cannot be read\n" + b"".join(b"%d:/ 1 MiB\n" % k for k in range(6, 18))
    look = lambda p: None if p.lower().startswith("3:/efi/") else listing(b, p[3:])
    fs = {"/": volumes, "//": volumes, "3://": everything(b, "3:/", look)} | {"2:/" + n: x for n, x in good.items()} | {"3:/" + n: x for n, x in two.items() if n != "cut.txt" and n[:3].lower() != "efi"} | {f"{k}:{e}": b"" for k in range(6, 18) for e in ("/", "//")}
    assert b"3:/EFI/ not looked into: cannot" in fs["3://"]
    ks = "ls\rcat 2:/ok.txt\rcat 3:/ok.txt\rcat 3:/cut.txt\rls 3:/efi\rfind 3:/ | tail -n 5\rcat 1:/ok.txt\rls 4:/\rcat 4:/ok.txt < 2:/ok.txt\rls 5:/ 2:/sub/\rls 6:/\rfind 9:/\rls 17:/\rcat 12:/ok.txt\rcat 18:/ok.txt\rcat ok.txt\rfind\rcat 3:/ok.txt | grep still\rls 2:/"
    r = play("evil", "medium", i, drives, fs, ks.encode(), random.Random(1)); print(r); sys.exit(r[:2] != "ok")
