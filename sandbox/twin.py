#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""twin.py OUT NANO: is `Twin` (proofs/Blind.lean), which the proofs assume, true of the running machine? One run is recorded (QEMU's record and replay: the same clock, keys and interrupts at the same instructions), and played twice: with the same disk, and with one that is different in every block of partitions 2 to 4 that the command may not read, but for the first ones of each partition, which are the firmware's to look at.
Both machines stop before each record: the record, the registers, and every byte of our memory (of the base, its buffer and its copies of what the firmware said, of `sys` and of the processes) that has changed since the last one, must be the same in both: that is what `Pair` (proofs/Kin.lean) assumes of the firmware, too. At the end the blocks that differed must still differ, but for those that were written. Needs numpy, and 5 GiB in /dev/shm."""
import hashlib, os, shutil, struct, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
sys.argv[3:] = []; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import disk
from obey import O, START, REC, V, W, SIZE, Gdb, programs, loop_
from machine import Machine
READ = range(84000, 84010); WRITE = range(84104, 84112); FORBIDDEN = [b for b in range(83968, disk.BLOCKS) if b not in READ and all(not f <= b < f + 8 for f, _ in disk.P)]
def machine(t, mode, img, name, *more):
    return Machine(None, ("-icount", f"shift=auto,rr={mode},rrfile={t}/run", "-machine", "memory-backend=ram", "-object", f"memory-backend-file,id=ram,size=2G,mem-path={t}/ram{name},share=on", *more), mem="2G", board="q35", drive=("-drive", f"file={img},format=raw,if=none,id=d0", "-drive", "driver=blkreplay,if=none,image=d0,id=d1", "-device", "ide-hd,drive=d1"))
def play(t, img, name, total):      # yields for each record: itself, and a hash of what has changed
    m = machine(t, "replay", img, name, "-gdb", f"unix:{t}/gdb{name},server=on,wait=off"); n = 0
    try:
        g = Gdb(f"{t}/gdb{name}"); g.ask(b"?"); r = g.ask(b"Z1,%x,1" % (START + loop_())); assert r == b"OK", r
        ram = np.memmap(f"{t}/ram{name}", np.uint8, "r"); r = g.ask(b"c"); assert r[:1] in b"TS", r
        base = (START + g.read8(START + V + 16)) % 2 ** 64; now = ram[base:base + W + SIZE].view(np.uint64); old = np.zeros_like(now); own = lambda a: int.from_bytes(ram[base + a:base + a + 8].tobytes(), "little")
        while True:
            i, end = own(V) - START, own(V + 216) - START; assert REC <= i < end <= REC + 0x200000
            ch = np.nonzero(now != old)[0]; new = now[ch]; old[ch] = new; k = struct.unpack("<4I", ram[base + i:base + i + 16].tobytes()); n += k[3] == 5; yield k, hashlib.sha256(ch.tobytes() + new.tobytes() + g.ask(b"g")).hexdigest()
            if n == total: return      # it waits for a key that does not come
            while (own(V) - START, own(V + 216) - START) == (i, end):
                for q in (b"s", b"c"): r = g.ask(q); assert r[:1] in b"TS", r
    finally: m.stop()
def main():
    t = tempfile.mkdtemp(prefix="twin", dir="/dev/shm"); more = programs()
    try:
        img = f"{t}/disk"; disk.make(img, f"{O}/sandbox.efi", {n: f for n, (_, f) in more.items()}); shutil.copy(img, f"{t}/a"); shutil.copy(img, f"{t}/b")
        with open(f"{t}/b", "r+b") as f:
            for b in FORBIDDEN: f.seek(b * 512); f.write(hashlib.sha512(b"other %d" % b).digest() * 8)
        lines = [f"{more[n][0]} {n.lower()}" for n in ("IO", "DEEP")]; m = machine(t, "record", img, "r")
        try: m.until("\n$ ", 90); said = [m.do(l) for l in lines]; m.read(.5)
        finally: m.stop()
        assert all(said), said; total = 1 + sum(len(l) + 1 for l in lines)      # so often it waits for a key
        kinds = {}; two = [play(t, f"{t}/{n}", n, total) for n in "ab"]
        with ThreadPoolExecutor(2) as ex:      # in step: after a difference the replay could not go on
            while True:
                x, y = ex.map(lambda g: next(g, None), two)
                if x != y: [g.close() for g in two]
                assert x == y, f"BAD  before record {sum(kinds.values())}, {x[0]} and {y[0]}: not the same in both"
                if x is None: break
                kinds[x[0][3]] = kinds.get(x[0][3], 0) + 1
        x, y = (open(f"{t}/{n}", "rb").read() for n in "ab"); same = [b for b in FORBIDDEN if x[b * 512:b * 512 + 512] == y[b * 512:b * 512 + 512]]; assert same and all(b in WRITE for b in same), f"BAD  {same[:9]}"
        print(f"ok   {sum(kinds.values())} records, the registers and all of our memory the same in both machines before each: {dict(sorted(kinds.items()))}; {len(FORBIDDEN)} blocks were different, and are, but for {same}, which were written")
    finally: shutil.rmtree(t)
if __name__ == "__main__": main()
