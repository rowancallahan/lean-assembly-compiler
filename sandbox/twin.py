#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""twin.py OUT NANO: is `Twin` (proofs/Blind.lean), which the proofs assume, true of the running machine? One run is recorded (QEMU's record and replay: the same clock, keys and interrupts at the same instructions), and played twice: with the same disk, and with one that is different in every block of partitions 2 to 4 that the command may not read, but for the first ones of each partition, which are the firmware's to look at.
Both machines stop before each record: the record, and every byte of the memory of `sys` that has changed since the last one, must be the same in both. At the end the blocks that differed must still differ, but for those that were written. Needs numpy, and 5 GiB in /dev/shm."""
import hashlib, os, shutil, struct, subprocess, sys, tempfile, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
sys.argv[3:] = []; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import disk
from obey import O, START, REC, V, W, SIZE, Gdb, programs, loop_
from machine import Machine
READ = range(84000, 84010); WRITE = range(84100, 84105); FORBIDDEN = [b for b in range(83968, disk.BLOCKS) if b not in READ and all(not f <= b < f + 8 for f, _ in disk.P)]
def machine(t, mode, img, name, *more):
    return Machine(None, ("-icount", f"shift=auto,rr={mode},rrfile={t}/run", "-machine", "memory-backend=ram", "-object", f"memory-backend-file,id=ram,size=2G,mem-path={t}/ram{name},share=on", *more), mem="2G", board="q35", drive=("-drive", f"file={img},format=raw,if=none,id=d0", "-drive", "driver=blkreplay,if=none,image=d0,id=d1", "-device", "ide-hd,drive=d1"))
def play(t, img, name, total):      # -> for each record: itself, and a hash of what has changed
    m = machine(t, "replay", img, name, "-gdb", f"unix:{t}/gdb{name},server=on,wait=off"); l = []; h = hashlib.sha256()
    try:
        g = Gdb(f"{t}/gdb{name}"); g.ask(b"?"); r = g.ask(b"Z1,%x,1" % (START + loop_())); assert r == b"OK", r
        ram = np.memmap(f"{t}/ram{name}", np.uint8, "r"); r = g.ask(b"c"); assert r[:1] in b"TS", r
        base = (START + g.read8(START + V + 16)) % 2 ** 64; now = ram[base + W:base + W + SIZE].view(np.uint64); old = np.zeros_like(now); own = lambda a: int.from_bytes(ram[base + a:base + a + 8].tobytes(), "little")
        while True:
            i, end = own(V) - START, own(V + 216) - START; assert REC <= i < end <= REC + 0x200000
            ch = np.nonzero(now != old)[0]; new = now[ch]; old[ch] = new; h.update(ch.tobytes()); h.update(new.tobytes()); k = struct.unpack("<4I", ram[base + i:base + i + 16].tobytes()); l.append((k, len(ch), h.hexdigest()))
            if len(l) % 100 == 0: print(name, len(l), k, file=sys.stderr, flush=True)
            if k[3] == 5 and sum(x[0][3] == 5 for x in l) == total: return l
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
        with ProcessPoolExecutor(2) as ex: a, b = [j.result() for j in [ex.submit(play, t, f"{t}/{n}", n, total) for n in "ab"]]
        for n, (x, y) in enumerate(zip(a, b, strict=True)): assert x == y, f"BAD  record {n} of {len(a)}: {x[0]}, {y[0]}: not the same in both"
        x, y = (open(f"{t}/{n}", "rb").read() for n in "ab"); same = [b for b in FORBIDDEN if x[b * 512:b * 512 + 512] == y[b * 512:b * 512 + 512]]; assert same and all(b in WRITE for b in same), f"BAD  {same[:9]}"
        kinds = {k: sum(r[0][3] == k for r in a) for k in sorted({r[0][3] for r in a})}; print(f"ok   {len(a)} records, the memory of `sys` the same in both machines before each: {kinds}; {len(FORBIDDEN)} blocks were different, and are, but for {same}, which were written")
    finally: shutil.rmtree(t)
if __name__ == "__main__": main()
