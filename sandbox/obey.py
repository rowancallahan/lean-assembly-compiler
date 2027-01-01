#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""obey.py OUT NANO [LINE ..]: is `Obey` (proofs/Rounds.lean), which the proofs assume, true of the running machine? QEMU stops before each record; then all of the memory of `sys` (288 MiB) the segments, the task state and the gates in BOSS, and all blocks of both disks are compared with what they were before the record, and with what `Obey` allows it to do.
Each run of a program of nano (record 3) is done once more by Lean, on the same bytes: the output must be the same. So for these records `Twin` (proofs/Blind.lean) is tested, too: the output comes from the input alone.
Every third read for a process fails: the test puts an error in place of the firmware's answer, and other bytes into the block. Not tested here: `Twin` for ring 3 (code/Ring3.lean proves that on Kraken). Needs numpy, and 2.5 GiB in /dev/shm."""
import collections, os, struct, subprocess, sys, tempfile, time
import numpy as np
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); O = os.path.abspath(sys.argv[1]); N = os.path.abspath(sys.argv[2]); LINE = sys.argv[3:]; del sys.argv[3:]      # test.py reads them, too
import disk, test
from machine import Machine, reach
START = 0x80000000; REC, V, W, SIZE = 0x800000, 0xB00000, 0xE000000, 0x12000000; CEL, BLK, INF, OUT = 0x1200000, 0x1320000, 0x1300000, 0x200000
NAMES = ["sys", "show", "words", "fat", "boxtables", "boxgates"]; TAB = [0x1340000 + 16384 * j for j in range(4)]; MEM = [0x2000000 + 0x4000000 * j for j in range(4)]
class Gdb:      # as much of GDB's protocol as we need
    def __init__(self, path): self.s = reach(path); self.s.settimeout(60); self.b = b""
    def answer(self):
        while True:
            i = self.b.find(b"$"); j = self.b.find(b"#", i)
            if i >= 0 and j >= 0 and len(self.b) >= j + 3: r = self.b[i + 1:j]; self.b = self.b[j + 3:]; self.s.sendall(b"+"); return r
            d = self.s.recv(65536); assert d, "QEMU has gone"; self.b += d
    def ask(self, q): self.s.sendall(b"$" + q + b"#%02x" % (sum(q) % 256)); return self.answer()
    def read8(self, a): r = self.ask(b"m%x,8" % a); assert len(r) == 16, r; return int.from_bytes(bytes.fromhex(r.decode()), "little")
def ranges(d):      # sorted places of words -> pieces, for a message
    return [hex(int(i) * 8) for i in d[:6]]
def loop_():      # `loop`: the number V, and the place of the next record
    image = open(f"{O}/s/image", "rb").read(); p = b"\x49\xbb" + (START + V).to_bytes(8, "little") + b"\x49\x8b\x9c\x23" + bytes(4); at = image.find(p); assert at >= 0 and image.count(p) == 1; return at
def back_():      # behind the firmware's read: the number V, and 0 as the answer
    image = open(f"{O}/s/image", "rb").read(); p = b"\x49\xbb" + (START + V).to_bytes(8, "little") + b"\x49\x89\x84\x23\xc0\0\0\0"; assert image.count(p) == 1; return START + image.find(p)
def programs():      # name -> rights, code: many reads, writes and flushes, allowed and refused, at odd places; four processes, one starting the next, each with requests before and after; and some of the random ones of test.py
    base = open(f"{O}/s/p_script", "rb").read(); test.SCRIPT = len(base); q, out, work = test.q, test.OUT, test.WORK; r, w, g = (84000, 10), (84104, 8), "r:84000-84009 w:84104-84111"
    io = [y for i in range(24) for y in (1, 84000 + i * 7 % 11, (out[0] + 4097 * i + 1, work[1] - 512 - 513 * i)[i % 2], 2, 84104 + i * 5 % 9, out[0] + 4097 * (i // 2 * 2) + 1 + i % 3, *((8, 5, 0) if i % 3 == 0 else ()))]
    deep = [1, 84003, out[0] + 5, 2, 84104, out[0] + 5, 6, 0, 0]
    for j in range(3): deep = [1, 84001 + j, out[0] + 9 * j + 1, *test.child(out[0] + 0x100000, q(*deep), [r], [w]), 2, 84105 + j, out[0] + 9 * j + 1, 8, 5, 0, 1, 84105 + j, work[0] + 3, 3, out[0], 5]
    return {"IO": (g, base + q(*io, 9, 0, 0)), "DEEP": (g, base + q(*deep, 9, 0, 0))} | {f"T{i}": (c[0], c[1]) for i, c in enumerate(test.cases_of("obey", 8))}
def main():
    t = tempfile.mkdtemp(prefix="obey", dir="/dev/shm"); img, img2, runs = f"{t}/disk", f"{t}/second", f"{t}/runs"; os.mkdir(runs)
    names = ("mark", "script", "flushes", "x87"); [test.program(n) for n in names]; more = programs()
    disk.make(img, f"{O}/sandbox.efi", {n.upper(): open(f"{O}/s/p_{n}", "rb").read() for n in names} | {n: f for n, (_, f) in more.items()} | {"ECHO": open(f"{O}/w/echo.x86", "rb").read()}); open(img2, "wb").write(os.urandom(1 << 20))
    m = Machine(img, ("-machine", "memory-backend=ram", "-object", f"memory-backend-file,id=ram,size=2G,mem-path={t}/ram,share=on", "-gdb", f"unix:{t}/gdb,server=on,wait=off", "-drive", f"format=raw,file={img2},if=virtio"), mem="2G", board="q35")
    lines = [f"{more[l][0]} {l.lower()}".strip() if l in more else l for l in LINE or [*LINES, *more]]; keys = collections.deque("".join(l + "\r" for l in lines)); count = collections.Counter(); seen = {}; kinds9 = collections.Counter()
    try:
        z = time.time()
        g = Gdb(f"{t}/gdb"); g.ask(b"?"); r = g.ask(b"Z1,%x,1" % (START + loop_())); assert r == b"OK", r
        ram = np.memmap(f"{t}/ram", np.uint8, "r"); D = [np.memmap(f, np.uint8, "r") for f in (img, img2)]; r = g.ask(b"c"); assert r[:1] in b"TS", r
        add = g.read8(START + V + 16); base = (START + add) % 2 ** 64; w = ram[base + W:base + W + SIZE]; now = w.view(np.uint64); s = np.array(w); old = s.view(np.uint64); d0 = [np.array(d) for d in D]; u8 = lambda a: int.from_bytes(w[a:a + 8].tobytes(), "little"); own = lambda a: int.from_bytes(ram[base + a:base + a + 8].tobytes(), "little"); at_boss = lambda: u8(CEL + 56) or own(V + 112)
        def doors(): z = bytearray(ram[at_boss() + 0x8000:at_boss() + 0xA000].tobytes()); z[0x2D] &= 0xFD; z[0x0D] &= 0xFE; z[0x15] &= 0xFE; z[0x1D] &= 0xFE; z[0x25] &= 0xFE; return bytes(z)      # segments, task state and gates, without the marks of the processor: `busy` at the task state, `accessed` at the four segments (Intel SDM 3A, 3.4.5.1, 9.2.2)
        gates = doors()
        mine = ram[base:base + W].view(np.uint64); was = np.array(mine); places = collections.defaultdict(set)      # the base's own memory: code, tables, numbers, buffer, the memory of nano's programs
        while True:
            i = own(V) - START; end = own(V + 216) - START; assert REC <= i < end <= REC + 0x200000 and (i - REC) % 16 == 0, ("the records have ended", hex(i), hex(end))
            a, b, c, k = struct.unpack("<4I", ram[base + i:base + i + 16].tobytes()); count[k] += 1; name = f"record {sum(count.values())}: {k} {a:#x} {b:#x} {c:#x}"; assert k != 7, "sys has stopped: " + m.text[-200:]
            if k == 5:
                if not keys: break
                m.send(keys.popleft())
            fails = k == 15 and count[15] % 3 == 0      # every third read for a process fails, and the driver leaves something in the block: a driver with a memory of its own may do that
            if fails:
                assert g.ask(b"Z1,%x,1" % back_()) == b"OK"; r = g.ask(b"s"); r = g.ask(b"c"); assert r[:1] in b"TS", r
                while g.ask(b"p10") != back_().to_bytes(8, "little").hex().encode(): r = g.ask(b"s"); r = g.ask(b"c"); assert r[:1] in b"TS", r      # number 16 is rip
                assert g.ask(b"M%x,200:" % (START + 0xA00000) + b"a7" * 512) == b"OK" and g.ask(b"P0=" + (2 ** 63 + 7).to_bytes(8, "little").hex().encode()) == b"OK" and g.ask(b"z1,%x,1" % back_()) == b"OK"
                for q in (b"s", b"c"): r = g.ask(q); assert r[:1] in b"TS", r      # up to the next record
            while (own(V) - START, own(V + 216) - START) == (i, end):      # one step first: else it stops at the same place at once. If the clock interrupts this step, it comes here again, and the record has not begun
                for q in (b"s", b"c"): r = g.ask(q); assert r[:1] in b"TS", r
            ch = np.nonzero(now != old)[0]; may = []; bad = lambda why: (name, why, ranges(ch))
            if k == 1: may = [(b, c)]; assert np.array_equal(w[b:b + c], s[a:a + c]), bad("not the copy")
            elif k == 2: may = [(a, 8)]; assert u8(a) == b + (c << 32), bad("not the number")
            elif k == 3:
                x = s[:b].tobytes(); n = own(V + 216) - START - REC if a == 0 else u8(CEL + 8); assert n <= (0x200000 if a == 0 else 0x1000000); y = (ram[base + REC:base + REC + n] if a == 0 else w[OUT:OUT + n]).tobytes()
                if a != 0: may = [(OUT, n), (CEL + 8, 8)]
                assert seen.setdefault((a, x), y) == y, bad("another output for the same input")
            elif k in (4, 15, 6, 14):
                e = INF + 32 + 48 * a; assert a < u8(CEL + 40) or u8(CEL + 40) == 0, bad("no such disk"); assert w[e + 6] == 0, bad("a partition, not a whole disk"); f = {92159: 0, 2047: 1}[u8(e + 16)]; q = (b + (c << 32)) * 512; said = u8(CEL + 24)
                if k in (4, 15): may = [(BLK, 512)] + [(CEL + 24, 8)] * (k == 15); assert (not w[BLK:BLK + 512].any() if fails else np.array_equal(w[BLK:BLK + 512], d0[f][q:q + 512])), bad("not the block")
                else: may = [(CEL + 24, 8)]
                assert k == 4 or said == (2 ** 64 - 5) * fails, bad("the disk says something else")
                if k == 6: assert np.array_equal(D[f][q:q + 512], s[BLK:BLK + 512]), bad("not written"); d0[f][q:q + 512] = s[BLK:BLK + 512]
            elif k in (5, 12): may = [(CEL + 16, 8)]
            elif k in (8, 10, 16): pass
            elif k == 13: assert 0x8000 <= b and b + c <= 0xA000, bad("elsewhere in BOSS"); gates = gates[:b - 0x8000] + s[a:a + c].tobytes() + gates[b - 0x8000 + c:]
            elif k == 9: j = TAB.index(b); kinds9[j] += 1; may = [(a, 1024), (MEM[j], 0x4000000)]
            elif k == 11: may = [(a, c)]; assert not w[a:a + c].any(), bad("not zero")
            else: assert False, bad("a kind that nobody knows")
            assert doors() == gates, bad("the segments, the task state or the gates have changed")
            at8 = ch * 8; whole = np.zeros(len(ch), bool)
            for lo, n in may: whole |= (at8 >= lo) & (at8 + 8 <= lo + n)
            for q in at8[~whole][:4096]:      # words at the edges, byte by byte: a place that must not change ends the test, so more than a few cannot come
                assert all(w[z] == s[z] or any(lo <= z < lo + n for lo, n in may) for z in range(int(q), int(q) + 8)), bad(f"changed outside of {may}: {int(q):#x}")
            assert (~whole).sum() <= 4096
            assert all(np.array_equal(x, y) for x, y in zip(D, d0)), bad("a block of a disk has changed that must not")
            old[ch] = now[ch]
            ch = np.nonzero(mine != was)[0]; was[ch] = mine[ch]; at8 = ch * 8      # `Back.below` and `Reply`: of the base's own memory only its numbers and, for a block, the buffer; for a program of nano also its output for `sys` and its place to work
            if k == 16: at8 = at8[(mine[ch] != 0) | (at8 < REC)]      # the wipe: what it changes becomes 0, and no code
            for lo, n in [(V, 0x4000)] + [(0xA00000, 512)] * (k in (4, 6, 15)) + [(REC, 0x200000), (0x1000000, W - 0x1000000)] * (k == 3): x = (at8 >= lo) & (at8 + 8 <= lo + n); places[k] |= set((at8[x] - V).tolist()) if lo == V else set(); at8 = at8[~x]
            assert len(at8) == 0, (name, "the base's own memory has changed", [hex(int(q)) for q in at8[:6]])
            if os.environ.get("SHOW"): print(f"{time.time() - z:.2f}", name, len(ch), flush=True)
        text = m.o.read(); print(f"ok   {sum(count.values())} records, each as Obey says: {dict(sorted(count.items()))}; ring 3 as process: {dict(kinds9)}", flush=True)
        print("     the base's own numbers that changed, from V on, by kind of record:", {k: [hex(q) for q in sorted(v)][:12] for k, v in sorted(places.items())}, flush=True)
        for n, ((a, x), y) in enumerate(seen.items()): open(f"{runs}/{n}.{NAMES[a]}.in", "wb").write(x); open(f"{runs}/{n}.{NAMES[a]}.out", "wb").write(y)
        subprocess.run(["bash", f"{H}/again.sh", t, N], check=True)
    finally: m.stop(); subprocess.run(["rm", "-r", "--", t], check=True)
LINES = ["", "echo a b", "nothere", "r:0-92159 w:83968-92159 script x", "mark", "r:84000-84010 w:84104-84111 flushes r:2 w:2 flushes", "r:1-0 echo", "ech\bho \\ a:b", "x87"]
if __name__ == "__main__": main()
